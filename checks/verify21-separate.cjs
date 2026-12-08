// Independent verification with separate searches for each possible deleted disk.
// Run with Node.js: node verify21-separate.cjs
"use strict";

const assert = require("node:assert/strict");
const PEGS = 5;
const CHUNK = 5;
const RADIX = PEGS ** CHUNK;
const parts = new Uint8Array(RADIX * PEGS);
for (let code = 0; code < RADIX; code++) {
  let x = code;
  for (let disk = 0; disk < CHUNK; disk++) {
    parts[code * PEGS + x % PEGS] |= 1 << disk;
    x = Math.floor(x / PEGS);
  }
}

function board(n) {
  assert.ok(n <= 25, "exact integer coding supports up to 25 disks");
  const powers = Array.from({length: n}, (_, i) => PEGS ** i);
  const full = (1 << n) - 1;
  // For 24 disks the four largest positions have just 52 possible
  // canonical words. A dense prefix times 5^20 is still an exact integer.
  const lowWidth = n >= 24 ? 20 : n;
  const lowMask = (1 << lowWidth) - 1;
  const lowRadix = PEGS ** lowWidth;
  const highWords = [];
  const highIndex = new Int16Array(PEGS ** 4).fill(-1);
  if (n === 24) {
    for (let word = 0; word < highIndex.length; word++) {
      const pos = word * PEGS;
      if (parts[pos+1] >= parts[pos+2] && parts[pos+2] >= parts[pos+3] &&
          parts[pos+3] >= parts[pos+4]) {
        highIndex[word] = highWords.length;
        highWords.push(word);
      }
    }
    assert.equal(highWords.length, 52);
    assert.ok(Number.isSafeInteger(highWords.length * lowRadix));
  }
  const placeSum = new Float64Array(lowMask + 1);
  for (let mask = 1; mask <= lowMask; mask++) {
    const bit = mask & -mask;
    placeSum[mask] = placeSum[mask - bit] + powers[31 - Math.clz32(bit)];
  }
  function decode(code) {
    const pegs = [0, 0, 0, 0, 0];
    if (n >= 24) {
      const word = n===25 ? Number(code/BigInt(lowRadix)) : highWords[Math.floor(code/lowRadix)];
      const pos = word * PEGS;
      for (let peg = 1; peg < PEGS; peg++) pegs[peg] = parts[pos+peg] << lowWidth;
      code = n===25 ? Number(code%BigInt(lowRadix)) : code%lowRadix;
    }
    for (let shift = 0; shift < lowWidth; shift += CHUNK) {
      const offset = (code % RADIX) * PEGS;
      for (let peg = 1; peg < PEGS; peg++) {
        pegs[peg] |= parts[offset + peg] << shift;
      }
      code = Math.floor(code / RADIX);
    }
    pegs[0] = full ^ (pegs[1] | pegs[2] | pegs[3] | pegs[4]);
    return pegs;
  }
  function encode(pegs) {
    // At n=23, assign the largest non-source mask label 1. The top digit
    // is then at most 1, so every canonical code is below 2 * 5^22 < 2^53.
    const masks = pegs.slice(1).sort(n >= 23 ? (a,b) => b-a : (a,b) => a-b);
    if (n >= 24) {
      let word = 0, suffix = 0;
      for (let i = 0; i < masks.length; i++) {
        word += (i+1) * placeSum[masks[i] >>> lowWidth];
        suffix += (i+1) * placeSum[masks[i] & lowMask];
      }
      return n===25 ? BigInt(word)*BigInt(lowRadix)+BigInt(suffix) : highIndex[word]*lowRadix+suffix;
    }
    return placeSum[masks[0]] + 2*placeSum[masks[1]] +
           3*placeSum[masks[2]] + 4*placeSum[masks[3]];
  }
  function neighbors(id, visit) {
    const pegs = decode(id);
    for (let from = 0; from < PEGS; from++) {
      const bit = pegs[from] & -pegs[from];
      if (!bit) continue;
      for (let to = 0; to < PEGS; to++) {
        if (pegs[to] && (pegs[to] & -pegs[to]) <= bit) continue;
        pegs[from] ^= bit;
        pegs[to] ^= bit;
        visit(encode(pegs));
        pegs[to] ^= bit;
        pegs[from] ^= bit;
      }
    }
  }
  function goal(id) {
    const pegs = decode(id);
    return !pegs[0] && !pegs[n >= 23 ? 4 : 1];
  }
  return {powers, decode, encode, neighbors, goal, start:n===25?0n:0};
}

// Every candidate path of the required length survives the forward pass.
// The backward pass finds precisely the vertices on such paths.
function corridor(graph, budget, distances, keep) {
  distances.set(graph.start,1);
  let frontier = [graph.start];
  const ends = new Set();
  for (let d = 0; d <= budget && frontier.length; d++) {
    const next = [];
    for (const state of frontier) {
      if (graph.goal(state)) ends.add(state);
      if (d === budget) continue;
      graph.neighbors(state, id => {
        if (distances.get(id) !== 0) return;
        distances.set(id,d+2);
        next.push(id);
      });
    }
    frontier = next;
  }
  frontier = Array.from(ends);
  const local = new Set(ends);
  for (let d = 1; frontier.length; d++) {
    const next = [];
    for (const state of frontier) {
      graph.neighbors(state, id => {
        if (local.has(id)) return;
        const reached = distances.get(id);
        if (!reached || reached-1+d > budget) return;
        local.add(id);
        next.push(id);
      });
    }
    frontier = next;
  }
  for (const id of local) keep.add(id);
}

function separateLifts(n, old, budget = 4 * n - 18) {
  const graph = board(n);
  const keep = new Set();
  if (!old) {
    const distances = new Uint8Array(PEGS ** n);
    corridor(graph,budget,{
      get: id => distances[id],
      set: (id,d) => { distances[id] = d; },
    },keep);
    return keep;
  }
  const wideParents = n >= 23 ? Array.from(old, board(n-1).decode) : null;
  for (const [rank, power] of graph.powers.entries()) {
    const allowed = new Map();
    if (wideParents) {
      // A raw noncanonical base-five code here can exceed 2^53. Insert
      // directly into the peg masks, and only encode after canonicalization.
      const bit = 1 << rank, low = bit - 1;
      for (const parent of wideParents) {
        const masks = parent.map(mask => (mask & low) | ((mask & ~low) << 1));
        for (let peg = 0; peg < PEGS; peg++) {
          masks[peg] |= bit;
          allowed.set(graph.encode(masks), 0);
          masks[peg] ^= bit;
        }
      }
    } else {
      for (const parent of old) {
        const low = parent % power;
        const inserted = (parent-low)*PEGS + low;
        for (let peg = 0; peg < PEGS; peg++) {
          const raw = inserted + peg*power;
          allowed.set(graph.encode(graph.decode(raw)),0);
        }
      }
    }
    corridor(graph,budget,allowed,keep);
  }
  return keep;
}

module.exports = {board, separateLifts};

if (require.main === module) {
  const expected = [81811,120417,129633,110154,81200,48719,22138,5622,0];
  let previous;
  for (let n = 12; n <= 20; n++) {
    previous = separateLifts(n,previous);
    console.log(`m=${n}  corridor vertices=${previous.size}`);
    assert.equal(previous.size,expected[n-12]);
  }
}
