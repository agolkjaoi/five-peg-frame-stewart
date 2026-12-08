// Run with Node.js: node verify21.cjs
// Disk 0 is the smallest. A base-five digit gives its disk's peg.
"use strict";

const assert = require("node:assert/strict");
const PEGS = 5;

// Fix peg 0. Give the four other pegs names 1,2,3,4 as they first appear
// when scanning from the largest disk down. Carry that partial renaming
// from one chunk of five disk positions to the next.
function makeRenamer(width) {
  const size = PEGS ** width;
  const maps = [[0, -1, -1, -1, -1]];
  const ids = new Map([[maps[0].join(","), 0]]);
  const tables = [];
  for (let id = 0; id < maps.length; id++) {
    const codes = new Uint32Array(size);
    const tails = new Uint8Array(size);
    for (let code = 0; code < size; code++) {
      const map = maps[id].slice();
      let nextLabel = Math.max(...map) + 1;
      let normalized = 0;
      for (let place = size / PEGS; place >= 1; place /= PEGS) {
        const peg = Math.floor(code / place) % PEGS;
        if (map[peg] === -1) map[peg] = nextLabel++;
        normalized += map[peg] * place;
      }
      const key = map.join(",");
      if (!ids.has(key)) {
        ids.set(key, maps.length);
        maps.push(map);
      }
      codes[code] = normalized;
      tails[code] = ids.get(key);
    }
    tables.push({codes, tails});
  }
  return tables;
}

function describeChunk(width) {
  const size = PEGS ** width;
  const tops = new Uint8Array(size * PEGS).fill(width);
  const masks = new Uint8Array(size);
  for (let code = 0; code < size; code++) {
    let digits = code;
    for (let disk = 0; disk < width; disk++) {
      const peg = digits % PEGS;
      digits = Math.floor(digits / PEGS);
      const slot = code * PEGS + peg;
      if (tops[slot] === width) tops[slot] = disk;
      masks[code] |= 1 << peg;
    }
  }
  return {tops, masks};
}

const chunkWidth = 5;
const chunkBase = PEGS ** chunkWidth;
const maps = makeRenamer(chunkWidth);
const chunks = describeChunk(chunkWidth);

function board(n) {
  const chunksNeeded = Math.ceil(n / chunkWidth);
  const strides = Array.from({length: chunksNeeded}, (_, k) => chunkBase ** k);
  const powers = Array.from({length: n}, (_, i) => PEGS ** i);
  const tops = new Uint8Array(PEGS);
  function canonical(raw) {
    let names = 0;
    let key = 0;
    for (let k = chunksNeeded - 1; k >= 0; k--) {
      const digit = Math.floor(raw / strides[k]) % chunkBase;
      const map = maps[names];
      key += map.codes[digit] * strides[k];
      names = map.tails[digit];
    }
    return key;
  }
  function neighbors(state, visit) {
    tops.fill(n);
    let raw = state;
    for (let k = 0; k < chunksNeeded; k++) {
      const code = raw % chunkBase;
      raw = Math.floor(raw / chunkBase);
      for (let peg = 0; peg < PEGS; peg++) {
        const at = chunks.tops[code * PEGS + peg];
        const disk = k * chunkWidth + at;
        if (at < chunkWidth && disk < tops[peg]) tops[peg] = disk;
      }
    }
    for (let from = 0; from < PEGS; from++) {
      for (let to = 0; to < PEGS; to++) {
        const disk = tops[from];
        if (disk < tops[to]) visit(canonical(state + (to - from) * powers[disk]), disk);
      }
    }
  }
  const lastWidth = n - (chunksNeeded - 1) * chunkWidth;
  const last = describeChunk(lastWidth);
  function isGoal(state) {
    let occupied = 0;
    for (let k = 0; k < chunksNeeded - 1; k++) {
      occupied |= chunks.masks[state % chunkBase];
      state = Math.floor(state / chunkBase);
    }
    occupied |= last.masks[state];
    return (occupied & 1) === 0 && occupied !== 0b11110;
  }
  return {canonical, neighbors, isGoal, powers};
}

function computeTube(n, budget, previous, firstRank = 0, endRank = n) {
  const {canonical, neighbors, isGoal, powers} = board(n);
  const allowed = previous ? new Map() : null;
  const direct = allowed ? null : new Uint8Array(PEGS ** n);
  if (allowed) {
    // In a batch, the same deleted rank can be chosen along the whole path.
    const insertions = powers.slice(firstRank, endRank);
    for (const state of previous) {
      for (const power of insertions) {
        const low = state % power;
        const inserted = (state - low) * PEGS + low;
        for (let peg = 0; peg < PEGS; peg++) {
          const id = canonical(inserted + peg * power);
          allowed.set(id, 0);
        }
      }
    }
    console.log(n, "allowed", allowed.size);
  }
  const get = allowed ? id => allowed.get(id) : id => direct[id];
  // Zero means permitted and unvisited. Missing keys are outside the graph.
  const set = allowed
    ? (id, value) => allowed.set(id, value)
    : (id, value) => { direct[id] = value; };
  assert.equal(get(0), 0);
  set(0, 1);
  const goals = [];
  let layer = [0];
  for (let depth = 0; depth <= budget && layer.length; depth++) {
    const next = [];
    for (const state of layer) {
      if (isGoal(state)) goals.push(state);
      if (depth === budget) continue;
      neighbors(state, id => {
        if (get(id) !== 0) return;
        set(id, depth + 2);
        next.push(id);
      });
    }
    layer = next;
  }
  console.log(n, "goals", goals.length, "min", goals.length ? get(goals[0]) - 1 : null);
  // Reverse distance plus forward distance must fit within the same budget.
  const tube = new Set(goals);
  layer = goals;
  for (let depth = 1; layer.length; depth++) {
    const next = [];
    for (const state of layer) {
      neighbors(state, id => {
        const forward = get(id);
        if (!forward || forward - 1 + depth > budget || tube.has(id)) return;
        tube.add(id);
        next.push(id);
      });
    }
    layer = next;
  }
  console.log(n, "tube", tube.size);
  return tube;
}

module.exports = {board, computeTube};

if (require.main === module) {
  let previous;
  for (let n = 12; n <= 20; n++) {
    previous = computeTube(n, 4 * n - 18, previous);
    assert.equal(previous.size === 0, n === 20);
  }
}
