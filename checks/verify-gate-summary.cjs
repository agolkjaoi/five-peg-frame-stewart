// node verify-gate-summary.cjs PARENT67.bin
"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const {board} = require("./verify21.cjs");
const {checkShortSuffixes} = require("./verify-split.cjs");

const n = 20;
const full = (1 << n) - 1;
const height = new Uint8Array(full + 1);
for (let m = 1; m <= full; m++) height[m] = 1 + height[m & (m - 1)];
const top = m => m ? 31 - Math.clz32(m & -m) : n;
const disks = m => Array.from({length: n}, (_, i) => i).filter(i => m & (1 << i));

// Exact corner distances through 67. A shortest path to any such gate
// lies entirely inside this corridor since the gate is an evacuation goal.
function prefixGates(file) {
  const data = fs.readFileSync(file);
  assert.equal(data.toString("ascii", 0, 4), "H5G1");
  assert.equal(data.readUInt32LE(4), n);
  assert.equal(data.readUInt32LE(8), 67);
  const count = data.readUInt32LE(12);
  assert.equal(data.length, 16 + 8 * count);
  const depth = new Map();
  for (let i = 0; i < count; i++) depth.set(Number(data.readBigUInt64LE(16 + 8*i)), -1);
  assert.equal(depth.size, count);
  assert.equal(depth.get(0), -1);
  const graph = board(n);
  const queue = [0], groups = new Map();
  depth.set(0, 0);
  for (const state of queue) {
    const p = depth.get(state);
    if (graph.isGoal(state)) {
      assert.ok(p >= 63);
      let code = state;
      const pegs = [0, 0, 0, 0, 0];
      for (let i = 0; i < n; i++) {
        pegs[code % 5] |= 1 << i;
        code = Math.floor(code / 5);
      }
      const parked = pegs.slice(1).filter(Boolean);
      while (parked.length < 3) parked.push(0);
      for (const [i, x] of parked.entries()) {
        const t = height[x];
        if (t < 2 || t > 4 || p + 1 + Math.max(t, 2*t - 3) >= 71) continue;
        const b = parked[(i + 1) % 3], c = parked[(i + 2) % 3];
        if (!groups.has(x)) groups.set(x, []);
        groups.get(x).push({p, b, c});
      }
    }
    if (p === 67) continue;
    graph.neighbors(state, next => {
      if (depth.get(next) !== -1) return;
      depth.set(next, p+1);
      queue.push(next);
    });
  }
  assert.equal(queue.length, count);
  return groups;
}

function first(mask, count) {
  let rest = mask;
  for (let i = 0; i < count; i++) rest &= rest - 1;
  return mask ^ rest;
}

function cappedSuffix(table, x, b, c) {
  const t = height[x];
  if (t === 2) return Math.max(top(b), top(c)) > top(x) ? 2 : 3;
  const keep = t === 3 ? 4 : 2;
  b = first(b, keep);
  c = first(c, keep);
  let word = 0, place = 1;
  for (let m = x | b | c; m; m &= m-1) {
    const bit = m & -m;
    if (b & bit) word += place;
    if (c & bit) word += 2 * place;
    place *= 3;
  }
  const q = table[place + word];
  assert.ok(q >= 3 && q <= 7);
  return q;
}

// Pegs B and C may be exchanged. For mixed height/top keys, label the
// peg containing the smallest non-X disk first, so the pairing is kept.
const features = [
  ["X", () => 0],
  ...[1, 2, 3, 4].map(k => [`X + heights capped at ${k}`, (x,b,c) => Math.min(k,height[b],height[c])]),
  ["X + both heights at least 3", (x,b,c) => Number(Math.min(height[b],height[c])>=3)],
  ["X + heights", (x,b,c) => Math.min(height[b],height[c])],
  ["X + tops", (x,b,c) => Math.max(top(b),top(c))],
  ["X + heights + tops", (x,b,c) => top(b)<top(c) ? 32*height[b]+top(c) : 32*height[c]+top(b)],
];

// Track only those of the three globally largest small disks that are on
// X. Distinguish whether these k disks use zero, one or both of B and C.
function blockerBound(t, k, tall) {
  const heightLower = tall ? 3 : 0;
  const onePeg = [0,1,2,4][k] + Math.max(0,heightLower-(3-k));
  const bothPegs = k + (n-t)-(3-k);
  return Math.max(t, 2*t-3, t-k + Math.min(2**k-1,onePeg,bothPegs));
}

function summarize(file) {
  const groups = prefixGates(file);
  const lookup = new Uint8Array(2 * 3 ** 11);
  checkShortSuffixes((word, size, t, q) => { lookup[3 ** size + word] = q; });
  const results = features.map(() => ({best: 71, below: 0}));
  let alternatives = 0, cheapGates = 0;
  const profiles = new Map();
  for (const [x, gates] of groups) {
    const t = height[x], k = height[x >>> (n-3)];
    cheapGates += gates.length;
    const rest = full ^ x;
    const minima = features.map(() => new Map());
    for (let b = rest; ; b = (b-1) & rest) {
      const c = rest ^ b;
      if (b >= c) {
        alternatives++;
        const q = cappedSuffix(lookup,x,b,c);
        assert.ok(Math.min(7,blockerBound(t,k,Math.min(height[b],height[c])>=3)) <= q);
        for (let i=0; i<features.length; i++) {
          const key = features[i][1](x,b,c);
          const old = minima[i].get(key);
          if (!old || q < old.q) minima[i].set(key,{q,b,c});
        }
      }
      if (!b) break;
    }
    for (const gate of gates) {
      const actualQ = cappedSuffix(lookup,x,gate.b,gate.c);
      const tall = Math.min(height[gate.b],height[gate.c])>=3;
      const bound = blockerBound(t,k,tall);
      assert.ok(gate.p+1+bound >= 71);
      const key = [t,k,tall].join(",");
      const profile = profiles.get(key) ?? {count:0, p:Infinity, qBound:bound};
      profile.count++;
      profile.p = Math.min(profile.p,gate.p);
      profiles.set(key,profile);
      assert.ok(gate.p+1+actualQ >= 71);
      for (let i=0; i<features.length; i++) {
        const key = features[i][1](x,gate.b,gate.c);
        const suffix = minima[i].get(key);
        const total = gate.p+1+suffix.q;
        if (total < 71) results[i].below++;
        if (total < results[i].best) {
          results[i].best = total;
          results[i].witness = {x:disks(x), p:gate.p, actualQ,
            front:[disks(gate.b),disks(gate.c)], q:suffix.q, back:[disks(suffix.b),disks(suffix.c)]};
        }
      }
    }
  }
  assert.deepEqual(results.map(result => result.best), [68,69,70,71,71,71,71,69,71]);
  assert.equal(cheapGates, 30);
  console.log({cheapGates, xSets: groups.size, alternatives});
  for (const [key,profile] of [...profiles].sort()) console.log("t,k,tall:",key,profile);
  for (let i=0; i<features.length; i++)
    console.log(features[i][0], JSON.stringify(results[i]));
}

summarize(process.argv[2]);
