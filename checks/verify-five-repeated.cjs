// Exact distances for the five-peg alternating clearance problem.
// Run with Node.js: node verify-five-repeated.cjs 8
"use strict";
const assert = require("node:assert/strict");

function graph(n, outerDisks = 0) {
  const powers = Array.from({length: n}, (_, i) => 5 ** i);
  const size = 5 ** n;
  const offsets = new Int32Array(size + 1);
  const edges = new Int32Array(10 * size);
  const tops = new Int8Array(5);
  let used = 0;
  for (let state = 0; state < size; state++) {
    tops.fill(n);
    let digits = state;
    for (let i = 0; i < n; i++) {
      const peg = digits % 5;
      if (tops[peg] === n) tops[peg] = i;
      digits = Math.floor(digits / 5);
    }
    offsets[state] = used;
    for (let a = 0; a < 5; a++) {
      for (let b = a + 1; b < 5; b++) {
        // In a restricted run the largest outerDisks may move only on 0,3,4.
        if (Math.min(tops[a], tops[b]) >= n - outerDisks &&
            (a === 1 || a === 2 || b === 1 || b === 2)) continue;
        if (tops[a] < tops[b]) edges[used++] = state + (b-a) * powers[tops[a]];
        if (tops[b] < tops[a]) edges[used++] = state + (a-b) * powers[tops[b]];
      }
    }
  }
  offsets[size] = used;
  const count = 3 ** n;
  const start = new Int32Array(count), goal = new Int32Array(count);
  const mask = new Int32Array(count);
  for (let key = 0; key < count; key++) {
    let digits = key;
    for (let i = 0; i < n; i++) {
      const peg = digits % 3;
      digits = Math.floor(digits / 3);
      start[key] += peg * powers[i];
      goal[key] += (peg === 0 ? 4 : peg) * powers[i];
      if (peg === 0) mask[key] |= 1 << i;
    }
  }
  const distance = new Int32Array(size), queue = new Int32Array(size);
  // Shortest paths to the checkpoint states, each with its own continuation cost.
  function oneMoreStage(cost) {
    const seeds = [];
    for (let key = 0; key < count; key++) (seeds[cost[key]] ??= []).push(goal[key]);
    distance.fill(-1);
    let head = 0, tail = 0;
    for (let d = 0; d < seeds.length || head < tail; d++) {
      for (const state of seeds[d] ?? []) {
        if (distance[state] !== -1) continue;
        distance[state] = d;
        queue[tail++] = state;
      }
      const end = tail;
      while (head < end) {
        const state = queue[head++];
        for (let k = offsets[state]; k < offsets[state+1]; k++) {
          const next = edges[k];
          if (distance[next] !== -1) continue;
          distance[next] = d+1;
          queue[tail++] = next;
        }
      }
    }
    return start.map(state => distance[state]);
  }
  return {count, mask, oneMoreStage};
}

function candidate(n, mask, m) {
  const weights = [];
  for (let i = 0; i < n; i++) {
    if (!(mask & (1 << i))) continue;
    let j = 0;
    while ((j+1)*(j+2)*(j+3)/6 <= i) j++;
    weights.push(2 ** j);
  }
  let best = 0;
  // Beyond the largest weight the sum is constant and both deductions grow.
  for (let l = 0; 2 ** l <= Math.max(1, ...weights); l++) {
    const q = 2 ** l;
    let c = 0;
    for (let k = 1; k <= l+1; k++) c = Math.min(c, m*(2**k-1)-k*q);
    const w = weights.reduce((sum, weight) => sum + Math.min(q, weight), 0);
    best = Math.max(best, w - (1+l*(l-1)/2)*q + 1 + c);
  }
  return best;
}

function verifyCandidate(n) {
  const {count, mask, oneMoreStage} = graph(n);
  let previous = new Int32Array(count), previousGain;
  const tower = [];
  for (let m = 1; ; m++) {
    const values = oneMoreStage(previous);
    const byMask = Array.from({length: 2**n}, (_, e) => candidate(n, e, m));
    const gains = values.map((v, key) => v-previous[key]);
    for (let key = 0; key < count; key++) {
      assert.ok(values[key] >= byMask[mask[key]]);
      assert.ok(gains[key] >= 0);
      if (previousGain) assert.ok(gains[key] <= previousGain[key]);
    }
    assert.equal(values[0], byMask[mask[0]]);
    if (gains.every(gain => gain === 0)) {
      // The distance transform is now at a fixed point. Check the candidate
      // there also at its eventual saturation value, for every initial state.
      const saturated = byMask.map((_, e) => candidate(n, e, 2 ** n));
      assert.ok(values.every((v, key) => v >= saturated[mask[key]]));
      assert.equal(values[0], saturated[mask[0]]);
      console.log([n,count,m,m*count,tower.join(",")].join("\t"));
      break;
    }
    if (tower.at(-1) !== values[0]) tower.push(values[0]);
    previous = values;
    previousGain = gains;
  }
}

if (require.main === module) {
  const limit = Number(process.argv[2] ?? 8);
  if (!Number.isInteger(limit) || limit < 1 || limit > 8) throw Error("Expected 1..8");
  console.log("disks\tstarts\tfirst unchanged round\tchecks\tfull-tower costs up to saturation");
  for (let n = 1; n <= limit; n++) verifyCandidate(n);
}
module.exports = {graph};
