// node verify-four-peg-marker.cjs
// High disks are numbered in increasing size. Pegs 0 and 1 must end empty.
// The extra smallest disk starts on 0, ends on 2 or 3, and moves at most m times.
"use strict";
const assert = require("node:assert/strict");

function highCosts(k, maxChanges, cap) {
  const count = 4 ** k, size = 4 * count, unseen = cap + 1;
  const top = new Uint8Array(4 * count).fill(k);
  for (let state = 0; state < count; state++) {
    let code = state;
    for (let d = 0; d < k; d++, code >>>= 2) {
      const slot = 4 * state + (code & 3);
      if (top[slot] === k) top[slot] = d;
    }
  }
  const goals = [];
  for (let mask = 0; mask < 2 ** k; mask++) {
    let state = 0, onLast = 0;
    for (let d = 0; d < k; d++) {
      const bit = (mask >> d) & 1;
      state += (2 + bit) * 4 ** d;
      onLast += bit;
    }
    goals.push({state, shorter: Math.min(onLast, k - onLast)});
  }

  let previous = new Uint8Array(size).fill(unseen);
  previous[0] = 0;
  const rows = [];
  for (let m = 1; m <= maxChanges; m++) {
    const distance = new Uint8Array(size).fill(unseen);
    const queue = Array.from({length: cap + 1}, () => []);
    for (let state = 0; state < count; state++) {
      const base = state * 4;
      const seed = Math.min(previous[base], previous[base+1], previous[base+2], previous[base+3]);
      if (seed > cap) continue;
      // A change of the marker costs no high move. Keeping it also fits the bound.
      for (let peg = 0; peg < 4; peg++) {
        const id = base + peg;
        distance[id] = seed;
        queue[seed].push(id);
      }
    }
    for (let cost = 0; cost < cap; cost++) {
      for (const id of queue[cost]) {
        if (distance[id] !== cost) continue;
        const marker = id & 3, base = id - marker;
        for (let a = 0; a < 4; a++) {
          if (a === marker) continue;
          const d = top[base + a];
          for (let b = 0; b < 4; b++) {
            if (b === marker || d >= top[base + b]) continue;
            const next = id + ((b - a) << (2 * d + 2));
            if (distance[next] > cost + 1) {
              distance[next] = cost + 1;
              queue[cost + 1].push(next);
            }
          }
        }
      }
    }
    const best = new Uint8Array(1 + Math.floor(k / 2)).fill(unseen);
    for (const {state, shorter} of goals) {
      best[shorter] = Math.min(best[shorter], distance[4 * state + 2], distance[4 * state + 3]);
    }
    rows.push(Array.from(best));
    previous = distance;
  }
  return rows;
}

if (require.main === module) {
  for (let k = 5; k <= 9; k++) {
    const rows = highCosts(k, 7, 35);
    if (k === 5) assert.deepEqual(rows[2], [13, 10, 10]);
    for (let m = 1; m < rows.length; m++) {
      assert.ok(rows[m].every((cost, i) => cost <= rows[m-1][i]));
    }
    console.log(JSON.stringify({k, cap: 35, byMarkerMovesAndSmallerPile: rows}));
  }
}
module.exports = {highCosts};
