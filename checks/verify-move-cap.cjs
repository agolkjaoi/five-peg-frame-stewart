// Check per-disk move caps by BFS, with and without peg relabeling.
// Run: node verify-move-cap.cjs
"use strict";
const assert = require("node:assert/strict");

function evacuate(n, quotient, pegCount = 5, cap = 3) {
  const radix = cap <= 3 ? 4 : 8;
  const place = Array.from({length: n}, (_, i) => pegCount ** i);
  const counter = Array.from({length: n}, (_, i) => radix ** i);
  assert.ok(cap < radix && Number.isSafeInteger(radix ** n));
  const pegValue = new Int32Array(2 ** n);
  for (let mask = 1; mask < pegValue.length; mask++) {
    const lowest = mask & -mask;
    pegValue[mask] = pegValue[mask - lowest] + place[Math.log2(lowest)];
  }
  const lowBits = (4 ** n - 1) / 3;
  function dominates(a, b) {
    if (quotient && radix === 4 && n <= 15) {
      // Each two-bit field is one count. Compare its high bit first.
      const ah = (a >>> 1) & lowBits, bh = (b >>> 1) & lowBits;
      return !(ah & ~bh) && !(a & ~b & lowBits & ~(ah ^ bh));
    }
    for (let i = 0; i < n; i++, a = Math.floor(a / radix), b = Math.floor(b / radix))
      if (a % radix > b % radix) return false;
    return true;
  }

  const profiles = new Map([[0, [0]]]);
  let states = [0], costs = [0], visited = 0;
  const tops = new Int8Array(pegCount), pegs = new Int32Array(pegCount);
  for (let length = 0; states.length; length++) {
    const nextStates = [], nextCosts = [];
    for (let j = 0; j < states.length; j++) {
      const state = states[j], cost = costs[j];
      visited++;
      tops.fill(n);
      pegs.fill(0);
      let code = state;
      for (let i = 0; i < n; i++, code = Math.floor(code / pegCount)) {
        const peg = code % pegCount;
        if (tops[peg] === n) tops[peg] = i;
        pegs[peg] |= 1 << i;
      }
      if (!pegs[0] && tops.subarray(1).includes(n)) return {length, visited};
      for (let from = 0; from < pegCount; from++) {
        const i = tops[from];
        if (i === n || Math.floor(cost / counter[i]) % radix === cap) continue;
        const nextCost = cost + counter[i];
        for (let to = 0; to < pegCount; to++) {
          if (tops[to] <= i) continue;
          let nextState = state + (to - from) * place[i];
          if (quotient) {
            const bit = 1 << i;
            pegs[from] ^= bit;
            pegs[to] ^= bit;
            const other = pegs.slice(1).sort().reverse();
            nextState = 0;
            for (let p = 0; p < other.length; p++) nextState += (p + 1) * pegValue[other[p]];
            pegs[from] ^= bit;
            pegs[to] ^= bit;
          }
          const existing = profiles.get(nextState);
          if (existing && existing.some(old => dominates(old, nextCost))) continue;
          if (existing) existing.push(nextCost);
          else profiles.set(nextState, [nextCost]);
          nextStates.push(nextState);
          nextCosts.push(nextCost);
        }
      }
    }
    states = nextStates;
    costs = nextCosts;
  }
  return {length: null, visited};
}

for (const quotient of [true, false]) {
  for (const [cap, max, moves] of [[5, 9, 24], [6, 10, 32], [7, 10, 32]]) {
    for (const n of [max, max + 1]) {
      const result = evacuate(n, quotient, 4, cap);
      assert.equal(result.length, n === max ? moves : null);
      console.log(JSON.stringify({pegs: 4, cap, n, quotient, ...result}));
    }
  }
  for (const n of [5, 6]) {
    const result = evacuate(n, quotient, 4);
    assert.equal(result.length, n === 5 ? 8 : null);
    console.log(JSON.stringify({pegs: 4, n, quotient, ...result}));
  }
  for (const n of [9, 10]) {
    const result = evacuate(n, quotient);
    assert.equal(result.length, n === 9 ? 15 : null);
    console.log(JSON.stringify({n, quotient, ...result}));
  }
}
