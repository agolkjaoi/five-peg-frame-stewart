// node verify-four-peg-gate-bound.cjs
// Rule out 50 moves for 12 disks with six initially on peg 2, using
// only distances for at most 11 disks and projections of the prefix.
// On a geodesic to a full tower the largest disk moves directly. Reverse
// the path: if its first two moves are 0->p->r and r is nonzero, exchange
// p and r up to its second move, then omit that move. The smaller disks
// avoid both pegs at the join. If r is zero, omit both moves instead.
"use strict";
const assert = require("node:assert/strict");
const {cornerDistances, startingState} = require("./verify-four-peg-push.cjs");

const small = 11, active = 5, budget = 50;
const dist = cornerDistances(small);
const splitDistance = (n, mask) => dist[startingState(n, mask)];
function bestSplit(n) {
  let best = Infinity;
  for (let mask = 0; mask < 2 ** n; mask++) best = Math.min(best, splitDistance(n, mask));
  return best;
}
function count(mask) {
  let n = 0;
  for (; mask; mask &= mask - 1) n++;
  return n;
}
// Restrict a peg-3 gate mask to a chosen subset, preserving relative ranks.
function restrict(gate, subset) {
  let compressed = 0, place = 1;
  while (subset) {
    const bit = subset & -subset;
    if (gate & bit) compressed += place;
    place *= 2;
    subset ^= bit;
  }
  return compressed;
}

const floor = bestSplit(active), suffixFloor = bestSplit(small);
assert.equal(floor, 8);
assert.equal(suffixFloor, 40);
assert.equal(budget - floor - 1 - suffixFloor, 1);
const all = 2 ** small - 1;
let tested = 0, survivors = 0;
for (let gate = 0; gate <= all; gate++) {
  const suffix = splitDistance(small, gate);
  if (floor + 1 + suffix > budget) continue;
  const word = Array.from({length: small}, (_, i) => (gate >> i & 1) ? 3 : 1).join("");
  console.log(word, suffix);
  for (let a = 0; a <= all; a++) {
    if (count(a) !== active) continue;
    const b = all ^ a, moved = b & gate, z = count(moved);
    if (floor + z + 1 + suffix > budget) continue;
    tested++;
    // The budget allows at most one B move. A B disk which ends on 1
    // has therefore stayed on 1 throughout the prefix.
    const fixed = b ^ moved, smallestFixed = fixed & -fixed;
    assert.ok(smallestFixed);
    const large = all & ~(smallestFixed - 1);
    if ((moved & large) || ((a & ~gate) & large)) continue;
    // Large A disks have only three pegs and must all terminate on 3.
    // The remaining A disks transfer from a tower to their projected gate.
    const lowA = a & ~large;
    const prefix = 2 ** count(a & large) - 1 +
      splitDistance(count(lowA), restrict(gate, lowA)) + z;
    if (prefix + 1 + suffix <= budget) survivors++;
  }
}
assert.equal(survivors, 0);
// 221111112222 has a construction costing H(2) + (2^4-1) + H(8).
const upper = splitDistance(2, 3) + 15 + splitDistance(8, 255);
assert.equal(upper, budget + 1);
console.log({tested, survivors, minimum: upper});
