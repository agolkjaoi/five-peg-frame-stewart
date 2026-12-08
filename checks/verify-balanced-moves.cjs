// Replay the evacuation paths in docs/README.md, including every individual move.
"use strict";
const assert = require("node:assert/strict");
const tetrahedral = t => t * (t + 1) * (t + 2) / 6;
const triangular = t => t * (t + 1) / 2;

function verify(level, choices) {
  const n = tetrahedral(level + 1);
  const stacks = [Array.from({length: n}, (_, i) => n - 1 - i), [], [], [], []];
  const counts = new Array(n).fill(0);
  function one(from, to) {
    const disk = stacks[from].pop();
    assert.ok(disk !== undefined && disk < (stacks[to].at(-1) ?? Infinity));
    stacks[to].push(disk);
    counts[disk]++;
  }
  // The two visits to the parking tower may choose different optimal paths.
  function split(from, to, spares, top, bottom) {
    const [parking, ...rest] = spares;
    top(from, parking, [to, ...rest]);
    bottom(from, to, rest);
    top(parking, to, [from, ...rest]);
  }
  function three(n, from, to, spares) {
    if (!n) return;
    const [other] = spares;
    three(n - 1, from, other, [to]);
    one(from, to);
    three(n - 1, other, to, [from]);
  }
  function four(t, from, to, spares) {
    if (!t) return;
    split(from, to, spares, four.bind(null, t-1), three.bind(null, t));
  }
  function five(t, from, to, spares) {
    if (!t) return;
    split(from, to, spares, five.bind(null, t-1), four.bind(null, t));
  }
  function exceptional(t, j, from, to, spares) {
    if (j === t - 1) {
      split(from, to, spares, four.bind(null, t-1), three.bind(null, t+1));
    } else {
      split(from, to, spares, exceptional.bind(null, t-1, j), three.bind(null, t));
    }
  }
  let copies = 0;
  function balanced(t, from, to, spares) {
    if (t === choices) {
      exceptional(t, copies++ % choices, from, to, spares);
    } else {
      split(from, to, spares, balanced.bind(null, t-1), three.bind(null, t));
    }
  }
  five(level, 0, 1, [2, 3, 4]);
  balanced(level, 0, 2, [3, 4]);
  three(level, 0, 3, [4]);
  const lengths = stacks.map(s => s.length);
  assert.deepEqual(lengths, [0, tetrahedral(level), triangular(level)+1, level, 0]);
  assert.equal(copies, 2 ** (level - choices));
  assert.equal(copies % choices, 0);
  const moves = counts.reduce((a,b) => a+b, 0);
  const half = 2 ** (level - 1);
  assert.equal(moves, 2 * half * (2 + triangular(level)) - 1);
  const largestCounts = counts.sort((a,b) => b-a);
  assert.ok(largestCounts[0] <= (1 + 1/choices) * half);
  let deleted = 0;
  for (let k = 1; k < choices; k++) {
    deleted += largestCounts[k-1];
    assert.ok(deleted < (k+1)*half);
  }
  console.log(JSON.stringify({level, choices, disks: n, moves, maxMoves: largestCounts[0]}));
}

verify(3, 2);
verify(6, 4);
verify(11, 8);
