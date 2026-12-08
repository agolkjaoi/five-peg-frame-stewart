// Run with Node.js: node verify-psi-level2.cjs
"use strict";

const assert = require("node:assert/strict");
const primary = require("./verify21.cjs");
const separate = require("./verify21-separate.cjs");
const useSeparate = process.argv.includes("--separate");
function board(n) {
  if (!useSeparate) return primary.board(n);
  const g = separate.board(n);
  return {...g, isGoal: g.goal, canonical: id => g.encode(g.decode(id))};
}

function preparationCosts() {
  const graph = board(4);
  const distance = new Map([[0, 0]]);
  const queue = [0];
  for (const state of queue) {
    graph.neighbors(state, next => {
      if (!distance.has(next)) {
        distance.set(next, distance.get(state) + 1);
        queue.push(next);
      }
    });
  }
  return Array.from(distance, ([state, moves]) => {
    const weight = graph.powers.reduce((sum, p, i) => {
      const onSource = Math.floor(state / p) % 5 === 0;
      return sum + (onSource ? [1, 2, 2, 2][i] : 0);
    }, 0);
    return {state, moves, weight};
  });
}

function checkReducedStarts(n, tube, starts) {
  const graph = board(n);
  const distance = new Map();
  const queue = [];
  for (const state of tube) {
    if (graph.isGoal(state)) {
      distance.set(state, 0);
      queue.push(state);
    }
  }
  for (const state of queue) {
    graph.neighbors(state, next => {
      if (tube.has(next) && !distance.has(next)) {
        distance.set(next, distance.get(state) + 1);
        queue.push(next);
      }
    });
  }
  let present = 0;
  for (const {state, moves, weight} of starts) {
    const target = 4 * (n - 4) + weight - 12;
    assert.ok(moves + target - 1 <= 4 * n - 17);
    // Larger disks start on peg zero, contributing only leading zero digits.
    assert.equal(state, graph.canonical(state));
    if (!distance.has(state)) continue;
    present++;
    assert.ok(distance.get(state) >= target,
      `counterexample: n=${n}, start=${state}, distance=${distance.get(state)}, bound=${target}`);
  }
  console.log(`n=${n}  retained=${tube.size}  reduced starts present=${present}/${starts.length}`);
}

const starts = preparationCosts();
assert.equal(starts.length, 52);
assert.equal(Math.max(...starts.map(x => x.moves + x.weight)), 12);

// Up through n=5 the proposed lower bound is nonpositive on every board.
let previous;
for (let n = 6; n <= 16; n++) {
  const budget = 4 * n - 17;
  if (useSeparate) {
    previous = separate.separateLifts(n, n >= 13 ? previous : null, budget);
  } else if (n <= 13) {
    previous = primary.computeTube(n, budget, n === 13 ? previous : null);
  } else {
    const joined = new Set();
    for (let first = 0; first < n; first += 4) {
      const batch = primary.computeTube(n, budget, previous, first, Math.min(first + 4, n));
      for (const state of batch) joined.add(state);
    }
    previous = joined;
  }
  checkReducedStarts(n, previous, starts);
}
