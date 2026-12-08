// node verify-fixed-pile-intervals.cjs 5 13
// node verify-fixed-pile-intervals.cjs 6 10
// Disk 0 is the smallest. Peg 0 is the target. At the split, the largest
// disk is on peg p-2 and the other disks use pegs 1 through p-2.
"use strict";

const assert = require("node:assert/strict");
const {board} = require("./verify21.cjs");

function fullBoard(p, n) {
  const powers = Array.from({length: n}, (_, j) => p ** j);
  const top = new Uint8Array(p);
  function neighbors(state, visit) {
    top.fill(n);
    let code = state;
    for (let disk = 0; disk < n; disk++) {
      const peg = code % p;
      code = Math.floor(code / p);
      if (top[peg] === n) top[peg] = disk;
    }
    for (let from = 0; from < p; from++) {
      for (let to = 0; to < p; to++) {
        if (top[from] < top[to]) visit(state + (to - from) * powers[top[from]]);
      }
    }
  }
  return {canonical: state => state, neighbors, powers};
}

function cornerDistances(p, n, graph) {
  const distance = new Uint8Array(p ** n).fill(255);
  let layer = [0];
  distance[0] = 0;
  for (let d = 1; layer.length; d++) {
    assert.ok(d < 255);
    const next = [];
    function discover(s) {
      if (distance[s] === 255) {
        distance[s] = d;
        next.push(s);
      }
    }
    for (const state of layer) graph.neighbors(state, discover);
    layer = next;
  }
  return distance;
}

function checkSplits(p, n, graph, distance) {
  const last = p - 2;
  const groups = new Map();
  for (let word = 0; word < last ** (n - 1); word++) {
    const sizes = new Uint8Array(last + 1), runs = new Uint8Array(last + 1);
    let code = word, state = 0, previous = 0, text = "";
    for (let disk = 0; disk < n; disk++) {
      const peg = disk === n - 1 ? last : 1 + code % last;
      code = Math.floor(code / last);
      sizes[peg]++;
      if (previous !== peg) runs[peg]++;
      state += peg * graph.powers[disk];
      previous = peg;
      text += peg;
    }
    const d = distance[graph.canonical(state)];
    assert.notEqual(d, 255);
    const key = sizes.slice(1).join(",");
    if (!groups.has(key)) groups.set(key, {any: null, intervals: null, endsOnly: null});
    const best = groups.get(key);
    function record(field) {
      if (best[field] === null || d < best[field].d) best[field] = {d, text};
    }
    record("any");
    if (runs.slice(1, last).every(r => r <= 1)) {
      record("intervals");
      if (runs[last] === 1 || (runs[last] === 2 && text[0] === String(last))) record("endsOnly");
    }
  }
  return groups;
}

const p = Number(process.argv[2] ?? 5), limit = Number(process.argv[3] ?? 9);
assert.ok(Number.isInteger(p) && p >= 4 && p <= 10);
assert.ok(Number.isInteger(limit) && limit >= 1 && p ** limit <= 2 ** 31);
// For five pegs the existing graph quotients out permutations fixing peg 0.
// Placing larger disks on peg 0 gives the same distances for smaller n.
const graph = p === 5 ? board(limit) : fullBoard(p, limit);
const distance = cornerDistances(p, limit, graph);
const failures = {intervals: 0, endsOnly: 0}, first = {};
let profiles = 0;
for (let n = 1; n <= limit; n++) {
  const groups = checkSplits(p, n, graph, distance);
  profiles += groups.size;
  for (const [sizes, best] of groups) {
    for (const rule of Object.keys(failures)) {
      if (best[rule].d > best.any.d) {
        failures[rule]++;
        first[rule] ??= {n, sizes, any: best.any, restricted: best[rule]};
      }
    }
  }
}
console.log(JSON.stringify({p, limit, profiles, failures, first}, null, 2));
