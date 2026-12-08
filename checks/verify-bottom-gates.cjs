// node verify-bottom-gates.cjs 11
// node verify-bottom-gates.cjs --example 6 9 11
// node verify-bottom-gates.cjs --example 6 9 11 1,3,7
// The last form forgets only the assignment of the listed disks at T2.
// One-based disk numbers. A=0, destinations=1,2,3, spare X=4.
"use strict";
const assert = require("node:assert/strict");
const {board} = require("./verify21.cjs");
const modes = ["moves", "heights", "heights+middleTogether", "bands", "bands+tops", "exact"];
const infinity = 32767;

// Each bottom travels directly from A to its own final peg and stays there.
// The three moves are therefore ordered. Other moves are ordinary five-peg
// moves subject to the rule that disks larger than Tj never use peg j.
function directBranch(bottom) {
  const m = bottom[2];
  const disks = Array.from({length: m}, (_, i) => i + 1).filter(d => !bottom.includes(d));
  const size = 5 ** disks.length;
  const stride = Array.from({length: m + 1}, () => 0);
  disks.forEach((d, i) => { stride[d] = 5 ** i; });
  const allowed = d => [0, 1, 2, 3, 4].filter(p => !bottom[p - 1] || d <= bottom[p - 1]);
  const places = Array.from({length: m + 1}, (_, d) => allowed(d));
  const middle = disks.filter(d => bottom[0] < d && d < bottom[1]);
  function decode(state) {
    const pegs = [];
    for (const d of disks) {
      pegs[d] = state % 5;
      state = Math.floor(state / 5);
    }
    return pegs;
  }

  const top = new Uint8Array(5);
  const fixed = Array.from({length: 4}, (_, stage) => {
    const row = new Uint8Array(5).fill(m + 1);
    bottom.forEach((d, i) => {
      const peg = i < stage ? i + 1 : 0;
      row[peg] = Math.min(row[peg], d);
    });
    return row;
  });
  function neighbors(stage, state, visit) {
    top.set(fixed[stage]);
    let word = state;
    for (const d of disks) {
      const p = word % 5;
      if (d < top[p]) top[p] = d;
      word = Math.floor(word / 5);
    }
    for (let from = 0; from < 5; from++) {
      const d = top[from];
      if (!stride[d]) continue; // empty peg or fixed bottom disk
      for (const to of places[d]) {
        if (d < top[to]) visit(state + (to - from) * stride[d]);
      }
    }
  }

  // At gate i, disks below Ti on A have never had a chance to move.
  // Every smaller disk must clear both A and the destination of Ti.
  // At stage 3 enumerate the possible terminal layouts instead.
  const boundaries = Array.from({length: 4}, (_, stage) => {
    const layouts = [];
    function enumerate(index, state) {
      if (index === disks.length) { layouts.push(state); return; }
      const d = disks[index];
      for (const p of places[d]) {
        const possible = stage === 3 ? p >= 1 && p <= 3
          : d > bottom[stage] ? p === 0 : p !== 0 && p !== stage + 1;
        if (possible) enumerate(index + 1, state + p * stride[d]);
      }
    }
    enumerate(0, 0);
    return layouts;
  });
  function label(mode, state, stage) {
    if (mode === "exact") return state;
    if (mode === "moves") return 0;
    const pegs = decode(state);
    // Retain the multiset of peg locations of the indicated disks and the
    // exact peg of every other disk. This also preserves all peg heights.
    if (Array.isArray(mode)) {
      const sorted = mode.map(d => pegs[d]).sort((a, b) => a - b);
      return mode.reduce((key, d, i) => key + (sorted[i] - pegs[d]) * stride[d], state);
    }
    const byBand = mode === "bands" || mode === "bands+tops";
    const heights = Array(byBand ? 15 : 5).fill(0);
    // Record actual top identities just before the distinguished move.
    const visible = Array.from(fixed[stage]);
    for (const d of disks) {
      const p = pegs[d];
      const band = byBand ? bottom.findIndex(t => d < t) : 0;
      heights[5 * band + p]++;
      visible[p] = Math.min(visible[p], d);
    }
    if (mode === "bands+tops") return heights.concat(visible).join(",");
    if (stage === 1 && mode === "heights+middleTogether") {
      heights.push(Number(middle.every(d => pegs[d] === pegs[middle[0]])));
    }
    return heights.join(",");
  }
  return {size, disks, decode, neighbors, boundaries, label};
}

// Multi-source shortest paths with different integer seed distances.
// Real moves cost one. At a gate, a recorded move also costs one, but its
// input and output may choose different small-disk layouts with one label.
function solve(branch, mode, trace = false) {
  const {size, neighbors, boundaries, label} = branch;
  let seeds = new Map([[0, 0]]);
  const history = [];
  for (let stage = 0; stage <= 3; stage++) {
    const dist = new Int16Array(size).fill(infinity);
    const parent = trace ? new Int32Array(size).fill(-1) : null;
    const buckets = [];
    for (const [state, cost] of seeds) {
      (buckets[cost] ??= []).push(state);
      dist[state] = cost;
    }
    for (let d = 0; d < buckets.length; d++) {
      for (const state of buckets[d] ?? []) {
        if (dist[state] !== d) continue;
        neighbors(stage, state, next => {
          if (dist[next] <= d + 1) return;
          dist[next] = d + 1;
          if (parent) parent[next] = state;
          (buckets[d + 1] ??= []).push(next);
        });
      }
    }
    if (stage === 3) {
      const end = boundaries[stage].reduce((a, b) => dist[a] <= dist[b] ? a : b);
      if (!trace) return dist[end];
      history.push({parent});
      let at = end;
      const segments = [];
      for (let i = 3; i >= 0; i--) {
        const path = [at], link = history[i].parent;
        while (link[at] !== -1) { at = link[at]; path.push(at); }
        segments.unshift(path.reverse());
        if (i) at = history[i - 1].fromGate.get(at);
      }
      assert.equal(at, 0);
      assert.equal(segments.reduce((s, path) => s + path.length, -1), dist[end]);
      return {cost: dist[end], segments};
    }
    const shared = Array.isArray(mode) ? mode[stage] : mode;
    const layouts = boundaries[stage], classes = new Map(), keys = [];
    for (const state of layouts) {
      const key = label(shared, state, stage);
      keys.push(key);
      if (dist[state] < (classes.get(key)?.cost ?? infinity)) {
        classes.set(key, {cost: dist[state], state});
      }
    }
    seeds = new Map();
    const fromGate = trace ? new Map() : null;
    layouts.forEach((state, i) => {
      const best = classes.get(keys[i]);
      if (!best) return;
      seeds.set(state, best.cost + 1);
      if (fromGate) fromGate.set(state, best.state);
    });
    if (trace) history.push({parent, fromGate});
  }
}

function trueEvacuation(m) {
  const graph = board(m), seen = new Set([0]);
  let layer = [0];
  for (let d = 0; ; d++) {
    if (layer.some(graph.isGoal)) return d;
    const next = [];
    for (const state of layer) graph.neighbors(state, id => {
      if (!seen.has(id)) { seen.add(id); next.push(id); }
    });
    layer = next;
  }
}

function scan(limit) {
  console.log(["evacuated", "unrestricted", ...modes].join("\t"));
  for (let m = 3; m <= limit; m++) {
    const optimum = trueEvacuation(m), best = modes.map(() => infinity);
    for (let a = 1; a < m - 1; a++) {
      for (let b = a + 1; b < m; b++) {
        const branch = directBranch([a, b, m]);
        let previous = 0;
        modes.forEach((mode, i) => {
          const cost = solve(branch, mode);
          assert.ok(cost >= previous);
          best[i] = Math.min(best[i], cost);
          previous = cost;
        });
        assert.ok(previous >= optimum);
      }
    }
    console.log([m, optimum, ...best].join("\t"));
  }
}

// Replay the reconstructed pieces with actual stacks on labeled pegs.
// Check the boundary move on both layouts and check exactly the shared key.
function verifyTrace(bottom, branch, mode, segments) {
  function layout(state, stage) {
    const pegs = branch.decode(state);
    bottom.forEach((d, i) => { pegs[d] = i < stage ? i + 1 : 0; });
    return pegs;
  }
  function checkMove(before, after) {
    const moved = [];
    for (let d = 1; d <= bottom[2]; d++) if (before[d] !== after[d]) moved.push(d);
    assert.equal(moved.length, 1);
    const d = moved[0];
    for (let i = 1; i < d; i++) {
      assert.ok(before[i] !== before[d] && before[i] !== after[d]);
    }
    if (after[d] >= 1 && after[d] <= 3) assert.ok(d <= bottom[after[d] - 1]);
  }
  assert.equal(segments[0][0], 0);
  for (const [stage, path] of segments.entries()) {
    for (let i = 1; i < path.length; i++) checkMove(layout(path[i-1], stage), layout(path[i], stage));
    if (stage === 3) continue;
    const left = path.at(-1), right = segments[stage+1][0];
    const shared = Array.isArray(mode) ? mode[stage] : mode;
    assert.equal(branch.label(shared, left, stage), branch.label(shared, right, stage));
    for (const gate of [left, right]) checkMove(layout(gate, stage), layout(gate, stage+1));
  }
  assert.ok(layout(segments[3].at(-1), 3).slice(1).every(p => p >= 1 && p <= 3));
}

function example(bottom, forget) {
  const branch = directBranch(bottom);
  console.log("unrestricted", trueEvacuation(bottom[2]));
  const choices = forget ? [["exact", forget, "exact"]] : modes;
  for (const mode of choices) {
    const {cost, segments} = solve(branch, mode, true);
    verifyTrace(bottom, branch, mode, segments);
    console.log(mode, cost);
    for (const [i, path] of segments.entries()) {
      const show = state => {
        const pegs = branch.decode(state);
        bottom.forEach((d, j) => { pegs[d] = j < i ? j + 1 : 0; });
        return [0,1,2,3,4].map(p => Array.from({length: bottom[2]}, (_, k) => k+1)
          .filter(d => pegs[d] === p).join(",") || "-").join(" | ");
      };
      console.log("  ", path.length - 1, "moves:", show(path[0]), " -> ", show(path.at(-1)));
    }
  }
}

if (require.main === module) {
  const args = process.argv.slice(2);
  if (args[0] === "--example") {
    const b = args.slice(1, 4).map(Number);
    if (args.length > 5 || b.length !== 3 || !b.every(Number.isInteger) || !(0 < b[0] && b[0] < b[1] && b[1] < b[2] && b[2] <= 11)) throw Error("Expected 1 <= T1 < T2 < T3 <= 11");
    const forget = args[4]?.split(",").map(Number);
    if (forget && (new Set(forget).size !== forget.length || forget.some(d =>
      !Number.isInteger(d) || d < 1 || d >= b[1] || b.includes(d)))) {
      throw Error("Expected distinct non-bottom disk numbers below T2");
    }
    example(b, forget);
  } else {
    const n = Number(args[0] ?? 11);
    if (!Number.isInteger(n) || n < 3 || n > 11) throw Error("Expected 3..11");
    scan(n);
  }
}
module.exports = {directBranch, solve, trueEvacuation, modes};
