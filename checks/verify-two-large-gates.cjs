// node verify-two-large-gates.cjs
"use strict";
const assert = require("node:assert/strict");
const {makeBoard, residualWords} = require("./verify-bousch-contacts.cjs");

// Before 12 moves directly from A to D, 11 goes from A to X. After
// that move 11 goes from X to D. Remove cycles in either three-peg walk.
const routes = [];
for (const prefix of [["AX"], ["AD", "DX"]]) {
  for (const suffix of [["XD"], ["XA", "AD"]]) {
    routes.push([...prefix, "AD", ...suffix]);
  }
}

function bandCosts(pegs, count, route) {
  const p = pegs.length, size = p ** count;
  const stride = Array.from({length: count}, (_, i) => p ** i);
  const neighbors = Array.from({length: size}, () => []);
  const occupied = new Uint8Array(size);
  for (let state = 0; state < size; state++) {
    const top = Array(p).fill(count);
    for (let i = count - 1; i >= 0; i--) {
      const peg = Math.floor(state / stride[i]) % p;
      top[peg] = i;
      occupied[state] |= 1 << peg;
    }
    for (let from = 0; from < p; from++) {
      for (let to = 0; to < p; to++) {
        if (top[from] < top[to]) neighbors[state].push(state + (to - from) * stride[top[from]]);
      }
    }
  }
  const masks = route.map(edge => (1 << pegs.indexOf(edge[0])) | (1 << pegs.indexOf(edge[1])));
  const total = size * (masks.length + 1);
  const dist = new Int16Array(total).fill(-1), queue = new Int32Array(total);
  dist[0] = 0;
  let tail = 1;
  for (let head = 0; head < tail; head++) {
    const id = queue[head], phase = Math.floor(id / size), state = id % size;
    for (const next of neighbors[state]) {
      const dest = phase * size + next;
      if (dist[dest] >= 0) continue;
      dist[dest] = dist[id] + 1;
      queue[tail++] = dest;
    }
    if (phase < masks.length && !(occupied[state] & masks[phase]) && dist[id + size] < 0) {
      dist[id + size] = dist[id] + 1;
      queue[tail++] = id + size;
    }
  }
  return word => {
    assert.equal(word.length, count);
    let index = 0;
    for (let i = 0; i < count; i++) {
      const peg = pegs.indexOf(word[i]);
      assert.notEqual(peg, -1);
      index += peg * stride[i];
    }
    // The gates were unit-cost edges for BFS; charge them separately once.
    return dist[masks.length * size + index] - masks.length;
  };
}

// For up to five disks the levels 0, 1, 2 contain the maximum in Ψ.
function psiTable(p, count) {
  assert.ok(count <= 5 && (p === 4 || p === 5));
  const weights = p === 4 ? [1,2,2,4,4] : [1,2,2,2,4];
  const constants = p === 4 ? [0,1,5] : [0,2,12];
  return Array.from({length: 1 << count}, (_, mask) => {
    const levels = constants.map((constant, level) => {
      let value = -constant;
      for (let i = 0; i < count; i++) {
        if (mask & (1 << i)) value += Math.min(weights[i], 2 ** level);
      }
      return value;
    });
    return Math.max(...levels);
  });
}

function intervalBounds(pegs, count, usePivot = true) {
  const psi = psiTable(pegs.length, count), full = (1 << count) - 1;
  const configurations = [];
  for (let i = 0; i < pegs.length ** count; i++) {
    const piles = Array(pegs.length).fill(0), locations = [];
    let word = "", code = i;
    for (let d = 0; d < count; d++) {
      const peg = code % pegs.length;
      word += pegs[peg];
      piles[peg] |= 1 << d;
      locations.push(peg);
      code = Math.floor(code / pegs.length);
    }
    configurations.push({i, word, piles, locations});
  }
  const memo = new Int8Array(configurations.length ** 2).fill(-1);
  function cost(u, v) {
    const index = u.i * configurations.length + v.i;
    if (memo[index] >= 0) return memo[index];
    // At an empty pair of pegs take Ψ in either direction.
    function emptyPair(start, end) {
      let empty = 0, best = 0;
      for (let p = 0; p < pegs.length; p++) {
        if (end.piles[p] === 0) {
          empty++;
          best = Math.max(best, psi[start.piles[p]]);
        }
      }
      return empty >= 2 ? best : 0;
    }
    let best = Math.max(emptyPair(u,v), emptyPair(v,u)), above = 0;
    for (let d = count - 1; d >= 0; d--) {
      const from = u.locations[d], to = v.locations[d];
      const smaller = (1 << d) - 1, larger = full ^ ((1 << (d + 1)) - 1);
      const changedBelow = (u.piles[from] ^ v.piles[to]) & larger;
      let moves = 0;
      if (from !== to) moves = 1;
      else if (changedBelow) moves = 2;
      if (!moves) continue;
      // Project to smaller disks before d's first departure and after
      // its final arrival. If d moves once, the same two pegs clear.
      let lower = psi[u.piles[from] & smaller] + psi[v.piles[to] & smaller] + 2;
      if (from !== to) {
        const first = Math.max(psi[u.piles[from] & smaller], psi[u.piles[to] & smaller]);
        const last = Math.max(psi[v.piles[from] & smaller], psi[v.piles[to] & smaller]);
        lower = Math.min(lower, first + 1 + last);
      }
      if (usePivot) best = Math.max(best, above + lower);
      above += moves;
    }
    memo[index] = Math.max(best, above);
    return memo[index];
  }
  const words = new Map(configurations.map(c => [c.word, c]));
  return (route, targets) => {
    let prev = new Map([[configurations[0], 0]]);
    const gates = route.map(edge => configurations.filter(c =>
      !c.piles[pegs.indexOf(edge[0])] && !c.piles[pegs.indexOf(edge[1])]));
    for (const allowed of [...gates, targets.map(w => words.get(w))]) {
      const next = new Map();
      for (const v of allowed) {
        let value = Infinity;
        for (const [u, prefix] of prev) value = Math.min(value, prefix + cost(u,v));
        next.set(v, value);
      }
      prev = next;
    }
    return word => prev.get(words.get(word));
  };
}

function compareBands() {
  const board = makeBoard([5,10,12]);
  const family = board.endpoints().map(g => board.positions(g).map(p => "ABCDX"[p]).join(""));
  const residual = new Set(residualWords());
  const witness = "BCDBBDCDCCDD";
  const lowerL = intervalBounds("ABCDX",5), lowerM = intervalBounds("ACDX",5);
  const plainL = intervalBounds("ABCDX",5,false), plainM = intervalBounds("ACDX",5,false);
  const smallTargets = [...new Set(family.map(w => w.slice(0,5)))];
  const midTargets = [...new Set(family.map(w => w.slice(5,10)))];
  const methods = ["exact", "formula L", "formula M", "both formulas", "no internal pivot"];
  const best = methods.map(() => new Map(family.map(w => [w, Infinity])));
  const sampleValues = new Map();
  for (const route of routes) {
    const low = bandCosts("ABCDX", 5, route), mid = bandCosts("ACDX", 5, route);
    const psiL = lowerL(route, smallTargets), psiM = lowerM(route, midTargets);
    const basicL = plainL(route, smallTargets), basicM = plainM(route, midTargets);
    const costs = new Set();
    for (const w of family) {
      const s = w.slice(0,5), m = w.slice(5,10);
      const exactSmall = low(s), exactMiddle = mid(m);
      const boundSmall = psiL(s), boundMiddle = psiM(m);
      assert.ok(boundSmall <= exactSmall && boundMiddle <= exactMiddle);
      const values = [exactSmall + exactMiddle, boundSmall + exactMiddle, exactSmall + boundMiddle,
        boundSmall + boundMiddle, basicL(s) + basicM(m)].map(b => b + route.length);
      values.forEach((v,i) => best[i].set(w, Math.min(v, best[i].get(w))));
      if (residual.has(w)) costs.add(values[0]);
    }
    console.log(route.join(" "), "witness L,M,H", low(witness.slice(0,5)), mid(witness.slice(5,10)), route.length,
      "formula L,M", psiL(witness.slice(0,5)), psiM(witness.slice(5,10)),
      "residual totals", [...costs].sort((a,b) => a-b));
    const sample = Array.from(residual);
    console.log("separate formula minima", Math.min(...sample.map(w => psiL(w.slice(0,5)))),
      Math.min(...sample.map(w => psiM(w.slice(5,10)))));
    if (route.length === 3) {
      for (const w of family) sampleValues.set(w, [low(w.slice(0,5)), mid(w.slice(5,10)), 3]);
    }
  }
  methods.forEach((name,i) => {
    const histogram = {};
    for (const w of residual) histogram[best[i].get(w)] = (histogram[best[i].get(w)] ?? 0) + 1;
    const misses = [...best[i].values()].filter(v => v < 27).length;
    console.log(name, histogram, "below 27 in whole family", misses);
    assert.equal(misses, [206,260,206,264,1226][i]);
    if (i === 4) assert.deepEqual(histogram, {20:1,21:5,22:3,23:5,24:2});
    else assert.deepEqual(histogram, i === 0 || i === 2 ? {27:6,28:6,29:4} : {27:8,28:6,29:2});
  });
  const smallest = Math.min(...best[0].values());
  const example = family.find(w => best[0].get(w) === smallest);
  assert.equal(smallest, 24);
  assert.deepEqual(sampleValues.get("BBCCBCCCCCDD"), [8,13,3]);
  console.log("minimum in whole family", smallest, example, "direct route L,M,H", sampleValues.get(example));
}

if (require.main === module) compareBands();
