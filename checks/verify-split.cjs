// node verify-split.cjs
"use strict";

const assert = require("node:assert/strict");
const {board, computeTube} = require("./verify21.cjs");

function frameStewart(limit) {
  const f = [];
  f[3] = Array.from({length: limit + 1}, (_, n) => 2 ** n - 1);
  for (let p = 4; p <= 5; p++) {
    f[p] = [0];
    for (let n = 1; n <= limit; n++) {
      let best = Infinity;
      for (let k = 0; k < n; k++) best = Math.min(best, 2 * f[p][k] + f[p - 1][n - k]);
      f[p].push(best);
    }
  }
  return f;
}
const f = frameStewart(22);
const half = n => (f[5][n + 1] - 1) / 2;

// Cheapest cost on any shortest path to each vertex when only the disks
// in [lo,hi] cost 1. Disk identities survive permutations of peg names.
function bandMinimum(graph, ordered, depth, lo, hi) {
  const cost = new Map([[0, 0]]);
  for (const x of ordered) {
    graph.neighbors(x, (y, disk) => {
      if (depth.get(y) !== depth.get(x) + 1) return;
      const value = cost.get(x) + Number(lo <= disk && disk <= hi);
      if (value < (cost.get(y) ?? Infinity)) cost.set(y, value);
    });
  }
  return cost;
}

function checkSplits(n, tube) {
  const graph = board(n);
  const ordered = [0];
  const depth = new Map([[0, 0]]);
  for (let i = 0; i < ordered.length; i++) {
    const x = ordered[i];
    graph.neighbors(x, y => {
      if (!tube.has(y) || depth.has(y)) return;
      depth.set(y, depth.get(x) + 1);
      ordered.push(y);
    });
  }
  const goals = ordered.filter(graph.isGoal);
  assert.equal(depth.get(goals[0]), half(n));
  const shortestGoals = goals.filter(goal => depth.get(goal) === half(n));
  const reverse = shortestGoals.slice();
  const shortest = new Set(reverse);
  for (let i = 0; i < reverse.length; i++) {
    const x = reverse[i];
    graph.neighbors(x, y => {
      if (shortest.has(y) || depth.get(y) !== depth.get(x) - 1) return;
      shortest.add(y);
      reverse.push(y);
    });
  }
  const shortestOrder = ordered.filter(x => shortest.has(x));
  let tested = 0;
  for (const goal of shortestGoals) {
    const bottom = new Map();
    for (let i = 0; i < n; i++) bottom.set(Math.floor(goal / graph.powers[i]) % 5, i);
    if (bottom.size !== 3) continue;
    const [b, c, largest] = [...bottom.values()].sort((x, y) => x - y);
    assert.equal(largest, n - 1);
    for (const [lo, hi, rods] of [[0, b, 5], [b + 1, c, 4], [c + 1, largest, 3]]) {
      const cost = bandMinimum(graph, shortestOrder, depth, lo, hi).get(goal);
      assert.ok(cost >= f[rods][hi - lo + 1], `split violation at n=${n}, goal=${goal}, [${lo},${hi}]`);
    }
    tested++;
  }
  assert.ok(tested > 0);
  console.log(`perfect start: n=${n}, distance=${half(n)}, tested terminal orbits=${tested}`);
}

// For an initial peg content E, maximize the proposed bound over projections.
// penalty[j] is the minimum omitted-peg penalty among j disks kept so far.
function potential(n, mask) {
  const penalty = Array(n + 1).fill(Infinity);
  penalty[0] = 0;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j >= 1; j--) {
      const extra = (mask & (1 << i)) ? 0 : f[5][j] - f[5][j - 1];
      penalty[j] = Math.min(penalty[j], penalty[j - 1] + extra);
    }
  }
  return Math.max(...penalty.map((cost, j) => half(j) - cost));
}

// Exact distances to the target set, with both forbidden pegs fixed.
function distancesToGoal(n, limit = Infinity, minimumByMask = null) {
  const powers = Array.from({length: n}, (_, i) => 5 ** i);
  const count = 5 ** n;
  const distance = new Int16Array(count).fill(-1);
  const queue = new Int32Array(count);
  let tail = 0;
  for (let word = 0; word < 3 ** n; word++) {
    let digits = word;
    let state = 0;
    for (const place of powers) {
      state += (2 + digits % 3) * place;
      digits = Math.floor(digits / 3);
    }
    distance[state] = 0;
    queue[tail++] = state;
  }
  const top = new Uint8Array(5);
  for (let head = 0; head < tail; head++) {
    const state = queue[head];
    if (distance[state] === limit) break;
    top.fill(n);
    let mask = 0;
    let digits = state;
    for (let i = 0; i < n; i++) {
      const peg = digits % 5;
      if (peg === 0) mask |= 1 << i;
      digits = Math.floor(digits / 5);
      if (top[peg] === n) top[peg] = i;
    }
    if (minimumByMask) minimumByMask[mask] = Math.min(minimumByMask[mask], distance[state]);
    for (let from = 0; from < 5; from++) {
      for (let to = 0; to < 5; to++) {
        if (top[from] >= top[to]) continue;
        const next = state + (to - from) * powers[top[from]];
        if (distance[next] !== -1) continue;
        distance[next] = distance[state] + 1;
        queue[tail++] = next;
      }
    }
  }
  return {distance, tail};
}

function checkPotential(n) {
  const minimum = new Int16Array(1 << n).fill(32767);
  const {tail} = distancesToGoal(n, Infinity, minimum);
  assert.equal(tail, 5 ** n);
  let strict = 0;
  for (let mask = 0; mask < minimum.length; mask++) {
    const lower = potential(n, mask);
    assert.ok(minimum[mask] >= lower, `potential violation at n=${n}, mask=${mask}`);
    if (minimum[mask] > lower) strict++;
  }
  console.log(`arbitrary start: n=${n}, visited=${tail}, strict masks=${strict}/${minimum.length}`);
}

// The two pegs occupied beside X at the gate are labeled B and C.
// A six-move suffix cannot uncover a disk below the retained top layers.
function checkShortSuffixes(visit) {
  const histogram = {3: Array(8).fill(0), 4: Array(8).fill(0)};
  for (let n = 3; n <= 11; n++) {
    const {distance} = distancesToGoal(n, 6);
    for (let word = 0; word < 3 ** n; word++) {
      let digits = word, state = 0, minX = n, firstB = n, firstC = n;
      const heights = [0, 0, 0];
      for (let i = 0; i < n; i++) {
        const peg = digits % 3; // X, B, C have base-five labels 1, 2, 3.
        heights[peg]++;
        if (peg === 0) minX = Math.min(minX, i);
        if (peg === 1) firstB = Math.min(firstB, i);
        if (peg === 2) firstC = Math.min(firstC, i);
        state += (peg + 1) * 5 ** i;
        digits = Math.floor(digits / 3);
      }
      const [t, b, c] = heights;
      if (t !== 3 && t !== 4) continue;
      const retained = t === 3 ? 4 : 2;
      if (b > retained || c > retained) continue;
      const q = distance[state] < 0 ? 7 : distance[state];
      const blocked = Number(firstB < minX) + Number(firstC < minX);
      assert.ok(q >= 2 * t - 3 + blocked);
      histogram[t][q]++;
      if (visit) visit(word, n, t, q);
    }
  }
  assert.deepEqual(histogram[3], [0, 0, 0, 4237, 12578, 4274, 2720, 2790]);
  assert.deepEqual(histogram[4], [0, 0, 0, 0, 0, 311, 250, 140]);
  return histogram;
}

// The finite minimization in the section on the 22-disk problem.
function compositions(total, parts) {
  if (parts === 1) return [[total]];
  const result = [];
  for (let first = 0; first <= total; first++) {
    for (const rest of compositions(total - first, parts - 1)) result.push([first, ...rest]);
  }
  return result;
}

function cutBounds(p, limit) {
  const rows = p - 2;
  const noDiagonal = [];
  const oneDiagonal = [];
  for (let size = 0; size < limit; size++) {
    const splits = compositions(size, rows);
    noDiagonal[size] = Infinity;
    oneDiagonal[size] = Infinity;
    for (const cells of splits) {
      const off = cells.reduce((sum, k) => sum + f[p][k], 0);
      noDiagonal[size] = Math.min(noDiagonal[size], off);
      const k = cells[0];
      oneDiagonal[size] = Math.min(oneDiagonal[size], off - f[p][k] + f[p][k + 1] - 1);
    }
  }
  const lower = [0];
  for (let k = 1; k <= limit; k++) {
    let best = Infinity;
    for (const amounts of compositions(k - 1, rows)) {
      const prefix = Math.max((f[p][k] - 1) / 2, amounts.reduce((sum, t) => sum + f[p][t], 0));
      // At most one of the cut pegs lies outside the allowed terminal set.
      const suffix = amounts.reduce((sum, t, i) => sum + (i === 0 ? noDiagonal[t] : oneDiagonal[t]), 0);
      best = Math.min(best, prefix + 1 + suffix);
    }
    lower.push(best);
  }
  return lower;
}

function checkTwentyTwo() {
  const low = cutBounds(5, 19);
  const middle = cutBounds(4, 19);
  const allowed = [];
  for (let r = 1; r <= 19; r++) {
    for (let s = 1; r + s < 21; s++) {
      const h = 21 - r - s;
      const fourPegEvacuation = (f[4][s + h + 1] - 1) / 2;
      const lower = low[r] + Math.max(fourPegEvacuation, middle[s] + f[3][h]);
      if (lower < half(21)) allowed.push([r, s, h]);
    }
  }
  assert.equal(half(21), 71);
  assert.equal(allowed.length, 22);
  console.log("22-disk screening (r,s,h):", JSON.stringify(allowed));
}

// Each band starts as a tower. Cut before its largest disk first leaves A.
// For each eventual peg j, project onto the smaller members of the band
// ending on j. Their reversed suffix, up to the arrival of j's final bottom,
// must clear two pegs. These suffix groups count disjoint disks, and all
// such arrivals occur after the band's largest disk first leaves A.
function reverseGateBound(pegs) {
  const [b, c, last] = pegs.map(peg => peg.at(-1));
  function band(p, first, top) {
    const evacuation = k => (f[p][k + 1] - 1) / 2;
    let cost = evacuation(top - first) + 1;
    for (const peg of pegs) {
      const members = peg.filter(d => first <= d && d < top);
      cost += evacuation(members.length);
    }
    return cost;
  }
  return band(5, 1, b) + band(4, b + 1, c) + 2 ** (last - c) - 1;
}

function checkReverseGates() {
  let previous;
  for (let n = 3; n <= 19; n++) {
    // The independently verified optimum grows by four from n=12 to n=19.
    // This is the budget increment required by the four-move deletion lemma.
    previous = computeTube(n, half(n), n <= 12 ? null : previous);
    const graph = board(n);
    let terminals = 0, mixed = 0;
    for (const state of previous) {
      if (!graph.isGoal(state)) continue;
      const pegs = Array.from({length: 5}, () => []);
      let word = state;
      for (let d = 1; d <= n; d++) {
        pegs[word % 5].push(d);
        word = Math.floor(word / 5);
      }
      const occupied = pegs.filter(peg => peg.length).sort((a, b) => a.at(-1) - b.at(-1));
      if (occupied.length !== 3) continue;
      assert.equal(reverseGateBound(occupied), half(n));
      terminals++;
      const [a, b, c] = occupied;
      if (b[0] < a.at(-1) || c[0] < b.at(-1)) mixed++;
    }
    assert.ok(terminals > 0);
    console.log(`evacuated=${n}, optimum=${half(n)}, sharp at all ${terminals} three-peg terminal orbits (${mixed} mixed)`);
  }
  // This reachable endpoint is obtained by parking the three consecutive
  // bands on their own pegs, then moving disks 1 and 2 onto pegs 2 and 3.
  const endpoint = [[3,4,5], [1,6,7,8], [2,9,10]];
  assert.equal(reverseGateBound(endpoint), 18);
  assert.equal(half(10), 19);
  console.log("Mixed ten-disk endpoint:", JSON.stringify(endpoint), "bound 18, global target 19");
}

module.exports = {checkShortSuffixes};
if (require.main !== module) return;
if (process.argv.includes("--reverse-gates")) {
  checkReverseGates();
  process.exit(0);
}
if (process.argv.includes("--short-suffixes")) {
  const histogram = checkShortSuffixes();
  for (const t of [3, 4]) console.log(`X=${t}, q=0,1,2,3,4,5,6,>=7: ${histogram[t].join(",")}`);
  process.exit(0);
}
checkTwentyTwo();
if (process.argv.includes("--bounds-only")) process.exit(0);

let previous;
for (let n = 3; n <= 20; n++) {
  // b(20)=63 and b(n)-b(n-1)=4. Retain the spare four moves at levels
  // 12..19 so a shortest evacuation at level 20 can always be projected.
  const budget = n < 12 ? half(n) : 4 * n - 17;
  if (n <= 13) {
    previous = computeTube(n, budget, n === 13 ? previous : null);
  } else {
    const full = new Set();
    for (let first = 0; first < n; first += 4) {
      const part = computeTube(n, budget, previous, first, Math.min(first + 4, n));
      for (const state of part) full.add(state);
    }
    previous = full;
  }
  checkSplits(n, previous);
}
for (let n = 0; n <= 11; n++) checkPotential(n);
