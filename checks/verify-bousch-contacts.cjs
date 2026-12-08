// node verify-bousch-contacts.cjs                 -- ten-disk diagnostic
// node verify-bousch-contacts.cjs --scan          -- four endpoint families
// node verify-bousch-contacts.cjs --gates         -- first/last moves of disk 11
"use strict";
const assert = require("node:assert/strict");
const pegs = [0, 1, 2, 3, 4]; // A, B, C, D, X
const bit = disk => 1 << (disk - 1);

function makeBoard(bottoms) {
  const n = bottoms[2];
  const band = disk => bottoms.findIndex(b => disk <= b);
  const rods = Array.from({length: n + 1}, (_, disk) =>
    pegs.filter(peg => !bottoms[peg - 1] || disk <= bottoms[peg - 1]));
  const stride = [0];
  let size = 1;
  for (let disk = 1; disk <= n; disk++) {
    stride[disk] = size;
    size *= rods[disk].length;
  }
  const offsets = rods.map((list, disk) => pegs.map(p => list.indexOf(p) * stride[disk]));
  function positions(state) {
    return Array.from({length: n}, (_, i) =>
      rods[i + 1][Math.floor(state / stride[i + 1]) % rods[i + 1].length]);
  }
  // Decode all peg masks with two lookups at each BFS expansion.
  function chunks(first, last) {
    const count = rods.slice(first, last + 1).reduce((s, r) => s * r.length, 1);
    const masks = new Uint16Array(5 * count);
    for (let id = 0; id < count; id++) {
      let digits = id;
      for (let d = first; d <= last; d++) {
        const p = rods[d][digits % rods[d].length];
        masks[5 * id + p] |= bit(d);
        digits = Math.floor(digits / rods[d].length);
      }
    }
    return {count, masks};
  }
  const low = chunks(1, bottoms[0]), high = chunks(bottoms[0] + 1, n);

  function distances(marked, options = {}) {
    // When the larger of two disks moves, the smaller must clear both
    // its source and target if the pair is checked. Every real move passes.
    const conflict = new Uint16Array(n + 1);
    for (let d = 1; d <= n; d++) {
      for (let s = 1; s < d; s++) {
        if (band(d) === band(s) || marked.includes(d) || marked.includes(s)) conflict[d] |= bit(s);
      }
    }
    for (const [s, d] of options.pairs ?? []) conflict[d] |= bit(s);

    const thresholds = options.thresholds ?? [];
    const forbidden = new Uint16Array(5);
    const visitFlag = Array.from({length: n + 1}, () => new Uint8Array(5));
    thresholds.forEach(([peg, maximum], i) => {
      assert.ok(maximum > 0 && maximum < bottoms[0]); // Both test pegs have a migrant.
      for (let d = maximum + 1; d < bottoms[0]; d++) forbidden[peg] |= bit(d);
      visitFlag[maximum][peg] |= 1 << i;
    });
    const arrival = options.arrival;
    const lastFlag = arrival ? 2 ** thresholds.length : 0;
    const departure = options.departure;
    const firstFlag = departure ? 2 ** thresholds.length * (arrival ? 2 : 1) : 0;
    const layers = 2 ** thresholds.length * (arrival ? 2 : 1) * (departure ? 2 : 1);
    const targetLayer = (layers - 1) * size;
    const stop = options.goal === undefined ? -1 : targetLayer + options.goal;
    const limit = options.limit ?? Infinity;
    const dist = limit < 127 ? new Int8Array(layers * size).fill(-1) : new Int16Array(layers * size).fill(-1);
    const queue = new Int32Array(layers * size);
    dist[0] = 0;
    let tail = 1;
    const pile = new Uint16Array(5);
    for (let head = 0; head < tail; head++) {
      const id = queue[head], nextDepth = dist[id] + 1;
      if (id === stop || nextDepth > limit) break;
      const flags = Math.floor(id / size), fixed = flags & lastFlag, state = id % size;
      const a = 5 * (state % low.count), b = 5 * Math.floor(state / low.count);
      for (const p of pegs) pile[p] = low.masks[a + p] | high.masks[b + p];
      for (const from of pegs) {
        for (let mask = pile[from]; mask; mask &= mask - 1) {
          const d = 32 - Math.clz32(mask & -mask);
          if (fixed && d === arrival.disk) continue;
          const first = firstFlag && !(flags & firstFlag) && d === departure.disk;
          if (first && (pile[from] & departure.fromMask)) continue;
          const blocking = conflict[d] | (fixed && d > arrival.disk ? bit(arrival.disk) : 0);
          if (pile[from] & blocking) continue;
          for (const to of rods[d]) {
            if (to === from || (pile[to] & blocking) || (forbidden[to] & bit(d))) continue;
            if (first && (pile[to] & departure.toMask)) continue;
            const moved = state + offsets[d][to] - offsets[d][from];
            const next = moved + size * (flags | visitFlag[d][to] | (first ? firstFlag : 0));
            if (dist[next] < 0) {
              dist[next] = nextDepth;
              queue[tail++] = next;
            }
            // Choose this actual move as the final landing. All smaller
            // disks clear the move. All larger disks on the destination
            // already match the specified final stack and stay there.
            if (!arrival || fixed || d !== arrival.disk || to !== arrival.peg) continue;
            const smaller = bit(d) - 1;
            if ((pile[from] & (arrival.fromMask ?? smaller)) || (pile[to] & (arrival.toMask ?? smaller))) continue;
            if ((pile[to] & ~smaller) !== arrival.under) continue;
            const tagged = next + size * lastFlag;
            if (dist[tagged] < 0) {
              dist[tagged] = nextDepth;
              queue[tail++] = tagged;
            }
          }
        }
      }
    }
    return dist.subarray(targetLayer);
  }

  function terminal(sets) {
    let state = 0;
    for (const [i, group] of sets.entries()) for (const d of group) state += offsets[d][i + 1];
    return state;
  }
  function endpoints() {
    const goals = [];
    function visit(d, state) {
      if (d > n) { goals.push(state); return; }
      const home = bottoms.indexOf(d);
      for (const peg of rods[d]) {
        if (peg >= 1 && peg <= 3 && (home < 0 || peg === home + 1)) {
          visit(d + 1, state + offsets[d][peg]);
        }
      }
    }
    visit(1, 0);
    return goals;
  }
  return {distances, terminal, endpoints, positions, band};
}

// Independent replay of an 18-move relaxed witness. Move numbers are
// one-based; C,D history maxima are 3,4. The last move places 2 on D.
function checkWitness() {
  const path = [
    [1,0,1], [2,0,4], [3,0,2], [4,0,3], [1,1,4], [5,0,1],
    [6,0,4], [4,3,1], [7,0,3], [3,2,1], [8,0,2], [9,0,4],
    [7,3,2], [10,0,3], [1,4,2], [6,4,2], [9,4,3], [2,4,3]
  ];
  const bottoms = [5,8,10], marked = [3,4,...bottoms];
  const location = Array(11).fill(0), maximum = [0,0,0,0,0];
  let violatesPair = false;
  for (const [d, from, to] of path) {
    assert.equal(location[d], from);
    assert.ok(!bottoms[to - 1] || d <= bottoms[to - 1]);
    for (let s = 1; s < d; s++) {
      if (location[s] !== from && location[s] !== to) continue;
      assert.ok(!marked.includes(s) && !marked.includes(d));
      assert.notEqual(bottoms.findIndex(b => s <= b), bottoms.findIndex(b => d <= b));
      if (s === 2 && d === 9) violatesPair = true;
    }
    if (d === 2 && to === 3) {
      assert.ok(location[1] !== from && location[1] !== to);
      for (let larger = 3; larger <= 10; larger++) assert.equal(location[larger] === 3, larger >= 9);
    }
    if (d < 5) maximum[to] = Math.max(maximum[to], d);
    location[d] = to;
  }
  assert.deepEqual(maximum.slice(2,4), [3,4]);
  assert.deepEqual(location.slice(1), [2,3,1,1,1,2,2,2,3,3]);
  assert.ok(violatesPair && path.length === 18);
}

function tenDiskExample() {
  const bottoms = [5,8,10], board = makeBoard(bottoms);
  const goal = board.terminal([[3,4,5], [1,6,7,8], [2,9,10]]);
  const arrival = {disk: 2, peg: 3, under: bit(9) | bit(10)};
  const all = Array.from({length: 10}, (_, i) => i + 1);
  const models = [
    ["bands only", [], {}, 17],
    ["all bottom contacts", bottoms, {}, 18],
    ["bottoms and last landing of 2", bottoms, {arrival}, 18],
    ["bottoms and pair 2,9", bottoms, {pairs: [[2,9]]}, 19],
    ["full graph with peg limits", all, {}, 21]
  ];
  for (const [name, marked, options, expected] of models) {
    const actual = board.distances(marked, {...options, goal})[goal];
    assert.equal(actual, expected);
    console.log(name, actual);
  }
  // Test all feasible values of the two visit maxima separately. A
  // threshold disk has all of its contacts enforced, including as blocker.
  const rows = [];
  for (let c = 1; c <= 4; c++) {
    const row = [];
    for (let d = 2; d <= 4; d++) {
      const marked = [...bottoms, c, d];
      const options = {thresholds: [[2,c], [3,d]], arrival, goal};
      row.push(board.distances(marked, options)[goal]);
    }
    rows.push(row);
  }
  console.log("C maxima 1..4 by D maxima 2..4, including last landing of 2", rows);
  assert.deepEqual(rows, [[21,20,19], [20,20,19], [20,21,18], [19,18,20]]);
  checkWitness();
}

function scan(bottoms, target) {
  const board = makeBoard(bottoms), goals = board.endpoints(), n = bottoms[2];
  const locations = goals.map(board.positions);
  const baseline = board.distances(bottoms, {limit: target - 1});
  // -1 means no path shorter than the target; only this comparison matters.
  const capped = value => value < 0 ? target : value;
  const best = goals.map(g => capped(baseline[g]));
  const mixed = best.slice(), largestSmall = best.slice();
  const largest = locations.map(pegs => pegs.slice(0, bottoms[0] - 1).findLastIndex(p => p !== 1) + 1);
  const missing = values => values.filter(v => v < target).length;
  const initial = missing(best);
  for (let d = 1; d <= n; d++) {
    if (bottoms.includes(d)) continue;
    const dist = board.distances([...bottoms, d], {limit: target - 1});
    goals.forEach((g, i) => {
      const value = capped(dist[g]);
      if (n === 12 && d === 11 && mixed[i] < target) {
        assert.ok(best[i] < target);
        assert.equal(value, target);
      }
      best[i] = Math.max(best[i], value);
      if (locations[i][d - 1] !== board.band(d) + 1) mixed[i] = Math.max(mixed[i], value);
      if (largest[i] === d) largestSmall[i] = Math.max(largestSmall[i], value);
    });
  }
  console.log({bottoms, target, endpoints: goals.length, baselineMisses: initial,
    largestMixedSmallMisses: missing(largestSmall), anyMixedMisses: missing(mixed), anyDiskMisses: missing(best)});
  if (n === 12) {
    const witness = board.terminal([[1,4,5], [2,7,9,10], [3,6,8,11,12]]);
    assert.equal(mixed[goals.indexOf(witness)], 26);
    assert.equal(missing(mixed), 16);
  }
  assert.equal(missing(best), 0);
  return goals.filter((g, i) => mixed[i] < target);
}

function residualWords() {
  const small = ["BCDBB","BDCBB","CBBBB","CBDBB","CDBBB","DBBBB","DBCBB","DCBBB"];
  return small.flatMap(word => ["DCDCC","DDCCC"].map(middle => word + middle + "DD"));
}

function gateScan() {
  const bottoms = [5,10,12], board = makeBoard(bottoms);
  const residual = scan(bottoms, 27), all = board.endpoints();
  const labels = residual.map(g => board.positions(g).map(p => "ABCDX"[p]).join(""));
  assert.deepEqual(labels.slice().sort(), residualWords().sort());
  const fullMask = bit(11) - 1;
  const departure = {disk: 11, fromMask: fullMask, toMask: fullMask};
  const arrival = {disk: 11, peg: 3, under: bit(12)};
  function measure(name, options, expected, marked = bottoms) {
    const dist = board.distances(marked, {limit: 30, ...options});
    const histogram = {};
    for (const g of residual) histogram[dist[g]] = (histogram[dist[g]] ?? 0) + 1;
    assert.deepEqual(histogram, expected);
    const values = all.map(g => dist[g] < 0 ? 31 : dist[g]);
    console.log(name, histogram, "below 27 in whole family", values.filter(v => v < 27).length);
    return values;
  }
  measure("bottoms only", {}, {25:16});
  measure("first only", {departure}, {26:16});
  measure("last only", {arrival}, {26:16});
  const ends = measure("first and last", {departure, arrival}, {27:16});
  const full = measure("all contacts of 11", {}, {28:2,29:10,30:4}, [...bottoms, 11]);
  assert.ok(ends.every((v,i) => v <= full[i]));
  assert.equal(ends.filter(v => v < 27).length, 10);
  assert.equal(full.filter(v => v < 27).length, 10);
  console.log("end gates below 27 where full contacts reach 27", ends.filter((v,i) => v < 27 && full[i] >= 27).length);
}

if (require.main === module) {
  if (process.argv.includes("--gates")) {
    gateScan();
  } else if (process.argv.includes("--scan")) {
    for (const [bottoms, target] of [[[4,8,10],19], [[5,8,10],19], [[5,9,11],23], [[5,10,12],27]]) {
      scan(bottoms, target);
    }
  } else {
    tenDiskExample();
  }
}
module.exports = {makeBoard, residualWords};
