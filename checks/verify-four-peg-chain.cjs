// node verify-four-peg-chain.cjs [maximum number of disks, 1..15]
// A step runs from a two-peg configuration up to and including the largest
// remaining disk's move. Smaller disks on pegs 1 and 3 form the next step.
const assert = require("node:assert/strict");
const {neighbors, cornerDistances, startingState, largestDisks} = require("./verify-four-peg-push.cjs");

const limit = Number(process.argv[2] ?? 14);
assert.ok(Number.isInteger(limit) && limit >= 1 && limit <= 15);
const distance = cornerDistances(limit);
const pop = new Uint8Array(1 << limit);
for (let i = 1; i < pop.length; i++) pop[i] = 1 + pop[i & (i - 1)];
const disks = mask => Array.from({length: limit}, (_, i) => i).filter(i => mask & (1 << i));

// The raw gate is the subset on peg 3. The canonical successor is the pile
// containing the next largest disk, irrespective of whether it was on 1 or 3.
function successor(m, gate) {
  if (m === 0) return 0;
  return gate & (1 << (m - 1)) ? gate : gate ^ ((1 << m) - 1);
}

function gateHistories(n) {
  const m = n - 1, radix = 1 << m, cache = new Map();
  function visit(state) {
    if (cache.has(state)) return cache.get(state);
    const results = new Set();
    neighbors(state, n, (next, from, to, place) => {
      if (distance[next] + 1 !== distance[state]) return;
      if (place === 4 ** m) {
        assert.equal(from, 2);
        assert.equal(to, 0);
        let gate = 0;
        for (let d = 0; d < m; d++) {
          const peg = (state >>> (2 * d)) & 3;
          assert.ok(peg === 1 || peg === 3);
          if (peg === 3) gate |= 1 << d;
        }
        results.add(gate * radix);
      } else {
        const arrived = to === 1 ? 1 << (Math.log2(place) / 2) : 0;
        for (const packed of visit(next)) results.add(packed | arrived);
      }
    });
    assert.ok(results.size);
    cache.set(state, results);
    return results;
  }
  return visit;
}

// A canonical pile consists of an optional low interval and a high interval.
function isTwoIntervals(e) {
  if (!e) return true;
  let bits = e;
  while (bits & 1) bits >>>= 1;
  while (bits && !(bits & 1)) bits >>>= 1;
  return (bits & (bits + 1)) === 0;
}

const tables = [new Map([[0, {best: 0, simpleChain: true}]])];
const first = new Map();
function remember(key, value) {
  if (!first.has(key)) first.set(key, value());
}

for (let n = 1; n <= limit; n++) {
  const m = n - 1, radix = 1 << m, mask = radix - 1;
  const history = gateHistories(n);
  const table = new Map(), costs = new Map();
  const stats = {n, starts: radix, noGoodChain: 0, badMinVisitors: 0, badEarliestMinVisitors: 0,
    mixedAtSameGate: 0, badGate: 0, badChild: 0, badEarliest: 0,
    badMostOnFreshPeg: 0, noSimpleChild: 0, noSimpleChain: 0};
  for (let e = radix; e < 2 * radix; e++) {
    const state = startingState(n, e), best = distance[state];
    const options = new Map();
    for (const packed of history(state)) {
      const gate = Math.floor(packed / radix), visitors = e & (packed & mask);
      const k = pop[visitors], h = pop[e] - k;
      const key = gate * (n + 1) + k;
      if (options.has(key)) continue;
      const costKey = h * (n + 1) + k;
      if (!costs.has(costKey)) {
        const high = largestDisks(n, h);
        const values = Array.from({length: k + 1}, (_, t) =>
          distance[startingState(n, high | ((1 << t) - 1))]);
        costs.set(costKey, values);
      }
      const values = costs.get(costKey), child = successor(m, gate);
      const nextStage = tables[m].get(child);
      const nonvisitors = (e & mask) & ~visitors;
      assert.equal(nonvisitors & ~gate, 0);
      const q = pop[nonvisitors];
      assert.ok(best - nextStage.best >= 2 ** q + k + pop[gate] - q);
      const replacement = Math.min(...values);
      options.set(key, {gate, child, visitors, k, h, replacement, t: values.indexOf(replacement),
        prefix: best - 1 - nextStage.best, good: replacement <= best});
    }
    const rows = [...options.values()];
    const good = rows.filter(r => r.good && (m === 0 || tables[m].get(r.child).choice));
    const minK = Math.min(...rows.map(r => r.k));
    const earliest = Math.min(...rows.map(r => r.prefix));
    const earlyK = Math.min(...rows.filter(r => r.prefix === earliest).map(r => r.k));
    if (rows.some(r => r.prefix === earliest && !r.good)) {
      stats.badEarliest++;
      remember("earliest alone", () => ({n, e, best, rows}));
    }
    const greatestOverlap = Math.max(...rows.map(r => pop[r.gate & e]));
    const overlapK = Math.min(...rows.filter(r => pop[r.gate & e] === greatestOverlap).map(r => r.k));
    if (!rows.find(r => r.k === overlapK).good) stats.badMostOnFreshPeg++;
    if (rows.some(r => !r.good && !rows.some(s => s.gate === r.gate && s.good))) {
      stats.badGate++;
    }
    const badChild = rows.find(r => !r.good && !rows.some(s => s.child === r.child && s.good));
    if (badChild) {
      stats.badChild++;
      remember("unrepairable child", () => ({n, e, best, child: badChild.child,
        rows: rows.filter(r => r.child === badChild.child)}));
    }
    if (!good.length) stats.noGoodChain++;
    if (!rows.find(r => r.k === minK).good) stats.badMinVisitors++;
    if (!rows.find(r => r.k === earlyK).good) {
      stats.badEarliestMinVisitors++;
      remember("early", () => ({n, e, best, rows}));
    }
    const mixed = rows.find(r => r.good && rows.some(s => s.gate === r.gate && !s.good));
    if (mixed) {
      stats.mixedAtSameGate++;
      remember("mixed", () => ({n, e, best, rows: rows.filter(r => r.gate === mixed.gate)}));
    }
    const simpleChild = good.filter(r => isTwoIntervals(r.child));
    const simpleChain = simpleChild.some(r => tables[m].get(r.child).simpleChain);
    if (!simpleChild.length) {
      stats.noSimpleChild++;
      remember("shape", () => ({n, e, best, rows}));
    }
    if (!simpleChain) stats.noSimpleChain++;
    // Exhibit one chain. Break ties by the fewest visitors, shortest prefix
    // and lowest raw gate mask, in that order.
    good.sort((a, b) => a.k - b.k || a.prefix - b.prefix || a.gate - b.gate);
    table.set(e, {best, choice: good[0], simpleChain});
  }
  tables[n] = table;
  console.log(JSON.stringify(stats));
}

for (const [test, example] of first) console.log(test, JSON.stringify(example));
for (const [N, initial] of [[9, 421], [14, 8919]]) {
  if (N > limit) continue;
  let e = initial;
  for (let n = N; n > 0; n--) {
    const {best, choice} = tables[n].get(e);
    if (!choice) break;
    const {prefix, visitors, t, child, gate, replacement} = choice;
    console.log("chain", JSON.stringify({N, m: n - 1, E: disks(e), best, prefix,
      visitors: disks(visitors), x: t ? t - 1 : null, replacement,
      peg3: disks(gate), child: disks(child)}));
    e = child;
  }
}
