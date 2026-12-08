// node verify-deletion.cjs [tower size 1..13, or 21 for the construction] [--witness]
// Compare one-disk deletion with the exact increase in tower distance.
"use strict";
const assert = require("node:assert/strict");
const {board} = require("./verify21.cjs");

// Enumerate the shortest routes for parking m disks on at most three pegs.
// Pegs other than the source are interchangeable. Counts are by disk rank,
// so a change of peg names leaves the entire count vector unchanged.
function parkingLayers(m, graph) {
  const depth = new Uint8Array(5 ** m);
  const layers = [[0]];
  depth[0] = 1; // zero is reserved for unseen states
  for (let d = 0; ; d++) {
    const goals = layers[d].filter(graph.isGoal);
    if (goals.length) {
      layers[d] = goals;
      break;
    }
    const next = [];
    for (const state of layers[d]) {
      graph.neighbors(state, id => {
        if (depth[id]) return;
        depth[id] = d + 2;
        next.push(id);
      });
    }
    layers.push(next);
  }
  for (let d = layers.length - 1; d > 0; d--) {
    const previous = new Set();
    for (const state of layers[d]) {
      graph.neighbors(state, id => {
        if (depth[id] === d) previous.add(id);
      });
    }
    layers[d - 1] = Array.from(previous);
  }
  return layers;
}

function decode(key, radix, length) {
  const digits = [];
  for (let i = 0; i < length; i++) {
    digits.push(key % radix);
    key = Math.floor(key / radix);
  }
  return digits;
}

function countProfiles(layers, graph, weights) {
  const profiles = new Map([[0, new Set([0])]]);
  for (const layer of layers.slice(1)) {
    // Add this layer to the map only after all its predecessors were read.
    const next = [];
    for (const state of layer) {
      const all = new Set();
      graph.neighbors(state, (previous, disk) => {
        const known = profiles.get(previous);
        if (!known) return;
        for (const key of known) all.add(key + weights[disk]);
      });
      assert.ok(all.size);
      next.push([state, all]);
    }
    for (const [state, all] of next) profiles.set(state, all);
  }
  return profiles;
}

// The first and last moves of the largest disk cost at least one parking
// distance on either side. Reflecting any shortest parking route attains
// that bound. Thus every optimal transfer moves the largest disk once.
// Its two optimal parking routes can be joined precisely when their gate
// states agree up to peg names. Identical profiles include all reflections.
function bestPair(goals, profiles, base, m, distances, distance) {
  let best = Infinity, worstDeletion = 0, symmetricWorst = 0;
  let witnessPeak = Infinity, witness;
  for (const state of goals) {
    const choices = Array.from(profiles.get(state), key => ({
      key, counts: decode(key, base, m)
    }));
    for (let i = 0; i < choices.length; i++) {
      for (let j = i; j < choices.length; j++) {
        const counts = [1];
        for (let k = 0; k < m; k++) {
          counts.push(choices[i].counts[k] + choices[j].counts[k]);
        }
        counts.sort((a, b) => b - a);
        const peak = counts[0];
        best = Math.min(best, peak);
        // For a fixed number of deletions, removing the most frequently
        // moved disks leaves the shortest possible projected route.
        let remaining = distance;
        for (let k = 1; k <= counts.length; k++) {
          remaining -= counts[k - 1];
          const optimum = distances[counts.length - k];
          assert.ok(remaining >= optimum);
          if (remaining === optimum) {
            if (i === j) symmetricWorst = Math.max(symmetricWorst, k);
            if (k > worstDeletion || (k === worstDeletion && peak < witnessPeak)) {
              worstDeletion = k;
              witnessPeak = peak;
              witness = {state, left: choices[i].key, right: choices[j].key};
            }
            break;
          }
        }
      }
    }
  }
  return {best, worstDeletion, symmetricWorst, witness};
}

// Lift a route through canonical states back to a route on labeled pegs.
// Working backward from the same labeled gate keeps the two halves aligned.
function recover(state, key, layers, profiles, graph, weights, m) {
  const pegs = decode(state, 5, m);
  const moves = [];
  for (let d = layers.length - 1; d > 0; d--) {
    const previousLayer = new Set(layers[d - 1]);
    const tops = Array(5).fill(m);
    for (let disk = m - 1; disk >= 0; disk--) tops[pegs[disk]] = disk;
    let found = false;
    for (let from = 0; from < 5 && !found; from++) {
      const disk = tops[from];
      for (let to = 0; to < 5; to++) {
        if (disk >= tops[to]) continue;
        const previousRaw = state + (to - from) * graph.powers[disk];
        const previous = graph.canonical(previousRaw);
        const oldKey = key - weights[disk];
        if (!previousLayer.has(previous) || !profiles.get(previous).has(oldKey)) continue;
        moves.push([disk, to, from]);
        pegs[disk] = to;
        key = oldKey;
        state = previousRaw;
        found = true;
        break;
      }
    }
    assert.ok(found);
  }
  assert.equal(state, 0);
  assert.equal(key, 0);
  return moves.reverse();
}

function transfer(left, right, dest, m) {
  const exchange = peg => peg === 0 ? dest : peg === dest ? 0 : peg;
  const finish = right.slice().reverse().map(([disk, from, to]) =>
    [disk, exchange(to), exchange(from)]);
  const moves = [...left, [m, 0, dest], ...finish];
  const pegs = Array(m + 1).fill(0), counts = Array(m + 1).fill(0);
  for (const [disk, from, to] of moves) {
    assert.equal(pegs[disk], from);
    assert.notEqual(from, to);
    for (let smaller = 0; smaller < disk; smaller++) {
      assert.ok(pegs[smaller] !== from && pegs[smaller] !== to);
    }
    counts[disk]++;
    pegs[disk] = to;
  }
  assert.ok(pegs.every(peg => peg === dest));
  return {moves, counts};
}

function experiment(n, distances) {
  const m = n - 1;
  if (!m) {
    const single = transfer([], [], 1, 0);
    return {distance: 1, best: 1, worstDeletion: 1, symmetricWorst: 1, paired: single, mirrored: single};
  }
  const graph = board(m);
  const layers = parkingLayers(m, graph);
  const distance = 2 * (layers.length - 1) + 1;
  // Deleting any disk from a shortest parking route leaves a legal parking
  // route on one fewer disk. This bounds every digit of every count vector.
  const base = 1 + (distance - distances[n - 1]) / 2;
  assert.ok(Number.isInteger(base));
  assert.ok(Number.isSafeInteger(base ** m));
  const weights = Array.from({length: m}, (_, i) => base ** i);
  const profiles = countProfiles(layers, graph, weights);
  const {best, worstDeletion, symmetricWorst, witness} = bestPair(layers.at(-1), profiles, base, m, distances, distance);
  const route = key => recover(witness.state, key, layers, profiles, graph, weights, m);
  const left = route(witness.left);
  const occupied = decode(witness.state, 5, m);
  const dest = [1,2,3,4].find(peg => !occupied.includes(peg));
  const paired = transfer(left, route(witness.right), dest, m);
  const mirrored = transfer(left, left, dest, m);
  assert.equal(paired.moves.length, distance);
  assert.equal(mirrored.moves.length, distance);
  const counts = paired.counts.slice().sort((a, b) => b - a);
  let remaining = distance;
  for (let k = 1; k <= worstDeletion; k++) {
    remaining -= counts[k - 1];
    assert.equal(remaining === distances[n - k], k === worstDeletion);
  }
  return {distance, best, worstDeletion, symmetricWorst, paired, mirrored};
}

// For n=14..20 the README lemma forces a disk with >=4 parking moves.
// Reflection doubles its count and the verified distance increment is 8,
// so deleting this disk from a reflected route preserves optimality.
// At n=21 park 11, 6 and 3 disks on pegs 1, 2 and 3 in 39+17+7 moves.
// Only the internal 11-disk transfer changes. Both 21-disk transfers
// reflect their entire parking route. The 127 lower bound is checked
// separately by verify21.cjs, using the deletion lemma in docs/README.md.
function symmetric21(eleven) {
  function build(inner) {
    const rename = [0, 4, 2, 3, 1];
    const half = inner.moves.map(([disk, from, to]) => [disk, rename[from], rename[to]]);
    function threeOnFour(small, from, to, a, b) {
      half.push([small, from, a], [small + 1, from, b], [small + 2, from, to],
        [small + 1, b, to], [small, a, to]);
    }
    function threeOnThree(small, from, to, spare) {
      half.push([small, from, to], [small + 1, from, spare], [small, to, spare],
        [small + 2, from, to], [small, spare, from], [small + 1, spare, to], [small, from, to]);
    }
    threeOnFour(11, 0, 3, 2, 4);
    threeOnThree(14, 0, 2, 4);
    threeOnFour(11, 3, 2, 0, 4);
    threeOnThree(17, 0, 3, 4);
    assert.equal(half.length, 63);
    return transfer(half, half, 4, 20);
  }
  const paired = build(eleven.paired), mirrored = build(eleven.mirrored);
  assert.equal(Math.max(...paired.counts), 12);
  assert.equal(Math.max(...mirrored.counts), 16);
  return {distance: paired.moves.length, paired, mirrored};
}

if (require.main === module) {
  const args = process.argv.slice(2);
  const limit = Number(args.find(arg => arg !== "--witness") ?? 13);
  if (!Number.isInteger(limit) || (limit !== 21 && (limit < 1 || limit > 13))) throw Error("Expected 1..13 or 21");
  const showWitness = args.includes("--witness");
  const table = !showWitness && limit !== 21;
  if (table) console.log("disks\tdistance\tincrease\tmin peak moves\tworst deletions\tworst deletions (symmetric)");
  const distances = [0];
  for (let n = 1; n <= (limit === 21 ? 11 : limit); n++) {
    const result = experiment(n, distances);
    const {distance, best, worstDeletion, symmetricWorst} = result;
    if (table) console.log([n, distance, distance - distances[n-1], best, worstDeletion, symmetricWorst].join("\t"));
    if (showWitness && n === limit) console.log(JSON.stringify(result, null, 2));
    if (limit === 21 && n === 11) {
      const example = symmetric21(result);
      if (showWitness) console.log(JSON.stringify(example, null, 2));
      else console.log("Two symmetric transfers:", example.distance, "moves each. Peak disk counts:",
        Math.max(...example.paired.counts), "and", Math.max(...example.mirrored.counts));
    }
    distances.push(distance);
  }
}
module.exports = {experiment, symmetric21};
