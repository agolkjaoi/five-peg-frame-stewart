// node verify-four-peg-push.cjs [maximum disk count, 1..14]
// Add --families to print all allowed E_x distances as JSON lines, starting
// with x empty, then x = 0 through b.
const assert = require("node:assert/strict");
const places = Array.from({length: 15}, (_, i) => 4 ** i);

// Disk i occupies digit i in base four. The least set bit in a peg's
// mask gives the place value of its top disk.
function neighbors(state, n, visit) {
  const empty = 4 ** n;
  const digits = (empty - 1) / 3;
  const hi = state >>> 1;
  const top = [~state & ~hi, state & ~hi, ~state & hi, state & hi];
  for (let p = 0; p < 4; p++) {
    const bits = top[p] & digits;
    top[p] = (bits & -bits) || empty;
  }
  for (let a = 0; a < 4; a++) {
    for (let b = a + 1; b < 4; b++) {
      if (top[a] < top[b]) visit(state + (b - a) * top[a], a, b, top[a]);
      if (top[b] < top[a]) visit(state - (b - a) * top[b], b, a, top[b]);
    }
  }
}

function cornerDistances(n) {
  const distance = new Uint8Array(4 ** n);
  distance.fill(255);
  distance[0] = 0;
  let front = new Uint32Array(1024), next = new Uint32Array(1024);
  let length = 1, visited = 1;
  for (let d = 0; length; d++) {
    assert.ok(d < 254);
    let write = 0;
    function discover(s) {
      if (distance[s] !== 255) return;
      distance[s] = d + 1;
      if (write === next.length) {
        const grown = new Uint32Array(2 * next.length);
        grown.set(next);
        next = grown;
      }
      next[write++] = s;
    }
    for (let i = 0; i < length; i++) neighbors(front[i], n, discover);
    visited += write;
    [front, next] = [next, front];
    length = write;
  }
  assert.equal(visited, distance.length);
  return distance;
}

function startingState(n, onTwo) {
  let state = 0;
  for (let i = 0; i < n; i++) state += (onTwo & (1 << i) ? 2 : 1) * places[i];
  return state;
}

function largestDisks(n, b) {
  return ((1 << b) - 1) << (n - b);
}

// Disks beyond n are already on peg 0 and can be deleted from any path.
// Thus one table gives exact corner distances for every n <= maxN.
function scan(n, distance, families) {
  const labels = Array.from({length: n}, (_, i) => i);
  const disks = mask => labels.filter(i => mask & (1 << i));
  const memo = new Map();
  function visits(state) {
    if (memo.has(state)) return memo.get(state);
    const masks = new Set();
    neighbors(state, n, (next, from, to, place) => {
      if (distance[next] + 1 !== distance[state]) return;
      if (place === places[n - 1]) {
        assert.equal(from, 2);
        assert.equal(to, 0);
        masks.add(0);
        return;
      }
      const arrived = to === 1 ? 1 << (Math.log2(place) / 2) : 0;
      for (const mask of visits(next)) masks.add(mask | arrived);
    });
    assert.ok(masks.size > 0);
    memo.set(state, masks);
    return masks;
  }

  let shorter = 0, equal = 0, longer = 0, allLonger = 0, someLonger = 0;
  let minDelta = Infinity, maxDelta = -Infinity, maxBestDelta = -Infinity;
  let firstLonger, firstAllLonger;
  for (let e = 1 << (n - 1); e < (1 << n); e++) {
    const state = startingState(n, e), before = distance[state];
    const cases = new Map();
    for (const mask of visits(state)) {
      const b = disks(e & ~mask).length;
      if (cases.has(b)) continue;
      const replacement = largestDisks(n, b);
      const after = distance[startingState(n, replacement)];
      // Follow the three-peg prefix, then optimize the suffix on four pegs.
      const prefix = 2 ** (b - 1);
      const suffix = distance[startingState(n - 1, largestDisks(n - 1, b - 1))];
      assert.ok(after <= prefix + suffix);
      cases.set(b, {b, visitors: disks(e & mask), replacement: disks(replacement),
        after, fixedPrefix: prefix, suffix});
      if (after < before) shorter++;
      else if (after > before) longer++;
      else equal++;
    }
    const rows = [...cases.values()];
    if (families) {
      for (const row of rows) {
        const a = n - row.b, k = disks(e).length - row.b;
        const high = largestDisks(n, row.b);
        const lengths = Array.from({length: k + 1}, (_, t) =>
          distance[startingState(n, high | ((1 << t) - 1))]);
        assert.equal(lengths[0], row.after);
        console.log(JSON.stringify({N: n, E: disks(e), a, b: k ? k - 1 : null,
          before, lengths}));
      }
      continue;
    }
    const deltas = rows.map(row => row.after - before);
    const best = Math.min(...deltas), worst = Math.max(...deltas);
    minDelta = Math.min(minDelta, best);
    maxDelta = Math.max(maxDelta, worst);
    maxBestDelta = Math.max(maxBestDelta, best);
    const example = () => ({n, E: disks(e), before, cases: rows});
    if (worst > 0) {
      someLonger++;
      firstLonger ??= example();
    }
    if (best > 0) {
      allLonger++;
      firstAllLonger ??= example();
    }
    if ((n === 9 && e === 421) || (n === 14 && e === 8919)) {
      console.log("previous example", JSON.stringify(example()));
    }
  }
  const summary = {n, starts: 2 ** (n - 1), shorter, equal, longer, someLonger,
    allLonger, minDelta, maxDelta, maxBestDelta};
  if (!families) console.log(JSON.stringify(summary));
  return {firstLonger, firstAllLonger};
}

module.exports = {neighbors, cornerDistances, startingState, largestDisks};
if (require.main === module) {
  const maxN = Number(process.argv[2] ?? 14);
  const families = process.argv.includes("--families");
  assert.ok(Number.isInteger(maxN) && maxN >= 1 && maxN <= 14);
  const distance = cornerDistances(maxN);
  let firstLonger, firstAllLonger;
  for (let n = 1; n <= maxN; n++) {
    const result = scan(n, distance, families);
    firstLonger ??= result.firstLonger;
    firstAllLonger ??= result.firstAllLonger;
  }
  if (firstLonger) console.log("first increase", JSON.stringify(firstLonger));
  if (firstAllLonger) console.log("first unavoidable increase", JSON.stringify(firstAllLonger));
}
