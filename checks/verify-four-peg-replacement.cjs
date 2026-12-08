// node verify-four-peg-replacement.cjs
// Disk i's peg is digit i in a base-four state (disk 0 is the smallest).
const assert = require("node:assert/strict");

function checkCase(n, original, expected) {
  const m = n - 1;
  const size = 4 ** m;
  const distance = new Uint8Array(size);
  const queue = new Uint32Array(size);
  const places = Array.from({length: m}, (_, i) => 4 ** i);

  function neighbors(state, visit) {
    const low = state, high = state >>> 1, digits = (size - 1) / 3;
    // Each set bit in these masks is at position 2*i for a disk on that peg.
    const masks = [~low & ~high, low & ~high, ~low & high, low & high];
    const top = masks.map(mask => {
      const bits = mask & digits;
      return bits ? bits & -bits : size;
    });
    for (let a = 0; a < 4; a++) {
      for (let b = a + 1; b < 4; b++) {
        if (top[a] < top[b]) visit(state + (b - a) * top[a], a, b, top[a]);
        if (top[b] < top[a]) visit(state - (b - a) * top[b], b, a, top[b]);
      }
    }
  }

  // inspect runs once per vertex in increasing distance order. It may stop
  // the search as soon as a whole distance layer is no longer needed.
  function bfs(start, inspect) {
    const unseen = 255;
    distance.fill(unseen);
    distance[start] = 0;
    queue[0] = start;
    let end = 1;
    for (let head = 0; head < end; head++) {
      const state = queue[head], depth = distance[state];
      if (inspect && !inspect(state, depth)) return;
      neighbors(state, next => {
        if (distance[next] !== unseen) return;
        assert.ok(depth + 1 < unseen);
        distance[next] = depth + 1;
        queue[end++] = next;
      });
    }
  }

  // At the largest disk's move, the other disks are all on pegs 1 and 3.
  // The suffix cost is their distance to the full tower on peg 0.
  bfs(0);
  const suffix = new Map();
  for (let subset = 0; subset < 2 ** m; subset++) {
    const gate = places.reduce((state, p, i) =>
      state + ((subset & (1 << i)) ? 3 : 1) * p, 0);
    suffix.set(gate, distance[gate]);
  }
  const leastSuffix = Math.min(...suffix.values());

  function solve(disks, needVisitors) {
    const start = places.reduce((state, p, i) => state + (disks.includes(i) ? 2 : 1) * p, 0);
    let best = Infinity, gates = [];
    bfs(start, (state, depth) => {
      if (depth + 1 + leastSuffix > best) return false;
      if (suffix.has(state)) {
        const length = depth + 1 + suffix.get(state);
        if (length < best) {
          best = length;
          gates = [];
        }
        if (length === best) gates.push(state);
      }
      return true;
    });
    const splits = gates.map(state => [distance[state], 1, suffix.get(state)]);
    if (!needVisitors) return {best, splits};

    // Follow all shortest prefixes backwards. A backwards move from peg 1
    // undoes a forwards arrival there. Keep only disks originally on peg 2.
    const tracked = disks.reduce((mask, i) => mask | (1 << i), 0);
    const memo = new Map([[start, new Set([0])]]);
    function histories(state) {
      if (memo.has(state)) return memo.get(state);
      const masks = new Set();
      neighbors(state, (prev, from, to, place) => {
        if (distance[prev] + 1 !== distance[state]) return;
        const arrived = from === 1 ? tracked & (1 << (Math.log2(place) / 2)) : 0;
        for (const mask of histories(prev)) masks.add(mask | arrived);
      });
      memo.set(state, masks);
      return masks;
    }
    const masks = new Set(gates.flatMap(state => [...histories(state)]));
    return {best, splits, masks: [...masks].sort((a, b) => a - b)};
  }

  const {best, splits, masks} = solve(original, true);
  const rows = masks.map(mask => {
    const visitors = original.filter(i => mask & (1 << i));
    const k = visitors.length, b = original.length - k;
    const replacement = Array.from({length: n}, (_, i) => i).filter(i => i < k || i >= n - b);
    const after = solve(replacement, false);
    return {visitors, replacement, distance: after.best, splits: after.splits};
  });
  assert.deepEqual([best, rows.map(row => [row.visitors, row.distance])], expected);
  console.log(JSON.stringify({n, original, distance: best, splits, replacements: rows}));
}

checkCase(9, [0, 2, 5, 7, 8], [32, [[[0, 2], 27]]]);
checkCase(10, [0, 1, 3, 4, 9], [38, [[[0, 3], 35], [[1, 3], 35], [[0, 1, 3], 39]]]);
checkCase(14, [0, 1, 2, 4, 6, 7, 9, 13], [88, [[[0, 1, 2, 4, 6, 9], 91]]]);
