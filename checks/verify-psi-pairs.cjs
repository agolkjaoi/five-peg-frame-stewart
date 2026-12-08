// Four-peg Hanoi, with peg 1 fixed. Disk 0 occupies the low two bits.
const assert = require('node:assert/strict');

function makeGraph(n) {
  const size = 4 ** n;
  const masks = 2 ** n;
  const offsets = new Int32Array(size + 1);
  const edges = new Int32Array(6 * size);
  const place = Array.from({ length: n }, (_, d) => 4 ** d);
  const top = new Int8Array(4);
  let used = 0;
  for (let state = 0; state < size; state++) {
    top.fill(n);
    for (let d = n - 1; d >= 0; d--) top[(state >>> (2 * d)) & 3] = d;
    offsets[state] = used;
    for (let a = 0; a < 3; a++) {
      for (let b = a + 1; b < 4; b++) {
        if (top[a] < top[b]) edges[used++] = state + (b - a) * place[top[a]];
        if (top[b] < top[a]) edges[used++] = state + (a - b) * place[top[b]];
      }
    }
  }
  offsets[size] = used;

  const source = new Int32Array(masks);
  const target = new Int32Array(masks);
  for (let e = 0; e < masks; e++) {
    for (let d = 0; d < n; d++) {
      const outside = (e >>> d) & 1;
      source[e] += (1 - outside) * place[d];
      target[e] += (1 + outside) * place[d];
    }
  }

  const distance = new Int32Array(size);
  const queue = new Int32Array(size);
  // Return min_F (d(source[E], target[F]) + costs[F]). At level d, add
  // unvisited seeds of cost d before expanding any vertex of that level.
  function transform(costs) {
    const seeds = [];
    for (let f = 0; f < masks; f++) {
      const cost = costs[f];
      if (Number.isFinite(cost)) (seeds[cost] ??= []).push(target[f]);
    }
    distance.fill(-1);
    let head = 0;
    let tail = 0;
    for (let d = 0; d < seeds.length || head < tail; d++) {
      for (const state of seeds[d] ?? []) {
        if (distance[state] >= 0) continue;
        distance[state] = d;
        queue[tail++] = state;
      }
      const layerEnd = tail;
      while (head < layerEnd) {
        const state = queue[head++];
        for (let k = offsets[state]; k < offsets[state + 1]; k++) {
          const next = edges[k];
          if (distance[next] >= 0) continue;
          distance[next] = d + 1;
          queue[tail++] = next;
        }
      }
    }
    return Array.from(source, state => distance[state]);
  }
  return { masks, transform };
}

function verify(n, tower) {
  const { masks, transform } = makeGraph(n);
  const toFixed = Array(masks).fill(Infinity);
  toFixed[0] = 0;
  const D = transform(toFixed);
  tower[n] = D[masks - 1];
  const terminal = Array.from({ length: masks }, (_, e) => (e & (e - 1)) === 0);
  let cost = terminal.map(done => done ? 0 : Infinity);
  let oneInterval;
  let passes = 0;
  for (;;) {
    const next = transform(cost).map((value, e) => terminal[e] ? 0 : value - 1);
    passes++;
    if (passes === 1) oneInterval = next;
    if (next.every((value, e) => value === cost[e])) break;
    cost = next;
  }

  let pairs = 0;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const e = (1 << i) | (1 << j);
      assert.equal(oneInterval[e] + 1, tower[i + 1] + 1, 'one-interval distance for ' + [n, i, j]);
      assert.equal(cost[e], tower[i + 1], 'intercept for n,i,j=' + [n, i, j]);
      if (i === 0) assert.equal(D[e], tower[j + 1] - Number(j >= 3));
      pairs++;
    }
  }

  let horizonChecks = 0;
  if (n <= 8) {
    let values = Array(masks).fill(0);
    const maxD = Math.max(...D);
    for (let r = 1; r <= maxD + 1; r++) {
      values = transform(values);
      for (let i = 0; i < n; i++) {
        for (let j = i + 1; j < n; j++) {
          const e = (1 << i) | (1 << j);
          assert.equal(values[e], Math.min(3 * r, r + cost[e], D[e]));
          horizonChecks++;
        }
      }
    }
    assert.deepEqual(values, D);
  }
  const basePair = n < 2 ? null : cost[3 << (n - 2)];
  console.log([n, tower[n], basePair ?? '-', passes, pairs, horizonChecks].join('\t'));
}

const limit = Number(process.argv[2] ?? 11);
if (!Number.isInteger(limit) || limit < 2 || limit > 12) {
  throw new Error('Usage: node verify-psi-pairs.cjs [2..12]');
}
console.log('n\tT4(n)\tC(n-2,n-1)\tpasses\tpairs\thorizon checks');
const tower = [0];
for (let n = 1; n <= limit; n++) verify(n, tower);
