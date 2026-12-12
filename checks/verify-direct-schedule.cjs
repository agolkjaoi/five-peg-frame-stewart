'use strict';

const assert = require('node:assert/strict');

function legal(board, disk, to) {
  const from = board[disk];
  return from !== to && board.slice(0, disk).every(peg => peg !== from && peg !== to);
}

function move(board, disk, to) {
  assert.ok(legal(board, disk, to));
  const next = board.slice();
  next[disk] = to;
  return next;
}

// Try actual legal interleavings, keeping the prescribed order of large moves.
function canReplay(start, finish, initialBig, moves) {
  const j = start.length;
  const failed = new Set();
  function visit(board, t, done) {
    if (t === moves.length && done === (1 << j) - 1) return true;
    const key = t + '/' + done;
    if (failed.has(key)) return false;
    if (t < moves.length) {
      const [d, to] = moves[t];
      if (legal(board, j+d, to) && visit(move(board, j+d, to), t+1, done)) return true;
    }
    for (let i = 0; i < j; ++i) {
      if (!(done & (1 << i)) && legal(board, i, finish[i]) &&
          visit(move(board, i, finish[i]), t, done | (1 << i))) return true;
    }
    failed.add(key);
    return false;
  }
  return visit([...start, ...initialBig], 0, 0);
}

// Gap t follows t large moves. Compute the earliest feasible gap in an
// ordering that unpacks each source and builds each destination in rank order.
function byDeadlines(start, finish, pegs, initialBig, moves) {
  const first = Array(pegs).fill(moves.length+1);
  const last = Array(pegs).fill(0);
  let big = initialBig;
  moves.forEach(([d, to], index) => {
    for (const peg of [big[d], to]) {
      first[peg] = Math.min(first[peg], index+1);
      last[peg] = index+1;
    }
    big = move(big, d, to);
  });
  const j = start.length;
  const next = start.map(() => []);
  const indegree = Array(j).fill(0);
  for (let i = 0; i < j; ++i) {
    for (let d = 0; d < j; ++d) {
      if ((i < d && start[i] === start[d]) || (d < i && finish[i] === finish[d])) {
        next[i].push(d);
        indegree[d]++;
      }
    }
  }
  const queue = start.map((_, i) => i).filter(i => indegree[i] === 0);
  const gap = finish.map(peg => last[peg]);
  for (let pos = 0; pos < queue.length; ++pos) {
    const i = queue[pos];
    if (gap[i] >= first[start[i]]) return false;
    for (const d of next[i]) {
      gap[d] = Math.max(gap[d], gap[i]);
      if (--indegree[d] === 0) queue.push(d);
    }
  }
  return queue.length === j;
}

function tuples(options, n) {
  if (!n) return [[]];
  return tuples(options, n-1).flatMap(p => options.map(v => [...p,v]));
}

// Recompute all sources before comparing the two legal orders. Dropping a
// large disk first is allowed; its moves must then disappear from the scan.
function checkPegOrder(start, moves, V, drop) {
  const ranks = start.map((_, i) => i).filter(i => i !== drop);
  const initial = ranks.map(i => start[i]);
  let original = initial;
  const routes = [];
  for (const [d, dst] of moves) {
    if (d === drop) continue;
    const disk = ranks.indexOf(d);
    routes.push({disk, src:original[disk], dst});
    original = move(original, disk, dst);
  }
  const needed = new Set([V]);
  const kept = [], deferred = [];
  for (let i = routes.length-1; i >= 0; --i) {
    const e = routes[i];
    if (needed.has(e.src) || needed.has(e.dst)) {
      kept.push(e);
      needed.add(e.src);
      needed.add(e.dst);
    } else {
      deferred.push(e);
    }
  }
  let replay = initial;
  for (const e of [...kept.reverse(), ...deferred.reverse()]) {
    assert.equal(replay[e.disk], e.src);
    replay = move(replay, e.disk, e.dst);
  }
  assert.deepEqual(replay, original);
  assert.ok(deferred.every(e => e.src !== V && e.dst !== V));
  return kept;
}

let cases = 0;
let possible = 0;
let incompatible = 0;
let histories = 0;
for (const [p, k, depth] of [[3,2,4],[4,2,4],[5,2,3]]) {
  const pegs = Array.from({length:p}, (_,i) => i);
  const initialBig = Array(k).fill(0);
  const exterior = pegs.slice(1);
  function test(big, moves) {
    const destinations = [...new Set(big.filter(q => q !== 0))];
    for (const v of exterior) for (const drop of [-1,0,1]) {
      checkPegOrder(initialBig, moves, v, drop);
      histories++;
    }
    for (const j of [1,2,3]) {
      for (const finish of tuples(destinations, j)) {
        for (const start of tuples(exterior, j)) {
          if (start.some((q,i) => q === finish[i])) continue;
          const actual = canReplay(start, finish, initialBig, moves);
          const predicted = byDeadlines(start, finish, p, initialBig, moves);
          assert.equal(predicted, actual, JSON.stringify({p, k, start, finish, moves}));
          if (actual) possible++;
          if (!predicted && j > 1 && start.every((q,i) =>
            byDeadlines([q], [finish[i]], p, initialBig, moves))) incompatible++;
          cases++;
        }
      }
    }
    if (moves.length === depth) return;
    for (let d = 0; d < k; ++d) for (const q of pegs) {
      if (legal(big, d, q)) test(move(big, d, q), [...moves,[d,q]]);
    }
  }
  test(initialBig, []);
}
assert.ok(possible > 0 && incompatible > 0 && possible < cases);
const example = checkPegOrder([0,0], [[0,1],[1,2],[0,3],[1,4]], 4, -1);
assert.ok(example.every(e => e.src !== 3 && e.dst !== 3));
console.log({cases, possible, individuallyPossibleButIncompatible:incompatible, histories});
