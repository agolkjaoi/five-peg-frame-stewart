// Node.js, no packages required. Run: node verify.cjs
"use strict";

const assert = require("node:assert/strict");

// A one-bit in a peg mask denotes a disk. Low bits stand for small disks.
// Peg 0 is the source. The other four pegs can be permuted, since both
// the starting state and the set of allowed endpoints have this symmetry.
function evacuationDistance(n) {
  const base = 2 ** n;
  const full = base - 1;
  const tops = Array(5);
  const pegs = Array(5);
  const seen = new Set([0]);
  let layer = [0];
  for (let distance = 0; layer.length; distance++) {
    const following = [];
    for (let key of layer) {
      let occupied = 0;
      for (let peg = 4; peg > 0; peg--) {
        pegs[peg] = key % base;
        occupied |= pegs[peg];
        key = Math.floor(key / base);
      }
      pegs[0] = full ^ occupied;
      // Non-source masks are in increasing order, so peg 1 is empty
      // exactly when at most three non-source pegs are occupied.
      if (pegs[0] === 0 && pegs[1] === 0) return distance;
      for (let peg = 0; peg < 5; peg++) {
        tops[peg] = pegs[peg] ? pegs[peg] & -pegs[peg] : base;
      }
      for (let from = 0; from < 5; from++) {
        const disk = tops[from];
        for (let to = 0; to < 5; to++) {
          if (disk >= tops[to]) continue;
          const next = pegs.slice(1);
          if (from > 0) next[from - 1] -= disk;
          if (to > 0) next[to - 1] += disk;
          next.sort((a, b) => a - b);
          // For n <= 12 all four masks fit in 48 bits, exactly in Number.
          const id = ((next[0] * base + next[1]) * base + next[2]) * base + next[3];
          if (seen.has(id)) continue;
          seen.add(id);
          following.push(id);
        }
      }
    }
    layer = following;
  }
  throw new Error("No evacuation found");
}

// Independent upper bound obtained by constructing a Frame-Stewart split.
// Each row starts with the empty tower. The inner minimization parks k disks.
function frameStewart(limit) {
  const costs = [];
  costs[3] = Array.from({length: limit + 1}, (_, n) => 2 ** n - 1);
  for (let pegs = 4; pegs <= 5; pegs++) {
    const row = [0];
    for (let n = 1; n <= limit; n++) {
      let best = Infinity;
      for (let k = 0; k < n; k++) {
        best = Math.min(best, 2 * row[k] + costs[pegs - 1][n - k]);
      }
      row.push(best);
    }
    costs[pegs] = row;
  }
  return costs;
}

// Replay an upper-bound witness on labeled stacks and check every move.
function replay(n, costs) {
  const initial = Array.from({length: n}, (_, i) => n - i);
  const stacks = [initial.slice(), [], [], [], []];
  let moves = 0;
  function transfer(count, from, to, spare) {
    if (!count) return;
    if (count === 1) {
      const disk = stacks[from].pop();
      assert.ok(disk !== undefined && disk < (stacks[to].at(-1) ?? Infinity));
      stacks[to].push(disk);
      moves++;
      return;
    }
    const [parking, ...others] = spare;
    const p = spare.length + 2;
    const k = p === 3 ? count - 1 : costs[p].findIndex((value, k) =>
      k < count && 2 * value + costs[p - 1][count - k] === costs[p][count]);
    assert.ok(k >= 0);
    transfer(k, from, parking, [to, ...others]);
    transfer(count - k, from, to, others);
    transfer(k, parking, to, [from, ...others]);
  }
  transfer(n, 0, 1, [2, 3, 4]);
  assert.deepEqual(stacks[1], initial);
  return moves;
}

const observed = [];
for (let m = 0; m <= 12; m++) {
  const distance = evacuationDistance(m);
  observed.push(distance);
  assert.ok(distance >= 4 * m - 21);
  console.log(`m=${m}  E(m)=${distance}  4m-E(m)=${4 * m - distance}`);
}
assert.equal(Math.max(...observed.map((d, m) => 4 * m - d)), 21);

const costs = frameStewart(26);
const upper = costs[5];
for (let n = 1; n <= 20; n++) {
  const lower = n - 1 < observed.length ? 2 * observed[n - 1] + 1 : 8 * n - 49;
  assert.equal(lower, upper[n]);
}
assert.equal(upper[21], 127);
assert.equal(replay(21, costs), 127);
console.log(`H5(20)=${upper[20]}. Frame-Stewart upper bound for H5(21): ${upper[21]}`);
assert.equal(upper[22], 143);
assert.equal(replay(22, costs), 143);
console.log("22-disk transfer verified: 143 legal moves.");
assert.equal(upper[23], 159);
assert.equal(replay(23, costs), 159);
console.log("23-disk transfer verified: 159 legal moves.");
assert.equal(upper[24], 175);
assert.equal(replay(24, costs), 175);
console.log("24-disk transfer verified: 175 legal moves.");
assert.equal(upper[25], 191);
assert.equal(replay(25, costs), 191);
console.log("25-disk transfer verified: 191 legal moves.");
assert.equal(upper[26], 207);
assert.equal(replay(26, costs), 207);
console.log("26-disk transfer verified: 207 legal moves.");
