// node verify-four-one-clear.cjs
// Goals are pegs 2 and 3. Disk 7 is the sole disk initially off peg 0.
"use strict";
const assert = require("node:assert/strict");

const n = 13;
const missing = 7;
const size = 4 ** n;
const evenBits = (size - 1) / 3;

// Swapping the two goal pegs, or the two pegs to be cleared, preserves distance.
// In each pair, put its largest disk on the even-numbered peg.
function canonical(state) {
  const goals = (state >>> 1) & evenBits;
  const others = evenBits ^ goals;
  for (const group of [goals, others]) {
    if (group && (state & (1 << (31 - Math.clz32(group))))) state ^= group;
  }
  return state;
}

const distance = new Uint8Array(size).fill(255);
// There are (4^n + 2*2^n)/4 orbits under the two independent swaps.
const queue = new Int32Array(size / 4 + 2 ** (n - 1));
let head = 0, tail = 0;
for (let choices = 0; choices < 2 ** (n - 1); choices++) {
  let state = 2 * evenBits;
  for (let i = 0; i < n - 1; i++) {
    if ((choices >> i) & 1) state += 4 ** i;
  }
  distance[state] = 0;
  queue[tail++] = state;
}

const tops = new Int32Array(4);
function visitNeighbors(state, visit) {
  const high = (state >>> 1) & evenBits;
  const low = state & evenBits;
  tops[0] = evenBits & ~(high | low);
  tops[1] = low & ~high;
  tops[2] = high & ~low;
  tops[3] = high & low;
  for (let peg = 0; peg < 4; peg++) tops[peg] = (tops[peg] & -tops[peg]) || size;
  for (let a = 0; a < 3; a++) {
    for (let b = a + 1; b < 4; b++) {
      if (tops[a] < tops[b]) visit(state + (b - a) * tops[a]);
      if (tops[b] < tops[a]) visit(state + (a - b) * tops[b]);
    }
  }
}

while (head < tail) {
  const state = queue[head++];
  visitNeighbors(state, next => {
    const id = canonical(next);
    if (distance[id] !== 255) return;
    distance[id] = distance[state] + 1;
    queue[tail++] = id;
  });
}
assert.equal(tail, queue.length);
for (const peg of [1, 2, 3]) {
  let state = peg * 4 ** missing;
  const moves = distance[canonical(state)];
  assert.equal(moves, 52);
  // Recover a path on labeled pegs, following strictly decreasing distances.
  for (let remaining = moves; remaining > 0; remaining--) {
    let step;
    visitNeighbors(state, next => {
      if (distance[canonical(next)] === remaining - 1) step = next;
    });
    assert.notEqual(step, undefined);
    state = step;
  }
  assert.equal((state >>> 1) & evenBits, evenBits);
  console.log("disk 7 on peg " + peg + ": " + moves + " moves");
}
