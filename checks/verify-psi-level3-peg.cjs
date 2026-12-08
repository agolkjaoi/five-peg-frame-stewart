// node verify-psi-level3-peg.cjs
// Corner and evacuation bounds for all labeled configurations through ten disks.
"use strict";
const assert = require("node:assert/strict");

const weight = i => i === 0 ? 1 : i < 4 ? 2 : 4;

function checkDistances(n, goalPegs, deduction) {
  const sizes = Array.from({length: n}, (_, i) => 5 ** i);
  const total = 5 ** n;
  const distance = new Int16Array(total).fill(-1), queue = new Int32Array(total);
  const top = new Int8Array(5);
  let head = 0, tail = 0, minSlack = Infinity;
  for (let seed = 0; seed < goalPegs.length ** n; seed++) {
    let digits = seed, state = 0;
    for (let i = 0; i < n; i++, digits = Math.floor(digits / goalPegs.length))
      state += sizes[i] * goalPegs[digits % goalPegs.length];
    distance[state] = 0;
    queue[tail++] = state;
  }
  while (head < tail) {
    const state = queue[head++];
    let code = state, weightOnSource = 0;
    top.fill(n);
    for (let i = 0; i < n; i++, code = Math.floor(code / 5)) {
      const peg = code % 5;
      if (peg === 1) weightOnSource += weight(i);
      if (top[peg] === n) top[peg] = i;
    }
    minSlack = Math.min(minSlack, distance[state] - weightOnSource + deduction);
    for (let from = 0; from < 5; from++) {
      for (let to = 0; to < 5; to++) {
        if (top[from] >= top[to]) continue;
        const next = state + (to - from) * sizes[top[from]];
        if (distance[next] >= 0) continue;
        distance[next] = distance[state] + 1;
        queue[tail++] = next;
      }
    }
  }
  assert.equal(tail, total);
  assert.ok(minSlack >= 0);
  if (deduction === 0 || n === 10) assert.equal(minSlack, 0);
  return tail;
}

let tested = 0;
for (let n = 0; n <= 10; n++) {
  tested += checkDistances(n, [0], 0);
  checkDistances(n, [0,2,3], 12);
}
console.log("Labeled configurations checked for each of the two bounds:", tested);

// Six is a common denominator for the probabilities 1, 1/2 and 1/3.
const rows = [];
for (let deficit = 1; deficit <= 12; deficit++) {
  let sixths = 6;
  for (let v = deficit + 1; v <= 12; v++) sixths += 6 / Math.ceil(v / 4);
  const changes = Math.floor(sixths / 6);
  const tower = deficit <= 5 ? 1 : 2;
  const costPerChange = tower === 1 ? 1 : 3;
  assert.ok(8 * tower - costPerChange * changes >= deficit);
  rows.push(changes);
}
console.log("Maximum changes for deficits 1 through 12:", rows.join(", "));

// In the restricted graph only the r smallest disks may move to peg 1.
// Pegs 0 and 4 must be empty at the end.
function restrictedDistance(n, r) {
  const powers = Array.from({length: n}, (_, i) => 5 ** i);
  const size = 5 ** n;
  const distance = new Int16Array(size).fill(-1), queue = new Int32Array(size);
  const top = new Int8Array(5);
  distance[0] = 0;
  let tail = 1;
  for (let head = 0; head < tail; head++) {
    const state = queue[head];
    top.fill(n);
    let digits = state;
    for (let i = 0; i < n; i++, digits = Math.floor(digits / 5)) {
      const peg = digits % 5;
      if (top[peg] === n) top[peg] = i;
    }
    if (top[0] === n && top[4] === n) return distance[state];
    for (let from = 0; from < 5; from++) {
      for (let to = 0; to < 5; to++) {
        const disk = top[from];
        if (disk >= top[to] || (disk >= r && to === 1)) continue;
        const next = state + (to - from) * powers[disk];
        if (distance[next] >= 0) continue;
        distance[next] = distance[state] + 1;
        queue[tail++] = next;
      }
    }
  }
  throw Error("Missing restricted evacuation");
}

const maxDisks = 8;
const three = Array.from({length: maxDisks+2}, (_, n) => 2 ** n - 1);
function frameRow(previous) {
  const row = [0];
  for (let n = 1; n < previous.length; n++)
    row.push(Math.min(...row.map((cost, b) => 2*cost + previous[n-b])));
  return row;
}
const four = frameRow(three), five = frameRow(four);
let checked = 0;
for (let n = 0; n <= maxDisks; n++) {
  for (let r = 0; r <= n; r++) {
    const expected = Math.min(...five.slice(0,r+1).map((cost,b) =>
      cost + (four[n-b+1]-1)/2));
    assert.equal(restrictedDistance(n,r), expected);
    checked++;
  }
}
console.log("Restricted distances verified on the legal graph:", checked);
