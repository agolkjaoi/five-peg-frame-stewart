// node verify-outer-disks.cjs
"use strict";
const assert = require("node:assert/strict");
const {graph} = require("./verify-five-repeated.cjs");

// Compare restricted legal moves directly with the distance identity.
function checkRestrictedGraphs(maxDisks, rounds) {
  const unrestricted = [];
  let checks = 0;
  for (let n = 0; n <= maxDisks; n++) {
    const full = graph(n);
    const costs = [new Int32Array(full.count)];
    let stationary = false;
    for (let m = 1; m <= rounds * 2 ** (maxDisks - n); m++) {
      const previous = costs[m - 1];
      const next = stationary ? previous : full.oneMoreStage(previous);
      stationary ||= next.every((v, key) => v === previous[key]);
      costs.push(next);
    }
    unrestricted.push(costs);
    for (let h = 1; h <= n; h++) {
      const restricted = graph(n, h);
      let distance = new Int32Array(restricted.count);
      for (let m = 1; m <= rounds; m++) {
        distance = restricted.oneMoreStage(distance);
        // The high ternary digits are zero: these h disks start on peg 0.
        const lower = unrestricted[n - h][m * 2 ** h];
        for (let key = 0; key < lower.length; key++) {
          assert.equal(distance[key], m * (2 ** h - 1) + lower[key]);
          checks++;
        }
      }
    }
  }
  return checks;
}

// Check the endpoint-preserving form against all labeled boundary pairs.
function checkEndpoints() {
  let checked = 0;
  for (let n = 1; n <= 4; n++) {
    for (let h = 1; h <= n; h++) {
      const small = graph(n-h), restricted = graph(n,h), scale = 2 ** h;
      for (let end = 0; end < small.count; end++) {
        // Below, also assert that each measured distance is below the penalty.
        let d = new Int32Array(small.count).fill(1000);
        let r = new Int32Array(restricted.count).fill(1000);
        d[end] = r[end] = 0;
        for (let m = 1; m <= 2; m++) {
          for (let j = 0; j < scale; j++) d = small.oneMoreStage(d);
          r = restricted.oneMoreStage(r);
          for (let start = 0; start < small.count; start++) {
            assert.ok(r[start] < 1000);
            assert.equal(r[start], m*(scale-1) + d[start]);
            checked++;
          }
        }
      }
    }
  }
  return checked;
}

// The 18-disk table below uses the established small-size results cited
// in psi-five-repeated.md. No distance for a 23-disk tower is an input.
const tower = [[], [], [], [0], [0], [0]];
for (let n = 1; n <= 22; n++) tower[3].push(2 ** n - 1);
for (const p of [4, 5]) {
  for (let n = 1; n <= 22; n++) {
    tower[p][n] = Math.min(...Array.from({length: n}, (_, a) =>
      2 * tower[p][a] + tower[p - 1][n - a]));
  }
}
function repeated(n, rounds) {
  assert.ok(n >= 0 && n <= 18);
  let best = Infinity;
  for (let a = 0; a <= n; a++) {
    for (let b = 0; b <= n - a; b++) {
      best = Math.min(best, tower[5][a] + tower[4][b] + rounds * tower[3][n-a-b]);
    }
  }
  return best;
}

function firstFixedPegBound(j) {
  const small = 18, rounds = 8, remaining = rounds - j;
  let minimum = Infinity;
  for (let x = 0; x <= small; x++) {
    for (let y = 0; x + y <= small; y++) {
      const b = small - x - y;
      const prefix = Math.max(repeated(small, Math.max(1, 2*j)),
        tower[5][b] + Math.max(tower[5][x] + tower[5][y], repeated(x+y, 2*j)));
      const direct = Math.max(prefix, repeated(small, 2*j) + x+y);
      const detour = prefix + 1;
      const suffix = repeated(x, remaining-1) + repeated(y, remaining);
      minimum = Math.min(minimum, 7 + (j+1) + Math.min(direct, detour) + suffix);
    }
  }
  return minimum;
}

console.log("Restricted graph equality checks:", checkRestrictedGraphs(7, 4));
console.log("Prescribed endpoint checks:", checkEndpoints());
const bounds = Array.from({length: 8}, (_, j) => firstFixedPegBound(j));
const noVisit = 7 + 8 + repeated(18, 16);
assert.deepEqual(bounds, [69, 74, 79, 81, 83, 84, 84, 80]);
assert.equal(noVisit, 79);
assert.equal(tower[5][12] + tower[4][6] + tower[3][4], 79);
console.log("First fixed peg after j=0..7 checkpoints:", bounds.join(", "));
console.log("No fixed peg before the eighth checkpoint:", noVisit);

// In each of the two stages the outer pile may have a different membership.
function twoTargetLower(n) {
  if (n > 19) return 72 + 4 * (n - 19);
  return Math.min(...tower[5].slice(0, n+1).map((cost, i) => cost + tower[4][n-i]));
}
function evacuation(n) {
  assert.ok(n <= 21);
  return (tower[5][n+1] - 1) / 2;
}
const survivors = [];
for (let a = 0; a <= 21; a++) {
  for (let b = 0; b <= 21; b++) {
    for (let z = Math.max(0, a+b-21); z <= Math.min(a,b); z++) {
      const prefix = Math.max(71, tower[5][a] + twoTargetLower(21-a));
      const suffix = Math.max(evacuation(a), evacuation(b),
        tower[5][z] + twoTargetLower(a-z) + twoTargetLower(b-z));
      const finalPile = 2 * Math.max(evacuation(b), tower[5][z] + twoTargetLower(b-z));
      const total = Math.max(prefix + suffix, twoTargetLower(21-b) + finalPile);
      if (total < 78) survivors.push([a,b,z,total]);
    }
  }
}
assert.equal(survivors.length, 10);
assert.equal(Math.min(...survivors.map(row => row[3])), 76);
console.log("21-disk two-stage allocations below 78 (first, last, common, lower bound):");
console.log(survivors.map(row => row.join(",")).join(" | "));
