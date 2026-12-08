// node verify-occupied-pegs.cjs
// The three exact restricted rows use complete towers through 14 disks.
// The last check for the 24-disk problem uses towers through 19 disks.
"use strict";
const assert = require("node:assert/strict");

function frameRow(previous) {
  const row = [0];
  for (let n = 1; n < previous.length; n++) {
    row.push(Math.min(...row.map((cost, r) => 2 * cost + previous[n - r])));
  }
  return row;
}
const four = frameRow(Array.from({length: 25}, (_, n) => 2 ** n - 1));
const five = frameRow(four);
const evacuate = five.slice(1).map(cost => (cost - 1) / 2);

// Each checkpoint is a time at which the virtual tower chooses a peg.
// At a checkpoint at most two pegs outside P contain small disks.
function checkpoints(r, budget) {
  const states = [];
  for (let a = 0; a <= r; a++) {
    for (let b = Math.max(a, 1); a + b <= r; b++) {
      const z = a + b, p = r - z;
      for (const inside of [false, true]) {
        if (inside && p === 0) continue;
        const prefix = Math.max(evacuate[r], five[p] + five[a] + five[b]);
        const suffix = inside ? 0 : evacuate[p] + 1;
        if (prefix + suffix <= budget) states.push({a, b, z, p, inside, prefix, suffix});
      }
    }
  }
  return states;
}

// Lower bound on the number of small moves between choices. Every disk
// on either of the former outside piles must have moved by the next choice.
function between(u, v) {
  const sources = u.a > 0 ? 2 : 1;
  const ontoP = Math.max(0, u.z - v.z);
  let cost = Math.max(evacuate[u.a] + evacuate[u.b], u.z + Math.max(0, ontoP - sources));
  if (!u.inside && v.inside) {
    cost = Math.max(cost, evacuate[u.p] + 1 + evacuate[v.p - 1]);
  }
  return cost;
}

// g counts choices before the largest small disk reaches P. After it
// reaches P, some moves of the disks outside P add to the two evacuations.
function prefixAt(r, v, q, g) {
  if (!v.inside) return v.prefix;
  const afterArrival = Math.min(q - g - 1, 2) * v.z;
  return Math.max(v.prefix, evacuate[r - 1] + g + 1 + evacuate[v.p - 1] + afterArrival);
}

function switchBound(r, budget) {
  const states = checkpoints(r, budget);
  // times[i] maps g to the smallest lower bound among histories ending at i.
  let times = states.map(v => {
    const g = Number(!v.inside), time = prefixAt(r, v, 1, g);
    return new Map(time + v.suffix <= budget ? [[g, time]] : []);
  });
  let q = 0;
  while (times.some(m => m.size > 0)) {
    q++;
    const next = states.map(() => new Map());
    for (const [i, history] of times.entries()) {
      const u = states[i];
      for (const [j, v] of states.entries()) {
        if (u.inside && !v.inside) continue;
        const gap = between(u, v);
        for (const [g, time] of history) {
          const newG = g + Number(!v.inside);
          const lower = Math.max(time + gap, prefixAt(r, v, q + 1, newG));
          if (lower + v.suffix <= budget && lower < (next[j].get(newG) ?? Infinity)) {
            next[j].set(newG, lower);
          }
        }
      }
    }
    times = next;
  }
  return q;
}

for (const r of [11, 12, 13]) {
  const largestDeficit = new Map();
  let minSlack = Infinity;
  for (let budget = evacuate[r]; budget < five[r]; budget++) {
    const m = switchBound(r, budget), deficit = five[r] - budget;
    if (m === 0) continue;
    largestDeficit.set(m, Math.max(largestDeficit.get(m) ?? 0, deficit));
    // Each j supplies a valid witness. Restricting this maximum to j <= 14
    // only weakens the certificate, and keeps the arithmetic explicit.
    const gain = Math.max(...four.slice(0, 15).map((cost, j) => 8 * j - m * cost));
    minSlack = Math.min(minSlack, gain - deficit);
  }
  assert.ok(minSlack >= 0);
  console.log({r, largestDeficit: Object.fromEntries(largestDeficit), minSlack});
}

const switchesAt78 = switchBound(18, 78);
assert.ok(switchesAt78 <= 3);
console.log({r: 18, lowMoves: 78, switchesAt78});

// Bound the integral of 1 / (e4(floor(z/2)) + e4(ceil(z/2))) on a
// grid of width 1/8. Upper bounds are rounded up in units of 10^-8.
const h4 = [0];
for (let level = 0; h4.length <= 211; level++) {
  for (let copy = 0; copy <= level; copy++) h4.push(h4.at(-1) + 2 ** level);
}
const e4 = n => (h4[n + 1] - 1) / 2;
const scale = 100000000, integral = new Int32Array(420 * 8 + 1);
integral[420 * 8] = 500; // (1 + 1/20) * 2^-18 < 0.000005.
for (let i = 420 * 8 - 1; i >= 0; i--) {
  const z = 1 + Math.floor(i / 8);
  const cost = e4(Math.floor(z / 2)) + e4(Math.ceil(z / 2));
  const denom = 8 * cost;
  integral[i] = integral[i + 1] + Math.floor((scale + denom - 1) / denom);
}
let margin = Infinity;
for (let i = 0; i < 132 * 8; i++) {
  const best = Math.max(...h4.slice(0, 67).map((cost, j) =>
    4 * j * scale - cost * integral[i] - (i + 1) * scale / 8));
  margin = Math.min(margin, best);
}
assert.ok(margin > scale / 2);
console.log({normalizedMargin: margin / scale});

// In bottom-size.md each regular interval moves every outside disk.
// Use Grosu's exact four-peg essential distance to cover 41 <= z < 400.
const essentialScale = 1n << 120n;
const tailLevel = 80;
const tailStart = tailLevel * (tailLevel + 1) / 2;
const fourExact = [0n];
for (let level = 0; fourExact.length <= tailStart; level++) {
  for (let copy = 0; copy <= level; copy++) {
    fourExact.push(fourExact.at(-1) + (1n << BigInt(level)));
  }
}
const roundUp = (x, y) => (x + y - 1n) / y;
const tails = [];
tails[tailStart] = roundUp(8n * BigInt(tailLevel + 1) * essentialScale,
  BigInt(tailLevel - 1) * (1n << BigInt(tailLevel)));
for (let y = tailStart - 1; y >= 3; y--) {
  const essentialDistance = (fourExact[y] + 7n) / 4n;
  tails[y] = tails[y + 1] + roundUp(essentialScale, essentialDistance);
}
let weakest = null;
for (let z = 41; z < 400; z++) {
  let best = null;
  for (let j = z + 1; j <= 2 * z; j++) {
    const slack = BigInt(j - z) * essentialScale - fourExact[j] * tails[2 * z - 3];
    if (best === null || slack > best) best = slack;
  }
  assert.ok(4n * best > essentialScale);
  if (weakest === null || best < weakest) weakest = best;
}
console.log({bottomSizeRange: [41, 399],
  minimumSlackThousandths: Number(weakest * 1000n / essentialScale)});

// Compute the convolution in five-peg-relative-error.md directly over all
// splits, then check the shifted identity without merging the two slope lists.
for (const extra of [0, 1, 8, 81, 801]) {
  const limit = 1400, model = [0n], convolution = [];
  for (let level = 0; model.length <= limit + 1; level++) {
    const count = (level + 1) * (level + 2) / 2 + extra;
    for (let i = 0; i < count; i++) model.push(model.at(-1) + (1n << BigInt(level)));
  }
  for (let n = 0; n <= limit; n++) {
    let least = model[n];
    for (let high = 1; high <= n; high++) {
      const cost = model[n - high] + (fourExact[high + 1] - 1n) / 2n;
      if (cost < least) least = cost;
    }
    convolution.push(least);
    if (n >= extra) {
      assert.equal(model[n + 1] - 1n, BigInt(extra) + 2n * convolution[n - extra]);
    } else {
      assert.equal(model[n + 1] - 1n, BigInt(n));
    }
  }
  console.log({extraCopiesPerLevel: extra, convolutionVerifiedThrough: limit});
}
