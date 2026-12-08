// node verify22.cjs base OUTPUT.bin BASE_DISKS BASE_BUDGET
// node verify22.cjs check PARENT.bin
// node verify22.cjs check-24 PARENT80-22.bin[.gz]
// node verify22.cjs check-25 PARENT88-23.bin[.gz]
// node verify22.cjs check-26 PAIR96-24.bin[.gz]
// node verify22.cjs check-base BASE.bin 10|12|13 EXPECTED_BUDGET
"use strict";
const fs = require("node:fs");
const {computeTube} = require("./verify21.cjs");

const [mode, output, disks, budget] = process.argv.slice(2);
if (mode === "check-base") {
  const assert = require("node:assert/strict");
  const {board, separateLifts} = require("./verify21-separate.cjs");
  const n = Number(disks), b = Number(budget);
  assert.ok([10,12,13].includes(n) && Number.isInteger(b) && b >= 0 && b <= 100);
  const data = fs.readFileSync(output);
  assert.equal(data.toString("ascii", 0, 4), "H5G1");
  assert.equal(data.readUInt32LE(4), n);
  assert.equal(data.readUInt32LE(8), b);
  const count = data.readUInt32LE(12);
  assert.equal(data.length, 16 + 8 * count);
  const independent = separateLifts(n, null, b);
  assert.equal(independent.size, count);
  const graph = board(n);
  for (let i = 0; i < count; ++i) {
    const id = Number(data.readBigUInt64LE(16 + 8*i));
    assert.ok(independent.delete(graph.encode(graph.decode(id))));
  }
  assert.equal(independent.size, 0);
  console.log(`checked every base state: n=${n}, budget=${b}, count=${count}`);
  process.exit(0);
}
if (["check", "check-24", "check-25", "check-26"].includes(mode)) {
  const assert = require("node:assert/strict");
  const {board, separateLifts} = require("./verify21-separate.cjs");
  const input = fs.readFileSync(output);
  const data = input[0] === 0x1f && input[1] === 0x8b
    ? require("node:zlib").gunzipSync(input) : input;
  assert.equal(data.toString("ascii", 0, 4), "H5G1");
  const [n, budget, parentBudget] = {
    "check": [20, 70, 66], "check-24": [22, 86, 80], "check-25": [23, 94, 88],
    "check-26": [24, 102, 96],
  }[mode];
  assert.equal(data.readUInt32LE(4), n);
  assert.ok(data.readUInt32LE(8) >= parentBudget);
  const count = data.readUInt32LE(12);
  assert.equal(data.length, 16 + 8 * count);
  const graph = board(n);
  const parent = new Set();
  for (let i = 0; i < count; ++i) {
    let word = data.readBigUInt64LE(16 + 8 * i);
    if (n<24) {
      assert.ok(word<=BigInt(Number.MAX_SAFE_INTEGER));
      parent.add(graph.encode(graph.decode(Number(word))));
    } else {
      const masks=[0,0,0,0,0];
      for (let disk=0;disk<n;disk++) {
        masks[Number(word%5n)] |= 1<<disk;
        word/=5n;
      }
      assert.equal(word,0n);
      parent.add(graph.encode(masks));
    }
  }
  assert.equal(parent.size, count);
  const result = separateLifts(n+1, parent, budget);
  assert.equal(result.size, 0, `found a path of at most ${budget} moves`);
  console.log(`parent states=${count}; unrestricted ${n+1}-disk corridor at budget ${budget}: ${result.size}`);
  if (mode !== "check") {
    // Each positive control has a standard witness with a smaller disk
    // that moves at least eight times and can be deleted.
    const positive = separateLifts(n+1, parent, budget+1);
    assert.ok(positive.size > 0, "the upper-bound witness should survive this parent");
    console.log(`same parent at budget ${budget+1}: ${positive.size} states in the union of lifts`);
  }
  process.exit(0);
}
const n = Number(disks), b = Number(budget);
if (mode !== "base" || !output || ![10, 12, 13].includes(n) || !Number.isInteger(b) || b < 0 || b > 100) {
  throw new Error("usage: node verify22.cjs base OUTPUT.bin 10|12|13 BASE_BUDGET, or check PARENT.bin");
}
const states = computeTube(n, b, null);
const payload = Buffer.alloc(8 * states.size);
let offset = 0;
for (const state of states) {
  payload.writeBigUInt64LE(BigInt(state), offset);
  offset += 8;
}
const header = Buffer.alloc(16);
header.write("H5G1");
header.writeUInt32LE(n, 4);
header.writeUInt32LE(b, 8);
header.writeUInt32LE(states.size, 12);
fs.writeFileSync(output, Buffer.concat([header, payload]), {flag: "wx"});
