'use strict';

// Keep only occupancy of the omitted peg. Off-peg moves may always
// happen, even when the true board would forbid them. Charge a switch
// to a different outside disk one move even if their pegs coincide.
const assert = require('node:assert/strict');

function checkPaths(diskCount, cap) {
  const disks = Array.from({ length: diskCount }, (_, i) => i);
  const all = (1 << diskCount) - 1;
  const seen = new Set();
  let maximum = 0;
  let witness = [];
  const history = [];

  function visit(mask, counts, costs, minOutside) {
    const key = [mask, counts.join(','), costs.join(','), minOutside].join('/');
    if (seen.has(key)) return;
    seen.add(key);
    const best = Math.min(...costs);
    const excess = counts.reduce((sum, k) => sum + Math.max(0, k - 2), 0);
    assert.ok(best <= 3 + Math.floor(excess / minOutside), history.join(' '));
    if (Math.max(...counts) <= 3) assert.ok(best <= 5, history.join(' '));
    if (best > maximum) {
      maximum = best;
      witness = [...history];
    }

    for (const i of disks) {
      if (counts[i] === cap) continue;
      const bit = 1 << i;
      const inside = (mask & bit) !== 0;
      const blocked = (mask & (bit - 1)) !== 0;
      const events = [];
      if (!inside) events.push('across');
      if (!blocked) events.push(inside ? 'leave' : 'enter');
      for (const event of events) {
        const nextMask = event === 'across' ? mask : mask ^ bit;
        if (nextMask === all) continue;
        const nextCosts = disks.map(j => {
          if (nextMask & (1 << j)) return Infinity;
          // A small-disk step permits a jump straight to j's new
          // peg, including a step at which j leaves the omitted peg.
          const follow = costs[j] + Number(j === i && event === 'across');
          return Math.min(follow, best + 1);
        });
        const outside = nextCosts.filter(Number.isFinite).length;
        counts[i]++;
        history.push(i + ':' + event);
        visit(nextMask, counts, nextCosts, Math.min(minOutside, outside));
        history.pop();
        counts[i]--;
      }
    }
  }

  visit(0, disks.map(() => 0), disks.map(() => 1), diskCount);
  return { diskCount, cap, states: seen.size, maximum, witness: witness.join(' ') };
}

for (const [diskCount, cap] of [[2, 3], [3, 3], [4, 3], [3, 5]]) {
  const result = checkPaths(diskCount, cap);
  if (diskCount === 2 && cap === 3) assert.equal(result.maximum, 5);
  console.log(result);
}
