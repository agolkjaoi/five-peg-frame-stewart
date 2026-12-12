// Decide whether a bounded-move essential path can pass through a board
// supported on two pegs. Disk words run from smallest to largest.
'use strict';

function canActivate(pegs, budgets, targetPegs, pegCount) {
  const n = pegs.length;
  const bottom = [-1, -1];
  let board = 0;
  let budget = 0;
  for (let d = 0; d < n; d++) {
    bottom[pegs[d]] = d;
    board += pegs[d] * 4 ** d;
    budget += budgets[d] * 4 ** d;
  }
  const targets = targetPegs.map(p => bottom[p]).filter(d => d >= 0);
  if (!targets.length) return true;
  const factor = 4 ** n;
  const seen = new Set();

  function visit(state, remaining) {
    const pending = targets.filter(d => ((remaining >>> (2*d)) & 3) === budgets[d]);
    if (!pending.length) return true;
    const key = state * factor + remaining;
    if (seen.has(key)) return false;
    seen.add(key);
    const largest = Math.max(...pending);
    const top = Array(pegCount).fill(n);
    for (let d = largest; d >= 0; d--) top[(state >>> (2*d)) & 3] = d;
    for (const d of pending) {
      if (!budgets[d]) return false;
      const fixed = new Set();
      for (let j = 0; j < d; j++) {
        if (((remaining >>> (2*j)) & 3) === 0) fixed.add((state >>> (2*j)) & 3);
      }
      if (fixed.has(pegs[d]) || fixed.size >= pegCount-1) return false;
    }
    for (let from = 0; from < pegCount; from++) {
      const d = top[from];
      if (d > largest || ((remaining >>> (2*d)) & 3) === 0) continue;
      const unit = 4 ** d;
      for (let to = 0; to < pegCount; to++) {
        if (top[to] > d && visit(state + unit*(to-from), remaining-unit)) return true;
      }
    }
    return false;
  }
  return visit(board, budget);
}

function digits(word, n, base) {
  const result = [];
  for (let i = 0; i < n; i++) {
    result.push(word % base);
    word = Math.floor(word/base);
  }
  return result;
}

// Enumerate the minimal resource vectors for moving one specified
// bottom. No larger disk needs to move before this first departure.
function firstDeparture(pegs, targetPeg, pegCount) {
  const bottom = pegs.lastIndexOf(targetPeg);
  if (bottom < 0) return [0];
  let initial = 0;
  let capacity = 0;
  for (let d = 0; d < bottom; d++) {
    initial += pegs[d] * 4**d;
    capacity += (pegs[d] === targetPeg ? 3 : 2) * 4**d;
  }
  const goal = [];
  const seen = new Set();
  const factor = 4**bottom;
  function below(a, b) {
    // In each two-bit field, a <= b iff its high bit is smaller or
    // both are equal and its low bit is no larger.
    const high = 0xaaaaaaaa;
    return !((a & ~b & high) || ((a & ~b & 0x55555555) & ~((a^b) >>> 1)));
  }
  function visit(state, used) {
    const key = state*factor + used;
    if (seen.has(key)) return;
    seen.add(key);
    const top = Array(pegCount).fill(bottom);
    let fixed = 0;
    let necessary = used;
    for (let d = bottom-1; d >= 0; d--) {
      const pos = (state >>> (2*d)) & 3;
      const paid = (used >>> (2*d)) & 3;
      const cap = (capacity >>> (2*d)) & 3;
      top[pos] = d;
      if (paid === cap) fixed |= 1 << pos;
      if (pos === targetPeg) {
        if (paid === cap) return;
        necessary += 4**d;
      }
    }
    if (fixed & (1 << targetPeg)) return;
    if (goal.some(v => below(v, necessary))) return;
    if (top[targetPeg] === bottom && top.some((disk, p) => p !== targetPeg && disk === bottom)) {
      for (let i = goal.length-1; i >= 0; i--) if (below(used, goal[i])) goal.splice(i, 1);
      goal.push(used);
      return;
    }
    for (let from = 0; from < pegCount; from++) {
      const d = top[from];
      if (d === bottom || ((capacity-used) >>> (2*d) & 3) === 0) continue;
      const unit = 4**d;
      for (let to = 0; to < pegCount; to++) {
        if (top[to] > d) visit(state+unit*(to-from), used+unit);
      }
    }
  }
  visit(initial, 0);
  return goal.map(v => v + 4**bottom);
}

function splitPossible(pegs, pegCount) {
  const first = pegs.lastIndexOf(0) < pegs.lastIndexOf(1) ? 0 : 1;
  for (const used of firstDeparture(pegs, first, pegCount)) {
    const available = pegs.map((_, d) => 3-((used >>> (2*d)) & 3));
    if (canActivate(pegs, available, [1-first], pegCount)) return true;
  }
  return false;
}

function extend(previous, n, separate, pegCount) {
  // Same direction needs no split. In opposite directions a disk on its
  // assigned side needs one, two, or three of the three available moves.
  const base = separate ? 6 : 2;
  const next = new Set();
  let candidates = 0;
  for (const prefix of previous) {
    for (let x = 0; x < base; x++) {
      const word = prefix*base + x;
      let place = base;
      let fits = true;
      for (let j = 1; j < n; j++, place *= base) {
        const deleted = Math.floor(word/(place*base))*place + (word%place);
        if (!previous.has(deleted)) { fits = false; break; }
      }
      if (!fits) continue;
      candidates++;
      const symbols = digits(word, n, base);
      const pegs = symbols.map(s => s%2);
      const left = symbols.map(s => !separate ? 3 : (s%2 ? 2-Math.floor(s/2) : 1+Math.floor(s/2)));
      if (!canActivate(pegs, left, separate ? [0] : [0, 1], pegCount)) continue;
      if (separate && !canActivate(pegs, left.map(c => 3-c), [1], pegCount)) continue;
      next.add(word);
    }
  }
  console.log(`length ${n}, candidates ${candidates}, feasible ${next.size}`);
  return next;
}

if (require.main === module) {
  if (process.argv[2] === 'cut') {
    const n = Number(process.argv[3] || 10);
    const begin = Number(process.argv[4] || 0), end = Number(process.argv[5] || 2**(n-1));
    let count = 0;
    for (let word = begin; word < end; word++) {
      const pegs = digits(word, n, 2);
      const ones = pegs.reduce((a,b) => a+b,0);
      if (Math.max(ones,n-ones)>6) continue;
      count++;
      if (canActivate(pegs, Array(n).fill(3), [0,1], 4) || splitPossible(pegs,4)) {
        console.log('Feasible', pegs.join('')); process.exit(1);
      }
    }
    console.log('Excluded',count,'cut boards from',begin,'to',end);
    process.exit(0);
  }
  const separate = process.argv[2] === 'split';
  const limit = Number(process.argv[3] || 10);
  let current = new Set([0]);
  for (let n = 1; n <= limit && current.size; n++) current = extend(current, n, separate, 4);
}
