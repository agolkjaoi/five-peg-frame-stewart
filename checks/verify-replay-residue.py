"""Optimize the erasures of HanoiReplayResidue.Obstructed for a fixed pair.
Requires Python 3.10+. No packages. This tests a sufficient condition only.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O.")

layers = run_path(str(Path(__file__).with_name("verify-replay-layers.py")))
api, height, transfer = (layers[key] for key in ("base", "T", "transfer"))
K, moves, step = (api[name] for name in ("K", "moves", "step"))


def augmented(path, backward):
    return [(j, y, x) for j, x, y in reversed(backward)] + list(path)


def record(board, arms, d, park=((), ())):
    """Common pegs 1..d, left private peg 0, right private peg d+1."""
    assert len(park) == len(arms) == 2 and d >= 3 and all(0 <= p <= d+1 for p in board)
    sides = []
    for side, path in enumerate(arms):
        touched, freq = {}, Counter()
        state = board
        for j, x, y in park[side]:
            assert 0 <= j < len(board) and 1 <= x <= d and 1 <= y <= d
            state = step(state, (j, x, y))
        initial = state
        for j, x, y in augmented(path, park[side]):
            assert 0 <= j < len(board) and 0 <= y <= d+1
            assert (d+1 if side == 0 else 0) not in (x, y)
            state = step(state, (j, x, y))
            touched.setdefault(j, set()).update((x, y))
            freq[j] += 1
        sides.append([(j, initial[j], freq[j], touched[j]) for j in sorted(freq)])
    assert {row[0] for side in sides for row in side} == set(range(len(board)))
    return sides


def best_arm(rows, common, order, sides, side, lam):
    """Maximum sum of lambda - frequency over a feasible retained set."""
    k = len(order)
    removed = dict(zip(order, range(1, k+1)))
    limits = {p: i for p, i in removed.items() if sides[i-1] == side}
    # Index = latest release of disks kept so far. Track a witness bit mask.
    dp = [None]*(k+1)
    dp[0] = (0, 0)
    for disk, start, freq, touch in rows:
        release = removed.get(start, k if start in common else 0)
        stop = min((limits[p] for p in touch if p in limits), default=k+1)
        nxt = dp.copy()
        for state, val in enumerate(dp):
            if val is None:
                continue
            dest = max(state, release)
            if dest < stop:
                cand = val[0]+lam-freq, val[1] | (1 << disk)
                if nxt[dest] is None or nxt[dest] < cand:
                    nxt[dest] = cand
        dp = nxt
    return max(v for v in dp if v is not None)


def verify_witness(rows, common, lam, level, n, result, arms, park):
    margin, order, sides, masks = result
    current = set(common)
    kept = [[r for r in arm if (masks[s] >> r[0]) & 1] for s, arm in enumerate(rows)]
    for peg, side in zip(order, sides):
        assert peg in current
        low = min((j for j, start, *_ in kept[side] if start in current), default=n)
        assert all(peg not in touch or j < low for j, _, _, touch in kept[side])
        current.remove(peg)
    total = sum(map(len, arms))
    credit = total - lam*n + sum(lam-r[2] for arm in kept for r in arm)
    assert margin == credit-K(len(current), level)
    # Construct the full prepared paths and check every actual move. The
    # virtual towers are processed backwards in reverse order of insertion.
    full = tuple(order) + tuple(sorted(current))
    earned = credit
    for s, retained in enumerate(kept):
        pieces = [(j, None, start, 1) for j, start, _, _ in retained]
        for i, (peg, side) in enumerate(zip(order, sides)):
            if side != s:
                continue
            bound = min((j for j, start, *_ in retained if start in full[i:]), default=n)
            pieces.append((bound, i, peg, height(len(full)-i, level-1)))
        pieces.sort(key=lambda x: (x[0], n+len(full) if x[1] is None else x[1]))
        loc, real, towers = [], {}, {}
        for j, i, peg, count in pieces:
            if i is None:
                real[j] = len(loc)
            else:
                towers[i] = (len(loc), count)
            loc.extend([peg]*count)
        initial = state = tuple(loc)
        prefix = []
        for i in sorted(towers, reverse=True):
            offset, size = towers[i]
            earned += lam*size
            for move in transfer(size, list(full[i:]), full[i], full[i+1], offset):
                state = step(state, move)
                prefix.append(move)
                earned -= 1
                if move[0] == offset+size-1:
                    break
        for j, x, y in reversed(prefix):
            state = step(state, (j, y, x))
        assert state == initial
        path = [(real[j], x, y) for j, x, y in augmented(arms[s], park[s]) if j in real]
        for move in path:
            state = step(state, move)
        assert {j for j, _, _ in prefix+path} == set(range(len(loc)))
    assert earned == margin+K(len(full), level)


def optimize(board, arms, d, level, park=((), ())):
    """Return (margin, peg order, sides, retained masks). Nonnegative suffices."""
    assert level >= 4
    rows = record(board, arms, d, park)
    lam = 1 << (level-2)
    n = len(board)
    common = tuple(range(1, d+1))
    fixed = sum(map(len, arms))-lam*n
    best = None
    for k in range(d):
        for order in permutations(common, k):
            for sides in product((0, 1), repeat=k):
                val = [best_arm(rows[s], common, order, sides, s, lam) for s in range(2)]
                margin = fixed+val[0][0]+val[1][0]-K(d-k, level)
                if best is None or margin > best[0]:
                    best = margin, order, sides, (val[0][1], val[1][1])
    verify_witness(rows, common, lam, level, n, best, arms, park)
    return best


def powerset(seq):
    for k in range(len(seq)+1):
        yield from combinations(seq, k)


def exhaustive(board, arms, d, level):
    """Independent reference. Enumerate all retained subsets and all T."""
    rows = record(board, arms, d)
    common = tuple(range(1, d+1))
    sets = [T for T in powerset(common) if len(T) >= 2]
    lam = 1 << (level-2)
    def sweeps(arm, T):
        return all(any(start in T and j <= k and peg in touch
                       for j, start, _, _ in arm for k, _, _, touch in arm) for peg in T)

    tables = []
    for arm in rows:
        table = []
        for keep in powerset(arm):
            cost = sum(lam-r[2] for r in keep)
            table.append((cost, {T for T in sets if sweeps(keep, T)}))
        tables.append(table)
    best = None
    for (a, left), (b, right) in product(*tables):
        common_sets = left & right
        largest = max(map(len, common_sets), default=1)
        credit = sum(map(len, arms))-lam*len(board)+a+b
        margin = credit-K(largest, level)
        # Check the SharedFirst clause separately.
        for T in common_sets:
            j = next(j for j, start in enumerate(board) if start in T)
            assert all(any(r[0] == j for r in arm) for arm in rows)
        best = margin if best is None else max(margin, best)
    return best


def tests():
    rng = Random(65173)
    stats = Counter()
    for d, trials in ((3, 130), (4, 150), (5, 12)):
        for _ in range(trials):
            board = tuple(rng.randrange(d+2) for _ in range(rng.randrange(1, 9)))
            arms = []
            for forbidden in (d+1, 0):
                state = board
                path = []
                for _ in range(rng.randrange(1, 10)):
                    options = [m for m in moves(state, d+2) if forbidden not in m[1:]]
                    if not options:
                        break
                    m = rng.choice(options)
                    state = step(state, m)
                    path.append(m)
                arms.append(path)
            active = sorted({m[0] for path in arms for m in path})
            board = tuple(board[j] for j in active)
            arms = [[(active.index(j), x, y) for j, x, y in path] for path in arms]
            level = rng.choice((4, 5, 6))
            value, order, _, _ = optimize(board, arms, d, level)
            assert value == exhaustive(board, arms, d, level)
            stats["checked"] += 1
            stats["passed"] += int(value >= 0)
            stats["partial stop"] += int(0 < len(order) < d-1)
    print(dict(stats))
    # The smallest disk is the only shared disk. Moving it from peg 1
    # to peg 2 backwards on the right costs the erased left letter.
    board = (1, 2, 1)
    paths = ([(0, 1, 2), (2, 1, 3)], [(0, 1, 3), (1, 2, 1)])
    before = optimize(board, paths, 3, 6)
    after = optimize(board, paths, 3, 6, park=((), ((0, 1, 2),)))
    assert before[0] == exhaustive(board, paths, 3, 6) == -14
    assert after[0] >= 0
    print("One shared disk, credit minus residual requirement:", before[0], "->", after[0])


if __name__ == "__main__":
    tests()
