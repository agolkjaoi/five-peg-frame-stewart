"""Finite tests for docs/en/general-peg-replay.md. Run with Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Please run without -O")


def T(p, level):
    return comb(level+p-3, p-2)


@lru_cache(None)
def cell_cost(p, level):
    return sum((T(p, i+1)-T(p, i)) << i for i in range(level))


def K(p, level):
    if p == 1:
        return 0
    c = 1 << (level-2)
    if p == 2:
        return c-1
    n = T(p, level)
    cost = cell_cost(p, level)
    return c*n - (cost + 2*p - 1)//4


def arithmetic():
    for p in range(3, 41):
        assert T(p, 4) == comb(p+1, 3)
        assert K(p, 2) == 0 and K(p, 3) == comb(p, 2)
        for l in range(4, 81):
            lam, mu = 1 << (l-2), 1 << (l-3)
            assert K(p, l) == K(p, l-1) + mu*T(p, l)
            assert K(p, l) == 2*K(p, l-1) + K(p-1, l) + p-1
            assert K(p, l-1) == 2*K(p, l-2) + K(p-1, l-1) + p-1
            assert K(p, l-1) + p-1 >= mu
            gain = lam*T(p, l-1) - (cell_cost(p, l-1)+1)//2
            assert gain == K(p, l)-K(p-1, l)
            assert K(4, l) == lam*(comb(l, 2)+1)-2
            assert K(5, l) == lam*(comb(l+1, 3)+l-1)-2
            assert (K(3, l)-1)//lam == l-2
            assert (K(4, l)-1)//lam == comb(l, 2)
    print("Scalar identities passed for 3..40 pegs, levels 4..80.")


@lru_cache(None)
def moves(board, p):
    top = [len(board)]*p
    for i, x in enumerate(board):
        top[x] = min(i, top[x])
    return [(i, x, y) for x, i in enumerate(top) for y in range(p) if i < top[y]]


def step(board, move):
    i, x, y = move
    assert board[i] == x and x != y and all(z not in (x, y) for z in board[:i])
    return board[:i]+(y,)+board[i+1:]


def active(path):
    return {i for i, _, _ in path}


def pegs(path):
    return {z for _, x, y in path for z in (x, y)}


def cut(path, n, boundary, p):
    first = [next(t for t, m in enumerate(path) if m[0] == i) for i in range(n)]
    last = [max(t for t, m in enumerate(path) if m[0] == i) for i in range(n)]
    r, a, b = 0, boundary, len(path)
    while r < n and max(a, first[r]+1) <= min(b, last[r]):
        a, b = max(a, first[r]+1), min(b, last[r])
        r += 1
    if r == n:
        return "double"
    if last[r] < a:
        t, eps, kind = a, 0, "boundary" if a == boundary else "first"
    elif first[r] > b:
        t, eps, kind = b, 0, "last"
    else:
        assert first[r] == last[r]
        t, eps, kind = first[r], 1, "central"
    assert t >= boundary
    arms = (path[:t], path[t+eps:])
    R = r+eps
    assert all(set(range(r)) <= active(side) for side in arms)
    blocked = [set(range(p))-pegs([m for m in side if m[0] >= R]) for side in arms]
    assert any(x != y for x in blocked[0] for y in blocked[1])
    assert R+len({i for i in active(arms[1]) if i >= R}) <= len(active(path[boundary:]))
    return kind


@lru_cache(None)
def suffix_gain(edges, cap):
    # Lower bound for J with mu=2 by dynamic programming over legal replays.
    best = 0
    for j in range(1, min(cap, 3)+1):
        # On 3 pegs, for j>=4 the gain is at most 3 and for j=4
        # it is 3. We only claim a lower bound using j<=3.
        states = {(board, 0): 0 for board in product(range(3), repeat=j)}
        for edge in edges:
            new = states.copy()
            for (board, bits), cost in states.items():
                for m in moves(board, 3):
                    if tuple(sorted(m[1:])) == edge:
                        key = (step(board, m), bits | (1 << m[0]))
                        new[key] = min(new.get(key, cost+1), cost+1)
            states = new
            best = max(best, max((2*j-c for (_, mask), c in states.items()
                                  if mask == (1 << j)-1), default=0))
            if best >= 3:
                return best
    return best


def paths():
    stats = Counter()
    rng = Random(37007)

    def check(path, p, n):
        for b in range(len(path)+1):
            if len(pegs(path[:b])) == p:
                break
            stats[cut(path, n, b, p)] += 1
            if p == 3 and len(path) < 4*n-8:
                suffix = path[b:]
                word = tuple(tuple(sorted(m[1:])) for m in suffix)
                assert len(path)+suffix_gain(word, len(active(suffix))) >= 4*n-8
                stats["score"] += 1

    # All essential paths up to ten moves on 5 disks with peg symmetry
    # fixed at disk 0, discarding immediate backtracking by the same disk.
    def visit(board, path, mask):
        if mask == 31:
            check(path, 3, 5)
        if len(path) == 10 or (31 ^ mask).bit_count() > 10-len(path):
            return
        for m in moves(board, 3):
            if path and m[0] == path[-1][0] and m[2] == path[-1][1]:
                continue
            visit(step(board, m), path+[m], mask | (1 << m[0]))

    for tail in product(range(3), repeat=4):
        visit((0,)+tail, [], 0)
    assert stats["score"] > 0
    print("Three-peg suffix score tests at level 4:", stats["score"])
    for p in range(4, 9):
        for _ in range(1300):
            board = tuple(rng.randrange(p) for _ in range(rng.randint(2, 10)))
            path = []
            for _ in range(rng.randint(1, 35)):
                options = moves(board, p)
                count = max(x[0] for x in options)
                if rng.randrange(3) == 0:
                    options = [x for x in options if x[0] == count]
                m = rng.choice(options)
                board = step(board, m)
                path.append(m)
            ids = {k: i for i, k in enumerate(sorted(active(path)))}
            check([(ids[i], x, y) for i, x, y in path], p, len(ids))
    for kind in ("boundary", "first", "central", "last", "double"):
        assert stats[kind] > 0
    del stats["score"]
    print("Cut tests at all eligible prefix boundaries:", dict(stats))


def tower_cuts():
    """Test the bookkeeping in §5 on actual legal paths, with P=0, I=1."""
    rng = Random(48168)
    totals = Counter()

    def inspect(board, path, s, shared, pegs_available):
        assert active(path) == set(range(len(board)))
        assert all(x == 0 for x in board[:s])
        D = pegs_available - {0, 1}
        assert all(board[i] in D for i in shared)
        assert 1 not in pegs([m for m in path if m[0] >= s])
        first = [next(t for t, m in enumerate(path) if m[0] == i) for i in range(s)]
        b = max([0]+[i+1 for i, t in enumerate(first)
                     if set(range(i+1)) <= active(path[t:])])
        start = first[b-1] if b else 0
        stop = first[b] if b < s else start
        assert start <= stop
        U = [m for m in path[:stop] if m[0] >= b]
        assert pegs(U) <= D
        assert all(i >= s for i in active(U))
        suffix = [m for m in path[stop:] if m[0] >= b]
        if b == s:
            totals["A (all low)"] += 1
            return
        pos = board
        for move in path[:stop]:
            pos = step(pos, move)
        stationary = set(range(b))-active(path[stop:])
        assert stationary
        L = pos[min(stationary)]
        assert L != 0 and L not in pegs(suffix)
        if L == 1:
            totals["A (fixed I)"] += 1
            return
        totals["B"] += 1
        # Reverse the high prefix alone and verify its starting board.
        back = pos
        for i, x, y in reversed(U):
            # The low disks are projected away for this replay.
            assert back[i] == y and not set(back[s:i]) & {x, y}
            back = back[:i]+(x,)+back[i+1:]
        assert back[s:] == board[s:]
        c = len(active(U)-shared)
        new_shared = (shared | active(U)) & active(suffix)
        assert len(active(suffix)-new_shared) == len(board)-len(shared)-b-c
        assert all(pos[i] in D-{L} for i in new_shared)
        if new_shared-shared:
            totals["B creating overlap"] += 1
        ids = {k: i for i, k in enumerate(sorted(active(suffix)))}
        inspect(tuple(pos[i] for i in ids),
                [(ids[i], x, y) for i, x, y in suffix], s-b,
                {ids[i] for i in new_shared}, pegs_available-{L})

    for q in range(4, 8):
        for _ in range(2500):
            s, h = rng.randint(1, 4), rng.randint(1, 4)
            initial = (0,)*s + tuple(rng.randrange(2, q) for _ in range(h))
            board = initial
            path = []
            for _ in range(rng.randint(5, 22)):
                options = [m for m in moves(board, q) if m[0] < s or 1 not in m[1:]]
                if not options:
                    break
                m = rng.choice(options)
                path.append(m)
                board = step(board, m)
            if not set(range(s)) <= active(path):
                continue
            ids = {k: i for i, k in enumerate(sorted(active(path)))}
            inspect(tuple(initial[i] for i in ids),
                    [(ids[i], x, y) for i, x, y in path], s,
                    {j for j in range(s, len(ids)) if rng.randrange(5) == 0},
                    set(range(q)))
    assert all(totals[k] for k in ("A (all low)", "A (fixed I)", "B", "B creating overlap"))
    print("Tower cuts, including recursive calls:", dict(totals))


if __name__ == "__main__":
    arithmetic()
    paths()
    tower_cuts()
