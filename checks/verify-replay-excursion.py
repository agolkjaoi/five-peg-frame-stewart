"""Exhaust the three-share projections using the private peg in §6.

Only the small-disk projection and the pairs available to higher moves
are enumerated. Arbitrarily many high moves may use those pairs.
"""
from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('Run without -O')

local = run_path(str(Path(__file__).with_name('verify-replay-detour.py')))
moves, step = local['moves'], local['step']
I, X, P = 0, 1, 4
D = {1, 2, 3}
common = list(product(range(4), repeat=3))


def free(u):
    # All possible endpoints of high moves on D.
    available = D.difference(u)
    return available if len(available) >= 2 else set()


@cache
def routes(u):
    paths = {u: ()}
    queue = deque(paths)
    while queue:
        b = queue.popleft()
        for d, v in moves(b, 4):
            if v not in paths:
                paths[v] = paths[b]+((d, v[d]),)
                queue.append(v)
    assert len(paths) == 64
    return paths


def projections():
    # Include every placement from H=5, setting X=1 by symmetry.
    def extend(seq, letters):
        u = seq[-1]
        if P not in u and any(P in b for b in seq):
            a = next(b.index(P) for b in seq if P in b)
            B = u[a]
            # All smaller shares have frozen on B. A survivor cannot
            # start the suffix on B. Retain even impossible orderings.
            if (all(u[d] == B and d in letters for d in range(a)) and
                    all(d in letters or u[d] != B for d in range(3))):
                yield seq, letters, a
        if len(letters) == 4:
            return
        for d, v in moves(u, 5):
            if d in letters and u[d] != P:
                continue
            if v[d] == P and any(P in b for b in seq):
                continue
            yield from extend(seq+(v,), letters+(d,))

    for i, j in product((I, X), repeat=2):
        yield from extend(((i, j, X),), ())


@cache
def choices(u0, phases):
    # state -> shortest sequence of movements between successive phases
    dp = {u0: (0, ())}
    for endpoints in phases:
        nxt = {}
        for u in common:
            if endpoints.intersection(u):
                continue
            nxt[u] = min((k+len(routes(v)[u]), trace+(routes(v)[u],))
                         for v, (k, trace) in dp.items())
        dp = nxt
    return dp


def witness(seq, match_end):
    phases = tuple(frozenset(free(u)) for u in seq)
    result = choices(seq[0], phases)
    cost, trace = result[seq[-1]] if match_end else min(result.values())
    u = seq[0]
    for b, path in zip(seq, trace, strict=True):
        for disk, target in path:
            assert 0 <= target < 4
            u = step(u, disk, target)
        assert free(b).isdisjoint(u)
    assert len(trace) == len(seq)
    assert sum(map(len, trace)) == cost
    assert u == seq[-1] or not match_end
    return cost


def main():
    total = exact = flexible = 0
    exceptional = set()
    for seq, ops, a in projections():
        total += 1
        assert ops.count(a) == 2
        assert all(ops.count(d) <= 1 for d in range(3) if d != a)
        if witness(seq, True) <= len(ops):
            exact += 1
            continue
        # No further left preparation is needed in this case. Every
        # higher disk on the suffix has at most P and one other peg.
        assert len(set(ops)) == 3
        assert len(set(seq[-1]) & D) >= 2
        assert witness(seq, False) <= len(ops)
        flexible += 1
        # Record the more transparent two-block description as well.
        pairs = []
        for b in seq:
            if free(b) and (not pairs or pairs[-1] != free(b)):
                pairs.append(free(b))
        assert pairs[0] == {2,3} and len(pairs) == 2 and X in pairs[1]
        target, = D-pairs[1]
        assert min(len(p) for v,p in routes(seq[0]).items()
                   if set(v) <= {I,target}) <= len(ops)
        canon = tuple(tuple(3 if t==2 else 2 if t==3 else t for t in b)
                      for b in seq)
        exceptional.add(min(seq, canon))
    print('With X fixed:', total, 'exact endpoint:', exact,
          'tower alternative:', flexible, 'up to symmetry:', len(exceptional))
    assert (total, exact, flexible, len(exceptional)) == (431, 403, 28, 14)


if __name__ == '__main__':
    main()
