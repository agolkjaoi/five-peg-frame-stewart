"""Arithmetic and tracking checks for docs/en/six-through-72.md.

The reductions on legal Hanoi paths are in the manuscript. For the
separate five-peg input see verify-free-slots.py and the two C searches.
"""
from functools import cache
from pathlib import Path
from runpy import run_path


@cache
def fs(p, n):
    assert 3 <= p <= 6 and n >= 0
    if not n:
        return 0
    if p == 3:
        return 2**n - 1
    return min(2*fs(p, j) + fs(p-1, n-j) for j in range(n))


def W(p, n):
    return fs(p, n) // 2


def e5(k):
    return W(5, k+1)


def prep(r, s, t, h):
    return W(6, r) + W(5, s) + W(4, t) + W(3, h)


def triples(k):
    for s in range(1, k-1):
        for t in range(1, k-s):
            yield s, t, k-s-t


def extra(k, marker, height):
    return e5(k+height) - e5(k) - marker * fs(5, height)


def after_landing(n, r):
    k = n-1-r
    # S + (M - e5(k)) <= budget, including no setup fee for the marker.
    budget = W(6, n) - 2 - W(6, r) - e5(k)
    assert fs(6, r) + e5(k) >= W(6, n)
    assert extra(k, 2, 20) > budget - (r-1)
    C = budget - 4*(r-1) + 32
    # t>0. Split at z=t and z=2*t.
    assert extra(k, 3, 10) > C + 2*(r-15)
    assert extra(k, 4, 10) > C + r-15
    assert extra(k, 5, 4) > C
    # t<=0. With j=1 the coefficient of U cancels.
    if k >= 34:
        assert extra(k, 8, 1) > C
    else:
        assert (n, r, k, budget, C) == (72, 38, 33, 119, 3)
        assert extra(k, 7, 4) > C
        # If the <=4 group gathers, its size is at most 34.
        # The budget leaves room for only three moves above four.
        assert r-1-34 == C
        light = 4 + 2*(14-4) + 4*(34-14)
        assert light == W(6, 35) == 104
        assert light + 3*5 == budget
        assert light + 5 < W(6, 36)
    return budget, C


def check(n):
    target = W(6, n)
    K = target - (4*n - 85)
    assert e5(n-1) > target  # omitting a destination is impossible
    rows = [(r, *tail) for r in range(1, n-3) for tail in triples(n-1-r)]
    merged = min(prep(r+s, 0, t, h) for r, s, t, h in rows)
    singleton = min(prep(*row) for row in rows if row[1] == 1)
    assert min(merged, singleton) > K
    live = [row for row in rows if prep(*row) <= K]
    print(f"n={n}  F={fs(6,n)}  K={K}  merged={merged}  s=1 minimum={singleton}")
    print(f"{len(live)} surviving splits out of {len(rows)}")
    assert (target, len(live)) == {71: (400, 4), 72: (416, 40)}[n]
    print(" r  k  cap  dmax  minimum  budget  C")
    for r in sorted({row[0] for row in live}):
        k = n-1-r
        cap = K - 1 - min(prep(0, s-1, t, h) for s, t, h in triples(k))
        dmax = cap - W(6, r+1)
        lower = 8*(r-1) - 120 - 5*dmax
        assert dmax < 0 or lower > cap
        budget, C = after_landing(n, r)
        print(f"{r:2} {k:2} {cap:4} {dmax:5} {str(lower) if dmax>=0 else '-':>8}"
              f" {budget:7} {C:3}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable the checks")
    assert fs(4, 10) == 49
    for m in range(25, 56):
        j = min(35, m-10)
        assert fs(6, j) + fs(5, m-j) == 8*m - 120
    markers = Path(__file__).with_name("verify-five-peg-36-37.py")
    run_path(str(markers))["verify_marker_lemmas"]()
    for size in (71, 72):
        check(size)
    print("All scalar inequalities and marker bounds passed.")
