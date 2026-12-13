"""Integer checks for the proof using snapshots at large moves.

Run with Python 3. The snapshot lemma and the positional arguments are
proved on paper. The per-disk inequalities below use integer arithmetic.
"""

from itertools import combinations, product
from pathlib import Path
import runpy


base = runpy.run_path(str(Path(__file__).with_name("verify-five-peg-36-37.py")))
F = base["frame_stewart"](56)


def e4(k):
    return F[4][k+1] // 2


def gain(k, m):
    return max(e4(k+j)-m*F[4][j] for j in range(11))


# (multiplier on total cost, required per disk, list of terms).
# A positive a encodes (a-prefix)_+, a negative a encodes prefix <= -a.
# Indices start at zero. A term vanishes when the disk is off P.
LIMIT = {2: 3, 4: 21, 8: 97, -1: 3, -2: 9, -3: 9, -4: 19}
RULES = {
    6: (1, 5, [(i, -i, 1) for i in range(1, 5)]),
    7: (6, 36, [(2, 2, 4), (3, 4, 2), (5, 8, 1), (6, 8, 1),
                (2, -3, 2), (4, -3, 2), (4, -4, 4)]),
    8: (7, 44, [(2, 2, 1), (2, 4, 1), (3, 4, 1), (4, 8, 1),
                (5, 8, 1), (6, 8, 2), (3, -3, 2)]),
    11: (49, 356, [(2, 2, 3), (2, 4, 3), (3, 4, 6), (5, 8, 4), (6, 8, 5),
                   (7, 8, 7), (8, 8, 7), (9, 8, 7), (10, 8, 7),
                   (3, -3, 6), (4, -4, 12)]),
    15: (64, 497, [(2, 4, 2), (3, 2, 3), (4, 4, 1), (5, 8, 2), (6, 8, 2),
                   (7, 8, 3), (8, 8, 4), (9, 8, 5), (10, 8, 7), (11, 8, 9),
                   (12, 8, 9), (13, 8, 18), (3, -3, 4), (4, -4, 5)]),
}


def contribution(a, prefix):
    return max(0, a-prefix) if a > 0 else int(prefix <= -a)


def check_rule(m, rule):
    scale, target, terms = rule
    assert all(0 < i < m and a in LIMIT and w > 0 for i, a, w in terms)
    tests = 0
    for rest in product((0, 1), repeat=m-1):
        out = (1,) + rest
        tail = [0]*m
        for i in reversed(range(m-1)):
            tail[i] = tail[i+1]+max(out[i], out[i+1])
        # If scale*c >= target the inequality is automatic. For smaller c,
        # upper bounds on prefixes give lower bounds on all the contributions.
        for c in range(tail[0], (target+scale-1)//scale):
            price = sum(w*contribution(a, c-tail[i])
                        for i, a, w in terms if not out[i])
            assert scale*c+price >= target, (m, out, c, price)
            tests += 1
    constant = sum(w*LIMIT[a] for _, a, w in terms)
    print(m, "snapshots:", tests, "tests, lower", (target, constant, scale))
    return target, constant, scale


def short_paths(m, cap):
    """Enumerate statuses and actual counts in each gap for one disk."""
    for rest in product((0, 1), repeat=m-1):
        x = (1,) + rest
        for d in product(range(cap+1), repeat=m-1):
            if sum(d) > cap:
                continue
            if any((a or b) and not t or (not a and not b and t == 1)
                   for a, b, t in zip(x, x[1:], d)):
                continue
            yield x, d, [sum(d[:i]) for i in range(m)]


def charge(x, prefix, cuts):
    return sum(not x[i] and prefix[i] <= j for j, i in enumerate(cuts, 1))


def short_rules():
    # With four snapshots the sole possible loss comes from three
    # horizontal moves. A single move between two outsiders cannot visit P.
    for x, d, prefix in short_paths(4, 4):
        exception = all(x) and d == (1, 1, 1)
        assert prefix[-1]+charge(x, prefix, (1, 2, 3))+exception >= 4
    # With five snapshots all four triples work. Equality for all triples
    # forces any disk ending outside to make four horizontal moves.
    for x, d, prefix in short_paths(5, 4):
        prices = [prefix[-1]+charge(x, prefix, triple)
                  for triple in combinations(range(1, 5), 3)]
        assert min(prices) >= 4
        if x[-1] and max(prices) == 4:
            assert all(x) and d == (1, 1, 1, 1)


def setup():
    assert F[5][39] == 479 == 24*39-457
    assert e4(18) == 12*18-88 and e4(19)-e4(18) == 16
    splits = []
    for k in range(18):
        for h in range(k+1):
            s = k-h
            if not s and h:
                continue
            allowance = 8*k-66-sum(max(0, 2**i-4) for i in range(h-1))
            needed = F[4][s]//2+F[3][h]//2
            if needed > allowance:
                continue
            assert k >= 11 and min(s, h) >= 2
            assert min(8*s+F[3][h]//2, F[4][k]//2) > allowance
            assert allowance-needed <= 15
            splits.append(k)
    assert [splits.count(k) for k in range(11, 18)] == [3, 3, 4, 4, 4, 4, 4]
    for x in range(8):
        assert max(8, 48-6*x)+max(x, 2*x-6) >= 16


def budgets():
    bounds = {m: check_rule(m, rule) for m, rule in RULES.items()}
    assert bounds == {6: (5, 40, 1), 7: (36, 360, 6), 8: (44, 451, 7),
                      11: (356, 4069, 49), 15: (497, 5926, 64)}
    for k in range(11, 18):
        nsmall = 37-k  # minimum at tower size 39
        C = 12*k-89
        assert C+16 < gain(k, 3)
        assert C < gain(k, 4)
        if k == 11:
            assert gain(k, 4) == C+1 == 44
            assert C+10+21 < e4(k+4)
            assert C+3+3+6 < e4(k+2)
        else:
            assert C+3 < gain(k, 4) and C+16+21 < e4(k+4)
        assert C <= gain(k, 5)
        if C == gain(k, 5):
            assert k in (11, 12) and nsmall-19 >= 4 and C+25 < e4(k+4)
        margins = []
        for m, (slope, intercept, denom) in bounds.items():
            assert slope >= 4*denom
            M = e4(k) if m == 15 else gain(k, {6: 6, 7: 7, 8: 10, 11: 14}[m])
            budget = 4*nsmall-21+C-M
            gap = slope*nsmall-intercept-denom*budget
            assert gap > 0
            margins.append((gap+denom-1)//denom)
        print("k", k, "minimum integer gaps for 6, 7, 8-10, 11-14, >=15", margins)


def eleven():
    # Four-peg equality with a one-disk or three-disk marker.
    for q, allowed in ((12, [3, 4]), (14, [4])):
        K = e4(q)+1-(F[4][q+1]+7)//4
        assert e4(q) == 2*K+2
        assert [h for h in range(q+1) if F[4][q-h]//2+F[3][h]//2 <= K] == allowed
    assert 44+4 == e4(12) and 44+4*F[4][3] == e4(14)
    assert [(b, v) for b in range(45) for v in range(5)
            if b+v == e4(7) and b+F[4][3]*v == e4(9)] == [(14, 2)]
    assert 44-14-F[3][4]//2+1 == 24
    assert [(a, b, c, d) for a, b, c, d in product(range(13), repeat=4)
            if a+b+c+d == 12 and a <= 6 and a+b+c <= 9 and
            a+2*b+3*c+4*d <= 24] == [(6, 3, 0, 3)]

    # At the second cut at least three of the nine have moved just once.
    # Those three exhaust the one-move positions at the first cut.
    for x, d, prefix in short_paths(4, 4):
        if not x[1] and prefix[1] == 1 and (x[2] or prefix[2] != 1):
            continue
        if x[2]:
            assert prefix[2] >= 2
            if prefix[2] == 2:
                assert x[1] and d[1] == 1
            else:
                assert d[2] == 1
    # Name the four pegs A, B, C, D, with B and D the destinations.
    for pair in combinations("ABCD", 2):
        count = sum(i != j for i in "CD" for j in pair)
        # Singles to P, then singles to B or D. A single B->D is
        # incompatible with any permanent incoming single to B.
        singles = 2+(1 if "B" in pair else 2)
        assert count-1+singles <= 6
    assert 26-19 > 6


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    setup()
    short_rules()
    budgets()
    eleven()
    print("H5(n) >= 24n-457 for n >= 39 under the path lemmas. H5(39) = 479.")
