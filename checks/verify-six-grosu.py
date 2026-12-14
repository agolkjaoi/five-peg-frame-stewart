"""Marked suffix cuts and six-peg price losses. Run with Python 3.10+.

The path tests exercise the cut combinatorics. The scalar bounds use
the manuscript lifting and virtual-tower arguments, not a graph search.
"""
from collections import Counter
from math import comb, isqrt
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions.")

general = run_path(str(Path(__file__).with_name("verify-general-replay.py")))
K, T, moves, step = (general[k] for k in ("K", "T", "moves", "step"))
six = run_path(str(Path(__file__).with_name("verify-six-peg-cutoff.py")))
S, base6, f4 = (six[k] for k in ("S", "base6", "f4"))


def check_marked(path, boundary, n, mark, unused):
    """The mark is inserted at the boundary, absent from the prefix."""
    first = [len(path)]*n
    last = [-1]*n
    for t, (i, _, _) in enumerate(path):
        first[i] = min(first[i], t)
        last[i] = t
    assert min(last) >= 0 and first[mark] >= boundary
    a, b = boundary, len(path)
    r = 0
    while r < n:
        x = a if r == mark else max(a, first[r]+1)
        y = min(b, last[r])
        if x > y:
            break
        a, b = x, y
        r += 1
    if r == n:
        return "double"
    eps = 0
    if last[r] < a:
        t = a
        if t == boundary:
            p = unused
            case = "boundary"
        else:
            p = path[t-1][1]
            assert path[t-1][0] < r and path[t-1][0] != mark
            case = "first"
        q = path[last[r]][2]
    elif first[r] > b:
        assert r != mark
        t = b
        p, q = path[first[r]][1], path[b][2]
        case = "last"
    else:
        assert r != mark and first[r] == last[r]
        eps = 1
        t = first[r]
        _, p, q = path[t]
        case = "central"
    assert p != q and t >= boundary
    R = r+eps
    for i in range(r):
        assert (i == mark or first[i] < t) and last[i] >= t+eps
    for u, (i, x, y) in enumerate(path):
        if i >= R and i != mark:
            assert (p if u < t else q) not in (x, y)
    if eps and mark >= r:
        assert r < mark  # The sole central move is below the omitted mark.
    return case + ("-kept" if mark < r else "-lost")


def test_cuts():
    rng = Random(614)
    counts = Counter()
    for _ in range(40000):
        n, p = rng.randint(2, 8), 5
        mark = rng.randrange(n)
        c = tuple(rng.randrange(p) for _ in range(n-1))
        path = []
        for _ in range(rng.randrange(16)):
            cand = [m for m in moves(c, p) if 0 not in m[1:]]
            if not cand:
                break
            m = rng.choice(cand)
            c = step(c, m)
            i, x, y = m
            path.append((i+int(i >= mark), x, y))
        boundary = len(path)
        c = c[:mark]+(rng.randrange(p),)+c[mark:]
        for _ in range(rng.randint(1, 36)):
            m = rng.choice(moves(c, p))
            c = step(c, m)
            path.append(m)
        if len({i for i, _, _ in path}) == n:
            counts[check_marked(path, boundary, n, mark, 0)] += 1
    assert counts["central-lost"] and counts["central-kept"]
    assert check_marked([(0, 0, 1), (1, 2, 3)], 0, 2, 1, 4) == "central-lost"
    print("Sampled marked cuts:", sum(counts.values()), dict(sorted(counts.items())))


def gather_table(level):
    """C4(h) = sum_{i<h}(1+F4(i)) at the triangular knots."""
    totals = [0]
    for i in range(level):
        span = i+1
        totals.append(totals[-1] + span*(1+f4(comb(i+1, 2))) + (comb(span, 2) << i))
    return totals


def excess(h, totals):
    """C4(h)-h, evaluated exactly by summing affine pieces."""
    t = (isqrt(8*h+1)-1)//2
    start = comb(t+1, 2)
    u = h-start
    return totals[t]-start + u*f4(start) + (comb(u, 2) << t)


def level_loss(level, totals):
    lam = 1 << (level-2)
    cap = comb(level, 2)
    k4, k3 = K(4, level), K(3, level)
    assert k4 == lam*(cap+1)-2 and k3 == lam*(level-1)-1
    best = (0, 0, 0)
    for b in range(level-1):
        offset = min(k3-lam*b, (1 << b)-1-b)
        lo, hi = 0, cap-b
        while lo < hi:
            mid = (lo+hi)//2
            if k4-lam*(mid+b) <= excess(mid, totals)+offset:
                hi = mid
            else:
                lo = mid+1
        for a in {max(0, lo-1), lo}:
            loss = min(k4-lam*(a+b), excess(a, totals)+offset)
            best = max(best, (loss, a, b))
    if level <= 16:
        # Directly check all three stopping rules for each packet split.
        brute = 0
        for a in range(cap+1):
            for b in range(cap-a+1):
                e = excess(a, totals)
                for i in range(b+1):
                    third = 0 if i == b else K(2, level)-lam*(b-i)
                    brute = max(brute, min(k4-lam*(a+b), e+k3-lam*b, e+(1 << i)-1-i+third))
        assert best[0] == brute
    return best


def check_losses():
    last = 256
    totals = gather_table(last)
    assert all(excess(i, totals) == sum(map(f4, range(i))) for i in range(200))
    for a in range(3):
        for b in range(3-a):
            assert excess(a, totals)+(1 << b)-1-b <= int(a+b == 2)
    assert excess(2, totals) == 1
    accumulated = 0
    print("level, last disk, loss, worst a,b, first-failure ppm, all-size ppm")
    for level in range(4, last+1):
        lam = 1 << (level-2)
        loss, a, b = level_loss(level, totals)
        accumulated = 2*accumulated+loss
        assert loss <= (10+(level-1).bit_length())*level*lam
        assert K(6, level) == 2*K(6, level-1)+K(5, level)+5
        assert K(5, level)+4 == lam*T(5, level)-K(4, level)
        if level in (4, 5, 6, 8, 10, 16, 20, 32, 64, 128, 256):
            g = (base6(level)+11)//4+lam
            print(level, S(level+1), loss, (a, b),
                  (loss*10**6+g-1)//g, (accumulated*10**6+g-1)//g)


if __name__ == "__main__":
    check_losses()
    test_cuts()
