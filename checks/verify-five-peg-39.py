"""Finite checks for the five-peg lower bounds starting at 39 disks.

Path inequalities and the interpretation of a missing representative
pattern are proved in the accompanying notes, not by this script.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import runpy


base = runpy.run_path(str(Path(__file__).with_name("verify-five-peg-38.py")))
e4, e5, prep, partitions = (base[k] for k in ("e4", "e5", "prep", "partitions"))
gain = lru_cache(None)(base["gain"])


def fits(small, big):
    return len(small) <= len(big) and all(x <= y for x, y in zip(small, big))


def collect_patterns():
    raw = defaultdict(set)

    def record(score, stack, first, counts):
        assert score <= 17
        inside, outside = [], []
        slots = 0
        for i, cost in enumerate(counts):
            bit = 1 << i
            (inside if stack & bit else outside).append(cost)
            # Direct starts other than waiters and two-move outsiders.
            if first & bit and cost > 1 and not (cost == 2 and not stack & bit):
                slots += 1
        if max(counts) <= 4:
            assert score == 7 and any(
                cost == 4 and first & (1 << i) and not stack & (1 << i)
                for i, cost in enumerate(counts))
        signature = (tuple(sorted(inside, reverse=True)),
                     tuple(sorted(outside, reverse=True)), slots)
        raw[score].add(signature)

    for size in range(1, 6):
        base["check_representatives"](size, max_excess=15, visit=record)
    result = {}
    for m in range(7, 17):
        candidates = set().union(*(raw[j] for j in range(m, 18)))
        kept = []
        for inside, outside, g in sorted(candidates, key=lambda p: (
                len(p[0])+len(p[1])+sum(p[0])+sum(p[1])+p[2], p)):
            if any(d <= g and fits(i, inside) and fits(o, outside) for i, o, d in kept):
                continue
            kept.append((inside, outside, g))
        result[m] = kept
    print("minimal endpoint patterns for m=7..16", list(map(len, result.values())))
    assert list(map(len, result.values())) == [10, 15, 19, 19, 20, 22, 19, 12, 5, 2]
    return result


def check_splits():
    # E <= 12n-230. This also covers every smaller budget used below.
    assert e4(18) == 12*18-88 and e4(19)-e4(18) >= 12
    splits = Counter()
    for k in range(18):
        for h in range(k+1):
            s = k-h
            if not s and h:
                continue
            L = 8*k-66 - sum(max(0, 2**j-4) for j in range(h-1))
            if prep(0, s, h) > L:
                continue
            assert 11 <= k <= 17 and min(s, h) >= 2
            assert min(8*s + prep(0, 0, h), prep(0, k, 0)) > L
            assert L-prep(0, s, h) <= 15
            splits[k] += 1
        if k >= 11:
            r0 = 38-k
            assert 16*r0-209+e4(k) > 12*(r0+1+k)-230
            assert 12*k-89+26 < min(2**i+2**(k-i)-2 for i in range(k+1))
    # For x >= 7, 8+(2x-6) >= 16 already.
    for x in range(8):
        assert max(8, 48-6*x) + max(x, 2*x-6) >= 16
    print("rank splits by large group size", dict(splits))
    assert splits == {11: 3, 12: 3, 13: 4, 14: 4, 15: 4, 16: 4, 17: 4}


def gathering_possible(inside, outside):
    # Each outsider on P must move again. This allows upper caps, not
    # necessarily the actual counts at the gathering.
    caps = inside + tuple(x-1 for x in outside)
    return (sum(x <= 1 for x in caps) <= 3 and
            sum(x <= 3 for x in caps) <= 9 and
            sum(x <= 4 for x in caps) <= 19 and
            sum(caps) >= e5(len(caps)))


def gathering_with_cap_five(inside, outside):
    # Section 5 also applies at an intermediate gathering. Even a six
    # ending outside has spent at most five moves when it is on P.
    if not gathering_possible(inside, outside):
        return False
    caps = sorted(c for c in inside + tuple(x-1 for x in outside) if c <= 5)
    return all(sum(caps[:q]) >= e5(q)+2 for q in (20, 21, 22) if len(caps) >= q)


def passes_subsets(patterns, m, inside, outside, slots, gather):
    # Omit the largest move counts in each class independently.
    for x in range(len(inside)+1):
        for y in range(len(outside)):
            I, O = inside[x:], outside[y:]
            if max(I+O) > 7 or gather(I, O):
                continue
            if not any(d <= slots and fits(i, I) and fits(o, O)
                       for i, o, d in patterns[m]):
                return False
    return True


def marker_bound(excess):
    uniform = (7, 10, 13, 17)
    cap = max(excess, default=0)
    return min(8+sum(excess), 12+sum(excess)-len(excess),
               uniform[cap] if cap <= 3 else 100)


def cheap_subsets(m, n, total, u):
    if m > marker_bound(u):
        return False
    for drop in range(1, len(u)+1):
        if total-4*drop-sum(u[-drop:]) < e5(n-drop) and m > marker_bound(u[:-drop]):
            return False
    return True


def classify(patterns, k, r, C, stats, gather=gathering_possible):
    n = r-1
    for t, w, z in product(range(-9, 1), range(4), range(10)):
        if w+z > 9+t:
            continue
        lam = 3-w+z-2*t
        for U in range(C-e4(k)-lam+1):
            sigma = U+lam
            M = C-sigma
            if sigma < r-20-t:
                continue
            assert M < gain(k, 6) and U <= 15
            m = next(p for p in range(7, 17) if M >= gain(k, p))
            total = 4*n-21+sigma
            for u in partitions(U):
                low = n-len(u)
                if 9+t > low:
                    continue
                stats["counts"] += 1
                free = 3-w if m == 7 else 0
                if low-free > 19 or not cheap_subsets(m, n, total, u):
                    continue
                for i, j, f in product(range(4-w), range(z+1), range(1-t+free)):
                    # Two-move insiders use distinct unordered pairs.
                    if 9+t-w-z-i > 6:
                        continue
                    slots = 3-w-i
                    omit = min(slots, f) if m == 7 else 0
                    lo = i+j+f
                    if low-omit > 19 or f > -t+omit:
                        continue
                    assert e5(low-omit) == 4*(low-omit)-21
                    if lo-omit > lam:
                        continue
                    for b in range(len(u)+1):
                        lower = e5(n-lo-b)+2*i+3*j+4*f+5*b
                        if lower > total:
                            continue
                        for rem in sorted(set(combinations(u, b))):
                            if lower+sum(rem)-b > total:
                                continue
                            inside = ([1]*w + [2]*(9+t-w-z-i) + [3]*(z-j) +
                                      [4]*(low-9-t-f) + [4+x for x in u])
                            for x in rem:
                                inside.remove(x+4)
                            outside = [2]*i+[3]*j+[4]*f+[4+x for x in rem]
                            I, O = tuple(reversed(inside)), tuple(reversed(outside))
                            assert sum(I+O) == total and len(I+O) == n
                            if not gather(I, ()):
                                continue
                            if m >= 8:
                                # The two mandatory gatherings of the 38-disk proof.
                                if low+max(0, rem.count(1)-slots) > 19:
                                    continue
                                # Keep all lights and as many inside fives as
                                # guaranteed. With a possible unguarded outside
                                # four we only require the light disks.
                                drop = slots-1 if j else 0
                                if f and slots:
                                    drop = I.count(5)
                                if m >= 10:
                                    drop = 0
                                keep5 = max(0, I.count(5)-max(0, drop))
                                selected = tuple(x for x in I if x <= 4)+(5,)*keep5
                                if not gather(selected, tuple(x for x in O if x <= 4)):
                                    continue
                            stats["endpoints"] += 1
                            if not passes_subsets(patterns, m, I, O, slots, gather):
                                continue
                            stats["subsets"] += 1
                            # All nine one- and two-move disks end inside.
                            if w == 3 and t == z == 0:
                                assert i == 0
                                if not gather(tuple(x for x in I if x <= 5),
                                              tuple(x for x in O if x <= 5)):
                                    stats["nine"] += 1
                                    continue
                            yield (k, r, m, w, t, z, u, sigma, i, j, f, rem)


def test_budget(patterns, first, extra):
    # E <= 12n-234+extra, n >= first.
    stats = Counter()
    remaining = []
    for k in range(11, 18):
        C = 12*k-93+extra
        assert C+16 < gain(k, 3) and C < gain(k, 5)
        assert C+16+21 < e4(k+4)
        if C+3 >= gain(k, 4):
            assert k == 11 and C+1 < gain(k, 4)
            assert C+3+3+6 < e4(k+2)
        if k >= 16:
            assert C+8 < e4(k+1)
            continue
        for r in range(first-1-k, 21+C-e4(k)):
            remaining.extend(classify(patterns, k, r, C, stats))
    print("n >=", first, "extra", extra, dict(stats), "before last exclusions", len(remaining))
    return remaining


def check_switches(size, cap=5, limit=7):
    # Every exit in move two or three permits tracking any outsider
    # at cost <= 3. Test this separately from the ordinary model.
    full = (1 << size)-1
    bits = tuple(1 << i for i in range(size))
    seen = {}
    def walk(stack, best, counts, score):
        key = (stack, best, counts)
        if seen.get(key, 0) >= score:
            return
        seen[key] = score
        assert score <= limit
        for i, bit in enumerate(bits):
            if counts[i] == cap:
                continue
            nxt = counts[:i]+(counts[i]+1,)+counts[i+1:]
            keep = best & ~bit
            cost = score + (not keep)
            if not stack & bit:
                walk(stack, keep or (full ^ stack), nxt, cost)
            if not stack & (bit-1) and stack ^ bit != full:
                after = stack ^ bit
                if stack & bit and nxt[i] <= 3 and cost >= 3:
                    walk(after, full ^ after, nxt, 3)
                else:
                    walk(after, keep or (full ^ after), nxt, cost)
    walk(0, full, (0,)*size, 1)
    print("six pairs", size, "states", len(seen), "max", max(seen.values()))
    seen.clear()

def reverse_cap_five():
    # A shortest evacuation with a cap of five, at most one move above e5(q).
    assert gain(9, 3) > 31 and gain(9, 4) == 28
    assert gain(9, 5) > 25 and gain(9, 6) == 26 and gain(9, 7) > 24
    assert 31+5+3*3 < e4(12)
    for q in (20, 21, 22):
        K = e5(q)+2-(4*(q+1)-50)
        possible = [(b, s, q-b-s) for b in range(q-9, q+1)
                    for s in range(q+1-b)
                    if s <= 6 and q-b-s <= 3 and prep(b, s, q-b-s) <= K]
        b = q-9
        assert possible == [(b, 6, 3)] and prep(b, 6, 3) == K-1
        assert min(prep(b+6, 0, 3), prep(b, 9, 0),
                   prep(b+1, 5, 3)+1, prep(b, 7, 2)+1) > K
        assert e5(q)+1-e5(b-1) == 4*b+1
        assert min(2**i+2**(9-i)-2 for i in range(10)) > 4*b+1-b
        assert 4*b+1-(1+2*(b-1)-3) == 2*b+5 <= 31
        assert e5(q) == e4(9)+2*e5(b-1)+1
        prefixes = [(a, v, z, h) for a, v, z, h in product(range(b), repeat=4)
                    if a <= 3 and h >= b-10 and a+v+z+h == b-1
                    and a+2*v+3*z+4*h == e5(b-1)]
        assert prefixes == [(3, 6, 0, b-10)]
        print("cap five", q, "lower", e5(q)+2, "split", possible, "prefix", prefixes)


def refine(rows):
    causes = Counter()
    for row in rows:
        k, r, m, w, t, z, u, sigma, i, j, f, rem = row
        assert (k, r, m, sigma) == (13, 25, 8, 10)
        I = ([1]*w + [2]*(9+t-w-z-i) + [3]*(z-j) + [4]*(r-10-t-len(u)-f)
             + [x+4 for x in u])
        for x in rem:
            I.remove(x+4)
        O = [2]*i + [3]*j + [4]*f + [x+4 for x in rem]
        assert sum(I+O) == 85
        cap5_fails = not gathering_possible(
            tuple(x for x in I if x <= 5), tuple(x for x in O if x <= 5))
        if I.count(2) == 6 and cap5_fails:
            causes["six pairs"] += 1
        elif w == 3 and t == 0 and z == 1 and cap5_fails:
            causes["nine with a three"] += 1
        elif w == 3 and t == 0 and z == 0:
            assert u == rem == (2,)*5 and not i+j+f
            assert len(I) == 19 and sum(I)+6 < e5(20)
            causes["one outside six"] += 1
        else:
            assert len(I) == 21 and sum(I) <= 72 and max(I) == 5
            causes["reverse 21"] += 1
    print("last exclusions", dict(causes))
    assert causes == {"six pairs": 20, "nine with a three": 5,
                      "one outside six": 1, "reverse 21": 2}


def next_budget(patterns):
    # At n=39 only. The direct landing argument allowed this extra move.
    # At k=11,12 we separately handle equality at m=5 in the text.
    stats = Counter()
    before_nine, remaining = Counter(), Counter()
    for k in range(11, 18):
        r = 38-k
        C = 12*k-89
        assert C+16 < gain(k, 3) and C <= gain(k, 5)
        if k in (11, 12):
            assert C == gain(k, 5) and C+25 < e4(k+4) and r-20 >= 4
        if k == 11:
            # d>=4 gives at least four avoiders and d<=10. For d<4,
            # two avoiders also suffice, even if one has cap four.
            assert C+10+21 < e4(k+4)
            assert C+3+3+6 < e4(k+2)
            assert C+1+3+7 < e4(k+2) and C+1 == gain(k, 4)
        else:
            assert C+16+21 < e4(k+4) and C+3 < gain(k, 4)
        if k >= 16:
            assert C+8 < e4(k+1)
            continue
        if r > 20+C-e4(k):
            continue
        for row in classify(patterns, k, r, C, stats, gathering_with_cap_five):
            _, _, m, w, t, z, u, sigma, i, j, f, rem = row
            I = ([1]*w + [2]*(9+t-w-z-i) + [3]*(z-j) + [4]*(r-10-t-len(u)-f)
                 + [x+4 for x in u])
            for x in rem:
                I.remove(x+4)
            O = [2]*i + [3]*j + [4]*f + [x+4 for x in rem]
            assert len(I+O) == r-1 and sum(I+O) == 4*(r-1)-21+sigma
            if m >= 8 and (I.count(2) == 6 or (w == 3 and t == 0 and z == 1)):
                if not gathering_with_cap_five(tuple(x for x in I if x <= 5),
                                               tuple(x for x in O if x <= 5)):
                    continue
            if m >= 8 and w == 3 and t == z == 0 and len(I) == 19 and max(I) <= 4:
                if 6 in O and sum(I)+6 < e5(20):
                    continue  # the single outside six argument
            before_nine[(k, r, m, sigma)] += 1
            if t == 0 and w+i == 3:
                a = 5 if m == 7 else 6
                if not gathering_with_cap_five(tuple(x for x in I if x <= 5),
                                               tuple(x for x in O if x <= a)):
                    continue
            assert sum(I+O) == 86 and e4(k) == C-sigma == 56
            assert 238-sum(I+O)-1-e4(k) == e5(r-1) == 95
            remaining[(k, r, m, sigma)] += 1
    print("238 moves, m>=6: before final gathering", dict(before_nine))
    print("238 moves, m>=6: unresolved counts", dict(remaining))
    assert before_nine == {(13, 25, 8, 11): 39, (13, 25, 7, 6): 3}
    assert remaining == {(13, 25, 8, 11): 27}


def check_equalities():
    F = base["F"]
    for q, bmin in ((24, 10), (26, 12)):
        # The prefix is itself optimal. The deletion allowance excludes
        # fewer than three groups and any extra preparation.
        E = e5(q)
        K = E+1-(4*(q+1)-50)
        assert E == 2*K+3
        splits = [(q-s-h, s, h) for h in range(q+1) for s in range(q+1-h)
                  if prep(q-s-h, s, h) <= K]
        assert len(splits) == 10
        assert all(prep(b, s, h) == K and bmin <= b <= bmin+5 and
                   6 <= s <= 10 and h in (3, 4) for b, s, h in splits)
    assert 238-44-(4*27-24-1) == e5(26) == 111
    for q, allowed in ((12, [3, 4]), (13, [3, 4]), (14, [4])):
        E = e4(q)
        K = E+1-(F[4][q+1]+7)//4
        assert E == 2*K+2
        assert [h for h in range(q+1) if prep(0, q-h, h) <= K] == allowed
    assert 44+4 == e4(12) and 44+4*F[4][3] == e4(14)
    assert [(b, moves) for b in range(45) for moves in range(5)
            if b+moves == e4(7) and b+F[4][3]*moves == e4(9)] == [(14, 2)]
    assert 44-14-F[3][4]//2+1 == 24
    # Singles, twos, threes and disks moving at least four times.
    assert [(a, b, c, d) for a, b, c, d in product(range(13), repeat=4)
            if a+b+c+d == 12 and a <= 6 and a+b+c <= 9 and
            a+2*b+3*c+4*d <= 24] == [(6, 3, 0, 3)]
    print("238 moves: exact prefixes 111 or 95, k=11 split 7+4, counts 6/3/0/3")


def verify(patterns):
    check_splits()
    for size in range(1, 5):
        check_switches(size)
    reverse_cap_five()
    assert not test_budget(patterns, 39, 2)
    assert not test_budget(patterns, 40, 3)
    cases = test_budget(patterns, 39, 3)
    assert len(cases) == 28
    refine(cases)
    print("H5(n) >= 24n-459 for n >= 39 under the path lemmas")
    print("H5(39) is 477 or 479")
    next_budget(patterns)
    check_equalities()
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify(collect_patterns())
