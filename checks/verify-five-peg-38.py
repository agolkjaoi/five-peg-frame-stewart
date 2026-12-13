"""Finite checks for docs/five-peg-38.md. Run with Python 3, without -O.

This verifies the relaxed representative paths and the integer case splits.
The path reductions, evacuation capacities and smaller distances are inputs.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import runpy


previous = runpy.run_path(str(Path(__file__).with_name("verify-five-peg-36-37.py")))
F, e4, prep = (previous[key] for key in ("F", "e4", "prep"))


def e5(n):
    # Used only for smaller instances.
    assert 0 <= n < 37
    return F[5][n+1] // 2


def check_representatives(size, max_excess=11, visit=None):
    """Inclusion-minimal sets with cap seven, optionally recording each endpoint."""
    full = (1 << size) - 1
    bits = [1 << i for i in range(size)]
    counts = [0]*size
    seen = {}
    checked = 0

    @lru_cache(None)
    def future(stack, missing):
        # To reach a given witness, remove and replace the part of the
        # stack up to and including the largest differing rank (smallest = bit 0).
        # Minimize separately per rank over orders of the missing witnesses.
        if not missing:
            return (0,)*size
        lower = [100]*size
        for bit in bits:
            if not missing & bit:
                continue
            target = full ^ bit
            height = (stack ^ target).bit_length()
            rest = future(target, missing ^ bit)
            for i, b in enumerate(bits):
                cost = rest[i]
                if i < height:
                    cost += bool(stack & b) + bool(target & b)
                lower[i] = min(lower[i], cost)
        return tuple(lower)

    def test(score, stack, first):
        nonlocal checked
        checked += 1
        if visit is not None and score >= 7:
            visit(score, stack, first, counts)
        if score < 8:
            return
        cap = max(counts)
        direct = {i for i, bit in enumerate(bits) if first & bit and counts[i] > 1}
        inside = {i for i, bit in enumerate(bits) if stack & bit}
        outside = set(range(size)) - inside
        assert score < 16 or counts.count(7) >= 3
        assert score < 15 or counts.count(7) >= 2
        assert score < 15 or direct
        if cap <= 6:
            assert score <= 13
            assert score < 13 or (counts.count(6) >= 3 and direct)
        if cap <= 5:
            assert score <= 10
            five_in = {i for i in inside if counts[i] == 5}
            five_out = {i for i in outside if counts[i] == 5}
            # If every five is horizontal-first and ends outside, seven suffice.
            assert five_in or (five_out & direct)
            if not five_out:
                assert score <= 9
                four_out = {i for i in outside if counts[i] == 4}
                three_out = {i for i in outside if counts[i] == 3}
                assert ((four_out & direct) or
                        ((four_out or (three_out & direct)) and (five_in & direct)))

    def walk(stack, best, missing, code, score, first):
        outside = full ^ stack
        if outside & (outside-1) == 0:
            missing &= stack  # the sole outsider has a witness
        excess = 0
        for i, needed in enumerate(future(stack, missing)):
            c = counts[i] + needed
            if c > 7:
                return
            if c > 4:
                excess += c-4
        if excess > max_excess:
            return
        # Fixed-width packing. Counters have three bits, masks have size bits.
        key = (code << size) | first
        for mask in (stack, best, missing):
            key = (key << size) | mask
        if seen.get(key, 0) >= score:
            return
        seen[key] = score
        if not missing:
            test(score, stack, first)
        for i, bit in enumerate(bits):
            if counts[i] == 7:
                continue
            counts[i] += 1
            updated = code + (1 << (3*i))
            stay = best & ~bit
            cost = score + (not stay)
            if not stack & (bit-1) and stack ^ bit != full:
                after = stack ^ bit
                start = first | bit if counts[i] == 1 else first
                walk(after, stay or (full ^ after), missing, updated, cost, start)
            if outside & bit:
                walk(stack, stay or outside, missing, updated, cost, first)
            counts[i] -= 1

    walk(0, full, full, 0, 1, 0)
    print("representatives", size, "states", len(seen), "tests", checked)
    expected = {11: [8, 1268, 78802, 732470, 115611],
                15: [8, 1268, 78802, 744966, 224202]}
    assert len(seen) == expected[max_excess][size-1]
    assert checked
    seen.clear()


def twenty_disks():
    # Reverse the 20 insiders. D' <= 63+1-Gamma_5(21) <= 30.
    bound = e5(20) + 1 - (4*21-50)
    assert bound == 30
    triples = []
    for r in range(1, 21):
        for s in range(21-r):
            h = 20-r-s
            if prep(r, s, h) <= bound:
                assert prep(r, s, h) == bound
                assert min(prep(r+s, 0, h), prep(r, s+h, 0)) > bound
                triples.append((r, s, h))
    assert triples == [(10, 6, 4), (10, 7, 3), (11, 6, 3)]
    assert 2**3 > 5  # four disks on three pegs
    assert 7-1 > 5   # cap-four evacuation on four pegs
    prefix = [(a, b, c, d) for a, b, c, d in product(range(11), repeat=4)
              if a <= 3 and d >= 1 and a+b+c+d == 10 and a+2*b+3*c+4*d == e5(10)]
    assert prefix == [(3, 6, 0, 1)]
    print("20-disk reverse evacuation", triples, "10-disk prefix", prefix)


def partitions(n, least=1):
    if n == 0:
        yield ()
    for head in range(least, n + 1):
        for tail in partitions(n - head, head):
            yield (head,) + tail


def rank_cases(budget):
    result = set()
    count = 0
    for r in range(1, 38):
        for s in range(38-r):
            h = 37-r-s
            if not s and h:
                continue
            limit = budget + 1 - (4*38-50) - sum(max(0, 2**j-4) for j in range(h-1))
            if prep(r, s, h) > limit:
                continue
            assert min(s, h) >= 2
            count += 1
            result.add(r)
            if r >= 23:
                assert min(prep(r+s, 0, h), prep(r, s+h, 0)) > limit
                spare = limit - 1 - prep(r+1, s-1, h)
                for d in range(spare+1):
                    assert F[5][r-1-d] + 2*d > limit-1-prep(0, s-1, h)-d
    print("rank splits", count, "first group", sorted(result))
    assert count == 26 and sorted(result) == list(range(18, 26))
    return sorted(result)


def gain(k, m):
    return max(e4(k+j) - m*F[4][j] for j in range(11))


def high_count_cases(r, C, k):
    # Only t<=0. All quantities below are computed for the post-landing
    # counts c_i. u is the sorted list of positive excesses over four.
    n = r - 1
    checked = 0
    survivors = Counter()
    last = set()
    for t, w, z in product(range(-9, 1), range(4), range(10)):
        if w+z > 9+t:
            continue
        lam = 3-w + z - 2*t
        for U in range(C - e4(k) - lam + 1):
            for u in partitions(U):
                h = len(u)
                if h + 9+t > n:
                    continue
                sigma = U+lam
                M = C - sigma
                checked += 1
                # The price at five forces m >= 6. It does not rule out
                # the profile until a matching upper bound is available.
                assert M < gain(k, 5)
                # For m>=6 and t<=0 the outsiders of cap four require
                # sigma >= r-20-t by the first final exit argument.
                if sigma < r-20-t:
                    continue
                assert M < gain(k, 7) and U <= 11
                if h < n-19:
                    # At least 20 disks of cap four: cannot all gather.
                    continue
                if k == 14:
                    # The whole set and all cheapest subgroups.
                    marker = min(12+U-h, 8+U)
                    for drop in range(h+1):
                        kept = u[:h-drop]
                        excess = sum(kept)
                        cost = 4*(n-drop)-21+lam+excess
                        if cost < e5(n-drop):
                            marker = min(marker, 8+excess)
                            if max(kept, default=0) <= 2:
                                marker = min(marker, {0:7, 1:10, 2:13}[max(kept, default=0)])
                    if M < gain(k, marker):
                        continue
                assert k in (13,14)
                low = n-h
                assert e5(low) == 4*low-21
                for two, three, four in product(range(4-w), range(z+1), range(1-t)):
                    lo = two+three+four
                    if lo > lam:
                        continue
                    # At most one unguarded first entry per initial peg,
                    # including those made by two-move final outsiders.
                    max_hi = 19-low+(3-w-two)+sum(x>=2 for x in u)
                    for hi in range(max_hi+1):
                        total = 4*n-21+sigma
                        price = e5(n-lo-hi) + 2*two+3*three+4*four + 5*hi
                        if price > total:
                            continue
                        assert r+k == 37
                        survivors[sigma] += 1
                        if r == 23:
                            assert max(u) <= 3 and M == 75-sigma
                            assert M < gain(k, 4+sigma)  # m >= 5+sigma
                            if sigma == 5:
                                # Drop the unique heavy outsider. No cap-five
                                # outsider remains. The marker then costs <= 9.
                                assert max(u) == 1 and hi == 1
                                assert total-5 < e5(21)
                            elif sigma in (8, 10):
                                cap = 6 if sigma == 8 else 7
                                need = 3 if cap == 6 else 2
                                assert max(u) == cap-4 and total-cap < e5(21)
                                if u.count(cap-4) <= need:
                                    # Dropping one maximum violates the threshold.
                                    continue
                                assert w == 3  # no unguarded direct starts
                            else:
                                assert sigma == 11 and total-7 == e5(21)
                                if u.count(3) < 3:
                                    continue
                                # After omitting any seven all remaining disks
                                # must gather and have no moves left.
                                assert u.count(3) == 3 and total < e5(22)
                            continue
                        assert r == 24
                        # Refine by the exact multiset of heavy outsiders.
                        for removed in set(combinations(u, hi)):
                            if price + sum(removed)-hi > total:
                                continue
                            slots = 3-w-two
                            if low + max(0, removed.count(1)-slots) > 19:
                                continue
                            heavy_in = list(u)
                            for x in removed:
                                heavy_in.remove(x)
                            big_in = [4+x for x in heavy_in if x >= 2]
                            assert not four or slots == 0
                            # Keep every low and every five-move insider,
                            # omitting unguarded direct fives, if needed.
                            skip = min(heavy_in.count(1), max(0, slots-1)) if three else 0
                            size = n-hi-len(big_in)-skip
                            spent = 4*hi + sum(removed) + sum(big_in) + 5*skip
                            if e5(size) + spent + lo > total:
                                continue
                            # All remaining cases are the 20-disk lemma.
                            assert (t, z, u, sigma, lo, removed) == (
                                0, 0, (1,)*(4+w), 7, 0, (1,)*3
                            )
                            assert total-spent == e5(20) == 63
                            last.add(w)
    print("k =", k, "r =", r, "nonpositive t profiles", checked, "before refinement", dict(survivors))
    if r+k > 37:
        assert not survivors
        return
    assert survivors == {23: {5: 2, 8: 46, 10: 19, 11: 905},
                         24: {6: 3, 7: 59}, 25: {}}[r]
    assert last == (set(range(4)) if r == 24 else set())


def verify_budget(budget):
    for r in rank_cases(budget):
        k = 37-r
        C = budget - F[5][r]//2 - 4*r + 24
        assert F[5][r]+e4(k) > budget
        assert C+26 < min(2**i+2**(k-i)-2 for i in range(k+1))
        if C < e4(k):
            assert k >= 14
            continue
        if r <= 22:
            assert k >= 14 and C+9 <= e4(k+1)
            assert C+16 < gain(k, 4)
            for m in range(5, 8):
                d = max(min(2*t, 15-(m-4)*t) for t in range(1, r)) - (m-5)
                assert C+d < gain(k, m)
            # For m>=8 the RHS below only decreases with m. Equality
            # forces t=2, w=3 and a=m-5, excluded by the waiting disk.
            for t in range(1, r):
                bound = 5 + min(2*t, 15-4*t)
                assert C+bound < e4(k+1) or (r, t, bound) == (22, 2, 9)
            continue
        assert C+16 < gain(k, 3)
        assert C+3 < gain(k, 4)
        assert C+16 + 9 + 4*3 < e4(k+4)
        assert C < gain(k, 5)
        high_count_cases(r, C, k)


def all_larger_towers():
    # At n>=39 assume E<=12n-234, r=n-1-k.  For k>=17 the
    # slope-24 proof already gives enough by e4(k)>=12k-92.
    assert e4(17) == 12*17-92 and e4(18)-e4(17) >= 12
    splits = Counter()
    for k in range(17):
        C = 12*k-93
        r0 = 38-k  # smallest r when n>=39
        if k <= 14:
            for h in range(k+1):
                s = k-h
                if not s and h:
                    continue
                # D' <= 8r-105 + limit. Use the slope-16 lower
                # bound for the first group even when r is large.
                limit = 8*k-70-sum(max(0, 2**j-4) for j in range(h-1))
                if prep(0, s, h) > limit:
                    continue
                assert 12 <= k <= 14 and min(s, h) >= 2
                splits[k] += 1
                assert min(8*s + F[3][h]//2, F[4][k]//2) > limit
                spare = limit-9-prep(0, s-1, h)
                for d in range(spare+1):
                    # Both lines for H5 grow at least eight per disk.
                    x = r0-1-d
                    assert x >= 1
                    tower = max(8*x-49, 16*x-209)
                    assert tower+2*d > 8*r0-105+limit-1-prep(0,s-1,h)-d
        if k < 12:
            continue
        assert C+26 < min(2**i+2**(k-i)-2 for i in range(k+1))
        assert 16*r0-209+e4(k) > 12*(r0+1+k)-234
        if k >= 15:
            assert C+9 <= e4(k+1) and C+16 < gain(k, 4)
            for m in range(5, 8):
                # The second term decreases beyond t=15.
                d = max(min(2*t, 15-(m-4)*t) for t in range(1, 16)) - (m-5)
                assert C+d < gain(k, m)
            # m>=8: m+d<=9, with equality excluded by a waiter.
            continue
        assert C+16 < gain(k, 3) and C+3 < gain(k, 4)
        assert C+16+21 < e4(k+4) and C < gain(k, 5)
        # Nonpositive t implies r<=20+sigma<=20+C-e4(k).
        for r in range(r0, 21+C-e4(k)):
            high_count_cases(r, C, k)
    assert splits == {12: 3, 13: 3, 14: 4}
    print("All n>=39: H_5(n) >= 24n-465 under the path lemmas")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for size in range(1, 6):
        check_representatives(size)
    twenty_disks()
    verify_budget(222)
    assert F[5][38] == 447
    print("38 disks: H_5(38) = 447 under the path lemmas")
    all_larger_towers()
