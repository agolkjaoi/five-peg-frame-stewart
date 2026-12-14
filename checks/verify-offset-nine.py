"""Ninth uniform increment. See docs/en/offset-nine.md.

Use after the checks through offset eight and verify-single-gap.py.
All sets of pegs in the enumeration are represented by integer masks.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
eight = runpy.run_path(str(HERE / "verify-offset-eight.py"))
inside, masks, grouped, pairs = (eight[k] for k in ("inside", "masks", "grouped", "contained_pairs"))


def share_outside(holes, profile, pair, need):
    """At least 'need' outside indices containing pair have the same extra peg.

    Test every pair of such indices by the five-peg bound. There may be
    further supports on those five pegs. Ignoring them only relaxes the test.
    """
    eligible = [v for v in profile if v in holes and inside(pair, v)]
    for group in combinations(eligible, need):
        for i, j in combinations(group, 2):
            w = i | j
            used = 2 + sum(s == w for s in profile)
            if used > sum(inside(h, w) for h in holes):
                break
        else:
            return True
    return False


def options(holes, n, outside):
    """Precompute the lower bound on joint supports and usable old tests."""
    patterns = {p: [row for _, row in eight["patterns"](holes, p)]
                for p in masks(n, 2)}
    out = {}
    for a, b in combinations(masks(n + 1, 2), 2):
        u = a | b
        if a & b & outside:
            # Neither omitted pair is internal. At most six internal
            # supports by the fully marked injection, and six external.
            continue
        need = 15 - sum((1, 2, 0)[inside(a, t) + inside(b, t)] for t in holes)
        if u & outside:
            if u.bit_count() == 4:
                # Every joint support would have the same outside index.
                continue
            p = u ^ outside
            rows = [r for r in patterns[p] if all(v.bit_count() == 4 for v in r)]
        else:
            # For either omitted pair, use any test on pegs avoiding
            # the other pair. Outside pegs cannot complete an internal pair.
            rows = [r for p in (a, b) for r in patterns[p] if all(v & u == p for v in r)]
        out.setdefault(u, []).append((a, b, need, rows))
    return out


def shape(holes, profile, a, b, outside):
    """Check the two residual graph descriptions, including multiplicity."""
    if b & outside or not a & outside and sum(inside(a, h) for h in holes) == 6:
        p, q = a, b
    else:
        p, q = b, a
    if p & outside or not p & q or any(not inside(p, t) for t in holes):
        raise ValueError(("unexpected pairs", holes, profile, a, b))
    leaves = {t ^ p for t in holes}
    z = q & ~p
    if z != outside and z not in leaves:
        raise ValueError(("missing leaf", z))
    remaining = leaves - {z}
    extended = {i for i in leaves if p | i in profile}
    if z != outside:
        # z sees all other leaves. On deleting z, K(2,3) remains,
        # with outside extensions on the three-vertex side.
        left, right = extended - {z}, leaves - extended
        if len(left) != 3 or len(right) != 2:
            raise ValueError(("internal parts", left, right))
        expected = [p | i for i in left | {z}]
        expected += [p | i | z for i in remaining]
        expected += [p | i | j for i in left for j in right]
        if Counter(expected) == Counter(profile):
            return "internal"
    else:
        # All six leaves have extensions and the internal graph is K(3,3).
        for three in combinations(leaves, 3):
            expected = list(holes) + [p | i | j for i in three for j in leaves - set(three)]
            if Counter(expected) == Counter(profile):
                return "outside"
    raise ValueError(("uncovered profile", holes, profile, a, b))


def check():
    totals = Counter()
    families = eight["families"](6)
    if len(families) != 4279:
        raise ValueError(len(families))
    for holes in families:
        n = max(holes).bit_length()
        outside = 1 << n
        tests = None
        for profile in grouped(holes, 15):
            totals["profiles"] += 1
            if tests is None:
                tests = options(holes, n, outside)
            used = set(profile)
            # Replacing every external peg by one symbol gives an upper
            # bound on the multiplicity of any three- or four-set.
            freq = Counter()
            for s in profile:
                v = s | outside if s in holes else s
                freq[v] += 1
                for i in range(n + 1):
                    if v & (1 << i):
                        freq[v ^ (1 << i)] += 1
            for u, count in freq.items():
                if count < 3:
                    continue
                for a, b, need, rows in tests.get(u, ()):
                    if count < need:
                        continue
                    totals["capacity"] += 1
                    if any(r <= used for r in rows):
                        continue
                    totals["avoidance"] += 1
                    if u & outside and not share_outside(holes, profile, u ^ outside, need):
                        continue
                    totals[shape(holes, profile, a, b, outside)] += 1
    print(dict(totals), flush=True)
    if (totals["profiles"], totals["internal"], totals["outside"]) != (109559, 120, 20):
        raise ValueError(totals)


def exclusions():
    p, q = (0, 1), (0, 2)
    # Internal case. The two outside pegs must differ by the five-peg cap.
    yield "missing pair at a leaf", 6, [p, q], [(*p, 2), (*p, 3)], [
        (*p, 2, 3), (*p, 2, 4), (*p, 3, 5)], None
    # Outside case. Peg 2 is the common extra peg on one side of K(3,3).
    for owner in [p, (*p, 2)]:
        yield f"outside, pair owner on {owner}", 6, [p, q], [(*p, 3), (*p, 4)], [
            (*p, 2, 3), (*p, 3, 4), (*p, 4, 5)], (p, owner)


if __name__ == "__main__":
    check()
    eight["seven"]["six"]["local"]["verify"](exclusions())
