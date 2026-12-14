"""Check the seventh uniform increment. See docs/en/offset-seven.md.

Uses the standard library plus the same LRAT toolchain as offset six.
Pass --direct to cross-check the grouped count by the original enumeration.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import runpy

six = runpy.run_path(str(Path(__file__).with_name("verify-offset-six.py")))
families, masks, inside = (six[key] for key in ("families", "masks", "inside"))


def grouped(holes, target=12):
    """All target-size profiles under the four- and five-peg clearance caps."""
    n = max(holes).bit_length()

    @cache
    def d(v):
        return sum(inside(t, v) for t in holes)

    multiple = []
    single = {t: [] for t in holes}
    for v in masks(n, 4):
        hit = [t for t in holes if inside(t, v)]
        if len(hit) >= 2:
            multiple.append(v)
        elif hit:
            single[hit[0]].append(v)

    # For one vacancy t we may take its outside class, or a compatible
    # subset of the internal supports having t as their only vacancy.
    groups = []
    for t, choices in single.items():
        opts = [()]
        for v in choices:
            opts += [old + (v,) for old in opts if all(d(v | w) >= 2 for w in old)]
        groups.append(opts + [(t,)])
    for v in multiple:
        groups.append([(v,) * k for k in range(d(v) + 1)])
    groups.sort(key=len)
    bound = [0] * (len(groups) + 1)
    for j in reversed(range(len(groups))):
        bound[j] = bound[j + 1] + max(map(len, groups[j]))
    if bound[0] < target:
        return

    # Charge a support once in every relevant row. An outside class
    # appears only in the rule for adding one outside peg to a four-set.
    internal = multiple + [v for choices in single.values() for v in choices]
    rows = {v: [] for v in internal + list(holes)}
    room = []
    for v in internal:
        rows[v].append(len(room))
        room.append(d(v))
        for t in holes:
            if inside(t, v):
                rows[v].append(len(room))
                rows[t].append(len(room))
                room.append(d(v))
    # Generate just five-sets containing a variable. Rows containing
    # a single four-set are implied by the four-set bound.
    near = {}
    for v in internal:
        for i in range(n):
            w = v | (1 << i)
            if w != v:
                near.setdefault(w, []).append(v)
    for w, items in near.items():
        if len(items) > 1:
            for v in items:
                rows[v].append(len(room))
            room.append(d(w))

    prepared = []
    for group in groups:
        prepared.append([(opt, [k for v in opt for k in rows[v]]) for opt in group])

    def extend(j, chosen):
        if len(chosen) == target:
            yield tuple(sorted(chosen))
            return
        if len(chosen) + bound[j] < target:
            return
        for opt, affected in prepared[j]:
            if not target - bound[j + 1] <= len(chosen) + len(opt) <= target:
                continue
            for k in affected:
                room[k] -= 1
            if all(room[k] >= 0 for k in affected):
                yield from extend(j + 1, chosen + opt)
            for k in affected:
                room[k] += 1

    yield from extend(0, ())


def marked_matching(holes, profile, pair):
    """Each fully marked support must take a distinct marked vacancy."""
    marked = [s for s in profile if not inside(pair, s)]
    available = {t for t in holes if not inside(pair, t)}

    def match(i, free):
        if len(marked) - i > len(free):
            return False
        if i == len(marked):
            return True
        return any(inside(t, marked[i]) and match(i + 1, free - {t}) for t in free)

    return match(0, available)


def cover(holes, profile, pair, stats):
    """Exhibit an excluded subconfiguration for every position of the owner."""
    def require(found, name):
        if not found:
            raise ValueError((holes, profile, pair, name))
        stats[name] += 1

    vertices = [i for i in masks(max(holes).bit_length(), 1) if not i & pair]
    leaves = {i for i in vertices if pair | i in holes}
    outside = {i for i in leaves if pair | i in profile}

    def clean(*indices):
        w = pair | sum(indices)
        return all(inside(pair, t) or not inside(t, w) for t in holes)

    def edge(i, j):
        return pair | i | j in profile

    # If the owner returns along the pair, choose two leaves with a
    # common internal edge. Their outside pegs may coincide or differ.
    require(any(clean(i, j) and edge(i, j) for i, j in combinations(outside, 2)),
            "return")
    # A third peg outside the vertex union may again coincide or differ.
    require(outside, "external")
    for z in vertices:
        if z not in leaves:
            # The same distinct-peg external test applies provided no
            # other vacancy occurs on the four internal pegs.
            require(any(clean(i, z) for i in outside), "internal nonleaf")
        elif z in outside:
            # The support P+z+x_z supplies the own-leaf exclusion.
            stats["own leaf"] += 1
        else:
            require(any(clean(i, z) and edge(i, z) for i in outside), "adjacent leaf")


def check(direct):
    stats = Counter()
    survivors = Counter()
    cases = families(0, 5)
    for holes in cases:
        profiles = list(grouped(holes))
        if direct:
            reference = Counter(tuple(sorted(p)) for p in six["high_counts"](holes))
            if Counter(profiles) != reference:
                raise ValueError(("different enumerations", holes))
        if not profiles:
            continue
        stats["families with profiles"] += 1
        stats["profiles"] += len(profiles)
        for pair in masks(max(holes).bit_length(), 2):
            for profile in profiles:
                if marked_matching(holes, profile, pair):
                    cover(holes, profile, pair, stats)
                    survivors[holes, pair] += 1
    print(len(cases), "families,", len(survivors), "marked cases,", sum(survivors.values()),
          "marked profiles", flush=True)
    print(dict(stats), flush=True)
    if (len(cases), len(survivors), sum(survivors.values()), stats["profiles"]) != (445, 5, 559, 575):
        raise ValueError("unexpected enumeration size")


def exclusions():
    yield from six["exclusions"]()
    p = (0, 1)
    yield "own leaf", 4, [p], [(0, 1, 2)], [(0, 1, 2, 3)], (p, (0, 1, 2))
    yield "adjacent leaf", 5, [p], [(0, 1, 2), (0, 1, 3)], [
        (0, 1, 2, 3), (0, 1, 3, 4)], (p, (0, 1, 2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true")
    check(parser.parse_args().direct)
    tests = list(exclusions())
    if len(tests) != 7:
        raise ValueError("missing local cases")
    six["local"]["verify"](tests)
