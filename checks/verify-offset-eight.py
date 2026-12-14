"""Eighth increment for arbitrary peg counts. See docs/en/offset-eight.md.

Python standard library for the enumeration. The four final exclusions
also need the CaDiCaL and Lean binaries used in verify-offset-local.py.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
seven = runpy.run_path(str(HERE / "verify-offset-seven.py"))
masks, inside, grouped, marked_matching = (
    seven[k] for k in ("masks", "inside", "grouped", "marked_matching"))


@cache
def image(perm, column):
    return sum(((column >> k) & 1) << i for i, k in enumerate(perm))


def canonical(holes):
    """Sort rows by the degrees of their pegs, permute ties, sort columns."""
    n = max(holes).bit_length()
    degree = [sum((v >> i) & 1 for v in holes) for i in range(n)]
    groups = {}
    for v in holes:
        signature = tuple(sorted(degree[i] for i in range(n) if v & (1 << i)))
        groups.setdefault(signature, []).append(v)
    ordered = sum((groups[key] for key in sorted(groups)), [])
    cols = [sum(((v >> i) & 1) << j for j, v in enumerate(ordered)) for i in range(n)]
    start = 0
    choices = []
    for key in sorted(groups):
        end = start + len(groups[key])
        choices.append(permutations(range(start, end)))
        start = end
    best = min(tuple(sorted(image(order, c) for c in cols))
               for order in (sum(parts, ()) for parts in product(*choices)))
    return tuple(sum(((c >> i) & 1) << j for j, c in enumerate(best))
                 for i in range(len(holes)))


@cache
def families(h):
    if not h:
        return [()]
    out = set()
    for holes in families(h - 1):
        n = max(holes, default=0).bit_length()
        for k in range(4):
            fresh = ((1 << (3 - k)) - 1) << n
            for old in masks(n, k):
                if old | fresh not in holes:
                    out.add(canonical((*holes, old | fresh)))
    return sorted(out)


def five():
    # In the eighth-increment case with h=5 and m+D=7, the
    # four-support count must be at least 13. See the graph argument.
    count = 0
    for holes in families(5):
        p = holes[0]
        for t in holes:
            p &= t
        allowed = set(holes) | {i | j for i, j in combinations(holes, 2)}
        for seq in grouped(holes, 13):
            if p.bit_count() != 2 or len(set(seq)) != 13 or set(seq) - allowed:
                raise ValueError((holes, seq))
            count += 1
    if count != 105:
        raise ValueError(count)
    print(count, "five-vacancy profiles, all on the common pair", flush=True)


@cache
def contained_pairs(s):
    vertices = [1 << i for i in range(s.bit_length()) if (s >> i) & 1]
    return tuple(i | j for i, j in combinations(vertices, 2))


def patterns(holes, pair):
    """Return forbidden sets of indices, using zero for an outside peg.

    The triple index Pi denotes a support Pi+x_i with x_i outside the
    union of the vacancies. The two x's may agree. Internal nonleaves
    can also play the role of extra pegs in the last pass.
    """
    vertices = [i for i in masks(max(holes).bit_length(), 1) if not i & pair]
    leaves = [i for i in vertices if pair | i in holes]
    extra = [0] + [i for i in vertices if i not in leaves]
    others = [t for t in holes if not inside(pair, t)]

    def clean(w):
        return not any(inside(t, w) for t in others)

    rows = []
    for i, j in combinations(leaves, 2):
        if clean(pair | i | j):
            rows.append(("two extensions", frozenset((pair | i | j, pair | i, pair | j))))
    for group in combinations(leaves, 3):
        if clean(pair | sum(group)):
            edges = {pair | i | j for i, j in combinations(group, 2)}
            for i in group:
                rows.append(("triangle", frozenset(edges | {pair | i})))
    for group in combinations(leaves, 4):
        if clean(pair | sum(group)):
            edges = {pair | i | j for i, j in combinations(group, 2)}
            for edge in sorted(edges):
                rows.append(("five edges", frozenset(edges - {edge})))
    for i, j in combinations(leaves, 2):
        for x, y in product(extra, repeat=2):
            if (x or y) and clean(pair | i | j | x | y):
                rows.append(("internal extension", frozenset(
                    (pair | i | j, pair | i | x, pair | j | y))))
    return rows


def six():
    totals = Counter()
    by_family = Counter()
    for holes in families(6):
        # If the missing pair is not internal there are at most six
        # internal supports by matching and at most six outside indices.
        options = [(p, 6 - sum(inside(p, t) for t in holes), patterns(holes, p))
                   for p in masks(max(holes).bit_length(), 2)]
        for seq in grouped(holes, 14):
            totals["profiles"] += 1
            used = set(seq)
            multiplicity = Counter(p for s in seq for p in contained_pairs(s))
            for p, room, rows in options:
                if len(seq) - multiplicity[p] > room:
                    continue
                if not marked_matching(holes, seq, p):
                    continue
                totals["marked"] += 1
                for name, subset in rows:
                    if subset <= used:
                        totals[name] += 1
                        if name == "internal extension":
                            by_family[holes] += 1
                        break
                else:
                    raise ValueError(("uncovered", holes, p, seq))
    print(dict(totals), flush=True)
    print("Internal extensions in", len(by_family), "families", flush=True)
    if (totals["profiles"], totals["marked"], totals["internal extension"],
            len(by_family)) != (480797, 428819, 858, 5):
        raise ValueError("unexpected profile counts")


def exclusions():
    pair = (0, 1)
    cases = [
        ("coincident extensions", 5, 2, [(2, 3), (2, 4), (3, 4)]),
        ("distinct extensions", 6, 2, [(2, 3), (2, 4), (3, 5)]),
        ("triangle with an extension", 6, 3, [(2, 3), (2, 4), (3, 4), (2, 5)]),
        ("five internal edges", 6, 4, [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]),
    ]
    for name, n, count, edges in cases:
        yield (name, n, [pair], [(*pair, i) for i in range(2, count + 2)],
               [(*pair, i, j) for i, j in edges], None)
    # In the distinct-extension test allow an arbitrary single missing
    # pair. The swap 0<->1 and simultaneous swaps 2<->3,4<->5 give
    # seven pair orbits. The first of these was already tested above.
    representatives = [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4), (2, 5), (4, 5)]
    covered = set()
    for omitted in representatives:
        for u, v in product((0, 1), repeat=2):
            covered.add(tuple(sorted(i ^ (u if i < 2 else v) for i in omitted)))
        if omitted != pair:
            yield (f"distinct extensions missing {omitted}", 6, [omitted],
                   [(0, 1, 2), (0, 1, 3)],
                   [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 5)], None)
    if covered != set(combinations(range(6), 2)):
        raise ValueError("missing pair orbit")


if __name__ == "__main__":
    sizes = [len(families(h)) for h in range(7)]
    if sizes != [1, 1, 3, 12, 66, 445, 4279]:
        raise ValueError(sizes)
    if {canonical(h) for h in seven["families"](0, 5)} != set(families(5)):
        raise ValueError("different five-vacancy families")
    print("Family sizes", sizes, flush=True)
    five()
    six()
    seven["six"]["local"]["verify"](exclusions())
