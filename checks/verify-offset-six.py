"""The sixth increment for arbitrary peg counts. See docs/en/offset-six.md.

This script checks the integer counts for 0 to 4 vacant triples and the
five local Boolean exclusions. Also run clear-pairs.c for the local cap.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "verify-offset-five.py"))
local = runpy.run_path(str(HERE / "verify-offset-local.py"))
families, masks, inside = (base[key] for key in ("families", "masks", "inside"))


def high_counts(holes):
    """Enumerate every multiset attaining size 2h+2 under the local caps.

    The internal support is a four-set, or a triple for a disk that
    additionally visits a peg outside the union of all vacant triples.
    """
    n = max(holes, default=0).bit_length()

    def count(v):
        return sum(inside(t, v) for t in holes)

    internal = [s for s in masks(n, 4) if count(s)]
    supports = internal + list(holes)
    targets = [[] for _ in supports]
    room = []

    def add(indices, capacity):
        for i in indices:
            targets[i].append(len(room))
        room.append(capacity)

    for i, s in enumerate(supports):
        if s in holes:
            add([i], 1)
        else:
            add([i], count(s))
            for j, t in enumerate(supports):
                if t in holes and inside(t, s):
                    add([i, j], count(s))
    for v in masks(n, 5):
        add([i for i, s in enumerate(internal) if inside(s, v)], count(v))

    # A nondecreasing sequence of indices represents a multiset exactly once.
    def extend(prefix, start, need):
        if need == 0:
            yield tuple(supports[i] for i in prefix)
            return
        for i in range(start, len(supports)):
            if all(room[k] > 0 for k in targets[i]):
                for k in targets[i]:
                    room[k] -= 1
                yield from extend(prefix + [i], i, need - 1)
                for k in targets[i]:
                    room[k] += 1

    yield from extend([], 0, 2 * len(holes) + 2)


def counts():
    for h in range(5):
        cases = families(0, h)
        special = 0
        for holes in cases:
            for profile in high_counts(holes):
                # The only way to attain the target has a common pair,
                # every outside class and every pairwise union used once.
                common = holes[0]
                for t in holes:
                    common &= t
                expected = list(holes) + [s | t for s, t in combinations(holes, 2)]
                if h != 4 or common.bit_count() != 2 or Counter(profile) != Counter(expected):
                    raise ValueError((holes, profile))
                special += 1
        if special != int(h == 4):
            raise ValueError((h, special))
        print(f"{h} vacant triples, {len(cases)} families, {special} extremal profiles", flush=True)


def exclusions():
    p = (0, 1)
    triples = [(*p, i) for i in range(2, 5)]
    internal = [(*p, i, j) for i, j in combinations(range(2, 5), 2)]
    yield "owner uses a leaf", 5, [p], triples, internal, (p, triples[0])
    # External pair owner, on the same or a different peg than the
    # candidate with internal part 012. Drop the 02 and 12 singles.
    for case in local["rows"]():
        if case[0].startswith("external owner,"):
            yield case
    for n in (5, 6):
        supports = [(*p, 2, 3), (*p, 2, 4), (*p, 3, n - 1)]
        yield f"return on the pair, {n} pegs", n, [p], triples[:2], supports, (p, p)


if __name__ == "__main__":
    counts()
    cases = list(exclusions())
    if len(cases) != 5:
        raise ValueError("missing local cases")
    local["verify"](cases)
