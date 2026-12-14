"""Exact certificates for the fourth and fifth essential-path increments.

python checks/verify-offset-five.py            # Python standard library only
python checks/verify-offset-five.py --generate # also needs SciPy, NumPy
python checks/verify-offset-five.py --six     # also check the 14-peg reduction

A solver only suggests weights and integer splits. check() rebuilds every
inequality, checks the weights by integer arithmetic, and follows both sides
of every split. See docs/en/offset-five.md for the combinatorial proof.
"""
import argparse
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import lcm
from pathlib import Path

FILE = Path(__file__).with_name("offset-five.json")
SIX = Path(__file__).with_name("offset-six-reduction.json")


def masks(n, k):
    for vertices in combinations(range(n), k):
        yield sum(1 << i for i in vertices)


def inside(a, b):
    return a & b == a


def canonical(edges):
    """Permute defects of each size, then sort the vertex incidence masks."""
    pairs = sum(e.bit_count() == 2 for e in edges)
    ordered = sorted(edges, key=int.bit_count)
    columns = [sum(1 << i for i, e in enumerate(ordered) if e >> j & 1)
               for j in range(max(edges).bit_length())]

    def reorder(perm):
        return tuple(sorted(sum(1 << i for i, k in enumerate(perm) if c >> k & 1)
                            for c in columns))

    best = min(reorder(a + b) for a in permutations(range(pairs))
               for b in permutations(range(pairs, len(edges))))
    return tuple(sum(1 << j for j, col in enumerate(best) if col >> i & 1)
                 for i in range(len(edges)))


@cache
def families(pairs, triples):
    if pairs + triples == 0:
        return [()]
    width = 3 if triples else 2
    smaller = families(pairs, triples - 1) if triples else families(pairs - 1, 0)
    cases = set()
    for edges in smaller:
        n = max(edges, default=0).bit_length()
        for k in range(min(n, width) + 1):
            new = ((1 << (width - k)) - 1) << n
            for old in masks(n, k):
                if (old | new) not in edges:
                    cases.add(canonical((*edges, old | new)))
    return sorted(cases)


def peg_bound(holes):
    """At most one outside peg per occupied outside class.

    For each subset of occupied outside pairs, count the possible
    outside triples. A filled triple with two missing pairs excludes
    both of its outside pair classes by the fork constraint.
    """
    pairs = [e for e in holes if e.bit_count() == 2]
    triples = len(holes) - len(pairs)
    cores = {a | b for a, b in combinations(pairs, 2) if a & b and a | b not in holes}
    forks = {c for c in cores if sum(inside(e, c) for e in pairs) == 2}
    best = 0
    for k in range(len(pairs) + 1):
        for chosen in combinations(pairs, k):
            blocked = sum(any(inside(e, c) for e in chosen) for c in forks)
            best = max(best, k + triples + len(cores) - blocked)
    return max(holes).bit_length() + min(11, best)


def inequalities(holes, extra=False):
    n = max(holes).bit_length()
    r = len(holes)
    # In the extra r=4 case at least one missing pair is unowned.
    # A violation of the slope-four line then needs ten candidates.
    target = 2 * r + 1 + int(extra)
    missing = [e for e in holes if e.bit_count() == 2]

    def defects(v):
        return [e for e in holes if inside(e, v)]

    # A variable records the exact support inside the defect union and
    # whether one further peg is used. Every variable is a nonnegative integer.
    variables = []
    regions = []
    for k in range(2, 6):
        for v in masks(n, k):
            local = defects(v)
            if not local:
                continue
            regions.append((v, k, len(local)))
            core = 0
            for e in local:
                core |= e
            if k > 4 or k > core.bit_count() + 1:
                continue
            if k == 4 and len(local) == 2 and not (local[0] & local[1]):
                continue
            variables.append((v, False))
            if k < 4 and core == v:
                variables.append((v, True))

    rows = {}

    def put(indices, bound):
        # Repeated indices are coefficients, not a set union.
        row = tuple(sorted(indices))
        if row:
            rows[row] = min(bound, rows.get(row, bound))

    # At most one outside peg per outside class. Use the five-peg cap.
    for v, k, count in regions:
        inner = [i for i, (w, out) in enumerate(variables) if not out and inside(w, v)]
        outer = [i for i, (w, out) in enumerate(variables) if out and inside(w, v)]
        for selected in combinations(outer, min(5 - k, len(outer))):
            put(inner + list(selected), count)

    # A four-peg support carrying all its holes on a triple C occurs at
    # most once. Two fourth pegs require another defect in the union.
    for core in masks(n, 3):
        count = len(defects(core))
        group = []
        for i, (w, out) in enumerate(variables):
            if (inside(core, w) and w.bit_count() + out == 4
                    and len(defects(w)) == count):
                group.append((i, w))
                put([i], 1)
        clique = True
        for (i, u), (j, v) in combinations(group, 2):
            if len(defects(u | v)) == count:
                put([i, j], 1)
            else:
                clique = False
        if clique:
            put([i for i, _ in group], 1)
        if core in holes or count != 2:
            continue
        # C has just two adjacent missing pairs and a filled triple.
        # If C+x is present it excludes every other token on C plus at
        # most one outside peg. In its absence these total at most two.
        for i, _ in group:
            others = [j for j, (w, out) in enumerate(variables) if j != i and inside(w, core)]
            put([i, i] + others, 2)

    # The Lean injection on fully marked supports into vacant marked triples.
    marked = [e for e in holes if e.bit_count() == 3 and len(defects(e)) == 1]
    for k in range(len(marked) + 1):
        for part in combinations(marked, k):
            put([i for i, (w, _) in enumerate(variables)
                 if all(e in part for e in defects(w))], k)

    for v, k, count in regions:
        local = defects(v)
        if k == 4 and count <= 3 and all(e.bit_count() == 2 for e in local):
            put([i for i, var in enumerate(variables) if var == (v, False)], 1)

    # For r=4 in the main proof, and for r=5 at offset six, every
    # missing pair has a two-move owner. Retain all of these owners.
    if extra:
        # For four edges of a star there are at most ten candidates
        # using all four pegs of their support (4 internal, 6 external).
        # If there is no smaller support, all four pairs are unowned,
        # requiring at least thirteen candidates. Retain a smaller one.
        if len(missing) == 4 and missing[0] & missing[1] & missing[2] & missing[3]:
            put([i for i, (v, out) in enumerate(variables) if v.bit_count() + out == 4],
                target - 1)
    elif r >= 4:
        for k in range(1, len(missing) + 1):
            for part in combinations(missing, k):
                put([i for i, (v, out) in enumerate(variables)
                     if v.bit_count() + out > 3 or not any(inside(e, v) for e in part)],
                    target - k)

        def exclude_external_owner(e, index, threshold):
            # If variable index reaches threshold, the pair owner must
            # occur on an internal support with two or three vertices.
            impossible = [j for j, (w, out) in enumerate(variables)
                          if out or w.bit_count() > 3 or not inside(e, w)]
            put(impossible + [index], target + threshold - 1)

        for i, (v, out) in enumerate(variables):
            pairs = [e for e in missing if inside(e, v)]
            if out and v.bit_count() == 3:
                for e in pairs:
                    exclude_external_owner(e, i, 1)
            if v.bit_count() != 4 or len(pairs) != 2 or not pairs[0] & pairs[1]:
                continue
            triples = [e for e in defects(v) if e.bit_count() == 3]
            if (len(triples) == 1 and triples[0] != (pairs[0] | pairs[1])
                    and any(inside(e, triples[0]) for e in pairs)):
                # The "three on four" exclusion caps this variable at 2.
                # Only then does the threshold give X <= 1 + I_e.
                put([i], 2)
                for e in pairs:
                    exclude_external_owner(e, i, 2)

    if r == 5:
        # A board reduced to the defect union plus the outside pegs
        # cannot have 15 or more pegs unless at least 15-n candidates
        # use outside pegs. Each candidate uses at most one.
        put([i for i, (_, out) in enumerate(variables) if not out], target + n - 15)

    return len(variables), sorted(rows.items()), target


def higher(rows, index, amount):
    return [(row, b - row.count(index) * amount) for row, b in rows]


def generate(n, rows, target):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    if any(bound < 0 for _, bound in rows):
        return None
    rid, col = [], []
    for j, (row, _) in enumerate(rows):
        rid.extend([j] * len(row))
        col.extend(row)
    mat = csr_matrix((np.ones(len(rid)), (rid, col)), shape=(len(rows), n))
    opt = linprog(-np.ones(n), A_ub=mat, b_ub=[b for _, b in rows], method="highs")
    if not opt.success:
        raise ValueError(opt.message)
    if -opt.fun < target - 1e-7:
        ys = [(j, Fraction(-float(y)).limit_denominator(1000000))
              for j, y in enumerate(opt.ineqlin.marginals) if y < -1e-9]
        denom = lcm(*(y.denominator for _, y in ys))
        return [[j, int(y * denom)] for j, y in ys]
    i = max(range(n), key=lambda j: abs(round(opt.x[j]) - opt.x[j]))
    if abs(opt.x[i] - round(opt.x[i])) < 1e-7:
        raise ValueError(("integer solution", n, target, opt.x))
    k = int(opt.x[i]) + 1
    lo = generate(n, rows + [((i,), k - 1)], target)
    hi = generate(n, higher(rows, i, k), target - k)
    return {"i": i, "k": k, "lo": lo, "hi": hi}


def require(ok):
    if not ok:
        raise ValueError("invalid certificate")


def check(n, rows, target, tree, stats):
    if tree is None:
        require(any(bound < 0 for _, bound in rows))
        stats["negative"] += 1
    elif isinstance(tree, list):
        # A nonnegative integer combination bounds every column below
        # by the smallest coefficient. All variables are nonnegative.
        coeff = [0] * n
        bound = 0
        for j, multiplier in tree:
            require(type(j) is int and 0 <= j < len(rows))
            require(type(multiplier) is int and multiplier > 0)
            row, rhs = rows[j]
            bound += multiplier * rhs
            for i in row:
                coeff[i] += multiplier
        require(min(coeff) > 0 and bound < min(coeff) * target)
        stats["weighted"] += 1
    else:
        # Either x_i < k, or write x_i = k + y with y >= 0.
        i, k = tree["i"], tree["k"]
        require(type(i) is int and 0 <= i < n and type(k) is int and k > 0)
        stats["splits"] += 1
        check(n, rows + [((i,), k - 1)], target, tree["lo"], stats)
        check(n, higher(rows, i, k), target - k, tree["hi"], stats)


def save(path, data):
    lines = [json.dumps(key) + ":" + json.dumps(tree, separators=(",", ":"))
             for key, tree in data.items()]
    path.write_text("{\n" + ",\n".join(lines) + "\n}\n", encoding="ascii")


def six_reduction(regenerate):
    data = {} if regenerate else json.loads(SIX.read_text(encoding="ascii"))
    stats = Counter()
    seen = set()
    small = 0
    for m in range(1, 6):
        for holes in families(m, 5 - m):
            if peg_bound(holes) <= 14:
                small += 1
                continue
            key = ",".join(map(str, holes))
            require(key not in seen)
            seen.add(key)
            task = inequalities(holes)
            if regenerate:
                data[key] = generate(*task)
            check(*task, data[key], stats)
    require(seen == set(data))
    if regenerate:
        save(SIX, data)
    print("Offset six:", small, "by peg count,", len(seen), "by certificates.", dict(stats))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--six", action="store_true")
    args = parser.parse_args()
    data = {} if args.generate else json.loads(FILE.read_text(encoding="ascii"))
    stats = Counter()
    seen = set()
    for r, extra in [(1, False), (2, False), (3, False), (4, False), (4, True)]:
        if extra:
            print("Additional case with at least one unowned pair", flush=True)
        for m in range(1, r + 1):
            cases = families(m, r - m)
            for holes in cases:
                key = ("extra:" if extra else "") + ",".join(map(str, holes))
                require(key not in seen)
                seen.add(key)
                task = inequalities(holes, extra)
                if args.generate:
                    data[key] = generate(*task)
                check(*task, data[key], stats)
            print(f"r={r}, missing pairs={m}, verified {len(cases)} families", flush=True)
        if r == 4 and not extra:
            print("Main proof:", len(seen), "families.", dict(stats))
    require(seen == set(data))
    if args.generate:
        save(FILE, data)
    print("Verified", len(seen), "cases including the extension.", dict(stats))
    if args.six:
        six_reduction(args.generate)


if __name__ == "__main__":
    main()
