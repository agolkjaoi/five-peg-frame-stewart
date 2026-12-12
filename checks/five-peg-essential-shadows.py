"""Bound 3*w1 + 2*w2 + w3 by projecting onto the five four-peg subsets.

The argument and the local move-order encoding are described in
docs/en/general-peg-short-trips.md. No integer optimization solver is needed.
"""

import argparse
import itertools
import runpy
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path


profiles = runpy.run_path(str(Path(__file__).with_name("essential-profiles.py")))


@lru_cache(None)
def four_peg_type(missing, empty):
    """Relabel incident vertices into four slots, preserving both label sets."""
    vertices = sorted(set().union(*missing, *empty))

    def relabel(edges, mapping):
        return tuple(sorted(tuple(sorted(mapping[x] for x in edge)) for edge in edges))

    forms = []
    for images in itertools.permutations(range(4), len(vertices)):
        mapping = dict(zip(vertices, images))
        forms.append((relabel(missing, mapping), relabel(empty, mapping)))
    return min(forms)


def restrictions(bound):
    cases = set()
    for deficit in range(61 - bound):
        for missing, empty in profiles["defect_orbits"](5, deficit + 1):
            required = bound + 1 - 50 + len(missing) + 2 * len(empty)
            if deficit <= 2 and required > len(missing) + 2 * len(empty):
                continue  # The first three offsets exclude this surplus.
            guards = [pair for pair in missing if pair not in empty]
            choices = [sorted(set(range(5)).difference(pair)) for pair in guards]
            for extra in itertools.product(*choices):
                boards = []
                for omitted in range(5):
                    local_missing = tuple(pair for pair in missing if omitted not in pair)
                    lost = [pair for pair, peg in zip(guards, extra) if peg == omitted]
                    local_empty = tuple(sorted([s for s in empty if omitted not in s] + lost))
                    boards.append(four_peg_type(local_missing, local_empty))
                cases.add((required, tuple(sorted(boards))))
    return cases


def initial_cap(local):
    missing, empty = local
    # The supporting line gives 26 and the cap-three stack bound gives 13.
    return min(len(missing) + 2 * len(empty), 3 + len(empty))


def verify_four_peg_caps(limit, solver, conflicts, certify):
    """The number of missing singles plus unused triples is hereditary."""
    pairs = list(itertools.combinations(range(4), 2))
    triples = list(itertools.combinations(range(4), 3))
    cases = set()
    for s in range(min(limit, len(pairs)) + 1):
        for missing in itertools.combinations(pairs, s):
            for h in range(min(limit - s, len(triples)) + 1):
                for unused_triples in itertools.combinations(triples, h):
                    for size in range(s + 1):
                        for unused_pairs in itertools.combinations(missing, size):
                            cases.add(four_peg_type(missing, unused_pairs + unused_triples))
    for missing, empty in sorted(cases):
        if profiles["solve"](4, missing, empty, solver, conflicts,
                             three_count=len(empty) + 1, certify=certify, free_order=True) != 20:
            raise SystemExit(f"Unresolved four-peg type: {missing}, {empty}")
    print(f"Verified the ten-disk cap in all {len(cases)} four-peg types "
          f"with at most {limit} missing singles and unused triples combined.")


def verify(bound, solver, conflicts, certify):
    cases = restrictions(bound)
    count = len(cases)
    caps = {local: initial_cap(local) for _, boards in cases for local in boards}
    tried = set()
    proved = 0
    while True:
        cases = {(required, boards) for required, boards in cases
                 if sum(caps[local] for local in boards) >= required}
        if not cases:
            print(f"Verified credit <= {bound} for five pegs. "
                  f"Excluded {count} projection patterns with {proved} additional local bounds.")
            return
        demand = Counter(local for _, boards in cases for local in set(boards)
                         if local not in tried and caps[local] > len(local[1]))
        if not demand:
            raise SystemExit(f"{len(cases)} projection patterns remain")
        # This choice affects runtime only. A cap is strengthened solely
        # when the corresponding four-peg formula is unsatisfiable.
        local = max(demand, key=lambda a: (demand[a] / (1 + len(a[1]))**1.5, -len(a[0]), a))
        tried.add(local)
        missing, empty = local
        result = profiles["solve"](4, missing, empty, solver, conflicts,
                                   three_count=len(empty) + 1, certify=certify, free_order=True)
        if result == 20:
            caps[local] = len(empty)
            proved += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--credit", type=int, choices=range(50, 61), help="upper bound on the five-peg move-count credit")
    group.add_argument("--four-cap", type=int, choices=range(11),
                       help="verify the four-peg ten-disk cap through this many missing singles and unused triples")
    parser.add_argument("--certify", action="store_true", help="check every new local bound using Lean LRAT")
    parser.add_argument("--conflicts", type=int, default=180000, help="per local SAT query, 0 for unlimited")
    args = parser.parse_args()
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    solver = str(Path(prefix) / "bin" / "cadical")
    if args.four_cap is not None:
        verify_four_peg_caps(args.four_cap, solver, args.conflicts, args.certify)
    else:
        verify(args.credit, solver, args.conflicts, args.certify)
