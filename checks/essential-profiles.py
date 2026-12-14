"""Test short essential paths at a fixed offset beyond the cubic boundary.

Disk sizes and all event times are variables. A satisfying assignment is
independently replayed as a sequence of ordinary Hanoi moves. See the proof
in docs/en/general-peg-short-trips.md for the reduction to these profiles.
"""

import argparse
import itertools
import subprocess
import tempfile
from pathlib import Path


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []
        self.true = self.variable()
        self.add(self.true)

    def variable(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        self.clauses.append(literals)

    def one_of(self, count):
        if count == 1:
            return [self.true]
        choices = [self.variable() for _ in range(count)]
        self.add(*choices)
        # A sequential counter enforces at most one choice.
        previous = -self.true
        for literal in choices[:-1]:
            seen = self.variable()
            self.add(-literal, seen)
            self.add(-previous, seen)
            self.add(-previous, -literal)
            previous = seen
        self.add(-previous, -choices[-1])
        return choices

    def union(self, choices):
        if not choices:
            return -self.true
        if len(choices) == 1:
            return choices[0]
        literal = self.variable()
        self.add(-literal, *choices)
        for choice in choices:
            self.add(-choice, literal)
        return literal

    def order(self, size):
        before = [[None] * size for _ in range(size)]
        for a, b in itertools.combinations(range(size), 2):
            literal = self.variable()
            before[a][b], before[b][a] = literal, -literal
        for a, b, c in itertools.combinations(range(size), 3):
            self.add(-before[a][b], -before[b][c], before[a][c])
            self.add(before[a][b], before[b][c], -before[a][c])
        return before

    def write(self, path):
        with path.open("w", encoding="ascii") as output:
            print("p cnf", self.variables, len(self.clauses), file=output)
            for clause in self.clauses:
                print(*clause, 0, file=output)


def edge(a, b):
    return tuple(sorted((a, b)))


def routes_on(pegs, moves, required):
    for word in itertools.product(pegs, repeat=moves + 1):
        if required.issubset(word) and all(a != b for a, b in zip(word, word[1:])):
            yield word


def interchangeable(a, b, missing, empty, supports):
    """Test the transposition of two peg names in the specified problem."""
    def swap(label):
        return tuple(sorted(b if x == a else a if x == b else x for x in label))

    return (all(swap(label) in missing for label in missing)
            and all(swap(label) in empty for label in empty)
            and all(swap(label) == tuple(sorted(label)) for label in supports))


def make_problem(pegs, missing_singles, empty_labels, supports=None, three_count=None,
                 free_order=False, local_caps=False, *, all_directions=False):
    pairs = list(itertools.combinations(range(pegs), 2))
    triples = list(itertools.combinations(range(pegs), 3))
    routes = []
    singles = {}
    # Transpositions preserving both defect families generate a full
    # symmetric group on each class of interchangeable pegs. Sort
    # just those classes in their relative singleton order.
    for pair in pairs:
        if pair not in missing_singles:
            singles[pair] = len(routes)
            allow_reverse = all_directions or (free_order and not interchangeable(
                *pair, missing_singles, empty_labels, supports or ()))
            routes.append([pair, pair[::-1]] if allow_reverse else [pair])
    triple_owners = {}
    for triple in triples:
        if triple in empty_labels:
            continue
        triple_owners[triple] = len(routes)
        if not all_directions and all(pair in singles for pair in itertools.combinations(triple, 2)):
            # With all three singles, the initial peg precedes the final
            # peg in their topological order.
            routes.append([w for w in itertools.permutations(triple)
                           if (w[0], w[2]) in routes[singles[edge(w[0], w[2])]]])
        else:
            routes.append(list(itertools.permutations(triple)))
    owners = singles.copy()
    for pair in missing_singles:
        if pair not in empty_labels:
            owners[pair] = len(routes)
            routes.append([w for w in routes_on(range(pegs), 2, set(pair))
                           if any(edge(a, b) == pair for a, b in zip(w, w[1:]))])
    # An intact four-set already contains the ten disks of length 14
    # at the cubic boundary. A three-mover wholly contained there
    # would violate the known four-peg lower bound of 18 at eleven disks.
    defects = [set(s) for s in (*missing_singles, *empty_labels)]
    # Four-peg runs establish the base lower bound without using it.
    intact = [set(s) for s in itertools.combinations(range(pegs), 4)
              if not all_directions and pegs > 4 and not any(bad.issubset(s) for bad in defects)]
    number = len(missing_singles) + 2 * len(empty_labels) + 1 if three_count is None else three_count
    expensive = []
    for index in range(number):
        expensive.append(len(routes))
        support = supports[index] if supports else None
        vertices = support if support else range(pegs)
        routes.append([w for w in routes_on(vertices, 3, set(support or ()))
                       if not any(group.issuperset(w) for group in intact)])

    formula = Formula()
    if any(not words for words in routes):
        # A required disk has no itinerary once the intact-board rule
        # or an explicit support has been applied.
        formula.add(-formula.true)
        return formula, routes, [], [], [], []
    choices = [formula.one_of(len(words)) for words in routes]
    events = []
    length = 0
    for words in routes:
        moves = len(words[0]) - 1
        events.append(list(range(length, length + moves)))
        length += moves
    earlier = formula.order(length)
    smaller = formula.order(len(routes))
    if not supports:
        for a, b in zip(expensive, expensive[1:]):
            formula.add(smaller[a][b])

    positions, touched = [], []
    for d, words in enumerate(routes):
        for first, second in zip(events[d], events[d][1:]):
            formula.add(earlier[first][second])
        positions.append([[formula.union([bit for bit, w in zip(choices[d], words) if w[i] == peg])
                           for peg in range(pegs)] for i in range(len(events[d]) + 1)])
        touched.append([[formula.union([bit for bit, w in zip(choices[d], words) if peg in w[i:i+2]])
                         for peg in range(pegs)] for i in range(len(events[d]))])
        for bit, word in zip(choices[d], words):
            for a, b in zip(word, word[1:]):
                owner = owners.get(edge(a, b))
                if owner is not None and owner != d:
                    formula.add(-bit, smaller[d][owner])

    if local_caps:
        # The certified ten-disk table is hereditary in the number of
        # missing singles plus missing triples. A pair owner that uses
        # a fifth peg contributes no disk to this projection.
        missing_triples = [label for label in empty_labels if len(label) == 3]
        guards = [owners[pair] for pair in missing_singles if pair in owners]
        for vertices in itertools.combinations(range(pegs), 4):
            group = set(vertices)
            holes = sum(group.issuperset(label) for label in (*missing_singles, *missing_triples))
            if holes > 4:
                continue
            counted = []
            for disk in [*expensive, *guards]:
                fits = [bit for bit, word in zip(choices[disk], routes[disk]) if group.issuperset(word)]
                if fits:
                    counted.append(formula.union(fits))
            for excess in itertools.combinations(counted, holes + 1):
                formula.add(*(-bit for bit in excess))

    # On each filled triangle the five events alternate. Direct clauses
    # save the solver from re-deriving this on every triangle.
    for triple, d in (() if all_directions else triple_owners.items()):
        if all(pair in singles for pair in itertools.combinations(triple, 2)):
            for bit, (a, b, c) in zip(choices[d], routes[d]):
                incident = [singles[edge(b, c)], singles[edge(a, c)], singles[edge(a, b)]]
                chain = [events[incident[0]][0], events[d][0], events[incident[1]][0],
                         events[d][1], events[incident[2]][0]]
                for first, second in zip(chain, chain[1:]):
                    formula.add(-bit, earlier[first][second])
                for single in incident:
                    formula.add(-bit, smaller[d][single])
                if free_order:
                    ac = incident[1]
                    orientation = routes[ac].index((a, c))
                    formula.add(-bit, choices[ac][orientation])

    # An arriving singleton cannot arrive before a departing singleton
    # leaves the same peg.
    for first in (() if all_directions else singles.values()):
        for second in singles.values():
            if first == second:
                continue
            for first_bit, (_, b) in zip(choices[first], routes[first]):
                for second_bit, (c, _) in zip(choices[second], routes[second]):
                    if b == c:
                        order = earlier[events[second][0]][events[first][0]]
                        if first_bit == second_bit == formula.true:
                            formula.add(order)
                        else:
                            formula.add(-first_bit, -second_bit, order)

    for d, steps in enumerate(events):
        for j, event in enumerate(steps):
            for other, itinerary in enumerate(events):
                if d == other:
                    continue
                for i, stage in enumerate(positions[other]):
                    outside = []
                    if i > 0:
                        outside.append(earlier[event][itinerary[i-1]])
                    if i < len(itinerary):
                        outside.append(earlier[itinerary[i]][event])
                    for peg, location in enumerate(stage):
                        endpoint = touched[d][j][peg]
                        if location != -formula.true and endpoint != -formula.true:
                            formula.add(-smaller[other][d], -location, -endpoint, *outside)
    return formula, routes, choices, events, earlier, smaller


def replay(problem, assignment):
    _, routes, choices, events, earlier, smaller = problem
    words = [next(w for w, bit in zip(options, bits) if bit in assignment)
             for options, bits in zip(routes, choices)]
    board = [w[0] for w in words]
    sizes = [sum(bit in assignment for bit in row if bit is not None) for row in smaller]
    chronological = sorted((sum(bit in assignment for bit in earlier[event] if bit is not None),
                            d, j) for d, seq in enumerate(events) for j, event in enumerate(seq))
    moves = []
    for _, d, j in reversed(chronological):
        a, b = words[d][j:j+2]
        assert a != b and board[d] == a
        # A larger row count means the disk is smaller.
        assert all(peg not in (a, b) for i, peg in enumerate(board) if sizes[i] > sizes[d])
        board[d] = b
        moves.append((sizes[d], a, b))
    assert sorted(sizes) == list(range(len(words)))
    return moves


def solve(pegs, missing_singles, empty_labels, solver, conflicts, supports=None,
          three_count=None, certify=False, free_order=False, local_caps=False):
    problem = make_problem(pegs, missing_singles, empty_labels, supports, three_count, free_order, local_caps)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "profile.cnf"
        problem[0].write(path)
        args = [solver, "-q"]
        if conflicts:
            args += ["-c", str(conflicts)]
        certificate = Path(temp) / "profile.lrat"
        command = [*args, "--lrat", str(path), str(certificate)] if certify else [*args, str(path)]
        result = subprocess.run(command, capture_output=True, text=True)
        if certify and result.returncode == 20:
            checker = Path(__file__).with_name("CheckEssentialLRAT.lean").resolve()
            subprocess.run(["lean", "--run", str(checker), str(path), str(certificate)], check=True)
    if result.returncode == 10:
        assignment = {int(lit) for line in result.stdout.splitlines() if line.startswith("v ")
                      for lit in line[2:].split()}
        print("SAT", pegs, missing_singles, empty_labels, replay(problem, assignment), flush=True)
    elif result.returncode == 20:
        print("UNSAT", pegs, missing_singles, empty_labels, "LRAT verified" if certify else "", flush=True)
    elif result.returncode == 0 and "UNKNOWN" in result.stdout:
        print("UNKNOWN", pegs, missing_singles, empty_labels, flush=True)
    else:
        raise RuntimeError(result.stderr or result.stdout)
    return result.returncode


def profiles(pegs, offset, missing_count=None):
    pairs = tuple(itertools.combinations(range(pegs), 2))
    triples = tuple(itertools.combinations(range(pegs), 3))
    for d1 in range(offset):
        if missing_count is not None and d1 != missing_count:
            continue
        d2 = offset-1-d1
        for missing in itertools.combinations(pairs, d1):
            for empty in itertools.combinations(missing + triples, d2):
                yield missing, empty


def small_board_orbits(pegs, offset, missing_count):
    pairs = tuple(itertools.combinations(range(pegs), 2))
    triples = tuple(itertools.combinations(range(pegs), 3))
    maps = [{edge: tuple(sorted(order[x] for x in edge)) for edge in (*pairs, *triples)}
            for order in itertools.permutations(range(pegs))]

    def image(labels, mapping):
        return tuple(sorted(mapping[label] for label in labels))

    for count in range(offset):
        if missing_count is not None and count != missing_count:
            continue
        seen_pairs = set()
        for missing in itertools.combinations(pairs, count):
            if missing in seen_pairs:
                continue
            images = [image(missing, mapping) for mapping in maps]
            seen_pairs.update(images)
            stabilizer = [mapping for mapping, moved in zip(maps, images) if moved == missing]
            seen_empty = set()
            for empty in itertools.combinations(sorted(missing + triples), offset-1-count):
                if empty in seen_empty:
                    continue
                seen_empty.update(image(empty, mapping) for mapping in stabilizer)
                yield missing, empty


def defect_orbits(pegs, offset, missing_count=None):
    """A colored hypergraph is determined by its vertex membership
    vectors up to reordering edges of the same color."""
    # With many defects and few pegs, permuting the peg names is cheaper.
    if pegs <= 6 and offset >= 4:
        yield from small_board_orbits(pegs, offset, missing_count)
        return
    seen = set()
    for missing, empty in profiles(min(pegs, 3*(offset-1)), offset, missing_count):
        keys = []
        for left in itertools.permutations(missing):
            for right in itertools.permutations(empty):
                edges = left + right
                keys.append(tuple(sorted(tuple(i for i, s in enumerate(edges) if v in s)
                                         for v in range(pegs))))
        key = len(missing), min(keys)
        if key not in seen:
            seen.add(key)
            yield missing, empty


def local_obstructions(pegs):
    """Small-board obstructions used in the support arguments.

    Empty pair labels deliberately omit their two-move owners. The rows
    remain necessary restrictions even when an omitted owner exists on
    the original board.
    """
    pair, adjacent = (0, 1), (0, 2)
    core = (0, 1, 2)
    if pegs == 3:
        yield (), (), None, 1
    if pegs == 4:
        yield (pair,), (pair,), [(*core, 3)], 1
        yield (pair,), (), None, 1
        yield (pair,), (pair,), None, 2
        disjoint = (pair, (2, 3))
        yield disjoint, disjoint, [(*core, 3)], 1
    if pegs == 5:
        yield (), (core,), None, 2
        both = (pair, adjacent)
        yield both, both, [(*core, 3), (*core, 4)], 2
        yield both, both, [(*core, 3), (*pair, 4)], 2
        yield (pair,), (pair, core), [(*core, 3), (*core, 4)], 2


def common_triple_cases():
    # Globally sort the singleton arrows. Try all positions of the
    # three common pegs in that topological order.
    for core in itertools.combinations(range(5), 3):
        pairs = tuple(itertools.combinations(core, 2))
        supports = [(*core, x) for x in range(5) if x not in core]
        yield pairs, (*pairs, core), supports, 2


def triangle_free_cases(pegs):
    first, second = (0, 1, 2), (0, 1, 3)
    core = (0, 1, 2, 3)
    if pegs == 5:
        yield (), (first, (0, 3, 4)), [(*first, 3), (*first, 4)], 2
        for supports in [[core, core, (*first, 4)], [core, first, (*second, 4)],
                         [core, (*first, 4), (*second, 4)]]:
            yield (), (first, second), supports, 3
    elif pegs == 6:
        holes = (first, second, (2, 4, 5), (3, 4, 5))
        yield (), holes, [core, (*first, 4), (*second, 5)], 3


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pegs", type=int, choices=range(3, 13))
    parser.add_argument("defect", help="peg labels of a single defect, 'all' for an offset, 'local' for the small-board obstructions, 'outside' for the common-triple restriction, or 'triples' for the triangle-free case")
    parser.add_argument("--offset", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--missing-count", type=int, help="select a fixed number of pairs without singles")
    parser.add_argument("--solver", help="CaDiCaL executable, defaults to the project's Lean toolchain")
    parser.add_argument("--conflicts", type=int, default=0)
    parser.add_argument("--certify", action="store_true", help="independently verify each UNSAT result with Lean's LRAT checker")
    parser.add_argument("--up-to-relabeling", action="store_true",
                        help="enumerate defect patterns up to peg permutations and solve for the singleton orientations")
    parser.add_argument("--local-caps", action="store_true",
                        help="use the certified four-peg ten-disk table through four missing singles and triples")
    parser.add_argument("--supports", help="exact peg sets of the three-move disks, separated by commas")
    options = parser.parse_args()
    special = options.defect in ("local", "outside", "triples")
    if options.local_caps and (options.pegs < 5 or special):
        parser.error("local caps apply to the larger-board searches")
    if options.pegs == 3 and options.defect != "local":
        parser.error("the three-peg run checks the intact triangle")
    if options.defect == "triples":
        if options.pegs not in (5, 6) or options.missing_count is not None or options.supports:
            parser.error("triangle-free obstructions have preset supports on five or six pegs")
        cases = triangle_free_cases(options.pegs)
    elif options.defect == "outside":
        if options.pegs != 5 or options.missing_count is not None or options.supports:
            parser.error("the common-triple test has preset supports on five pegs")
        cases = common_triple_cases()
    elif options.defect == "local":
        if options.pegs not in (3, 4, 5) or options.missing_count is not None or options.supports:
            parser.error("local obstructions have preset profiles on three to five pegs")
        cases = local_obstructions(options.pegs)
    elif options.defect == "all":
        if options.offset == 1 and options.pegs != 4:
            parser.error("the offset-one reduction uses the four-peg board")
        missing_count = options.missing_count
        # A single missing triple at offset two needs at most six pegs.
        if options.offset == 2 and options.pegs == 7 and missing_count is None:
            missing_count = 1
        enumerate_cases = defect_orbits if options.up_to_relabeling else profiles
        cases = enumerate_cases(options.pegs, options.offset, missing_count)
    else:
        defect = tuple(map(int, options.defect))
        if len(defect) not in (2, 3) or tuple(sorted(set(defect))) != defect or max(defect) >= options.pegs:
            parser.error("invalid defect")
        if options.offset != 2 or options.missing_count is not None:
            parser.error("an explicitly named defect describes an offset-two profile")
        cases = [((defect,), ()) if len(defect) == 2 else ((), (defect,))]
    supports = None
    if options.supports:
        if options.defect == "all":
            parser.error("fixed supports require a single defect")
        supports = [tuple(map(int, s)) for s in options.supports.split(",")]
        if len(supports) != len(defect) or any(not set(defect).issubset(s) or len(set(s)) != len(s)
                or not 2 <= len(s) <= 4 or max(s) >= options.pegs for s in supports):
            parser.error("invalid supports")
    solver = options.solver
    if not solver:
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        solver = str(Path(prefix) / "bin" / "cadical")
    checked = 0
    if special:
        for missing, empty, local_supports, count in cases:
            print(f"Testing {count} three-move disks, supports {local_supports or 'unrestricted'}", flush=True)
            if solve(options.pegs, missing, empty, solver, options.conflicts, local_supports,
                     count, options.certify, free_order=options.defect != "outside") != 20:
                raise SystemExit(1)
            checked += 1
        print(f"Excluded {checked} local configurations on {options.pegs} pegs.")
        raise SystemExit(0)
    for missing, empty in cases:
        if solve(options.pegs, missing, empty, solver, options.conflicts, supports,
                 certify=options.certify, free_order=options.up_to_relabeling,
                 local_caps=options.local_caps) != 20:
            raise SystemExit(1)
        checked += 1
    if not checked:
        parser.error("no matching profiles")
    print(f"Excluded {checked} profiles at {options.pegs} pegs and offset {options.offset}.")
