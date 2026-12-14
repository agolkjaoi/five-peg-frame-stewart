"""Local checks for the slope-four bound. See docs/en/single-gap.md.

All indices of pegs start at zero. All total orders of the disks and of the
moves are free, subject to ordinary Hanoi legality and the stated tests.
"""
from itertools import combinations, permutations
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
local = runpy.run_path(str(HERE / "verify-offset-local.py"))
profiles = local["profiles"]
pair = profiles["edge"]
P = (0, 1)


def require_clearance(problem, gap):
    """One cut works for all retained users of this unmarked pair.

    A larger traversal than the largest of these users gives such a cut.
    Membership in the selected set of disks is downward closed in size.
    """
    f, words, bits, events, earlier, smaller = problem
    before = [f.variable() for _ in range(sum(map(len, events)))]
    for i, j in permutations(range(len(before)), 2):
        f.add(-before[j], -earlier[i][j], before[i])
    selected = [f.variable() for _ in words]
    for i, j in permutations(range(len(words)), 2):
        f.add(-selected[i], -smaller[j][i], selected[j])
    for i, options in enumerate(words):
        for word, bit in zip(options, bits[i]):
            if any(pair(a, b) == gap for a, b in zip(word, word[1:])):
                f.add(-bit, selected[i])
            for k, peg in enumerate(word):
                if peg in gap:
                    outside = []
                    if k:
                        outside.append(-before[events[i][k - 1]])
                    if k < len(events[i]):
                        outside.append(before[events[i][k]])
                    f.add(-bit, -selected[i], *outside)


def local_problem(fours, gaps, twos=(), threes=()):
    """Keep only marks internal to a listed four-set, and the given disks.

    A two- or three-move disk on a triple has that exact support. The last
    len(fours) disks visit four pegs and have no fully marked middle hit.
    """
    n = 1 + max(max(s) for s in fours)
    keep = {pair(a, b) for s in fours for a, b in combinations(s, 2)} - set(gaps)
    missing = [e for e in combinations(range(n), 2) if e not in keep]
    empty = [*missing, *(s for s in combinations(range(n), 3) if s not in twos)]
    supports = [*threes, *fours]
    problem = profiles["make_problem"](n, missing, empty, supports, len(supports),
                                       free_order=True, all_directions=True)
    f, words, bits, events, earlier, _ = problem
    marks = {opts[0]: events[i][0] for i, opts in enumerate(words) if len(opts[0]) == 2}
    assert set(marks) == keep and len(words) == len(keep) + len(twos) + len(supports)
    for gap in gaps:
        require_clearance(problem, gap)
    for i in range(len(words) - len(fours), len(words)):
        for word, bit in zip(words[i], bits[i]):
            for a, b, c in combinations(word, 3):
                labels = pair(b, c), pair(a, c), pair(a, b)
                if all(e in marks for e in labels):
                    first, middle, last = (marks[e] for e in labels)
                    k = word.index(b)
                    # If the marks are in this order, the disk must be
                    # off b at the middle mark to avoid a hit.
                    f.add(-bit, -earlier[first][middle], -earlier[middle][last],
                          earlier[middle][events[i][k - 1]], earlier[events[i][k]][middle])
    return problem, marks


def both(f, *xs):
    return -f.union([-x for x in xs])


def rules(problem, marks, disk):
    """Conditional lower/upper bounds and the possible choices of endpoint.

    A bound (e, lit) applies when lit holds. A choice (z, lit, lo, hi)
    is allowed when lit holds and the cut is strictly between lo and hi.
    None denotes an unbounded side.
    """
    f, words, bits, events, t, _ = problem
    e1, e2, e3 = events[disk]
    lower, upper, choices, failures = [], [], [], []
    for word, bit in zip(words[disk], bits[disk]):
        u, v = [a for a in word if a in P]
        x, y = [a for a in word if a not in P]
        ux, vx, uy, vy = (marks[pair(i, j)] for j in (x, y) for i in (u, v))
        if word[0] == u:
            lower.append((e1, bit))
        if word[-1] == v:
            upper.append((e3, bit))

        if word[1] == v or word[2] == u:  # uvxy or xyuv
            brackets = []
            for z, uz, vz in [(x, ux, vx), (y, uy, vy)]:
                chain = (vz, e1, uz, e2) if word[1] == v else (e2, vz, e3, uz)
                bracket = both(f, *(t[a][b] for a, b in zip(chain, chain[1:])))
                brackets.append(bracket)
                choices.append((z, both(f, bit, bracket), None, None))
            failures.append(both(f, bit, -f.union(brackets)))
            continue

        # Remaining four shuffles. If x is unavailable insist on a late
        # cut (choice y), and conversely for an unavailable y.
        no_x = [t[ux][vx] if word[0] == u else t[e2][vx]]
        no_y = [t[uy][vy] if word[-1] == v else t[uy][e2]]
        if word == (u, x, v, y):
            no_x.append(both(f, t[e3][ux], t[e3][vx], t[e2][uy]))
        if word == (x, u, y, v):
            no_y.append(both(f, t[uy][e1], t[vy][e1], t[vx][e2]))
        lower.append((e2, both(f, bit, f.union(no_x))))
        upper.append((e2, both(f, bit, f.union(no_y))))
        choices.extend([(x, bit, None, e2), (y, bit, e2, None)])
    return lower, upper, choices, failures


def conflicts(problem, lower, upper):
    f, _, _, _, t, _ = problem
    for a, x in lower:
        for b, y in upper:
            yield both(f, x, y, t[b][a] if a != b else f.true)


def graph(edges, full=(), partial=False):
    return local_problem([(*P, i, j) for i, j in edges], [P],
                         [(*P, i) for i in full], [(*P, 2)] if partial else [])


def bad_edge():
    problem, marks = graph([(2, 3)])
    f = problem[0]
    lo, hi, _, failed = rules(problem, marks, -1)
    f.add(*failed, *conflicts(problem, lo, hi))
    return f


def bad_cut(edges):
    problem, marks = graph(edges)
    f = problem[0]
    lo = rules(problem, marks, -2)[0]
    hi = rules(problem, marks, -1)[1]
    f.add(*conflicts(problem, lo, hi))
    return f


def overload(neighbours, force, partial):
    """All edges end up charged to peg 2. If forced, 3 is full."""
    problem, marks = graph([(2, j) for j in neighbours], [3] if force else [], partial)
    f = problem[0]
    lower, upper = [], []
    for i, j in enumerate(neighbours, start=-len(neighbours)):
        lo, hi, choices, _ = rules(problem, marks, i)
        lower.extend(lo)
        upper.extend(hi)
        if force and j == 3:
            continue  # It can have either initial endpoint.
        possible = []
        for peg, bit, a, b in choices:
            if peg == 2:
                possible.append(bit)
                if a is not None:
                    lower.append((a, bit))
                if b is not None:
                    upper.append((b, bit))
        f.add(*possible)
    for bad in conflicts(problem, lower, upper):
        f.add(-bad)
    return problem


def exclusions():
    yield "one edge has no choice", bad_edge()
    for other in [(2, 3), (2, 4), (4, 5)]:
        yield f"inconsistent cuts 23 and {other}", bad_cut([(2, 3), other])
    yield "both ends full", graph([(2, 3)], [2, 3])[0][0]
    yield "two forced parallel edges", graph([(2, 3)] * 2, [3])[0][0]
    yield "two forced edges", graph([(2, 3), (2, 4)], [3, 4])[0][0]
    for partial, cases in [
            (False, [(3, 3, 3), (3, 4, 4), (3, 4, 5)]),
            (True, [(3, 3), (3, 4)])]:
        for neighbours in cases:
            for force in [False, True]:
                if force and neighbours.count(3) > 1:
                    continue
                name = f"overload {neighbours} partial={partial} forced={force}"
                yield name, overload(neighbours, force, partial)[0]

def controls():
    """Replay legal local instances at the two-unit limit."""
    root = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    solver = str(Path(root) / "bin" / "cadical")
    with tempfile.TemporaryDirectory() as temp:
        cnf = Path(temp) / "control.cnf"
        for neighbours in [(3, 3), (3, 4)]:
            problem = overload(neighbours, False, False)
            problem[0].write(cnf)
            result = subprocess.run([solver, "-q", str(cnf)], text=True, capture_output=True)
            if result.returncode != 10:
                raise RuntimeError(("expected SAT", neighbours, result.returncode))
            assignment = {int(x) for line in result.stdout.splitlines() if line.startswith("v ")
                          for x in line[2:].split()}
            moves = profiles["replay"](problem, assignment)
            print(f"Two charges {neighbours}, replayed {len(moves)} moves.", flush=True)


if __name__ == "__main__":
    controls()
    local["verify_formulas"](exclusions())
