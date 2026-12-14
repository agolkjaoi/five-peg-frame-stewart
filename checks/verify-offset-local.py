"""Small exclusions used for the all-peg fourth and fifth increments.

Run from the project root. The project's Lean distribution provides
CaDiCaL. Every UNSAT answer must carry an LRAT proof accepted by Lean.
"""
from itertools import combinations
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
profiles = runpy.run_path(str(HERE / "essential-profiles.py"))
P, Q, R = (0, 1), (0, 2), (1, 2)
C = (0, 1, 2)
F = (*C, 3)
G = (*C, 4)


def rows():
    # Entries give a name, number of pegs, holes in the singles and
    # triples, exact supports of three-movers (None means arbitrary),
    # then an optional pair label and exact support for its two-move owner.
    yield "one pair", 4, [P], [], [F], None
    yield "disjoint pairs", 4, [P, (2, 3)], [], [F], None
    yield "clean fourth peg", 4, [P, Q, R], [C], [F, F], None
    yield "two clean fourth pegs", 5, [P, Q, R], [C], [F, G], None
    # All unordered graphs of three missing pairs on four vertices.
    for name, missing in [
        ("triangle", [P, Q, R]), ("star", [P, Q, (0, 3)]),
        ("path", [P, R, (2, 3)]),
    ]:
        yield name, 4, missing, [], [F, F], None
    # A 4-support with exactly two adjacent missing singles and all
    # triple owners present cannot coexist with another local token.
    yield "fork inside, three", 4, [P, Q], [], [F, None], None
    yield "fork inside, two", 4, [P, Q], [], [F], (P, None)
    yield "fork outside, three", 5, [P, Q], [], [F, (*P, 4)], None
    yield "fork outside, two", 5, [P, Q], [], [F], (P, (*P, 4))
    # No other internal owners needed on C.
    yield "external owner, same peg", 4, [P, Q, R], [C], [F], (P, (*P, 3))
    yield "external owner, distinct pegs", 5, [P, Q, R], [C], [F], (P, (*P, 4))
    yield "three on four", 4, [P, Q], [(*P, 3)], [F, F, F], None
    for pair in (P, Q):
        yield f"double with owner {pair}", 5, [P, Q], [(*P, 3)], [F, F], (pair, (*pair, 4))


def build(n, missing, vacant, supports, owner):
    empty = [e for e in missing if not owner or e != owner[0]] + vacant
    problem = profiles["make_problem"](
        n, missing, empty, supports, len(supports), free_order=True, all_directions=True)
    formula, routes, bits = problem[:3]
    if owner and owner[1]:
        # The sole pair owner follows all triple owners and precedes
        # the specified three-movers. In particular the extra peg is fixed.
        i = len(routes) - len(supports) - 1
        assert all(len(w) == 3 and any(set(e) == set(owner[0])
                   for e in zip(w, w[1:])) for w in routes[i])
        for word, bit in zip(routes[i], bits[i]):
            if set(word) != set(owner[1]):
                formula.add(-bit)
    return formula


def verify(cases):
    verify_formulas((name, build(*row)) for name, *row in cases)


def verify_formulas(cases):
    """Check each named CNF using the same external LRAT pipeline."""
    root = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    solver = str(Path(root) / "bin" / "cadical")
    with tempfile.TemporaryDirectory() as temp:
        cnf = Path(temp) / "local.cnf"
        proof = Path(temp) / "local.lrat"
        for number, (name, formula) in enumerate(cases, 1):
            formula.write(cnf)
            result = subprocess.run([solver, "-q", "--lrat", str(cnf), str(proof)],
                                    text=True, capture_output=True)
            if result.returncode != 20:
                raise RuntimeError((name, result.returncode, result.stderr or result.stdout[:100]))
            subprocess.run(["lean", "--run", str(HERE / "CheckEssentialLRAT.lean"),
                            str(cnf), str(proof)], check=True)
            print(f"{number:2}  LRAT verified   {name}", flush=True)
    print(f"Verified {number} local exclusions.")


if __name__ == "__main__":
    verify(rows())
