"""Second check of the finite lemma in section 6 of replay-triple.md.

Build the graph by comparing boards and filter only after generating each
walk. The search keeps the current gap and the budget spent, without using
the primary checker's distances, candidate paths or transition functions.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")


def adjacency(n):
    vertices = list(product(range(n), repeat=3))
    adj = {v: [] for v in vertices}
    for x in vertices:
        for y in vertices:
            diff = [i for i in range(3) if x[i] != y[i]]
            if len(diff) == 1:
                i, = diff
                if {x[i], y[i]}.isdisjoint(x[:i]):
                    adj[x].append((y, i))
    return adj


def walks(adj, path, letters):
    if len(letters) >= 2:
        mid = [b for b in path if 4 in b]
        count = Counter(letters)
        if mid and 4 not in path[-1]:
            d = mid[0].index(4)
            peg = path[-1][d]
            if (all(count[i] == (2 if i == d else 1) for i in count)
                    and all(b.index(4) == d for b in mid)
                    and all(i in count and path[-1][i] == peg for i in range(d))
                    and all(path[-1][i] != peg for i in set(range(3))-set(count))):
                yield path
    if len(letters) < 4:
        for y, i in adj[path[-1]]:
            yield from walks(adj, path+(y,), letters+(i,))


def ready(b, v):
    # Every pair originally available to a high move must remain available.
    return all(not {x, y}.isdisjoint(b) or {x, y}.isdisjoint(v)
               for x, y in ((1, 2), (1, 3), (2, 3)))


def hit(adj, path):
    # Advance through a gap for free or take one common-peg move.
    states = {(path[0], 0)}
    for t in range(len(path)):
        expanded = set()
        for u, k in states:
            while True:
                expanded.add((u, k))
                if k == len(path) or not ready(path[k], u):
                    break
                k += 1
        if (path[-1], len(path)) in expanded:
            return True
        if t == len(path)-1:
            assert any(k == len(path) for _, k in expanded)
            assert all(any(b[i] != path[0][i] for b in path) for i in range(3))
            assert len(set(path[-1]) & {1, 2, 3}) >= 2
            return False
        states = {(v, k) for u, k in expanded for v, _ in adj[u]}


def main():
    a4, a5 = adjacency(4), adjacency(5)
    cases = {path for u in product([0, 1], repeat=2)
             for path in walks(a5, (u+(1,),), ())}
    result = {path: hit(a4, path) for path in cases}
    print("Independent walk enumeration and reachability:", len(cases),
          Counter(result.values()))
    assert Counter(result.values()) == {True: 403, False: 28}
    # Compare all projections and classifications, after both searches.
    other = run_path(str(Path(__file__).with_name("verify-replay-excursion.py")))
    assert result == {seq: other['witness'](seq, True) <= len(ops)
                      for seq, ops, _ in other['projections']()}


if __name__ == '__main__':
    main()
