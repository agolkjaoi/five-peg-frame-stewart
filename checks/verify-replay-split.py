"""Local certificates for docs/en/replay-split.md. Python 3.10+, standard library."""
from collections import Counter
from graphlib import CycleError, TopologicalSorter
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Use Python without -O.")

order = run_path(str(Path(__file__).with_name("verify-replay-order.py")))
K, T, step, transfer, active = (order[k] for k in ("K", "T", "step", "transfer", "active"))


def graph(board, path, keep):
    # An arc j -> k means that j must be smaller than k.
    loc = {j: board[j] for j in keep}
    edges = set()
    for j, x, y in path:
        if j in keep:
            assert loc[j] == x
            edges.update((j, k) for k, pos in loc.items() if k != j and pos in (x, y))
            loc[j] = y
    assert all(j < k for j, k in edges)
    return edges


def flip(board, right, keep, a, b):
    # Reorder only [a,b] so that b can be stacked on a.
    g = TopologicalSorter()
    for j in keep:
        g.add(j)
    for j, k in graph(board, right, keep):
        g.add(k, j)
    g.add(a, b)
    try:
        middle = [j for j in g.static_order() if a <= j <= b]
    except CycleError:
        return None
    return sorted(j for j in keep if j < a) + middle + sorted(j for j in keep if j > b)


def cheapest_flip(board, right, a, b, lam):
    # Small test instances only. A weighted vertex cut suffices in general.
    counts = Counter(j for j, _, _ in right)
    candidates = [j for j in counts if a < j < b]
    best = None
    for k in range(len(candidates)+1):
        for lost in combinations(candidates, k):
            ranks = flip(board, right, active(right)-set(lost), a, b)
            if ranks is not None:
                cost = sum(lam-counts[j] for j in lost)
                if best is None or cost < best[0]:
                    best = cost, ranks
    return best


def bottom(n, pegs, src, dst, offset):
    path = []
    for m in transfer(n, pegs, src, dst, offset):
        path.append(m)
        if m[0] == offset+n-1:
            return path
    raise AssertionError("No bottom departure")


def replay(board, path, ranks, towers, level, a, b, method):
    # Towers indexed by peg, inserted immediately before the listed threshold.
    start, pos, blocks = [], {}, {}
    for key in ranks:
        if key >= 0:
            pos[key] = len(start)
            start.append(board[key])
        else:
            i = -key
            n = T(5-i, level-1) - int(method == "split" and i == 2)
            blocks[i] = (len(start), n)
            start.extend([i]*n)
    back = []
    if method == "flip" and 3 in towers:
        back.append((pos[b], board[b], 2))
    for i in sorted(towers, reverse=True):
        off, n = blocks[i]
        if method == "split" and i == 2:
            # b plays the disk already moved in the first step of a three-peg transfer.
            assert pos[b] < off
            plans = [bottom(n+1, [2, 3, 4], 2, dst, off-1) for dst in (3, 4)]
            plan, = [path for path in plans if path[0] == (off-1, 2, board[b])]
            back.extend((pos[b] if j == off-1 else j, x, y) for j, x, y in plan[1:])
        else:
            back.extend(bottom(n, list(range(i, 5)), i, i+1, off))
    initial = state = tuple(start)
    for m in back:
        assert all(1 <= peg <= 4 for peg in m[1:])
        state = step(state, m)
    for j, x, y in reversed(back):
        state = step(state, (j, y, x))
    assert state == initial
    suffix = [(pos[j], x, y) for j, x, y in path if j in pos]
    for m in suffix:
        state = step(state, m)
    assert active(back+suffix) == set(range(len(start)))
    return len(start), len(back), len(path)-len(suffix)


def certify(board, left, right, level, method):
    a, b = sorted(active(left) & active(right))
    assert board[a] == 2 and board[b] in (3, 4)
    assert active(left) | active(right) == set(range(len(board)))
    for arm, off in ((left, 5), (right, 0)):
        state = board
        for m in arm:
            assert off not in m[1:]
            state = step(state, m)
    f1, f2, f3 = (min(j for j, p in enumerate(board) if p == i and j not in (a, b))
                  for i in (1, 2, 3))
    assert f1 < a < b < f2 < f3
    assert {f1, f3} <= active(left) and f2 in active(right)
    lam = 1 << (level-2)
    if method == "flip":
        lost, right_order = cheapest_flip(board, right, a, b, lam)
        margin = sum(j in (a, b) for j, _, _ in left) - 1 - lost
        left_order = sorted(active(left)-{a, b})
    else:
        left_order = sorted(active(left)-{a})
        right_order = sorted(active(right)-{b})
        margin = sum(j == a for j, _, _ in left)+sum(j == b for j, _, _ in right)-(lam-1)
    total = -lam*len(board)
    for path, ranks, towers in ((left, left_order, {2: f2}), (right, right_order, {1: f1, 3: f3})):
        for i, threshold in towers.items():
            ranks.insert(next((k for k, j in enumerate(ranks) if j >= threshold), len(ranks)), -i)
        n, cost, erased = replay(board, path, ranks, towers, level, a, b, method)
        total += lam*n-cost+erased
    assert total-K(4, level) == margin
    return margin


def examples():
    # Private pegs 0,5. Common pegs in order 1,2,3,4.
    checked = 0
    for j in (3, 4):
        other = 7-j
        board = (1, 2, 5, j, 2, 3, 4)
        left = [(other+2, other, 0), (1, 2, other), (3, j, 2), (0, 1, other), (j+2, j, 1)]
        easy = [(2, 5, other), (3, j, 5), (1, 2, other), (4, 2, j)]
        # The intermediary on peg 5 must be deleted to reverse the two ranks.
        via = [(2, 5, j), (2, j, other), (3, j, 5), (2, other, j), (1, 2, j), (4, 2, other)]
        assert flip(board, via, active(via), 1, 3) is None
        for level in range(4, 11):
            lam = 1 << (level-2)
            assert certify(board, left, easy, level, "flip") == 1
            assert certify(board, left, via, level, "flip") == 4-lam
            # Negative margins test the limit of this particular certificate.
            for repeats in (1, lam-2):
                seq = [j]+[5 if k % 2 == 0 else other for k in range(repeats)]
                # Remove the intermediary from this family and compress the ranks.
                moving = [(2, x, y) for x, y in zip(seq, seq[1:])]
                moving += [(1, 2, seq[-1]), (3, 2, j)]
                reduced = board[:2]+board[3:]
                shortened = [(k-(k>2), x, y) for k, x, y in left]
                assert cheapest_flip(reduced, moving, 1, 2, lam) is None
                assert certify(reduced, shortened, moving, level, "split") == repeats+2-lam
            checked += 4
    print(f"Checked {checked} preparations at levels 4..10, including both split positions.")


if __name__ == "__main__":
    examples()
