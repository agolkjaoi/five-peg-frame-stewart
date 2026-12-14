"""Test the rank-order criterion in docs/en/general-replay-finite.md.

Python 3.10+, no dependencies. Reconstruct and check every move, including
the preparation. Rejection of a certificate says nothing about the price.
"""
from graphlib import CycleError, TopologicalSorter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Use Python without -O.")

helpers = run_path(str(Path(__file__).with_name("verify-replay-layers.py")))
K, T, step, transfer = (helpers[k] for k in ("K", "T", "step", "transfer"))
moves, active = (helpers["base"][k] for k in ("moves", "active"))


def rank_order(board, arm, keep, towers, d, preserve):
    # Pegs are numbered 1..d in the selected exterior order. Use -i for
    # the block of virtual disks at peg i. Every edge goes small -> large.
    graph = TopologicalSorter()
    loc = {j: board[j] for j in keep}
    for j in keep:
        graph.add(j)
        if preserve:
            graph.add(j, *(k for k in keep if k < j))
    for i in towers:
        graph.add(-i, *(-k for k in towers if k < i))
        for j in keep:
            if i <= loc[j] <= d:
                graph.add(j, -i)
    for j, x, y in arm:
        if j not in keep:
            continue
        assert loc[j] == x
        for k, peg in loc.items():
            if j != k and peg in (x, y):
                graph.add(k, j)
        for i in towers:
            if i in (x, y):
                graph.add(-i, j)
        loc[j] = y
    try:
        return tuple(graph.static_order())
    except CycleError:
        return None


def check_arm(board, arm, keep, towers, d, order, level):
    loc, start, real = [], {}, {}
    for node in order:
        if node < 0:
            i = -node
            n = T(d-i+1, level-1)
            start[i] = len(loc), n
            loc.extend([i]*n)
        else:
            real[node] = len(loc)
            loc.append(board[node])
    initial = state = tuple(loc)
    backward = []
    for i in sorted(towers, reverse=True):
        offset, n = start[i]
        for m in transfer(n, list(range(i, d+1)), i, i+1, offset):
            state = step(state, m)
            backward.append(m)
            if m[0] == offset+n-1:
                break
    assert all(1 <= x <= d and 1 <= y <= d for _, x, y in backward)
    for j, x, y in reversed(backward):
        state = step(state, (j, y, x))
    assert state == initial
    suffix = [(real[j], x, y) for j, x, y in arm if j in keep]
    for m in suffix:
        state = step(state, m)
    assert active(backward+suffix) == set(range(len(loc)))
    return len(loc), len(backward), len(arm)-len(suffix)


def certificate(board, left, right, d, towers, keep, preserve=False, levels=(4,)):
    arms = (left, right)
    assert set(towers[0]).isdisjoint(towers[1])
    assert set(towers[0]) | set(towers[1]) == set(range(1, d))
    assert keep[0] | keep[1] == set(range(len(board)))
    orders = []
    for s, arm in enumerate(arms):
        assert keep[s] <= active(arm)
        state = board
        for m in arm:
            assert (d+1 if s == 0 else 0) not in m[1:]
            state = step(state, m)
        order = rank_order(board, arm, keep[s], towers[s], d, preserve)
        if order is None:
            return False
        orders.append(order)
    for level in levels:
        lam = 1 << (level-2)
        gain = -lam*len(board)
        for s, arm in enumerate(arms):
            n, cost, erased = check_arm(board, arm, keep[s], towers[s], d, orders[s], level)
            gain += lam*n-cost+erased
        assert gain == K(d, level)+lam*len(keep[0] & keep[1])+sum(
            j not in keep[s] for s, arm in enumerate(arms) for j, _, _ in arm)
    return True


def alternating():
    # f1 < a < b < c < f2 < f3 < f4. Disk c uses peg 2 on the left.
    board = (1, 2, 3, 0, 2, 3, 4)
    left = [(1, 2, 4), (3, 0, 2), (0, 1, 4), (2, 3, 1), (5, 3, 0)]
    right = [(6, 4, 5), (1, 2, 5), (2, 3, 4), (4, 2, 3)]
    towers = ({2}, {1, 3})
    keep = ({0, 2, 3, 5}, {1, 4, 6})
    args = (board, left, right, 4, towers, keep)
    assert not certificate(*args, preserve=True)
    assert certificate(*args, levels=range(4, 11))
    # A retained disk leaving the site of its own virtual tower creates a cycle.
    assert not certificate(board, left, right, 4, towers, (active(left), active(right)))
    print("Alternating example verified at levels 4..10, including both cycle tests.")


def sampled():
    rng = Random(71402)
    checked = changed = 0
    for d in (3, 4, 5):
        for _ in range(350):
            board = tuple(rng.randrange(d+2) for _ in range(rng.randrange(2, 12)))
            arms = []
            for off in (d+1, 0):
                state = board
                path = []
                for _ in range(rng.randrange(1, 18)):
                    choices = [m for m in moves(state, d+2) if off not in m[1:]]
                    if not choices:
                        break
                    m = rng.choice(choices)
                    path.append(m)
                    state = step(state, m)
                arms.append(path)
            old = sorted(active(arms[0]) | active(arms[1]))
            board = tuple(board[j] for j in old)
            arms = [[(old.index(j), x, y) for j, x, y in path] for path in arms]
            sets = list(map(active, arms))
            shared = sorted(sets[0] & sets[1])
            for owners in product((0, 1), repeat=len(shared)):
                keep = [(sets[s]-set(shared)) | {j for j, side in zip(shared, owners) if s == side}
                        for s in range(2)]
                # Use an order of occupied pegs, followed by vacant pegs.
                order = sorted(range(1, d+1), key=lambda i: board.index(i) if i in board else len(board))
                rename = {x: k for k, x in enumerate([0]+order+[d+1])}
                loc = tuple(rename[x] for x in board)
                paths = [[(j, rename[x], rename[y]) for j, x, y in arm] for arm in arms]
                towers = [set(), set()]
                for i in range(1, d):
                    towers[int(any(loc[j] == i for j in keep[0]))].add(i)
                args = (loc, *paths, d, towers, keep)
                if certificate(*args):
                    checked += 1
                    changed += not certificate(*args, preserve=True)
    assert checked > 0
    print("Valid sampled preparations:", checked, "requiring a rank change:", changed)


if __name__ == "__main__":
    alternating()
    sampled()
