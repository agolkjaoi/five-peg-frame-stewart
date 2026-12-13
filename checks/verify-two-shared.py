"""Small local tests of the two-shared-disk cut from replay-layers.md."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Use Python without -O.")
base = run_path(str(Path(__file__).with_name("verify-general-replay.py")))
moves, step = base["moves"], base["step"]
rng = Random(710917)
P, I = 0, 1
seen = Counter()


def inspect(board, path, q, special):
    ordinary = sorted(set(range(len(board)))-special)
    first = [next(t for t, m in enumerate(path) if m[0] == i) for i in ordinary]
    moved = lambda seq: {m[0] for m in seq}
    b = max([0]+[j+1 for j, t in enumerate(first)
                 if set(ordinary[:j+1]) <= moved(path[t:])])
    start = first[b-1] if b else 0
    stop = first[b] if b < len(ordinary) else start
    boundary = ordinary[b] if b < len(ordinary) else len(board)
    small = [i for i in special if i < boundary and i in moved(path[start:])]
    if small:
        group = set(ordinary[:b]) | {small[0]}
        assert group <= moved(path[start:])
        assert all(i < boundary for i in group)
        seen["bonus"] += 1
        return
    prefix = [m for m in path[:stop] if m[0] in special]
    assert all(P not in m[1:] for m in prefix)
    pos = board
    for m in path[:stop]:
        pos = step(pos, m)
    frozen = moved(prefix)
    alive = special-frozen
    assert alive <= moved(path[stop:])
    assert all(pos[i] == board[i] for i in alive)
    # Two disks starting split can finish together, but never both on I
    # for either of the two hard initial shapes.
    assert sum(pos[i] == I for i in frozen) <= 1
    assert all(pos[i] != P for i in frozen)
    if b == len(ordinary):
        assert frozen == special
        blocked = (I,)
    else:
        blocked = tuple({pos[i] for i in set(ordinary[:b])-moved(path[stop:])})
        assert blocked and P not in blocked
    for peg in blocked:
        assert all(peg not in m[1:] for m in path[stop:] if m[0] in alive or m[0] >= boundary)
        if peg != I:
            assert all(pos[i] != peg for i in alive)
            if len(alive) == 1 and any(pos[j] == I for j in frozen):
                i, j = min(alive), min(frozen)
                if j > i:
                    assert pos[i] != I
            seen["fewer pegs"] += 1
        else:
            outside = {i for i in frozen if pos[i] != I}
            if outside:
                assert not alive or min(outside) < min(alive)
                seen["early exclusive"] += 1
            else:
                assert board[min(special)] == board[max(special)] != I
                if frozen:
                    assert frozen == {min(special)}
                    assert pos[min(special)] == I
                seen["same tower"] += 1


def samples():
    for q in (4, 5):
        for n in range(2, 7):
            for z in combinations(range(n), 2):
                for shape in ((I, 2), (2, 2)):
                    initial = [P]*n
                    initial[z[0]], initial[z[1]] = shape
                    initial = tuple(initial)
                    for _ in range(220):
                        board, path, active = initial, [], set()
                        for _ in range(35):
                            choices = [m for m in moves(board, q)
                                       if m[0] not in z or m[0] not in active]
                            if not choices:
                                break
                            fresh = [m for m in choices if m[0] not in active]
                            m = rng.choice(fresh if fresh and rng.randrange(2) else choices)
                            path.append(m)
                            board = step(board, m)
                            active.add(m[0])
                            if len(active) == n:
                                inspect(initial, path, q, set(z))
                                break
    print(dict(seen))
    assert len(seen) == 4


if __name__ == "__main__":
    samples()
