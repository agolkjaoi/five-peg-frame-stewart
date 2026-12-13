"""Finite checks for docs/en/replay-layers.md. Python 3.10+, no dependencies."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Use Python without -O.")

base = run_path(str(Path(__file__).with_name("verify-general-replay.py")))
K, T, step = (base[name] for name in ("K", "T", "step"))


@lru_cache(None)
def split(d, n):
    if n <= 1:
        return n, 0
    if d == 3:
        return 2**n-1, n-1
    return min((2*split(d, k)[0]+split(d-1, n-k)[0], k) for k in range(n))


def transfer(n, pegs, a, b, start=0, force=()):
    if n == 0:
        return
    if n == 1:
        yield start, a, b
        return
    d = len(pegs)
    k = force[0] if force else split(d, n)[1]
    c = next(x for x in pegs if x not in (a, b))
    assert 2*split(d, k)[0]+split(d-1, n-k)[0] == split(d, n)[0]
    yield from transfer(k, pegs, a, c, start, force[1:])
    yield from transfer(n-k, [x for x in pegs if x != c], a, b, start+k)
    yield from transfer(k, pegs, c, b, start)


def test_nested_towers():
    count = 0
    for d in range(3, 8):
        for level in range(4, 7):
            lam = 2**(level-2)
            for z in range(1, T(d, level-1)+1):
                j = max(h for h in range(1, level-1) if T(d, h) <= z)
                e = z-T(d, j)
                t = T(d, level-1)+e
                force = tuple(T(d, h)+e for h in range(level-2, j-1, -1))
                assert force[-1] == z < t
                moves = transfer(t, list(range(d)), 0, 1, force=force)
                board = (0,)*t
                cost = split(d, z)[0]
                for _ in range(cost):
                    board = step(board, next(moves))
                assert len(set(board[:z])) == 1 and board[0] != 0
                assert board[z:] == (0,)*(t-z)
                extra, seen = 0, set()
                for move in moves:
                    board = step(board, move)
                    seen.add(move[0])
                    extra += 1
                    if move[0] == t-1:
                        break
                assert set(range(z, t)) <= seen
                assert 2*(extra+cost) == split(d, t)[0]+1
                assert lam*(t-z)-extra-cost+lam*z == K(d, level)-K(d-1, level)
                count += 1
    print("Nested FS transfers checked:", count)


def test_order():
    # Each exterior peg starts with one exclusive disk in increasing rank
    # order. It may have a smaller shared disk above it, or a shared disk
    # may instead start on a later peg. Use distinct ranks in every layer.
    count = 0
    for d in range(2, 6):
        level = 4
        lam = 2**(level-2)
        for owners in product((0, 1), repeat=d):
            for positions in product(*[range(i, d) for i in range(d-1)]):
                gains = 0
                for side in (0, 1):
                    # Order actual and virtual disks globally by layer.
                    board = []
                    parked, towers = {}, {}
                    for i in range(d):
                        if owners[i] == side:
                            if i < d-1:
                                parked[i] = len(board)
                                board.append(positions[i])
                            board.append(i)
                        elif i < d-1:
                            h = T(d-i, level-1)
                            towers[i] = (len(board), h)
                            board += [i]*h
                    board = tuple(board)
                    # Preparations run backwards from the initial board.
                    for i, disk in parked.items():
                        if board[disk] != i:
                            board = step(board, (disk, board[disk], i))
                            gains -= 1
                        gains += 1  # one deleted letter on the opposite arm
                    for i, (start, n) in reversed(towers.items()):
                        gains += lam*n
                        for move in transfer(n, list(range(i, d)), i, i+1, start):
                            board = step(board, move)
                            gains -= 1
                            if move[0] == start+n-1:
                                break
                assert gains >= K(d, level)
                count += 1
    print("Two ordered preparations including shared disks:", count)


if __name__ == "__main__":
    test_nested_towers()
    test_order()
