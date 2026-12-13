"""Finite part of the all-size bound H_5(n) >= 24*n - 489.

Pegs 0 and 1 must be empty at the end. Test every legal three-disk
evacuation using both other pegs, including paths of unbounded length.
The physical path and the extracted path may orient a peg pair differently.
"""

from collections import deque
from itertools import product


def physical_steps(board):
    for i, src in enumerate(board):
        if src in board[:i]:
            continue
        for dst in range(4):
            if dst == src or dst in board[:i]:
                continue
            nxt = board[:i] + (dst,) + board[i + 1:]
            yield tuple(sorted((src, dst))), nxt


def is_subsequence(short, long):
    stream = iter(long)
    return all(symbol in stream for symbol in short)


def patterns():
    # Start in every configuration. A pair determines the moving disk
    # uniquely: the smallest disk occupying either peg. An empty pair
    # cannot be used.
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    found = set()

    def extend(board, moved, word):
        if moved == 7 and all(peg >= 2 for peg in board):
            found.add(word)
            return
        if len(word) == 5:
            return
        for pair in pairs:
            for i, peg in enumerate(board):
                if peg in pair:
                    nxt = list(board)
                    nxt[i] = sum(pair) - peg
                    extend(nxt, moved | (1 << i), word + (pair,))
                    break

    for start in product(range(4), repeat=3):
        extend(start, 0, ())
    reduced = []
    for word in sorted(found, key=lambda w: (len(w), w)):
        if not any(is_subsequence(prev, word) for prev in reduced):
            reduced.append(word)
    assert len(found) == 3856 and len(reduced) == 120
    return frozenset(reduced)


def verify_extraction():
    # Each residual is the suffix left after greedily matching a prefix
    # of a pattern. Once any suffix is empty, this path and all extensions
    # already have a witness. Merge identical product states only.
    start = ((0, 0, 0), patterns())
    queue = deque([start])
    seen = {start}
    while queue:
        board, pending = queue.popleft()
        assert set(board) != {2, 3}, "split evacuation with no witness"
        for edge, nxt in physical_steps(board):
            if (edge,) in pending:
                continue
            tails = frozenset(w[1:] if w[0] == edge else w for w in pending)
            item = (nxt, tails)
            if item not in seen:
                seen.add(item)
                queue.append(item)
    print("split three-disk evacuation: 120 patterns,", len(seen),
          "reachable states without a match, no terminal escape")


def check_prices():
    # Exact four-peg increments 2^level, repeated level+1 times.
    inc = [2**level for level in range(8) for _ in range(level + 1)]
    tower = [0]
    for step in inc:
        tower.append(tower[-1] + step)
    assert min(v - 12*i for i, v in enumerate(tower)) == -71
    assert min(v//2 - 12*i for i, v in enumerate(tower[1:])) == -104
    assert inc[-1] >= 24  # subsequent increments are nondecreasing
    assert (tower[14], tower[15]//2, 2*(2**7-1)) == (113, 64, 254)
    for k in range(35):
        W = 12*k - 104 if k < 14 else tower[k+1]//2
        pair = min(2**i + 2**(k-i) - 2 for i in range(k+1))
        assert tower[k] >= W + 26 and pair >= W + 26
        assert W >= 16*k - 160
    # In the hard case m >= 5 and d > 0, s=m-5, t>=1 give
    # d <= min(2t,15-(1+s)t)-s. For m>=9 this is nonpositive:
    # t=1,2 use 2t-s, t>=3 use the other expression.
    for marker in range(5, 9):
        s = marker - 5
        best = max(min(2*t, 15 - (1+s)*t) - s for t in range(1, 16))
        assert best == {5: 10, 6: 6, 7: 4, 8: 1}[marker]
        height = 3 if marker <= 6 else 1
        gain = 12*height - marker*tower[height]
        assert gain >= best
        print("marker", marker, "maximum deficit", best, "gain", gain)
    assert 12*3 - 4*tower[3] == 16
    assert 2*(12*34 - 233) + 1 == 351
    assert 2*((24*35-489-1)//2 + 4*35-24 + tower[21]//2)+1 == 32*56-889 == 903


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify_extraction()
    check_prices()
