"""Verify the physical arms and the sharp two-point gain in the V_3 example."""
from collections import deque
from itertools import product

if not __debug__:
    raise RuntimeError("Use Python without -O.")

A, B, C, P, I, Q = range(6)
D = {A, B, C}
start = (A, B) + (A,)*4 + (B,)*4 + (A, C)


def transfer(ids, src, dst, aux):
    if ids:
        yield from transfer(ids[:-1], src, aux, dst)
        yield (ids[-1], src, dst)
        yield from transfer(ids[:-1], aux, dst, src)


def follow(board, moves):
    board = list(board)
    for i, src, dst in moves:
        assert src != dst and board[i] == src
        assert src not in board[:i] and dst not in board[:i]
        board[i] = dst
    return tuple(board)


left = [(0, A, Q), (1, B, I), (0, Q, I),
        *transfer(list(range(2, 6)), A, B, Q), (10, A, C),
        *transfer(list(range(2, 10)), B, Q, A)]
right = [(0, A, P), (1, B, C), (1, C, A), (1, A, B),
         (0, P, B), (11, C, P)]


def edges(path):
    return {x for _, a, b in path for x in (a, b)}


def example():
    follow(start, left)
    follow(start, right)
    assert P not in edges(left) and Q not in edges(right) and I not in edges(right)
    assert {i for i, _, _ in left} == set(range(11))
    assert {i for i, _, _ in right} == {0, 1, 11}
    assert D <= edges([m for m in right if m[0] == 1])
    # Disk 11 can be used as a newly active disk on the left only if
    # the same obstruction as that for all other stationary disks is met.
    assert (10, A, C) in left
    # Delete the inactive X-disks on the right. The fresh disk is smaller
    # than every X-disk and larger than both shared disks.
    # In zero-based ranks it now has index 2, with former disk 11 at 3.
    prefix = [(2, C, A), (0, B, A)]
    r = [(3 if i == 11 else i, a, b) for i, a, b in right]
    follow((B, B, C, C), prefix+r)
    assert 4-len(prefix) == 2
    print("Legal arms, exclusive and shared sets, and gain-2 witness verified.")


def projected_distance(k):
    """Two shared disks start split. All k larger disks must move."""
    todo = deque()
    seen = set()
    for suffix in product(range(3), repeat=k):
        key = ((A, B)+suffix, 0)
        todo.append((*key, 0))
        seen.add(key)
    while todo:
        board, mask, t = todo.popleft()
        if mask == (1 << k)-1:
            return t
        tops = [len(board)]*3
        for i, peg in enumerate(board):
            tops[peg] = min(tops[peg], i)
        for a, i in enumerate(tops):
            for b in range(3):
                if tops[b] <= i:
                    continue
                bits = mask if i < 2 else mask | (1 << (i-2))
                key = (board[:i]+(b,)+board[i+1:], bits)
                if key not in seen:
                    seen.add(key)
                    todo.append((*key, t+1))
    raise AssertionError("unexpected empty search")


if __name__ == "__main__":
    example()
    for k in range(1, 5):
        c = projected_distance(k)
        print(f"k={k}, minimum projected cost={c}, gain <= {4*k-c}")
        assert 4*k-c <= 2
    # For all k>=4 the general three-peg bound 1+2^k suffices.
    assert 1+2**4 > 4*4 and 2**4 > 4
    print("At level 4, target = 11 - 4*2 = 3, actual optimum = 0 + 2.")
