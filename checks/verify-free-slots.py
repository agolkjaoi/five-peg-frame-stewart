"""Check the attainable side of the bounds and compare slots to literal boards.
Run from the root with python checks/verify-free-slots.py.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb


def witness(pegs):
    """Gather the first binom(p,2) disks and freeze them on peg zero."""
    p = len(pegs)
    if p < 2:
        return [], []
    e = comb(p, 2)
    at = [pegs[0]] * e
    moves = []

    def move(d, dest):
        moves.append((d, at[d], dest))
        at[d] = dest

    d = 0
    for q in range(p, 2, -1):
        for j in range(q - 2):
            move(d + j, pegs[j + 1])
        move(d + q - 2, pegs[q - 1])
        for j in reversed(range(q - 2)):
            move(d + j, pegs[q - 1])
        d += q - 1
    assert d == e - 1
    move(d, pegs[1])
    tail, rest = witness(pegs[1:])
    return at + tail, ([(d, y, x) for d, x, y in reversed(moves)] +
                       [(d + e, x, y) for d, x, y in rest])


def check_witness(p):
    at, moves = witness(range(p))
    assert len(at) == comb(p + 1, 3)
    freq = Counter()
    for d, x, y in moves:
        assert 0 <= d < len(at) and x != y and 0 <= x < p and 0 <= y < p
        assert at[d] == x and x not in at[:d] and y not in at[:d]
        at[d] = y
        freq[d] += 1
    assert len(freq) == len(at)
    assert Counter(freq.values()) == Counter({1: comb(p, 2), 2: comb(p, 3)})
    print(f"{p} pegs, legal witness on {len(at)} disks in {len(moves)} moves")


def balanced_path(p, level, extra):
    """An essential path on T(p,level)+extra disks. For extra=1 route
    the extra disk through the four-peg part of the gathering phase."""
    assert 0 <= extra <= 1 and (not extra or p >= 4 and level >= 5)

    def transfer(k, a, b, aux, start, plus=False, variant=0):
        # Transfer T(q,k)+plus disks using q pegs.
        q = len(aux) + 2
        if k == 0 and not plus:
            return
        if q == 3:
            if k + plus:
                yield from transfer(k + plus - 1, a, aux[0], [b], start)
                yield start + k + plus - 1, a, b
                yield from transfer(k + plus - 1, aux[0], b, [a], start)
            return
        # At k = 3 split 7 into 4 + 3. Transfer the four disks by
        # different 4-peg splits going out (2+2) and back (1+3).
        large_extra = plus and (k == 1 or (k == 2 and variant == 1))
        small_extra = plus and not large_extra
        small = comb(k - 1 + q - 3, q - 2) + small_extra
        parking, *more = aux
        yield from transfer(k - 1, a, parking, [b] + more, start, small_extra, 0)
        yield from transfer(k, a, b, more, start + small, large_extra)
        yield from transfer(k - 1, parking, b, [a] + more, start, small_extra, 1)

    def build(pegs):
        if len(pegs) < 2:
            return [], []
        a, b, *aux = pegs
        d, steps = 0, []
        while aux:
            dest = aux[-1]
            plus = bool(extra and len(pegs) == p and len(aux) == 2)
            steps.extend(transfer(level - 2, a, dest, [b] + aux[:-1], d, plus))
            d += comb(level - 2 + len(aux) - 1, len(aux)) + plus
            aux.pop()
        steps.append((d, a, b))
        at = [a] * (d + 1)
        for i, x, y in steps:
            assert at[i] == x
            at[i] = y
        tail, rest = build(pegs[1:])
        return at + tail, ([(i, y, x) for i, x, y in reversed(steps)] +
                           [(i + d + 1, x, y) for i, x, y in rest])

    return build(list(range(p)))


def check_extra(p, level):
    at, moves = balanced_path(p, level, 1)
    n = comb(level + p - 3, p - 2) + 1
    assert len(at) == n
    freq = Counter()
    for d, x, y in moves:
        assert 0 <= d < n and x != y and 0 <= x < p and 0 <= y < p
        assert at[d] == x and x not in at[:d] and y not in at[:d]
        at[d] = y
        freq[d] += 1
    slope = 2 ** (level - 2)
    fs = sum((2 ** k) * comb(k + p - 3, p - 3) for k in range(level)) + 2 ** level
    assert 4 * len(moves) == fs + 2 * p - 1
    assert len(freq) == n and max(freq.values()) == 3 * slope // 4
    print(f"{p} pegs, level {level}, {n} disks in {len(moves)} moves,"
          f" frequencies {dict(sorted(Counter(freq.values()).items()))}")


def board_test(p, word, n, cap):
    """Try literal labelled configurations with a separate counter per disk."""
    states = {(board, (0,) * n) for board in product(range(p), repeat=n)}
    for available in word:
        queue = list(states)
        while queue:
            board, counts = queue.pop()
            for d, x in enumerate(board):
                if counts[d] == cap or x not in available or x in board[:d]:
                    continue
                for y in available:
                    if y == x or y in board[:d]:
                        continue
                    new = (board[:d] + (y,) + board[d + 1:],
                           counts[:d] + (counts[d] + 1,) + counts[d + 1:])
                    if new not in states:
                        states.add(new)
                        queue.append(new)
    return any(all(counts) for _, counts in states)


@cache
def slots(word, n, cap):
    """Unpruned smallest-disk recursion. No quotient, folds or partition bound."""
    if n == 0:
        return True

    def step(prefix, i, x, used):
        if i == len(word):
            return used > 0 and slots(prefix, n - 1, cap)
        a = word[i]
        prefix += (a - {x},)
        if step(prefix, i + 1, x, used):
            return True
        return used < cap and x in a and any(
            step(prefix, i, y, used + 1) for y in a if y != x)

    return any(step((), 0, x, 0) for x in frozenset().union(*word))


def compare():
    p = 3
    options = [frozenset(i for i in range(p) if mask & (1 << i))
               for mask in range(1 << p) if mask.bit_count() >= 2]
    checked = 0
    for length in range(1, 4):
        for word in product(options, repeat=length):
            for cap in range(1, 4):
                for n in range(1, 4):
                    assert board_test(p, word, n, cap) == slots(word, n, cap), (word, n, cap)
                    checked += 1
    print(f"Slot recursion agrees with labelled-board search on {checked} tests")


def check_profiles():
    """Check the 71-disk arithmetic both from raw counts and from deficits."""
    rows = set()
    for s in range(16):
        for d in range(36 - s):
            for t in range(72 - s - d):
                if 4*s + 3*d + 2*t > 120:
                    continue
                # Even if every other disk moves four times or more,
                # only this many extra moves remain for the heavy disks.
                room = 202 - (4*71 - 3*s - 2*d - t)
                for u in range(room + 1):
                    for v in range((room - u)//2 + 1):
                        for w in range((room - u - 2*v)//3 + 1):
                            f = 71 - s - d - t - u - v - w
                            if f >= 0:
                                rows.add((s, d, t, f, u, v, w))
    derived = []
    for a in range(4):
        for x in range(2*a + 1):
            for h in range(2*a + 1 - x):
                if x + 2*h < a:
                    continue
                for u in range(4 - a):
                    for v in range((3 - a - u)//2 + 1):
                        for w in range((3 - a - u - 2*v)//3 + 1):
                            derived.append((15-x, 20+x-h, x+2*h-a, 36+a-x-h-u-v-w, u, v, w))
    assert rows == set(derived) and len(rows) == len(derived) == 77
    lengths = Counter(sum(j*m for j, m in enumerate(row, start=1)) for row in rows)
    assert lengths == {199: 1, 200: 6, 201: 20, 202: 50}
    assert {row[3] for row in rows} == set(range(33, 38))
    print(f"71 disks, 77 candidate frequency profiles by length {dict(sorted(lengths.items()))}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks")
    for size in range(2, 7):
        check_witness(size)
    compare()
    check_profiles()
    for level in range(5, 8):
        for p in range(4, 8):
            check_extra(p, level)
