"""Exact scalar checks and local tests of the change of omitted peg.

The all-size argument is in docs/en/r6-cutoff.md. These finite tests do
not decide the conjecture on large boards. Run with assertions enabled.
"""
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def knot(p, j):
    return comb(j + p - 3, p - 2)


def fs(p, n):
    # Sum complete marginal-cost blocks and then the last partial block.
    total = 0
    j = 0
    while n:
        take = min(n, comb(j + p - 3, p - 3))
        total += take << j
        n -= take
        j += 1
    return total


def scalar_checks():
    cap = 186_229_582
    assert knot(6, 257) <= cap < knot(6, 258)
    assert cap + knot(5, 258) - 5 == 189_125_197
    assert fs(6, 70) == 4 * 190 + 9
    assert fs(6, 470_578_484) == 4 * ((8_531_182 << 322) - 2) + 9
    for j in range(2, 258):
        start = knot(6, j)
        width = knot(5, j + 1)
        for s in (0, min(width - 1, cap - start)):
            assert fs(6, start + s + width) == 2 * fs(6, start + s) + fs(5, width)
            x = min(2_825_680, 2_862_209 - s)
            assert 0 <= x <= knot(5, 324) - width
            u, v = s + x, 2_862_209 - s - x
            assert 0 <= u <= knot(5, 324)
            assert 0 <= v <= knot(5, 325) - knot(5, 324)
            a, b = knot(6, 323) + u, knot(5, 324) + v
            assert a + b == 470_578_484
            assert 2 * fs(6, a) + fs(5, b) == fs(6, a + b)
            assert 323 - j >= 66

    assert knot(6, 256) - 5 == 183_181_371
    rho = Fraction(4, 256) * (1 + Fraction(1, 32) + Fraction(3, 256)) ** 3
    assert 1000 * rho < 18 and 100 * (1 - 5 * rho) > 91
    for j in range(256, 4097):
        q = j // 32
        v = j + 1 + q
        assert j + 3 <= 32 * q + 34 <= 3 * 2**q
        assert (1 + comb(v, 2)) * 2**q >= knot(5, j) + j
        assert Fraction(knot(5, v), knot(6, j) - 4) <= rho
        if j <= 268:
            assert fs(5, knot(5, v)) >= fs(6, knot(6, j + 1)) - 2
    print("Scalar checks passed. Visitor fraction exceeds", float(1 - 5 * rho))


def legal(board, disk, dst):
    src = board[disk]
    return src != dst and src not in board[:disk] and dst not in board[:disk]


def move(board, disk, dst):
    return board[:disk] + (dst,) + board[disk + 1:]


def switches():
    # By relabelling already observed pegs, take 5 as the omitted one.
    # The physical board before the move then uses only positions 0..4.
    # A move avoiding 5 is literally the same on both boards.
    counts = [0, 0]
    for n in range(1, 7):
        for board in product(range(5), repeat=n):
            for disk in range(n):
                if not legal(board, disk, 5):
                    continue
                after = move(board, disk, 5)
                for first in (4, 3, 2):
                    for spare in range(first, 5):
                        if spare in after:
                            continue
                        # New encoding sends 5 to the label of the new spare.
                        target = tuple(spare if p == 5 else p for p in after)
                        if spare in board:
                            assert spare == board[disk] and target == board
                            counts[0] += 1
                        else:
                            assert legal(board, disk, spare)
                            assert move(board, disk, spare) == target
                            counts[1] += 1
    assert min(counts) > 0
    print("Local changes of omitted peg through six disks.",
          "Skipped moves", counts[0], "and relabelled moves", counts[1])


if __name__ == "__main__":
    scalar_checks()
    switches()
