"""Local and small-size checks for docs/en/replay-detour.md.

These experiments do not prove the infinite descent. Python 3.10+ only.
"""
from functools import cache
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

I, J, K, P = range(4)


def step(board, disk, target):
    x = board[disk]
    assert x != target and x not in board[:disk] and target not in board[:disk]
    return board[:disk] + (target,) + board[disk + 1:]


def moves(board, p):
    for x, y in permutations(range(p), 2):
        if x in board:
            disk = board.index(x)
            if y not in board[:disk]:
                yield disk, step(board, disk, y)


def starts(n, keep_d=True, keep_b=True):
    """All orientations and rank choices, allowing the same larger disk."""
    for a in range(n):
        larger = range(a+1, n)
        for d, b in product(larger if keep_d else [None], larger if keep_b else [None]):
            for rest in product(range(4), repeat=n-a-1):
                start = (P,)*a + (I,) + rest
                words = [(d, (J, K)), (a, (I, K)), (b, (I, J)), (a, (K, I))]
                c, active = start, 0
                for disk, edge in words:
                    if disk is None:
                        continue
                    x = c[disk]
                    if x not in edge or (disk == a and x != edge[0]):
                        break
                    y = sum(edge)-x
                    if x in c[:disk] or y in c[:disk]:
                        break
                    c = step(c, disk, y)
                    active |= 1 << disk
                else:
                    yield start, c, active, a, d, b


def shortened():
    # Replacement paths may change the initial board. Test the increase
    # in coverage backwards, starting at the same board after the prefix.
    count = 0
    for keep in [(False, False), (True, False), (False, True)]:
        for n in range(1, 7):
            for _, end, old, a, d, b in starts(n, *keep):
                c = end
                active = 0
                if d is not None:
                    c = step(c, d, K if c[d] == J else J)
                    active |= 1 << d
                c = step(c, a, K)
                active |= 1 << a
                if b is not None:
                    c = step(c, b, J if c[b] == I else I)
                    active |= 1 << b
                assert active == old
                count += 1
    return count


def canonical(c):
    rename = {}
    return bytes(rename.setdefault(x, len(rename)) for x in c)


def minimum(n):
    # A state records the board (up to peg names) and just the disks
    # already moved. The breadth-first search never uses a price bound.
    wave = {(canonical(end), mask) for _, end, mask, *_ in starts(n)}
    all_moved = (1 << n) - 1
    seen = set(wave)
    length = 4
    while wave:
        if any(mask == all_moved for _, mask in wave):
            return length
        nxt = set()
        for board, mask in wave:
            for disk, dest in moves(tuple(board), 4):
                state = canonical(dest), mask | (1 << disk)
                if state not in seen:
                    nxt.add(state)
        seen.update(nxt)
        wave = nxt
        length += 1
    raise RuntimeError(n)


def transfer(n, x, y):
    if n:
        z = 3-x-y
        yield from transfer(n-1, x, z)
        yield n-1, x, y
        yield from transfer(n-1, z, y)


def cycle_check():
    # Each edge is encoded by the peg it avoids. Any consecutive cyclic
    # block of length 2^(n-2)+1 plays on n disks, in either orientation.
    count = 0
    for n in range(3, 16):
        cycles = set()
        for x, y in permutations(range(3), 2):
            z = 3-x-y
            ops = [(n-1, y, z), *transfer(n-2, x, y), (n-2, x, z)]
            c = (x,)*(n-1)+(y,)
            letters = []
            for d, u, v in ops:
                assert c[d] == u
                c = step(c, d, v)
                letters.append(3-u-v)
            assert set(d for d, _, _ in ops) == set(range(n))
            assert len(letters) == 2**(n-2)+1
            direction = (letters[1]-letters[0]) % 3
            assert all(z == (letters[0]+i*direction) % 3 for i, z in enumerate(letters))
            cycles.add((letters[0], direction))
            count += 1
        assert len(cycles) == 6
    return count


def tower_check():
    # Check every 3-peg transfer of k-1 disks whose reversed tower word
    # starts with the prescribed detour, up to three extra moves.
    # Only the tight clipping case needs the new cyclic subsequence.
    cases = tight = 0
    for k in range(3, 9):
        size = k-1
        start = (I,)*size
        for i, destination in [(0, K), (1, J), (0, I)]:
            start = step(start, i, destination)

        @cache
        def dist(c, target):
            if not c:
                return 0
            x = c[-1]
            if x == target:
                return dist(c[:-1], target)
            return 2**(len(c)-1)+dist(c[:-1], 3-x-target)

        def visit(c, target, word, left, last):
            nonlocal cases, tight
            if c == (target,)*size:
                cases += 1
                q = 2**(k-2)
                assert len(word) >= 2*q+1
                cut = len(word)-last-1
                assert cut >= q-1
                if cut == q-1:
                    tight += 1
                    if k == 3:
                        indices = [0, 1, 2]
                    else:
                        need = (2*word[last]-word[last+1]) % 3
                        indices = [word[:3].index(need), *range(last, len(word))]
                    cycle = [word[i] for i in indices]
                    assert len(cycle) == q+1
                    direction = (cycle[1]-cycle[0]) % 3
                    assert direction in (1, 2)
                    assert all(x == (cycle[0]+i*direction) % 3 for i, x in enumerate(cycle))
                    assert len(word)-len(cycle) >= q
            if left:
                for disk, dest in moves(c, 3):
                    if dist(dest, target) < left:
                        visit(dest, target, word+[3-c[disk]-dest[disk]], left-1,
                              len(word) if disk == size-1 else last)

        for goal in (J, K):
            visit(start, goal, [I, J, K, J], 2**size+3-4, 2 if k == 3 else None)
        dist.cache_clear()
    assert tight > 0
    return cases, tight


def constants():
    base = run_path(str(Path(__file__).with_name("verify-general-replay.py")))
    T, price = base["T"], base["K"]
    for l in range(4, 81):
        mu = 2**(l-3)
        lam = 2*mu
        free = lambda p: mu*T(p, l)
        tower = lambda p: price(p, l-1)+p-1
        assert free(3) == mu*l and tower(3) == mu*(l-2)+1
        assert free(3)+tower(3) == price(3, l)+2
        assert free(4) == price(4, l-1)+price(3, l)+3
        assert tower(5)-tower(4) == 2*price(5, l-2)+5
        assert free(5)+tower(5) == price(5, l)+4
        gain = lam*(l-1)-2**(l-2)
        assert gain == price(3, l)-price(2, l)
        assert gain+2+lam-4+1 == free(4)-tower(4)
        for k in range(l, l+40):
            assert 2**(k-3) >= mu*(k-l+1)


if __name__ == "__main__":
    constants()
    print("Checked constants at levels 4 through 80.")
    print(shortened(), "shortened prefixes")
    print(cycle_check(), "cyclic replays")
    print("Transfers, including tight clips", tower_check(), flush=True)
    lengths = [minimum(n) for n in range(2, 10)]
    print("Four pegs, 2 through 9 disks", lengths)
    assert lengths == [4, 4, 5, 6, 7, 9, 11, 13]
    assert all(length >= 2*n-6+1 for n, length in enumerate(lengths, 2))
