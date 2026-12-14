"""Interior observations in a Frame--Stewart preparation.
No external packages. Disks in this file start at zero, smallest first.
"""
from collections import Counter, deque
from functools import cache
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def cell(h, j):
    return comb(j+h-3, h-2)


@cache
def fs(h, n):
    if n == 0:
        return 0
    if h == 3:
        return 2**n - 1
    return min(2*fs(h, n-k)+fs(h-1, k) for k in range(1, n+1))


def smaller(h, n):
    if h == 3:
        return n-1
    return next(r for r in range(n) if 2*fs(h, r)+fs(h-1, n-r) == fs(h, n))


def cost(K, h, n, r):
    tail = 1 if h == 3 else K(h-1, n-r)
    return 2*K(h, r) + tail


def transfer(pegs, first, n, src, dst, *, stop=False, child=None):
    """Emit a full transfer, or through the first move of the bottom disk."""
    if n == 0:
        return
    h = len(pegs)
    if n == 1:
        yield first, src, dst
        return
    if child is None:
        r = smaller(h, n)
        aux = next(v for v in pegs if v not in (src, dst))
    else:
        r, aux = child
    assert aux not in (src, dst)
    assert cost(fs, h, n, r) == fs(h, n)
    yield from transfer(pegs, first, r, src, aux)
    outer = tuple(v for v in pegs if v != aux)
    yield from transfer(outer, first+r, n-r, src, dst, stop=stop)
    if not stop:
        yield from transfer(pegs, first, r, aux, dst)


def lift(h, level, r, x):
    """Sizes and targets along the small-child branch, smallest problem first.
    Source 0, target of the supplied prefix x, desired free set {2,...,h-1}.
    """
    j = next(j for j in range(1, level-2) if cell(h,j) <= r <= cell(h,j+1))
    e = r-cell(h,j)
    sizes = [cell(h,k)+e for k in range(j, level)]
    assert len(sizes) >= 3
    targets = [x]
    for _ in sizes[1:]:
        targets.append(1 if targets[-1] != 1 else 2)
    for u, v in zip(sizes, sizes[1:]):
        assert cost(fs,h,v,u) == fs(h,v)
    return sizes, targets


def replay(board, moves):
    for i, src, dst in moves:
        assert src != dst and board[i] == src
        assert src not in board[:i] and dst not in board[:i]
        board[i] = dst


def check(h, level, r, x):
    sizes, targets = lift(h,level,r,x)
    pegs = tuple(range(h))
    t = sizes[-1]
    b = [x]*r + [0]*(t-r)
    used = 0
    pause = None
    for u, v, y, z in zip(sizes, sizes[1:], targets, targets[1:]):
        if y == 1 and pause is None:
            assert set(b) <= {0,1}
            pause = used
        # The transfer of the first u to y has already happened.
        tail = tuple(a for a in pegs if a != y)
        ops = list(transfer(tail, u, v-u, 0, z, stop=(v==t)))
        if v != t:
            ops.extend(transfer(pegs, 0, u, y, z))
        replay(b, ops)
        used += len(ops)
        if v != t:
            assert b == [z]*v + [0]*(t-v)
    assert pause is not None and b[-1] != 0
    lam = 2**(level-2)
    start = cell(h,level-1)
    assert used+fs(h,r) == (fs(h,t)+1)//2
    assert lam*t-used-fs(h,r) == lam*start-(fs(h,start)+1)//2
    return t, pause, used


@cache
def distance(h, n, peg):
    target = (peg,)*n
    d = {target: 0}
    q = deque([target])
    while q:
        b = q.popleft()
        free = set(range(h))
        for i, x in enumerate(b):
            if x not in free:
                continue
            free.remove(x)
            for y in free:
                v = b[:i]+(y,)+b[i+1:]
                if v not in d:
                    d[v] = d[b]+1
                    q.append(v)
    assert len(d) == h**n
    return d


@cache
def saving(b):
    """Best prefix credit with a free suffix of at least two levels."""
    if not b:
        return 0
    return max(fs(4,r)-distance(4,r,x)[b+(0,)*(r-len(b))]
               for r in range(len(b),7) for x in (1,2,3))


def credits(b, counts):
    scores = []
    for mask in range(1 << len(b)):
        w = tuple(x for j,x in enumerate(b) if mask >> j & 1)
        erased = sum(m for j,m in enumerate(counts) if not (mask >> j & 1))
        scores.append((erased+saving(w), w))
    return max(scores)


def survey(n):
    # For a single packet on four common pegs, use one per erased letter.
    # Strict comparison requires that pegs 2 and 3 be empty before lifting.
    hist = Counter()
    added = 0
    for b, h in distance(4,n,0).items():
        best, kept = credits(b, (1,)*n)
        old = max(sum(not (mask >> j & 1) for j in range(n)) +
                  saving(tuple(x for j,x in enumerate(b) if mask >> j & 1))
                  for mask in range(1 << n)
                  if all(x <= 1 or not (mask >> j & 1) for j,x in enumerate(b)))
        assert best >= old
        hist[max(0,h-best)] += 1
        added += old < h <= best
    return hist, added


def two_layers():
    # Actual indices 0..3, virtual indices 4..10 on peg 0 and 11 on 2.
    # The inner bottom moves during the outer preparation.
    pegs = tuple(range(4))
    b = [2]*4+[0]*7+[2]
    ops = list(transfer((0,1,3), 4,3,0,1))
    ops += list(transfer(pegs,0,4,2,1))
    replay(b,ops)
    assert b == [1]*7+[0]*4+[2]
    replay(b,[(11,2,3)])
    tail = list(transfer((0,2,3),7,4,0,2,stop=True))
    replay(b,tail)
    assert len(ops) == 16 and len(tail) == 8
    assert 8*4 + (8*8-25) + (8*4-8-9) == 86


if __name__ == "__main__":
    ntests = 0
    for h, level in product(range(3,8), range(4,8)):
        for r in range(1, cell(h,level-2)+1):
            for x in range(1,h):
                check(h,level,r,x)
                ntests += 1
    print("Lifted continuations with a pause:", ntests)
    two_layers()
    print("Two-layer witness: 32 + 39 + 15 = 86")
    for a, expected in [(4,(145,80)), (5,(358,238)), (6,(784,564))]:
        hist, added = survey(a)
        print("n =", a, "shortfalls:", sorted(hist.items()), "additional:", added)
        assert (hist[0],added) == expected
