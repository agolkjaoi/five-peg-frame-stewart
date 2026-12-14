"""Word-level checks. Slots are bitmasks, disk sizes increase with index.
This checks the examples, independent of Lean's general convolution theorem.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

A, B, C, D = 1, 2, 4, 8
W = (A|B, B|C, C|D, A|D, A|C, B|C, B|D, C|D, B|C, A|B, A|D)
X = ((2,D,B), (5,B,A), (9,A,C))  # number of letters of W already passed
PATH = ((2,B,A), (3,C,B), (0,D,C), (1,D,A), (0,C,A), (3,B,C),
        (4,B,D), (3,C,D), (5,B,C), (0,A,B), (1,A,D))


def play(start, path, limit=3):
    c = list(start)
    word = []
    counts = [0]*len(c)
    for i,x,y in path:
        assert c[i] == x and x != y and not any(v & (x|y) for v in c[:i])
        counts[i] += 1
        c[i] = y
        word.append(x|y)
    assert min(counts) >= 1 and max(counts) <= limit
    return tuple(word)


def least(word, pegs):
    """Minimum number of moves of one disk, with no activity requirement."""
    free = pegs
    n = 0
    for mask in word:
        free &= ~mask
        if not free:
            free = pegs & ~mask
            if not free:
                return float("inf")
            n += 1
    return n


def one_disk(word, pegs, limit):
    """All insertions of 1..limit moves, including repeated boundary times."""
    def go(i, x, emitted, actions):
        if i == len(word):
            if actions:
                yield emitted, actions
        elif not word[i] & x:
            yield from go(i+1, x, emitted+(word[i],), actions)
        if len(actions) < limit:
            for y in pegs:
                if y != x:
                    yield from go(i, y, emitted+(x|y,), actions+((i,x,y),))
    for x in pegs:
        yield from go(0, x, (), ())


def short_example():
    start = (D,D,B,C,B,B)
    assert play(start, PATH) == W
    merged = [(i+1,x,y) for i,x,y in PATH]
    for i,x,y in reversed(X):
        merged.insert(i,(0,x,y))
    u = play((D,)+start, merged)
    assert list(one_disk(W, (A,B,C,D), 3)) == [(u,X)]
    assert least(W, 15) == 3 and least(u, 15) == 6
    assert (least(W[:6],15), least(W[5:],15)) == (2,1)
    assert (least(u[:7],15), least(u[6:],15)) == (3,3)
    for t in (7,11,13,14):
        assert least(W,t) >= 4 and least(u,t) >= 4
    assert set(W) == set(u) == {a|b for a,b in combinations((A,B,C,D),2)}
    print("Six disks -> seven disks, lengths:",len(W),len(u))
    print("Minimum one-disk movements, before/after:",
          [(t,least(W,t),least(u,t)) for t in (7,11,13,14,15)])


def center_examples():
    cycle = (A|B,B|C,C|D,D|16,16|A)
    assert least(cycle*3,31) == 4
    assert any(least((cycle*3)[:i+1],31) >= 2 and least((cycle*3)[i:],31) >= 2
               for i in range(15))
    # A word meeting the sharp threshold using three pegs.
    w = (A|B,A|C,B|C)
    assert least((w*2)[:5],7) == 4
    E = 16
    minimal = (A|B,D|E,B|C,D|E,A|B,D|E,B|C,D|E,A|B)
    assert play((C,A,D),[(1,A,B),(2,D,E),(0,C,B),(2,E,D),(0,B,A),
                         (2,D,E),(1,B,C),(2,E,D),(0,A,B)],4) == minimal
    assert least(minimal,31) == 4
    # Four ABC moves and one DE move, in order. The upper bound is in the text.
    selected = play((C,C,A,D),[(2,A,B),(3,D,E),(0,C,B),(0,B,A),(1,C,B)])
    assert selected == tuple(minimal[i] for i in (0,1,2,4,6))
    assert 4*4-len(selected) == 11
    # Another minimum-length word with three moves per active disk.
    capped = play((A,A,B),[(0,A,C),(2,B,D),(0,C,E),(1,A,B),(2,D,A),
                          (1,B,C),(0,E,B),(1,C,D),(2,A,C)])
    assert least(capped,31) == 4 and len(capped) == 9
    for q in range(3,31):
        ps = [1<<i for i in range(q)]
        head, tail = ((ps[0]|ps[1],ps[1]|ps[2]) if q%2
                      else (ps[0]|ps[1],)*2)
        rest = [ps[i]|ps[i+1] for i in range(2+q%2,q,2)]
        # Each gap contains all remaining disjoint pairs.
        word = [head]
        for k in range(4):
            word.extend(rest)
            word.append(tail if k%2 == 0 else head)
        if q%2 == 0:
            word = (([head]+rest)*4)[:1+4*((q-1)//2)]
        assert len(word) == 1+4*((q-1)//2) and least(word,sum(ps)) == 4
    print("Splits for the center bound verified")


def rounds(p, mu):
    """A walk of one larger disk, with mu phases on all but one peg."""
    pegs = [1<<i for i in range(p)]
    gaps = [pegs[i%p] for i in range(mu)]
    prev = next(x for x in pegs if x != gaps[0])
    w, u = [], []
    for i, g in enumerate(gaps):
        active = [x for x in pegs if x != g]
        assert prev in active
        for _ in range(2*mu-1):
            seen = prev
            for v in active:
                if v != prev:
                    w.append(prev|v)
                    u.append(prev|v)
                    prev = v
                    seen |= v
            assert seen == sum(active)
        if i+1 < mu:
            if prev == gaps[i+1]:
                v = next(x for x in active if x != prev)
                w.append(prev|v)
                u.append(prev|v)
                prev = v
            u.append(g|gaps[i+1])
    assert least(w,sum(pegs)) == mu-1
    assert least(u,sum(pegs)) >= mu
    for t in combinations(pegs,min(p,mu)-1):
        assert least(w,sum(t)) >= mu and least(u,sum(t)) >= mu


if __name__ == "__main__":
    short_example()
    center_examples()
    for p in range(3,9):
        for mu in range(2,9):
            rounds(p,mu)
    print("Repeated-round witnesses: 42 cases")
