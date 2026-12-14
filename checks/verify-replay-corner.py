"""Checks for the four-peg corner penalty. No third party packages.
All disk numbers start at zero. A move is (rank, source, target).
The finite checks are independent of the induction on unbounded paths.
"""
from collections import Counter, deque
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


def apply(c, seq):
    for i,x,y in seq:
        assert c[i] == x and y != x and x not in c[:i] and y not in c[:i]
        c = c[:i]+(y,)+c[i+1:]
    return c


def rev(seq):
    return tuple((i,y,x) for i,x,y in reversed(seq))


def letters(seq):
    return tuple(3-x-y for _,x,y in seq)


def cyclic(seq):
    return (all(x != y for x,y in zip(seq,seq[1:])) and
            all(len(set(seq[i:i+3])) == 3 for i in range(len(seq)-2)))


@cache
def tr(n,x,y):
    if not n:
        return ()
    a = 3-x-y
    return tr(n-1,x,a)+((n-1,x,y),)+tr(n-1,a,y)


def from_corner(c,x):
    if not c:
        return ()
    n,y = len(c)-1,c[-1]
    if x == y:
        return from_corner(c[:-1],x)
    a = 3-x-y
    return tr(n,x,a)+((n,x,y),)+from_corner(c[:-1],a)


def prep(c):
    """Activate everyone, ending at the given board."""
    n = len(c)
    if n == 1:
        return ((0,(c[0]+1)%3,c[0]),)
    a = next(x for x in range(3) if x not in c[-2:])
    return ((n-1,3-a-c[-1],c[-1]),)+from_corner(c[:-1],a)


def dist(n,x):
    root = (x,)*n
    q = deque([root])
    d = {root:0}
    while q:
        c = q.popleft()
        free = {0,1,2}
        for i,y in enumerate(c):
            if y not in free:
                continue
            free.remove(y)
            for z in free:
                v = c[:i]+(z,)+c[i+1:]
                if v not in d:
                    d[v] = d[c]+1
                    q.append(v)
    assert len(d) == 3**n
    return d


def corner_check(max_z):
    H = [None]+[[dist(z,x) for x in range(3)] for z in range(1,max_z+1)]
    count = Counter()
    for z in range(1,max_z+1):
        zero = (0,)*z
        for c in product(range(3), repeat=z):
            t = prep(c)
            assert len(t) <= 2**(z-1) and len({i for i,_,_ in t}) == z
            assert apply(apply(c,rev(t)),t) == c
            w = from_corner(c,0)
            assert len(w) == H[z][0][c] and apply(zero,w) == c
            p = 2**z-1-min(H[z][i][c] for i in (1,2))
            gap = len(w)-p
            count["boards"] += 1
            if c[-1] == 0:
                if z > 1:
                    assert p == 2**(z-1)-1-min(H[z-1][i][c[:-1]] for i in (1,2))
                continue
            assert p >= 2**(z-1) and gap >= 0
            returns = len(w)-len({(i,y) for i,_,y in w if y != 0})
            assert returns >= gap
            assert len(t) <= p
            for r in range(1,z):
                low,top = c[:r],c[r:]
                j = len(top)
                h = 2**(j-1)
                uj = from_corner(top,0)
                assert uj == tuple((i-r,x,y) for i,x,y in w if i>=r)
                pj = 2**j-1-min(H[j][i][top] for i in (1,2))
                assert p >= 2**r*pj
                assert len(prep(low)) <= p-pj
                # Any sequence of b+1 distinct-adjacent symbols, b>=1,
                # can be met using b transfers and a prescribed last leg.
                for b in {h,h-1,h//2,1,pj-1}:
                    if not (1 <= b < pj):
                        continue
                    cost = b*(2**r-1)+max(H[r][i][low] for i in range(3))
                    assert cost <= p-pj
                    assert len(w)-len(uj)-cost+(len(uj)-pj) >= gap
                count["splits"] += 1
    return count


def repair(prefix, tail, h):
    # Both candidates have the original h+1 letters in total.
    for start in (0,1):
        part = prefix[start:start+h]
        for i,a in enumerate(tail):
            if cyclic(part+(a,)):
                return part+(a,)
    raise AssertionError((prefix,tail,h))


def cyclic_witness(word,k):
    # A cyclic word of length 1+2**(k-2) covers k disks.
    assert len(word) == 1+2**(k-2) and cyclic(word)
    x,y = word[0],word[-1]
    a = 3-x-y
    seq = ((k-1,y,a),)+tr(k-2,x,y)+((k-2,x,a),)
    assert letters(seq) == word
    apply((x,)*(k-1)+(y,),seq)


def core_check(max_j):
    count = Counter()
    for j in range(1,max_j+1):
        h = 2**(j-1)
        for c in product(range(3),repeat=j):
            x = c[-1]
            if x == 0:
                continue
            w = from_corner(c,0)
            pat = (0,)+letters(w)
            start = pat[:h+1]
            cyclic_witness(start,j+1)
            full = 2**j-1
            p = full-len(from_corner(c,x))
            gap = len(w)-p
            if j>=3:
                cyclic_witness(start[:h//2+1],j)
            for dest in (1,2):
                tail = rev(from_corner(c,dest))
                assert apply(c,tail) == (dest,)*j
                assert len(w)+len(tail) >= full+gap
                assert len(w)-h+len(tail) >= h-1+gap
                if len(w)>h and p==h:
                    chosen = repair(start,letters(tail),h)
                    cyclic_witness(chosen,j+1)
                    assert h-1 >= 1
                    count["tight replacements"] += 1
                count["completions"] += 1
    # The cost comparison for arbitrary tails uses only whether
    # one letter is available. Every pair of distinct letters suffices.
    for j in range(2,16):
        h = 2**(j-1)
        pat = (0,)+letters(tr(j,0,1))[:h]
        for a,b in product(range(3),repeat=2):
            if a != b:
                cyclic_witness(repair(pat,(a,b),h),j+1)
    return count


def slopes():
    for l in range(4,80):
        mu = 2**(l-3)
        for k in range(1,2*l+8):
            free = 2*mu*k-mu*l
            tower = 2*mu*k-mu*(l-2)-1
            if k <= l:
                assert mu*k >= free
            else:
                assert mu*(k-1)+2**(k-3) >= free
            if k <= l-2:
                assert mu*k >= tower
            else:
                assert mu*k+2**(k-2)-1 >= tower


if __name__ == "__main__":
    print(corner_check(8))
    print(core_check(8))
    slopes()
    print("Free and tower clips through level 79 OK")
