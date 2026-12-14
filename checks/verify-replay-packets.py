"""Arithmetic and independent checks of the choice of the two cuts."""
from functools import cache
from math import comb, isqrt
from random import Random


if not __debug__:
    raise RuntimeError("Run without -O")


def four(n):
    l = (1+isqrt(1+8*n))//2
    return 1+(l-2+n-comb(l,2))*2**(l-1)


def five(n):
    if not n:
        return 0
    l = 3
    while comb(l+1,3) < n:
        l += 1
    return 1+sum((comb(j,3)-comb(j-1,3))*2**(j-3)
                 for j in range(4,l+1)) + (n-comb(l,3))*2**(l-2)


@cache
def plan(p,n):
    if n == 0:
        return 0
    if p == 3:
        return 2**n-1
    return min(2*plan(p,n-i)+plan(p-1,i) for i in range(1,n+1))


def K(q,w):
    row = [0]*(q+1)
    for power in range(1,w.bit_length()):
        row[2] = 2**power-1
        for i in range(3,q+1):
            row[i] = 2*row[i]+row[i-1]+i-1
    return row[q]


def stats(l):
    mu = 2**(l-3)
    K3 = 2*mu*(l-1)-1
    top = comb(l,2)
    assert K3 == K(3,2*mu)
    assert K(4,2*mu) == 2*mu*(top+1)-2
    # Linear first range and second range (existing corner bounds).
    def upper(a):
        if a <= 3:
            return 2*a-1
        if a <= 5:
            return 4*a-7
        return 2*four(a)
    minimum = next(a for a in range(1,top+1) if upper(a) >= mu+a)
    p = max(1,l-(l-1).bit_length()-4)
    assert minimum > comb(p,2)
    # Distinct contributions from the frozen packet and the other two sets.
    # For fixed b, r+2*x >= a-b, so the smallest possible b satisfies:
    gamma = lambda b: (four(b)+7)//4 if b>=2 else b
    frozen = next(b for b in range(minimum+1)
                  if gamma(b)+mu*(minimum-b) < 2*K3)
    assert frozen >= max(0,minimum-4*(l-1)+1)
    return l, minimum, top, frozen


def check_constants():
    for n in range(130):
        assert four(n) == plan(4,n)
        assert five(n) == plan(5,n)
    for l in range(4,36):
        mu = 2**(l-3)
        lo,hi = comb(l,3),comb(l+1,3)
        d = K(5,mu)+4-(K(4,mu)+3)
        def slack(k):
            return d-mu*k+(five(k)-1)//2 if k else d
        assert slack(lo) == slack(hi) == 0
        for k in {0,1,lo-1,lo,hi,hi+1,hi+12,hi*2}:
            assert slack(k) >= max(0,(lo-k)*(mu//2),(k-hi)*mu)


def check_cut(c, history, f, I, P):
    # All active below f are either shared residents of the four common
    # pegs or ordinary disks starting on P. Disk f never moves.
    v = [[] for _ in c]
    for t,(i,x,y) in enumerate(history):
        v[i].append(t)
    active = [i for i in range(f) if v[i]]
    if len(active)!=f:
        return None
    u = [i for i in active if c[i] == P]
    S = set(active)-set(u)
    if not S:
        return None
    k = next((i for i,d in enumerate(u) if any(v[j][-1]<v[d][0] for j in range(d))),len(u))
    t = v[u[k-1]][0] if k else 0
    tau = v[u[k]][0] if k<len(u) else t
    cap = u[k] if k<len(u) else f
    a = {i for i in S if i<cap and v[i][-1]>=t}
    x = {i for i in S-a if v[i][-1]>=tau}
    F = S-a-x
    b = list(c)
    for i,_,y in history[:tau]:
        b[i] = y
    if k<len(u):
        d = next(i for i in range(cap) if v[i][-1]<tau)
        B = b[d]
        assert B != P
    else:
        B = I
    assert all(v[i][-1]>=t for i in u[:k])
    assert all(i >= cap for i in x)
    assert all(i>u[k-1] for i in S-a) if k else True
    for step,(i,y,z) in enumerate(history):
        if step<tau:
            if i>f:
                assert {y,z}.isdisjoint({P,I})
            if i in S-a:
                assert P not in (y,z)
            assert i not in u[k:]
        elif i not in a and i not in u[:k]:
            assert i >= cap and B not in (y,z)
        if i in F:
            assert step<tau and P not in (y,z)
    if not a:
        assert all(P not in (y,z) for i,y,z in history[:tau] if i in S or i>f)
    return k<len(u),B!=I,bool(a),bool(x),bool(F)


def sample():
    rng = Random(1601)
    accepted = 0
    shapes = set()
    for _ in range(5000):
        f = rng.randrange(1,7)
        I,P = 0,4
        start = [rng.randrange(5) for i in range(f)]+[I]+[rng.randrange(1,5) for _ in range(3)]
        board = start[:]
        hist = []
        for _ in range(rng.randrange(8,65)):
            edges = []
            for i,y in enumerate(board):
                if i!=f and y not in board[:i]:
                    edges.extend((i,y,z) for z in range(5) if y!=z and z not in board[:i])
            if not edges:
                break
            i,y,z = rng.choice(edges)
            hist.append((i,y,z))
            board[i] = z
        key = check_cut(start,hist,f,I,P)
        if key is not None:
            shapes.add(key)
            accepted += 1
    assert len(shapes) >= 10
    print("Sampled legal cuts:",accepted,"shapes:",len(shapes))


if __name__ == "__main__":
    check_constants()
    sample()
    print("level min-packet max-packet min-frozen")
    for l in (5,6,7,8,9,10,12,16,20,30,40,50,80,100,200,500,1000):
        print(*stats(l))
