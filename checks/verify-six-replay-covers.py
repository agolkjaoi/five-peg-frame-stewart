"""Exact scalar certificate for docs/en/six-replay-covers.md.

This checks levels 14..60, not the path arguments. No floating point,
board search, or optimization packages. The old proof covers 61 onward.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

old = run_path(str(Path(__file__).with_name("verify-six-replay-tail.py")))
E, E4, T = (old[name] for name in ("E", "E4", "T"))


def g4(n):
    return (E4(n)+4)//2 if n >= 3 else n


def frame4(n):
    return 2*E4(n)+1 if n else 0


def costs(limit,c):
    """Merge the increments of E5 and c Gamma4, preferring E5 on ties."""
    e = [E(n) for n in range(limit+1)]
    g = [g4(n) for n in range(limit+1)]
    a = [E4(n) for n in range(limit+1)]
    for seq in (e, g):
        assert all(seq[i-1]+seq[i+1] >= 2*seq[i] for i in range(1,limit))
    opt = [0]
    low = [0]
    u = 0
    for s in range(1,limit+1):
        if e[s-u]-e[s-u-1] > c*(g[u+1]-g[u]):
            u += 1
        opt.append(u)
        w = bisect_left(a,e[s],1)
        assert 1 <= w <= s and a[w] >= e[s]
        low.append(s-w+1)
    return e, g, opt, low, c


def endpoint(x, k, data):
    e, g, opt, _, c = data
    h = bisect_right(g,x,0,k+1)-1
    phi = [0]*(k+1)
    for n in range(1,k+1):
        u = min(h,opt[n])
        phi[n] = max(0,e[n-u]+c*(g[u]-x))
    return phi


def deficit(phi, J, data, base):
    e, _, _, low, _ = data
    z = 3
    for s in range(1,len(phi)):
        a = low[s]
        charge = e[max(0,a-J)]
        if not base:
            charge = min(charge,phi[a])
        z = max(z,e[s]-phi[s]-phi[a]-charge)
    return z


def corner14():
    """A and C on four pegs, D and H on five pegs. Small s use the
    corner theorem. H is needed only at a request with P as target."""
    K = T(15)+27
    f = [0]+[frame4(n) for n in range(1,K+1)]
    h = [0]+[2*E(n)+1 for n in range(1,K+1)]
    A, C, D = [0], [0], [0]
    for n in range(1,K+1):
        A.append(min([f[n] if n <= 5 else 2*f[n]]+
                     [A[n-w]+2*f[n-w]+(1<<w)+(1<<(w-1))-2 for w in range(1,n+1)]))
        C.append(min([A[n]]+[A[n-w]+f[n-w]+(1<<w)-1 for w in range(1,n+1)]))
        D.append(min(D[n-w]+h[n-w]+A[w] for w in range(1,n+1)))
        H = min(D[n-w]+h[n-w]+C[w] for w in range(1,n+1))
        assert H <= 5*old["G"](n), (n,H)
        if n <= 389:
            assert 10*H <= 49*old["G"](n), (n,H)
    return A


def certify(l, data, report=False, short=False):
    mu = 1 << (l-3)
    J = 2*l-1
    k = T(l+1)+J
    p = T(l)-4*l+1
    L = mu*(k-T(l))+E(T(l))
    j = l+3 if l == 15 else l+4
    if l == 14:
        j = 10 if short else 21
    f = frame4(j)
    phi = endpoint(f-1,k,data)
    U = deficit(phi,J,data,True)
    assert 0 < p <= k
    if l == 14:
        for m in range(p,k+1):
            for g in range(min(k-m,J)+1):
                assert E(m)+phi[m+g] >= mu*(m+g-T(l))+E(T(l))
    else:
        assert phi[p] >= mu*J, (l,p,phi[p],mu*J)
    assert 1 <= j <= J and U < L
    B0 = deficit(phi,J,data,False)
    assert U <= B0 < L
    # At each upper endpoint y-1 count all durations d < y.
    # All weights for a duration in [x,y) telescope to 1/x.
    x = f
    R = Fraction(4)
    bands = 0
    while x < L:
        y = x+x//16+1 if l == 15 else 2*x
        if l == 14:
            y = x+x//48+1
        B = min(L,deficit(endpoint(y-1,k,data),J,data,False))
        assert U <= B
        R += Fraction(B-U,x)-Fraction(B-U,y)
        x = y
        bands += 1
    R += Fraction(L-U,x)
    rounded = -(-R.numerator//R.denominator)
    first, last = 1, J
    if short:
        assert l == 14 and g4(16)<f<=g4(17)
        last = 16
    if l == 14 and not short:
        first = 3
        # With no duration below 49, use up to three shares from the start.
        for b in range(3):
            for g in range(max(1,b),J+1):
                h = min(g,3)
                assert frame4(h) <= 49
                loss = min(U,(g-b)*mu)
                assert loss+frame4(h)*(Fraction(B0,49)+rounded) <= (2*h-b)*mu
    else:
        assert B0+rounded <= 2*mu, (l,B0,rounded,mu)
    margin = min((2*min(b,j)-b)*mu-U-rounded*frame4(min(j,b))
                 for b in range(first,last+1))
    assert margin >= 0, (l,U,rounded,margin)
    if report:
        print(l,k,p,j,f,mu,U,B0,rounded,first,last,margin)
    return bands+1, k*(bands+1)


def crosscheck(data):
    c = data[-1]
    # Compare to literal enumeration, including caps and ties.
    for x in [0,1,2,3,5,10,19,43,99,200,288,300,512,3000,10**15]:
        phi = endpoint(x,190,data)
        for n,value in enumerate(phi):
            direct = min(E(n-u)+c*g4(u) for u in range(n+1) if g4(u)<=x)
            assert value == max(0,direct-c*x)
    # Independent summation of the six-peg tower increments.
    s = lambda v: comb(v+3,4)
    tower = 1+sum((s(v+1)-s(v))*(1<<v) for v in range(1,13))
    line = (1<<11)*s(13)-(tower+11)//4
    assert (tower+11)%4 == 0
    assert (s(14),line,line//2047+1) == (2380,2957309,1445)


if __name__ == "__main__":
    corner14()
    small = costs(T(15)+27,5)
    crosscheck(small)
    data = costs(T(61)+119,6)
    crosscheck(data)
    print("l K P0 j* T mu U B0 ceil(R0) b-min b-max min-margin")
    results = [certify(14,small,True,short) for short in (True,False)]
    results += [certify(l,data,l in (15,16,17,18,20,25,30,40,50,60)) for l in range(15,61)]
    print(len(results)-1,"levels,",sum(x for x,_ in results),"endpoint tables,",
          sum(y for _,y in results),"rank tests")
