"""The duration-order test for level 12 in six-replay-covers.md.

All comparisons are exact. A call to capacity returns an upper bound
on the number of intervals by lower-bounding successive durations.
"""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

v = run_path(str(Path(__file__).with_name("verify-six-replay-covers.py")))
E, E4, G, g4, F, T = v["E"], v["E4"], v["old"]["G"], v["g4"], v["frame4"], v["T"]
mu, J, K, P = 512, 23, 309, 173
assert (J,K,P) == (2*12-1,T(13)+J,T(12)-4*12+1)
C = mu*T(12)-E(T(12))
L = mu*K-C
e5, g, _, low, _ = v["costs"](K,5)
e4 = [E4(n) for n in range(K+1)]
g5 = [G(n) for n in range(K+1)]


def corners():
    f = [F(n) for n in range(K+1)]
    h = [0]+[2*E(n)+1 for n in range(1,K+1)]
    A, Ap, D, H = [0], [0], [0], [0]
    for n in range(1,K+1):
        opts = [f[n] if n<=5 else 2*f[n]]
        for w in range(1,n+1):
            z = n-w
            one = (1<<w)-1
            # The occupied option requires at least three large disks.
            two = f[z]+(1<<(w-1))+(1<<max(0,w-2))-2
            opts.append(A[z]+f[z]+max(one,two))
        A.append(min(opts))
        Ap.append(min([A[n]]+[A[n-w]+f[n-w]+(1<<w)-1 for w in range(1,n+1)]))
        D.append(min(D[n-w]+h[n-w]+A[w] for w in range(1,n+1)))
        H.append(min(D[n-w]+h[n-w]+Ap[w] for w in range(1,n+1)))
    assert all(H[n]>=max(H[n-1],e5[n]) for n in range(1,K+1))
    return A,H


A,H = corners()


@lru_cache(None)
def phi(x):
    h = bisect_right(g,x)-1
    cost = [H[bisect_right(g5,x-g[u])-1] for u in range(h+1)]
    out = [0]*(K+1)
    # The least minimizer cannot decrease with m because E is convex.
    u = 0
    for m in range(K+1):
        if e5[m] <= cost[0]:
            continue
        z,u = min((e5[m-b]-cost[b],b) for b in range(u,min(h,m)+1))
        out[m] = max(0,z)
    return out


@lru_cache(None)
def deficit(x,shares,limit,base=False):
    p = phi(x)
    z = 3
    for s in range(1,limit+1):
        if e5[s]-p[s] <= z:
            continue
        # Smaller a have E4(s-a) >= E(s).
        for a in range(s-1,low[s]-1,-1):
            if e5[s]-e4[s-a] <= z:
                break
            if e5[s]-p[s]-p[a] <= z:
                continue
            left = e5[max(0,a-shares)]
            if not base:
                left = min(left,p[a])
            out = max(p[s],e4[s-a]+p[a+1])
            z = max(z,e5[s]-out-p[a]-left)
    return z


def preliminary(j,lo,hi):
    f = F(j)
    for k in range(P,K+1):
        for r in range(1,min(J,K-k)+1):
            assert E(k)+min(phi(f-1)[k+r],G(k+r)) >= mu*(k+r)-C
    U = deficit(f-1,J,K,True)
    B0 = deficit(f-1,J,K)
    x = f
    R = Fraction(4)
    while x < L:
        y = x+x//20+1
        B = min(L,deficit(y-1,J,K))
        R += Fraction(B-U,x)-Fraction(B-U,y)
        x = y
    R += Fraction(L-U,x)
    assert U <= B0 < L
    for b in range(lo,hi+1):
        h = min(b,j)
        assert U+ceil(R)*F(h) <= (2*h-b)*mu
    if j == 6:
        assert B0+ceil(R)<=2*mu and g4(10)==14
    else:
        for b in range(lo):
            for r in range(max(1,b),J+1):
                h = min(r,3)
                assert F(h)<=14 and min(U,(r-b)*mu)+F(h)*(ceil(R)+Fraction(B0,14)) <= (2*h-b)*mu
    print("preliminary",j,U,B0,ceil(R),lo,hi)


def capacity(r,cross,allowance,untouched=None):
    # r denotes g in the text. The fixed projection omits the last 15
    # shares. In the adaptive projection we keep at least r-b earliest
    # shares at the last endpoint of the i shortest intervals.
    total = (L//2 if cross else L)-mu*r+allowance
    s, d, i = 0,F(15),0
    while s <= total:
        i += 1
        b = 15 if untouched is None else max(u for u in range(15) if i*g4(u)<=untouched)
        # If d_i >= d then B(d_i) >= s+d+(r-b)*mu-allowance.
        # Three successive lower bounds suffice. Convergence is not needed.
        for _ in range(3):
            lo, hi = d,L
            while lo < hi:
                m = (lo+hi)//2
                if deficit(m,r-b,K-b) >= s+d+(r-b)*mu-allowance:
                    hi = m
                else:
                    lo = m+1
            if d==lo:
                break
            d = lo
        s += d
    return i-1


def check_order(r,cross):
    f = F(15)
    setup = A[15]+(1+cross)*f
    budget = mu*(30-r)
    q, rem = divmod(budget-setup,f)
    assert q>=0 and (A[15],f)==(177,129)
    if r==23 and not cross:
        raw = (24-r)*mu-3
        assert raw==509
        bound = raw
        for _ in range(5):
            N = capacity(r,False,raw,bound)
            smaller = setup+N*f-budget-1
            print("adaptive",bound,N,smaller,flush=True)
            assert smaller < bound
            if smaller < 0:
                return
            bound = smaller
        raise AssertionError("adaptive test inconclusive")
    # A failure with more than q+1 intervals can discard the cheapest
    # ones, each of duration at least f. Test the last q+1.
    allowed = f-rem-1
    N = capacity(r,cross,allowed)
    print("order",r,int(cross),allowed,N,q,flush=True)
    assert N<=q


def independent():
    for x in (0,1,16,128,200,513,1500,6000,12000,51200):
        p = phi(x)
        for m in range(K+1):
            value = min(e5[m-u]-H[bisect_right(g5,x-g[u])-1]
                        for u in range(m+1) if g[u]<=x)
            assert p[m]==max(0,value)
        for b in (0,15):
            best = max(e5[s]-max(p[s],e4[s-a]+p[a+1])-p[a]-min(p[a],e5[max(0,a-(J-b))])
                       for s in range(1,K-b+1) for a in range(s))
            assert max(3,best)==deficit(x,J-b,K-b)
    knot = lambda i: comb(i+3,4)
    tower = 1+sum((knot(i+1)-knot(i))*(1<<i) for i in range(1,11))
    intercept = mu*knot(11)-(tower+11)//4
    assert (tower+11)%4==0 and (knot(12),intercept,intercept//511+1)==(1365,394749,773)


if __name__ == "__main__":
    independent()
    preliminary(6,1,9)
    preliminary(15,3,14)
    for r in range(23,14,-1):
        for cross in (False,True):
            check_order(r,cross)
    print("All level-12 scalar checks passed")
