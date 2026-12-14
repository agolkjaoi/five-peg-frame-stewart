"""Exact companion to section 9 of six-replay-covers.md."""
from runpy import run_path
from pathlib import Path
from fractions import Fraction
from math import comb, ceil
from functools import lru_cache
from bisect import bisect_right

if not __debug__:
    raise RuntimeError("Run without -O")

v = run_path(str(Path(__file__).with_name("verify-six-replay-covers.py")))
E, g4, F, T, deficit = (v[n] for n in ("E","g4","frame4","T","deficit"))
G = v["old"]["G"]
mu, J, K, P = 1024, 25, 389, 235
C = mu*T(13)-E(T(13))
L = mu*K-C
data = v["costs"](K,Fraction(49,10))
assert (J,K,P) == (2*13-1,T(14)+J,T(13)-4*13+1)


@lru_cache(None)
def phi(x):
    e, g, opt, _, _ = data
    h = bisect_right(g,x)-1
    # Costs are integral, so round the whole minimum upward.
    out = []
    for m in range(K+1):
        u = min(h,opt[m])
        out.append(max(0,e[m-u]+(49*(g[u]-x)+9)//10))
    return out


def small(j,lo,hi):
    f = F(j)
    for k in range(P,K+1):
        for g in range(1,min(J,K-k)+1):
            assert E(k)+phi(f-1)[k+g] >= mu*(k+g)-C
            assert E(k)+G(k+g) >= mu*(k+g)-C
    U = deficit(phi(f-1),J,data,True)
    B0 = deficit(phi(f-1),J,data,False)
    x = f
    R = Fraction(4)
    while x < L:
        y = x+x//48+1
        B = min(L,deficit(phi(y-1),J,data,False))
        R += Fraction(B-U,x)-Fraction(B-U,y)
        x = y
    R += Fraction(L-U,x)
    assert U <= B0 < L
    for b in range(lo,hi+1):
        h = min(b,j)
        assert U+ceil(R)*F(h) <= (2*h-b)*mu
    if j == 10:
        assert B0+ceil(R) <= 2*mu and g4(15)==34
    else:
        for b in range(lo):
            for g in range(max(1,b),J+1):
                h = min(g,4)
                assert F(h)<=34 and min(U,(g-b)*mu)+F(h)*(R+Fraction(B0,34)) <= (2*h-b)*mu
    print("first pass",j,U,B0,ceil(R),lo,hi)


def restart(g, crossing, A):
    j = 17
    f = F(j)
    e = g-j
    budget = mu*(2*j-g)
    setup = A+f+int(crossing)*f
    q = (budget-setup)//f
    critical = setup+(q+1)*f-budget
    assert q>=0 and 1 <= critical <= f
    # Every counted complete interval ends before t.
    # D_x <= max(0,Y+B_x'-e*mu) and D_x <= Y+cap.
    cap = (L//2 if crossing else L)-mu*g
    assert cap >= 0
    x = f
    R = Fraction(0)
    while x < L:
        y = x+x//240+1
        B = deficit(phi(y-1)[:K-j+1],e,data,False)
        paid = max(0,critical+min(cap,B-e*mu))
        R += Fraction(paid,x)-Fraction(paid,y)
        x = y
    R += Fraction(critical+cap,x)
    print("second pass",g,int(crossing),q,critical,ceil(1000*R),1000*(q+1))
    assert R < q+1


if __name__ == "__main__":
    A = v["corner14"]()
    assert A[17] == 329 and F(17)==193
    small(10,1,14)
    small(17,4,17)
    for g in range(18,26):
        for crossing in (False,True):
            restart(g,crossing,A[17])
    for x in (0,1,48,192,321,525,3000,10000):
        for n,value in enumerate(phi(x)):
            direct = min(10*E(n-u)+49*(g4(u)-x) for u in range(n+1) if g4(u)<=x)
            assert value == max(0,(direct+9)//10)
    s = lambda a: comb(a+3,4)
    tower = 1+sum((s(a+1)-s(a))*(1<<a) for a in range(1,12))
    line = mu*s(12)-(tower+11)//4
    assert (tower+11)%4 == 0 and (s(13),line,line//1023+1)==(1820,1093629,1070)
