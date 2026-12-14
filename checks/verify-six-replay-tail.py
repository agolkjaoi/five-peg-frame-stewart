"""Integer portion of the large-level six-peg replay argument.

Test breakpoints, never disk boards of the target sizes. The proof for
levels >= 4096 is analytic. The alternate check below uses slope lists.
"""
from math import comb, isqrt
from time import perf_counter
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")


def T(s):
    return comb(s,3)


def level(n):
    assert n>0
    # Start above the cube root with a power of two. All subsequent
    # comparisons and costs are exact integer operations.
    y=1<<(((6*n).bit_length()+2)//3)
    while True:
        z=(2*y+6*n//(y*y))//3
        if z>=y:
            break
        y=z
    s=max(3,y)
    while T(s+1)<=n:
        s+=1
    assert T(s)<=n<T(s+1)
    return s


def E(n):
    if not n:
        return 0
    s=level(n)
    return ((comb(s-2,2)+1+n-T(s))<<(s-3))-1


def G(n):
    return (E(n)+5)//2 if n>=4 else n


def E4(n):
    if not n:
        return 0
    s=(1+isqrt(1+8*n))//2
    return (s-2+n-comb(s,2))<<(s-2)


def first(lo,hi,f):
    assert f(hi)
    while lo<hi:
        mid=(lo+hi)//2
        if f(mid):
            hi=mid
        else:
            lo=mid+1
    return lo


def check(l, analytic=False, report=True):
    mu=1<<(l-3)
    U=3*mu//4
    J=2*l-1
    K=T(l+1)+J
    P=T(l)-4*l+1
    L=mu*(K-T(l))+E(T(l))
    F=lambda j: 2*E4(j)+1
    # One integer j for the largest possible packet. Concavity in b
    # gives all intermediate b. For large l it suffices to use j=b.
    if l<145:
        limit,j=max((((2*h-J)*mu-U)//F(h),h) for h in range(J//2+1,J+1))
    else:
        j=J
        limit=(J*mu-U)//F(J)
    if analytic:
        w=isqrt(l)
        V=T(3*w)
    else:
        V=first(J,P-2,lambda v: L<=(limit-2)*G(v))
    M=(L-1)//G(V)+3
    assert J<=V<P-1 and E(P-V)>=mu*J
    assert U+15*K+1<=2*mu
    assert U+M<=mu and U+M*F(j)<=mu*(2*j-J)
    if l<145:
        # Also check the integer choice for every size directly.
        for b in range(1,J+1):
            assert U+M*F(min(j,b))<=mu*(2*min(j,b)-b)
    # Testing one cell at a time reduces the omitted-peg threshold.
    # Above 144 use one common W. Where E(n)<=U the test is automatic.
    start=first(1,K,lambda n:E(n)>U)
    ranges=[(start,K)] if l>=145 else [
        (max(start,T(s)),min(K,T(s+1))) for s in range(level(start),level(K)+1)]
    worst=None
    count=0
    for lo,hi in ranges:
        W=comb(11*l//10,2) if analytic else first(1,K,lambda n:E4(n)>=E(hi))
        assert W>0 and E4(W)>=E(hi)
        pts={lo,hi}
        for shift in (0,V,W+J):
            if shift>hi:
                continue
            if lo<=shift:
                pts.add(shift)
            s=level(max(1,lo-shift))
            while T(s)+shift<=hi:
                if T(s)+shift>=lo:
                    pts.add(T(s)+shift)
                s+=1
        for n in pts:
            gap=E(max(0,n-W-J))+E(max(0,n-V))+U-E(n)
            if worst is None or gap<worst[0]:
                worst=gap,n,W
            count+=1
    if report:
        print(l,V,j,P,K,count,worst[1],worst[2],worst[0]>=0)
    assert worst[0]>=0, (l,V,j,worst)
    return count


def crosscheck():
    p=run_path(str(Path(__file__).with_name("verify-replay-packets.py")))
    for n in range(1,141):
        assert 2*E(n)+1==p["plan"](5,n)
        assert 2*E4(n)+1==p["plan"](4,n)
    cost=1
    for s in range(3,5001):
        assert level(T(s))==s and level(T(s+1)-1)==s
        assert 2*E(T(s))+1==cost
        cost+=comb(s,2)*(1<<(s-2))
        assert 2*E(T(s+1)-1)+1==cost-(1<<(s-2))


if __name__=="__main__":
    t=perf_counter()
    crosscheck()
    print("level V j P K checks worst-n W pass")
    count=sum(check(l,report=l in (61,62,70,90,120,144,145,200,300,500,1000,2000,4095))
              for l in range(61,4096))
    print("Finite checks",4096-61,"levels,",count,"breakpoints")
    for l in (4096,4097,5000,8192,10000,65536):
        check(l,analytic=True)
    assert comb(64,4)==635376
    print("Elapsed",round(perf_counter()-t,2),"seconds")
