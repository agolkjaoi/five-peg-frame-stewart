"""Arithmetic and explicit equality cases for the proposed four-peg subword inequality.

Run python checks/verify-grosu-subwords.py. Only the numerical reductions
and the listed families are checked. The universal subword claim is open.
"""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("assertions required")
fs = run_path(str(Path(__file__).with_name("verify-grosu-cut.py")))
tet, tri, f4, g4, g5 = (fs[t] for t in ("tet","tri","f4","g4","g5"))


def bound(l):
    lam = 1 << (l-2)
    mu = lam//2
    u, v = tri(l-1), tri(l)
    K = mu*u-g4(u)
    assert K == mu*v-g4(v)
    assert v < 2*u+1
    # At r=0 the two-cut estimate is stronger than the one-arm test.
    for n in range(tet(l)+1,tet(l+1)+1):
        assert 1+g4((n-1)//2)+g4(n//2) >= g5(n)
        assert g5(n) == 2*(g5(tet(l-1))-mu*tet(l-1))+lam*n-lam*(u+1)-2
    for t in range(tet(l+1)+1):
        assert g5(t) >= g5(tet(l-1))+mu*(t-tet(l-1))

    def profit(h):
        # Keep k cheapest disks from the input arm. Its length is >= g4(h).
        k = min(h,v)
        lower = max(g4(h),mu*k+((h-k)*g4(h)+h-1)//h) if h else 0
        return lam*h-lower

    # Beyond U_(l+1) the uncapped lambda*h-G4(h) decreases.
    stop = tri(l+1)
    threshold = lam*(u+1)+1
    max_raw = lam*v-g4(v)
    while lam*stop-g4(stop)+max_raw > threshold:
        stop += 1
    prof = [profit(h) for h in range(stop)]
    cases = [(a,b) for a in range(stop) for b in range(a+1)
             if a+b >= 2*u+1 and prof[a]+prof[b] > threshold]
    upper = max(a for a,b in cases)
    total = max(a+b for a,b in cases)
    # For the common-cut four-peg support at a larger slope.
    def support(j,m):
        return 3+(1 << (j-2))*(m-j*j+2*j-3)
    assert support(l,0)+2*K == -threshold
    # For small levels only use the elementary result. At levels >= 9
    # the existing switch manuscript supplies the stronger total bound.
    if l >= 9:
        assert g4(tri(l-1)-2) > lam
        assert 1+lam*(2-tri(l-1)+l-2) < 0
        while max(support(j,total)-support(l,total)
                  for j in range(l,l+8)) >= 2*K:
            total -= 1
    # A free arm with h<=v pays its full linear price by keeping all disks.
    # A tower arm pays the other price by prefix deletion.
    for h in range(stop+1):
        if h<=v:
            assert mu*h >= 2+lam*(h-v+l-1)+K
        if h>=3:
            assert mu*min(h,v)+g4(h)-3 >= 1+lam*(h-u+l-2)+K
        else:
            assert mu*h >= 1+lam*(h-u+l-2)+K
    return v,upper,total


# Disks are numbered from zero. The two pieces below are individually
# on four pegs and start at the same five-peg configuration.
def transfer(n, pegs, offset=0):
    if not n:
        return []
    a,b,*spare = pegs
    if n==1:
        return [(offset,a,b)]
    if len(pegs)==3:
        c, = spare
        return (transfer(n-1,(a,c,b),offset) + [(offset+n-1,a,b)]
                + transfer(n-1,(c,b,a),offset))
    c,d = spare
    t = next(i for i in range(n) if 2*f4(i)+(1<<(n-i))-1 == f4(n))
    return (transfer(t,(a,c,b,d),offset)+transfer(n-t,(a,b,d),offset+t)
            +transfer(t,(c,b,a,d),offset))


def clip(n,pegs,offset=0):
    # Initial segment of an FS transfer through its first bottom move.
    full=transfer(n,pegs,offset)
    return full[:(len(full)+1)//2]


def reverse(path):
    return [(d,b,a) for d,a,b in reversed(path)]


def essential(n,pegs,offset=0):
    # Retain the suffix starting at the bottom move of each parking group.
    a,b,c,d=pegs
    t=next(i for i in range(n) if 2*f4(i)+(1<<(n-i))-1 == f4(n))
    s=n-1-t
    assert s>0 and t>0
    return (reverse(clip(t,(c,a,b,d),offset))
            +reverse(clip(s,(d,a,b),offset+t))
            +[(offset+n-1,a,b)])


def recover(n, path, offset=0):
    pos=[None]*n
    for d,a,b in path:
        if pos[d-offset] is None:
            pos[d-offset]=a
    assert None not in pos
    return pos


def play(initial,path):
    pos=initial[:]
    top=[[] for _ in range(5)]
    for d in reversed(range(len(pos))):
        top[pos[d]].append(d)
    for d,a,b in path:
        assert a!=b and top[a][-1]==d and (not top[b] or top[b][-1]>d)
        top[a].pop()
        top[b].append(d)


def embeds(needle,haystack):
    it=iter(haystack)
    for _,a,b in needle:
        for _,x,y in it:
            if (x==a and y==b) or (x==b and y==a):
                break
        else:
            return False
    return True


def equality_case(l):
    lam=1<<(l-2)
    mu=lam//2
    u,v=tri(l-1),tri(l)
    # Smaller tower disks on peg 0 block only that peg on the left.
    # On the right all free-arm disks are larger and do not obstruct it.
    left=essential(v,(1,2,3,4),u)
    right=clip(u,(0,2,3,4))
    center=[0]*u+recover(v,left,u)
    play(center,left)
    play(center,right)
    assert len(left)==g4(v) and len(right)==(f4(u)+1)//2
    assert all(0 not in (a,b) for d,a,b in left)
    assert all(1 not in (a,b) for d,a,b in right)
    # Both arms even have a witness at the lower end u of the plateau.
    sub=essential(u,(0,2,3,4))
    other=reverse(essential(u,(3,1,2,4)))
    for short,arm in [(sub,right),(other,left)]:
        play(recover(u,short),short)
        assert len(short)==g4(u) and embeds(short,arm)
    J1=mu*u-len(other)
    J2=mu*u-len(sub)
    assert max(mu*j-g4(j) for j in range(u)) < J2
    assert mu*u-len(right)<J2  # projecting a whole subset would fail
    assert J1==J2==mu*u-g4(u)
    assert len(left)+len(right)+J1+J2==lam*(v+u-u-1)-1


if __name__=="__main__":
    print("level | subword cap | input per arm | combined input")
    for l in range(5,18):
        v,h,m=bound(l)
        print(l,v,h,m,flush=True)
        assert v<=153 and h<=212 and m<=388
        equality_case(l)
    print("Arithmetic and 13 equality cases passed. General inequality open.")
