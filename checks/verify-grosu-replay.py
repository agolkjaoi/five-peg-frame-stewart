"""Checks for the replay manuscript. No SAT solver or external packages needed.

Sampled paths are tests of the constructions, not an exhaustive proof.
Run with python checks/verify-grosu-replay.py (without -O).
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("assertions required")
fs = run_path(str(Path(__file__).with_name("verify-grosu-cut.py")))
tet, tri, f4, g4, g5 = (fs[k] for k in ("tet", "tri", "f4", "g4", "g5"))
rng = Random(102416)
seen = Counter()


def E(a):
    return (f4(a)-1)//2 if a else 0


def L(k):
    return (1 << (k-1))-1 if k else 0


def arithmetic():
    for n in range(21):
        assert g5(n) == max(n, 2*n-10)
    for l in range(4, 81):
        v,u,w = tri(l),tri(l-1),tri(l-2)+1
        mu = 1 << (l-3)
        assert v+w == 2*u+2
        assert (1 << (u-1)) + 1 >= mu*v
        assert (1 << (u-1)) >= 2*mu
        c = g5(tet(l-1))-mu*tet(l-1)
        for n in [0,1,2,3]+[tet(i)+j for i in range(1,l+2) for j in (0,1)]:
            assert g5(n) >= c+mu*n
        for n in [tet(l)+1, tet(l+1)]:
            assert g5(n) == 2*c+2*mu*n-2*mu*(u+1)-2
        for a in range(v+3):
            assert g4(a) >= 2+mu*(a-u+l-2)
            assert E(a) >= mu*(a-w+l-2)
        for k in range(2*l+3):
            assert L(k) >= mu*(k-l+3)-1
            assert 1 << k >= mu*(k-l+4)
            if k >= l:
                assert 1 << (k-3) >= mu*(k-l+1)
            if k >= 2:
                assert 1 << (k-2) >= mu*(k-l+2)
    print("Base n=0..20 and scalar checks at levels 4..80 passed.")


@lru_cache(None)
def options(board, p=4):
    top = [len(board)]*p
    for i, a in enumerate(board):
        top[a] = min(top[a], i)
    return [(d,a,b) for a,d in enumerate(top) for b in range(p) if d < top[b]]


def after(board, move):
    d,a,b = move
    assert board[d] == a and a != b and all(x not in (a,b) for x in board[:d])
    return board[:d]+(b,)+board[d+1:]


def walk(start, steps, p=4):
    board = start
    path = []
    for _ in range(steps):
        opts = options(board,p)
        if path and len(opts)>1 and rng.randrange(10):
            d,a,b = path[-1]
            opts = [z for z in opts if z != (d,b,a)]
        move = rng.choice(opts)
        board = after(board,move)
        path.append(move)
    return board,path


def back(moves):
    return [(d,b,a) for d,a,b in reversed(moves)]


def check_replay(moves, selected, order):
    """Recover the initial board, then check actual legality and edge times."""
    assert selected == sorted(set(selected))
    rank = {d:i for i,d in enumerate(order)}
    path = [(rank[moves[t][0]],*moves[t][1:]) for t in selected]
    board = [None]*len(order)
    for d,a,b in path:
        if board[d] is None:
            board[d] = a
    assert None not in board
    board = tuple(board)
    for move in path:
        board = after(board,move)


def first(times):
    return next(iter(times))


def intermediate(start, moves, tau, extra, e, targets):
    # P=0, I=1. The final virtual edge is not included in moves.
    n = len(start)
    core = [i for i in range(n) if i != e]
    ordinary = set(core)-set(extra)
    m = max(core)
    pos = [start]
    for move in moves:
        pos.append(after(pos[-1],move))
    assert all(start[i] == 0 for i in ordinary)
    assert set(pos[tau]) <= {0,1} and set(pos[-1]) <= set(targets)
    if e is not None:
        assert len(extra)==1 and e < extra[0] and pos[tau][e]==1
    def dep(d, t=0):
        return first(i for i in range(t,len(moves)) if moves[i][:2]==(d,0))
    def relevant(d, peg, end):
        return any(board[d]==peg for board in pos[dep(d)+1:end+1])
    s = len(ordinary)
    end = len(moves)
    final_edge = (n,0,first(a for a in (1,2,3) if a not in targets))
    bonus = int(e is not None)
    order = list(range(n))
    if relevant(m,1,tau):
        key = "early"
        keep = list(range(dep(m),end))
        assert end-len(keep) >= E(s)
    else:
        assert pos[tau][m]==0
        upper = dep(m,tau)
        landing = first(t for t in range(upper,end)
                        if moves[t][0]==m and moves[t][2] in targets)
        r = moves[landing][2]
        other = first(a for a in targets if a!=r)
        d = max((j for j in core if j<m and relevant(j,other,end)),default=-1)
        lower = dep(d) if d>=0 else upper
        assert lower<=upper
        a = sum(j<=d for j in ordinary)
        keep = [t for t,(j,src,dst) in enumerate(moves) if j!=e
                and t >= (lower if j<=d else upper) and (j!=m or t<=landing)]
        key = "common" if r==1 else "other" if other==1 else "disjoint"
        strong = e is not None and other==1 and extra[0]>d
        if strong:
            key += "-tower"
            order.remove(e)
        elif e is not None:
            if e<d:
                key += "-early"
                keep.extend(t for t in range(lower,end) if moves[t][0]==e)
            elif any(j==e for j,_,_ in moves[upper:]):
                key += "-late"
                keep.extend(t for t in range(upper,end) if moves[t][0]==e)
            elif d<0:
                key += "-single"
                order.remove(e)
                order.insert(0,e)
                keep.append(first(t for t in range(tau,upper)
                                  if moves[t][0]==e and moves[t][2]==other))
            else:
                key += "-rerank"
                assert lower<tau
                order.remove(e)
                order.insert(order.index(d)+1,e)
                keep.extend(t for t in range(lower,end) if moves[t][0]==e)
        keep.sort()
        assert end-len(keep) >= E(a)+L(s-a+int(strong))
    check_replay(moves+[final_edge],keep+[end],order+[n])
    for l in range(4,10):
        mu=1<<(l-3)
        assert end-len(keep)+mu*(len(order)+1) >= (
            2*mu*(s+1)-mu*(tri(l-2)+1)-1+mu*(len(extra)+bonus))
    seen[key] += 1


def examples(count):
    for _ in range(count):
        n = rng.randint(1,7)
        middle = tuple(rng.randrange(2) for _ in range(n))
        start,reverse = walk(middle,rng.randrange(35))
        end,suffix = walk(middle,rng.randrange(1,35))
        if 0 in end or len(set(end))>2:
            continue
        targets = rng.choice([t for t in [(1,2),(1,3),(2,3)] if set(end)<=set(t)])
        touched = {i for i,v in enumerate(middle) if v==0}
        touched.update(d for d,a,b in reverse if 0 in (a,b))
        outside = [i for i,x in enumerate(start) if x!=0]
        for e in [None]+[i for i in range(n) if middle[i]==1]:
            extra = [i for i in outside if i!=e]
            if not set(extra)<=touched:
                continue
            if e is not None and (len(extra)!=1 or e>extra[0]):
                continue
            args = (start,back(reverse)+suffix,len(reverse),extra,e,targets)
            try:
                intermediate(*args)
            except Exception:
                print("Failed intermediate case",args)
                raise
    print("Intermediate clearing replays:",sum(seen.values()),dict(sorted(seen.items())))



def skip_first(path):
    """Return move indices in a three-peg word witnessing (2) for l>=4."""
    disks=sorted(set(d for d,a,b in path))
    t=len(disks)
    assert t>=2
    if t<=3:
        take=list(range(1,len(path)))
    elif any(d==path[0][0] for d,a,b in path[1:]):
        take=[i for i,(d,a,b) in enumerate(path) if i and d!=disks[0]]
    else:
        lost=path[0][0]
        assert lost in disks[-2:]
        start=first(i for i,(d,a,b) in enumerate(path) if d==disks[-3])
        take=list(range(start,len(path)))
    order=sorted(set(path[i][0] for i in take))
    check_replay(path,take,order)
    assert len(order)>=t-1 and 0 not in take
    for l in range(4,12):
        mu=1<<(l-3)
        assert len(path)-len(take)+mu*len(order)>=mu*(2*t-l)
    return take


def all_three():
    count=0
    # Every legal word up to length eight on the indicated labelled boards.
    def visit(board, path, remaining, used):
        nonlocal count
        if len(used)==len(board):
            skip_first(path)
            count+=1
        if remaining:
            for mv in options(board,3):
                visit(after(board,mv),path+[mv],remaining-1,used|{mv[0]})
    for n in range(2,6):
        for start in product(range(3),repeat=n):
            if start[0]==0:  # symmetry
                visit(start,[],8,set())
    print("Three-peg essential paths tested:",count)


def stack_on(board, target):
    path=[]
    pos=list(board)
    def gather(n,p):
        if not n:
            return
        d=n-1
        if pos[d]!=p:
            a=pos[d]
            gather(d,rng.choice([x for x in range(4) if x not in (a,p)]))
            pos[d]=p
            path.append((d,a,p))
        gather(d,p)
    gather(len(board),target)
    return tuple(pos),path


def bridge(start, end, force=False):
    target=rng.randrange(3 if force else 4)
    return stack_on(start,target)[1]+back(stack_on(end,target)[1])


def check_high(start,moves,s,b,e,h):
    # P=0, I=3. include all low, additional, high, and optional e disks.
    ranks=list(range(s+b+(e is not None)))
    core=[d for d in ranks if d!=e]
    m=len(ranks)
    runs=[]
    pos=[start]
    for i,mv in enumerate(moves):
        pos.append(after(pos[-1],mv))
        if mv[0]>=m:
            edge=set(mv[1:])
            if not runs or edge!=runs[-1][0]:
                runs.append((edge,i))
    first_edge,tau=runs[0]
    end=runs[-1][1]
    assert len(runs)>=1+2**(h-2)
    assert 0 in first_edge or len(runs)>=3
    q=max((d for d in core if any(board[d]==3 for board in pos[tau:end+1])),default=-1)
    c=sum(d<=q for d in core[s:])
    a=sum(d<=q for d in core[:s])
    k=len(core)-a-c
    left=tau
    if q!=-1 and pos[tau][q]==3:
        left=first(i for i,(d,x,y) in enumerate(moves) if d==q and x==0)
    if q!=-1 and pos[tau][q]==0:
        left=first(i for i,(d,x,y) in enumerate(moves) if d==q and x==0 and i>=tau)
    group=[d for d in ranks if d<=q and (d!=e or c==1)]
    lo=[i for i in range(left,end+1) if moves[i][0] in group]
    hi_start=tau if left<=tau else max(i for i in range(tau,left) if moves[i][0]>=m)
    hi=[i for i in range(hi_start,end+1) if moves[i][0]>q and moves[i][0]!=e]
    sub=[moves[i] for i in hi]
    assert all(3 not in mv[1:] for mv in sub)
    assert len(set(d for d,x,y in sub))==k+h
    check_replay(moves,hi,sorted(set(moves[i][0] for i in hi)))
    keep=[hi[i] for i in skip_first(sub)]
    assert min(keep)>=left
    chosen=sorted(lo+keep)
    order=sorted(set(group+[moves[i][0] for i in keep]))
    check_replay(moves,chosen,order)
    assert len(moves)-len(hi)-len(lo)>=E(a)
    for l in range(4,12):
        mu=1<<(l-3)
        target=mu*(2*(s+h-1)-(tri(l-2)+1)+b+(e is not None))
        assert len(moves)-len(chosen)+mu*len(order)>=target
    return (left>tau,left<tau,k>0,e is not None)


def high_examples(number):
    stats=Counter()
    for _ in range(number):
        h=rng.choice([2,3,4])
        high=tuple(rng.randrange(3) for _ in range(h))
        _,word=walk(high,2**h*3,3)
        if len(set(d for d,a,b in word))<h:
            continue
        runs=[]
        for i,(d,a,b) in enumerate(word):
            if not runs or runs[-1]!=3-a-b:
                runs.append(3-a-b)
        if len(runs)<2 or (not runs[0] and len(runs)<3):
            continue
        s=rng.randint(0,4)
        b=rng.randrange(3)
        e=0 if b==1 and rng.randrange(2) else None
        n=s+b+(e is not None)
        # All additional disks start on P here. Mixed initial orders are
        # separately exercised by examples() for the two observations.
        small=(0,)*n
        start=small+high
        moves=[]
        force=n>0 and rng.randrange(2)
        for i,(d,x,y) in enumerate(word):
            peg=3-x-y
            if i and 3-sum(word[i-1][1:])==peg:
                target=small
            else:
                target=tuple(rng.choice([3,peg]) for j in range(n))
                if force:
                    target=target[:-1]+(peg,)
                if not i and e is not None:
                    target=(3,)+target[1:]
            if small!=target:
                moves.extend(bridge(small,target,force))
            small=target
            moves.append((d+n,x,y))
        stats[check_high(start,moves,s,b,e,h)] += 1
    assert any(x for x,y,z,f in stats) and any(y for x,y,z,f in stats)
    assert any(z for x,y,z,f in stats) and any(f for x,y,z,f in stats)
    print("Repeated-change replays:",sum(stats.values()),"branch combinations:",len(stats))


def ranges_of_moves(path,disks):
    ids={d:i for i,d in enumerate(disks)}
    lo,hi=[len(path)]*len(disks),[-1]*len(disks)
    for i,(d,_,_) in enumerate(path):
        a=ids[d]
        lo[a]=min(lo[a],i)
        hi[a]=i
    return lo,hi


def arms(path,disks):
    lo,hi=ranges_of_moves(path,disks)
    a,b=-1,len(path)
    for r in range(len(disks)):
        if max(a,lo[r])>=min(b,hi[r]):
            if hi[r]<a:
                return r,None,a+1
            if lo[r]>b:
                return r,None,b
            assert a<lo[r]==hi[r]<b
            return r,lo[r],lo[r]
        a,b=max(a,lo[r]),min(b,hi[r])
    return len(disks),None,a+1


def free_arm(path,l,prefix=0):
    """Extract a witness for the free four-peg inequality or its extension."""
    mu=1<<(l-3)
    ds=sorted(set(d for d,_,_ in path))
    n=len(ds)
    target=2*mu*n-mu*tri(l)
    actual=sorted(set(d for d,_,_ in path[prefix:]))
    assert len(actual)==n-int(prefix>0)
    r,central,cut=arms(path,ds)
    eps=int(central is not None)
    R=r+eps
    if prefix and (cut<prefix or (eps and central<prefix)):
        if len(actual)<=tri(l)-2:
            choices=[list(range(prefix,len(path)))]
        else:
            choices=[[]]
    else:
        choices=[]
        for side in (list(range(cut-1,-1,-1)),list(range(cut+eps,len(path)))):
            if any(t<prefix for t in side):
                continue
            if not side and not eps and n==0:
                choices.append([])
                continue
            high=[i for i in side if path[i][0] in ds[R:]]
            hd=sorted(set(path[i][0] for i in high))
            assert len(set(x for i in high for x in path[i][1:]))<=3
            sub=[path[i] for i in high]
            if high and high[0]<cut:
                sub=[(d,b,a) for d,a,b in sub]
            hs=set(high)
            fixed=([central] if eps else [])+[i for i in side if i not in hs]
            candidates=[high]
            if len(hd)>=2:
                candidates.append([high[i] for i in skip_first(sub)])
                # This suffix is only used if it still covers the largest.
                start=first(i for i,(d,a,b) in enumerate(sub) if d==hd[-2])
                if any(d==hd[-1] for d,a,b in sub[start:]):
                    candidates.append(high[start:])
            def score(ts):
                return mu*len(set(path[i][0] for i in ts))-len(ts)
            take=max(candidates,key=score)
            choices.append(sorted(fixed+take))
    for pick in choices:
        order=sorted(set(path[i][0] for i in pick))
        assert all(i>=prefix for i in pick)
        assert len(order)<=len(actual)
        check_replay(path,pick,order)
        assert len(path)-len(pick)+mu*len(order)>=target, (n,r,l,eps,path,pick)
    assert choices
    return r,eps


def test_free():
    ref=run_path(str(Path(__file__).with_name("verify-grosu-subwords.py")))
    cases=0
    for l in range(4,10):
        v=tri(l)
        for n in range(v-2,v+l+3):
            path=ref['essential'](n,(0,1,2,3))
            free_arm(path,l)
            free_arm(back(path),l)
            cases+=2
    for i in range(1200):
        n=rng.randint(2,10)
        board=tuple(rng.randrange(4) for _ in range(n))
        _,path=walk(board,rng.randrange(1,70))
        free_arm(path,4)
        cases+=1
    for i in range(1000):
        # A new largest move under a board on just two pegs, then a
        # short prefix touching at most two of the original active disks.
        n=rng.randint(2,13)
        board=tuple(rng.randrange(2) for _ in range(n))
        mid,head=walk(board,rng.randrange(3))
        _,tail=walk(mid,60)
        if set(d for d,_,_ in head)<=set(d for d,_,_ in tail):
            free_arm([(n,2,3)]+head+tail,4,1+len(head))
            cases+=1
    print("Free-arm tests including prefix extensions:",cases)


if __name__=="__main__":
    arithmetic()
    examples(90000)
    all_three()
    high_examples(6000)
    test_free()
