"""Geometry, accounting and sample checks for the first-cut manuscript.
Only standard Python is required. Does not rely on a six-peg price.
"""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

packet = run_path(str(Path(__file__).with_name("verify-replay-packets.py")))
five = packet["five"]
P, I = 4, 0


def legal(c, edge):
    d, x, y = edge
    return c[d] == x and x != y and x not in c[:d] and y not in c[:d]


def after(c, edge):
    assert legal(c, edge)
    d, _, y = edge
    return c[:d]+(y,)+c[d+1:]


def frontier(k, edges, target):
    """Compress a tower evacuation, keeping the trajectory of its maximum
    outside disk as a separate count. target is the second peg to clear."""
    boards = [(P,)*k]
    for e in edges:
        boards.append(after(boards[-1], e))
    assert set(boards[-1]).isdisjoint({P, target})
    maxima = [max((i for i in range(k) if b[i] != P), default=-1) for b in boards]
    index = [max(t for t, a in enumerate(maxima) if a < i) for i in range(k)]
    index.append(len(edges))
    keep = []
    for i in range(k):
        a, b = index[i:i+2]
        assert a < b and edges[a][:2] == (i, P)
        # Erase loops in the trajectory of i up to the next boundary.
        path, slots = [P], []
        for t in range(a,b):
            d, x, y = edges[t]
            if d != i:
                continue
            assert x == path[-1]
            if y in path:
                q = path.index(y)
                slots, path = slots[:q], path[:q+1]
            else:
                slots.append(t)
                path.append(y)
        assert len(slots) <= 4
        keep.extend(slots)
        keep.extend(t for t in range(b,len(edges)) if edges[t][0] == i)
    c = (P,)*k
    for t in sorted(keep):
        c = after(c, edges[t])
    assert c == boards[-1]
    changes = 0
    for t, (d, x, y) in enumerate(edges):
        j, h = maxima[t:t+2]
        if j == h and d != j:
            continue
        changes += 1
        if t in keep:
            assert index[d] <= t < index[d+1]
    assert changes <= 4*k + len(edges)-len(keep)
    assert len(keep) >= (five(k+1)-1)//2
    return len(edges)-len(keep)


def timeline(start, edges):
    b, times = [start], [[] for _ in start]
    for t,e in enumerate(edges):
        times[e[0]].append(t)
        b.append(after(b[-1], e))
    return b,times


def check(start, edges, f, stats):
    b,times = timeline(start, edges)
    if not all(times[:f]):
        return
    tower = [i for i in range(f) if start[i] == P]
    shares = set(range(f))-set(tower)
    if not shares:
        return
    first = lambda d: times[d][0]
    last = lambda d: times[d][-1]
    k = next((i for i,d in enumerate(tower)
              if any(last(j)<first(d) for j in range(d))), len(tower))
    t = first(tower[k-1]) if k else 0
    cap = tower[k] if k < len(tower) else f
    tau = first(cap) if cap != f else t
    r = {i for i in shares if i < cap and last(i)>=t}
    frozen = {i for i in shares-r if last(i)<tau}
    late = {i for i in frozen if last(i)>=t}
    assert all(i>cap for i in late)
    # Full suffix from t, dropping only >f moves before tau.
    n = {i for i,x,y in edges[tau:]} - r - set(tower[:k])
    full = {i for j,(i,x,y) in enumerate(edges) if j>=t and (i<f or j>=tau)}
    assert len(full)==k+len(r)+len(n)+len(late)
    stats["late"] += bool(late)

    early = [i for i in range(cap) if last(i)<t]
    if early:
        size, v = min(early), t
        B = b[t][size]
        stats["early barrier"] += 1
    elif cap == f:
        size, v, B = cap, t, I
        stats["no remaining ordinary"] += 1
    else:
        size = cap
        v = min(last(i) for i in range(cap))
        B = edges[v][2]
        stats["first finish"] += 1
    assert B!=P and v>=t and all(last(i)>=v for i in range(size))
    assert set(range(size)) == (set(tower[:k]) | {i for i in r if i<size})
    stop = t if early or cap==f else tau
    assert all(P not in (x,y) for i,x,y in edges[:stop] if i>=size)
    assert all(B not in (x,y) for i,x,y in edges[v:] if i>=size)
    assert all(first(i)<=tau for i in tower[:k])
    g = size-k
    heights = [sum(x!=P for x in c[:size]) for c in b[:v+1]]
    h = min(heights)
    stats["cuts"] += 1
    stats["two outside"] += h>=2
    group_test(size,k,g,heights.index(h),h,t,v,b,edges,stats)
    if h>1:
        return
    a = heights.index(h)
    resident = [i for i in range(size) if b[a][i]==P]
    outside = [i for i in range(size) if b[a][i]!=P]
    assert len(resident)==k+g-h
    if a>0:
        stats["new origin"] += 1
    if a>t:
        stats["after t"] += 1
    starts = [next(q for q in times[d] if q>=a) for d in resident]
    assert all(x<=stop for x in starts) and starts==sorted(starts)
    # Recut using the residents of P at the new origin.
    m = len(resident)
    j = next((i for i,d in enumerate(resident)
              if any(last(q)<starts[i] for q in range(d))), m)
    tj = starts[j-1] if j else a
    z = max(tj,v)
    end = starts[j] if j<m else z
    assert end>=z
    limit = resident[j] if j<m else size
    if j<m:
        assert end>v
        blocked = next(q for q in range(limit) if last(q)<end)
        peg = b[end][blocked]
        assert peg!=P
        stats["shorter tower"] += 1
    else:
        peg = B
    assert all(last(i)>=z for i in resident[:j])
    track = h==1 and outside[0]<limit and last(outside[0])>=z
    if h and not track:
        stats["copy outsider"] += 1
        u = outside[0]
        if u<limit:
            assert j and u>resident[j-1] and last(u)<tj
        assert all(P not in (x,y) for i,x,y in edges[a:end] if i==u)
        if last(u)>=end:
            assert u>=limit
    low = set(resident[:j]) | (set(outside) if track else set())
    assert all(q>max(low,default=-1) for q in range(size) if q not in low)
    assert all(P not in (x,y) for i,x,y in edges[a:end] if i not in low)
    assert all(peg not in (x,y) for i,x,y in edges[end:] if i not in low)
    assert all(last(i)>=z for i in low)
    if j:
        label = {d:i for i,d in enumerate(resident[:j-1])}
        evacuation = [(label[i],x,y) for i,x,y in edges[a:tj] if i in label]
        saved = frontier(j-1,evacuation,edges[tj][2])
        stats["shortened"] += saved>0
    if not track:
        return
    stats["one marker"] += 1
    # Pay one move for every change. Other upper slots must stay clear.
    def location(q):
        possible = [d for d in resident[:j] if b[q][d]!=P]
        return b[q][possible[-1] if possible else outside[0]]
    changes = sum(location(i)!=location(i+1) for i in range(a,v))
    assert all(location(q)!=P for q in range(a,v+1))
    assert all(location(q) not in edges[q][1:] for q in range(a,v)
               if edges[q][0] not in low)
    cost = sum(i in low for i,x,y in edges[a:z])
    e = (five(j)-1)//2 if j else 0
    assert changes<=cost-e+4*max(0,j-1)
    assert (sum(i in low for i,x,y in edges[a:v])
            >= sum(location(q)!=location(q+1) for q in range(a,v)))



def cost_bound(b,h):
    return 5*sum(4**(u-1)*comb(b,u) for u in range(1,h+1))


def erase_suffix_loops(b, edges, target, h):
    """For each rank, shorten the projected walk on the whole upper set.
    Chronological loop erasure leaves all smaller letters in place."""
    start = (P,)*b
    boards,_ = timeline(start,edges)
    assert set(boards[-1]).isdisjoint({P,target})
    keep = set(range(len(edges)))
    for i in range(b):
        walk = [start[i:]]
        loc = {walk[0]:0}
        path = []
        for q,(d,x,y) in enumerate(edges):
            if q not in keep or d<i:
                continue
            assert walk[-1] == boards[q][i:]
            nxt = boards[q+1][i:]
            if nxt in loc:
                index = loc[nxt]
                while len(path)>index:
                    del loc[walk.pop()]
                    keep.remove(path.pop())
                keep.remove(q)
            else:
                loc[nxt] = len(walk)
                walk.append(nxt)
                path.append(q)
        assert walk[-1]==boards[-1][i:]
        assert len(set(walk))==len(walk)
    reduced,_ = timeline(start,[edges[q] for q in sorted(keep)])
    assert reduced[-1]==boards[-1]
    assert len(keep)>=(five(b+1)-1)//2
    count = lambda q: sum(x!=P for x in boards[q][edges[q][0]+1:])<h
    assert sum(count(q) for q in keep)<=cost_bound(b,h)
    return len(edges)-len(keep)


def group_test(G,k,g,alpha,h,t,v,b,edges,stats):
    low = set(range(G))
    m = G-h
    tower = [i for i in low if b[alpha][i]==P]
    assert len(tower)==m
    if not m:
        assert k==0
        return
    omit = max(tower)
    if alpha<=t:
        assert k and edges[t][0] == omit
        cut = t
        target = edges[cut][2]
        slots = range(alpha,t)
    else:
        cut = max(q for q in range(t,alpha) if edges[q][0]==omit and edges[q][2]==P)
        target = edges[cut][1]
        slots = range(alpha-1,cut,-1)
    ranks = [i for i in tower if i!=omit]
    assert all(b[cut][i] not in {P,target} for i in ranks)
    evac = [(ranks.index(edges[q][0]),*(edges[q][1:] if alpha<=t else edges[q][:0:-1]))
            for q in slots if edges[q][0] in ranks]
    erase_suffix_loops(m-1,evac,target,max(1,h))
    stats["reverse tower" if alpha>t else "forward tower"] += 1
    e = (five(m)-1)//2
    D = sum(i in low for i,x,y in edges[:v])-e
    assert D>=0
    if not h:
        return
    priority = sorted(low,key=lambda i:(i in ranks,i),reverse=True)
    chosen = lambda q: [i for i in priority if b[q][i]!=P][:h]
    reps = chosen(0)
    changes = [0]*h
    for q,(i,x,y) in enumerate(edges[:v]):
        new = chosen(q+1)
        assert len(new)==h
        left = set(reps)-set(new)
        add = set(new)-set(reps)
        assert len(left)==len(add)<=1
        if i not in low:
            assert not left and all(b[q][d] not in {x,y} for d in reps)
        old = [b[q][d] for d in reps]
        if left:
            reps[reps.index(left.pop())] = add.pop()
        jump = [int(old[j]!=b[q+1][d]) for j,d in enumerate(reps)]
        assert sum(jump)<=1
        changes = [a+c for a,c in zip(changes,jump)]
    assert sum(changes)<=D+cost_bound(m-1,h)
    if h==1:
        assert sum(changes)<=D+4*(m-1)
    stats["several markers"] += h>=2
    # A counted move changes at most one of the top d outside places.
    d = max(h,2*h-4)
    erase_suffix_loops(m-1,evac,target,d)
    seen = set()
    last_slot = 0
    count = 0
    events = [0]
    for q,(i,x,y) in enumerate(edges[:v]):
        before = [a for a in priority if b[q][a]!=P][:d]
        after_set = [a for a in priority if b[q+1][a]!=P][:d]
        events.append(events[-1]+int(i in before or i in after_set))
        if i in low:
            continue
        if not seen:
            last_slot = q
        seen.update((x,y))
        if len(seen)==4:
            assert events[q]-events[last_slot]>=d
            seen = {x,y}
            last_slot = q
            count += 1
    cap = 4*(m-1) if d==1 else cost_bound(m-1,d)
    assert d*count<=events[-1]<=D+cap
    stats["cover intervals"] += count


def constants_many():
    def limit(l,h):
        b = comb(l+1,3)+4*(l-1)-h-2
        if h==1:
            return 4*b+3
        return cost_bound(b,d)+3*d
    four = packet['four']
    for h in range(1,15):
        d = max(h,2*h-4)
        a = max(j for j in range(h+1) if four(j)<=d)
        w = 2*(a+Fraction(d-four(a),four(a+1)-four(a)))-h
        if h==14:
            assert w<0
            break
        l = next(i for i in range(14,701) if limit(i,h)<=w*2**(i-3))
        print("outside, events, surplus, level",h,d,w,l)
        assert l == (14,31,50,70,113,159,206,255,305,356,409,463,518)[h-1]
        assert 2*(l-2)**d>=(l+1)**d
        for j in range(l,701):
            assert limit(j,h)<=w*2**(j-3)


def samples():
    rng = Random(48837)
    stats = Counter()
    for _ in range(24000):
        f = rng.randrange(1,9)
        start = tuple(rng.choices(range(5),k=f))+(I,1,2,3)
        b = start
        edges = []
        for step in range(rng.randrange(6,62)):
            opts = [(d,x,y) for d,x in enumerate(b) if d!=f and x not in b[:d]
                    for y in range(5) if y!=x and y not in b[:d]]
            e = rng.choice(opts)
            edges.append(e)
            b = after(b,e)
        check(start,edges,f,stats)
    assert min(stats.values())>0
    print(stats)


def arithmetic():
    for l in range(4,401):
        mu = 2**(l-3)
        K = 2*mu*(l-1)-1
        T = comb(l+1,2)
        assert T*mu == packet["K"](4,mu)+3+K
        assert (T+l+1)*2*mu == packet["K"](4,2*mu)+3+packet["K"](3,4*mu)
        m = comb(l+1,3)+4*(l-1)-1
        assert (4*(m-2)+2<=mu) == (l>=14)
        if l>=14:
            assert 2*m >= comb(l+2,3)+4*l-1
    print("Checked constants through 400")


if __name__=="__main__":
    arithmetic()
    constants_many()
    samples()
