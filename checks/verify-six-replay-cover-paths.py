"""Geometry checks for the cumulative estimate. Sampling is not a premise.

Request pairs are drawn from the pegs empty of all low disks. This
allows more words than those realized by one fixed upper population.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

root = Path(__file__).parent
v = run_path(str(root/"verify-six-replay-covers.py"))
E, G, g4 = v["E"], v["old"]["G"], v["g4"]
boards = run_path(str(root/"verify-six-replay-paths.py"))["boards"]
rng = Random(91731)
common = {1,2,3,4}
stats = Counter()


def sample():
    n = rng.randrange(4,14)
    c = tuple(rng.choices([2,3,4],k=n-1))+(0,)
    moves = []
    # Reverse from a board at the first bottom departure.
    for _ in range(rng.randrange(12,85)):
        i,y = rng.choice([(i,y) for i,x in enumerate(c[:-1]) if x not in c[:i]
                          for y in range(5) if y != x and y not in c[:i]])
        moves.append((i,c[i]))
        c = c[:i]+(y,)+c[i+1:]
    moves.reverse()
    states = list(boards(c,moves+[(n-1,1)]))[:-1]
    # Choose requests, then scan with the completing request reused.
    intervals = []
    used = set()
    for j,state in enumerate(states):
        if set(state) == {0}:
            return
        possible = list(combinations(sorted(common.difference(state)),2))
        if not possible:
            continue
        pair = rng.choice(possible)
        if not used:
            start = j
        used.update(pair)
        if used == common:
            intervals.append((start,j))
            start, used = j,set(pair)
    if not intervals:
        return
    stats["paths"] += 1
    stats["intervals"] += len(intervals)
    ords = [i for i,x in enumerate(c) if x==0]
    first = {i:next((t for t,u in enumerate(states) if u[i]==0),len(states))
             for i,x in enumerate(c) if x!=0}
    shares = sorted(first,key=first.get)
    h = rng.randrange(1,len(shares)+1)
    gamma = max([0]+[j for _,j in intervals if sum(t>j for t in first.values())>=h])
    rest = [(i,j) for i,j in intervals if i>=gamma]
    if not rest:
        return
    active = sorted(ords+shares[:-h])
    stats["switches"] += 1
    stats["later touch"] += any(first[i]>gamma for i in shares[:-h])
    stats["several remaining"] += len(rest)>1
    assert all(first[i]>gamma for i in shares[-h:])
    assert all(first[i]<=rest[0][1] for i in shares[:-h])
    credited = [0]
    for i,y in moves:
        credited.append(credited[-1]+int(i in active))
    copy = gamma-credited[gamma]
    M, e = len(active),len(active)-len(ords)
    data = v["costs"](M,5)
    for l,r in rest:
        top = max([0]+[1+active.index(i) for t,(i,y) in enumerate(moves[l:r],l)
                        if i in active and (states[t][i]==0 or y==0)])
        out = [i for i in active[top:] if states[l][i]!=0]
        assert out == [i for i in active[top:] if states[r][i]!=0]
        assert set(active[:top]+out) <= {i for i,y in moves[l:r]}
        assert G(top)+g4(len(out)) <= credited[r]-credited[l]
        stats["both groups"] += bool(top and out)
    for seq,(l,r) in enumerate(rest,1):
        # The new estimate starts at l and uses all shares touched by r.
        b = sum(t>r for t in first.values())
        current = set(ords+shares[:len(shares)-b])
        d = sum(any(q==i for q,_ in moves[:r]) for i in ords)
        a = len(current)-len(ords)+d
        suffix = sum(q in current for q,_ in moves[l:])
        assert suffix+E(a) >= E(len(current))
        assert len(moves)-copy-E(len(ords)) >= seq*g4(b)+2*(len(shares)-b)
        assert sum(q in first for q,_ in moves[gamma:]) >= G(len(shares))
        assert r-copy >= min(l-copy+G(d+len(shares)), E(d)+int(d>0)+G(d+e))
        stats["chronological"] += 1
    # Propagate simultaneous endpoint and departure prices, using
    # the actual touch history and no numerical failure assumptions.
    constants = (1,5,25,105,385,1281)
    for skip in range(min(3,len(rest))):
        Z = [0]*6
        a = 0
        f = min(j-i for i,j in rest[skip:])
        for number,(l,r) in enumerate(rest[skip:],1):
            e1 = sum(t<=r for t in first.values())
            b = len(shares)-e1
            assert e1 > len(shares)-h
            d = sum(any(q==i for q,_ in moves[:r]) for i in ords)
            raw = number*g4(b)+e1
            if number == 1:
                R = [raw]*6
            else:
                x = max(G(len(shares)-a),g4(b)+e1-a)
                R = [raw]+[max(raw,Z[u-1]+2**(u-1)*a+x) for u in range(1,6)]
            Z = [max(raw,min(R[u],Z[u]+f)) for u in range(6)]
            assert all(r-copy+cost >= 2**u*d+Z[u] for u,cost in enumerate(constants))
            keep = set(ords+shares[:e1])
            for rank in range(d+1,len(ords)+1):
                t = next((t for t,(disk,_) in enumerate(moves) if disk==ords[rank-1]),
                         len(moves))
                paid = r-copy+sum(q in keep for q,_ in moves[r:t])
                assert all(paid+cost >= 2**u*rank+R[u] for u,cost in enumerate(constants))
                stats["slope checks"] += 6
            a = e1
    for x in {j-i for i,j in rest}:
        removed = [(i,j) for i,j in rest if j-i<=x]
        alpha = removed[-1][1]
        depart = [i for i in ords if any(d==i for d,_ in moves[:alpha])]
        d = len(depart)
        a = d+e
        assert active[a:] == ords[d:]
        peak = 1+next(t for t,(i,y) in enumerate(moves) if i==depart[-1]) if d else 0
        assert all(states[peak][i]!=0 for i in active[:a])
        p = credited[alpha]-sum(credited[j]-credited[i] for i,j in removed)
        phi = v["endpoint"](x,M,data)
        assert p >= phi[a]+min(E(d),phi[a])
        B = v["deficit"](phi,e,data,False)
        for s in range(a+1,M+1):
            t = next((t for t,(i,y) in enumerate(moves) if i==active[s-1]),len(moves))
            assert p+credited[t]-credited[alpha]+B >= E(s)
        assert len(moves)-copy-sum(j-i for i,j in removed)+B>=E(M)
        assert p >= G(a)-x+min(E(d),max(0,G(a)-x))
        assert credited[-1]-credited[removed[-1][0]]+E(a) >= E(M)
        stats["cumulative"] += 1
        stats["peak inside"] += any(i<peak<j for i,j in removed)


if __name__ == "__main__":
    for _ in range(4000):
        sample()
    print(stats)
    assert all(stats[key]>0 for key in ("both groups","several remaining",
                                        "peak inside","later touch"))
