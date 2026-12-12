"""Replay small counterexamples to stronger exchange assertions.

No mathematical claim here is a counterexample to the ordinary unweighted
Frame--Stewart conjecture. Run with --exact to recompute the two weighted
corner-to-corner distances by an independent Dijkstra implementation.
"""
from pathlib import Path
from functools import lru_cache
import heapq,json,sys

def weighted_frame_stewart(weights,pegs):
    @lru_cache(None)
    def cost(lo,hi,p):
        if hi==lo:return 0
        if hi==lo+1:return weights[lo]
        if p<3:return float('inf')
        return min(2*cost(lo,split,p)+cost(split,hi,p-1)
                   for split in range(lo,hi))
    return cost(0,len(weights),pegs)

def replay(case):
    n,p=case['n'],case['p']
    board=case['initial'].copy();counts=[0]*n;history=[board.copy()]
    for d,src,dst in case['moves']:
        assert 0<=d<n and 0<=src<p and 0<=dst<p and src!=dst
        assert board[d]==src
        assert all(board[s] not in (src,dst) for s in range(d))
        board[d]=dst;counts[d]+=1;history.append(board.copy())
    assert board==case['final'] and counts==case['counts']
    return history

def exact_weighted(case):
    p,n=case['p'],case['n'];weights=case['weights']
    radix=[p**d for d in range(n)]
    target=p**n-1;dist={0:0};queue=[(0,0)]
    while queue:
        du,u=heapq.heappop(queue)
        if du!=dist[u]:continue
        if u==target:return du
        top=[n]*p;s=u
        for d in range(n):
            a=s%p;s//=p
            if top[a]==n:top[a]=d
        for src,d in enumerate(top):
            if d==n:continue
            for dst in range(p):
                if top[dst]<=d:continue
                v=u+(dst-src)*radix[d];dv=du+weights[d]
                if dv<dist.get(v,float('inf')):
                    dist[v]=dv;heapq.heappush(queue,(dv,v))

cases=json.loads(Path(__file__).with_name('conceptual_exchange_counterexamples.json').read_text())
for case in cases:
    history=replay(case)
    out=dict(name=case['name'],legal=True,length=len(case['moves']))
    if 'weights' in case:
        observed=sum(a*b for a,b in zip(case['weights'],case['counts']))
        fs=weighted_frame_stewart(tuple(case['weights']),case['p'])
        assert observed==case['cost']<fs==case['fs']
        out.update(witness_cost=observed,minimum_FS_cost=fs)
        if '--exact' in sys.argv:
            out['exact_graph_distance']=exact_weighted(case)
    if 'bottom_groups' in case:
        final=case['final'];used=set(final)
        assert 0 not in used and len(used)<=case['p']-2
        frozen=True
        for peg in used:
            bottom=max(i for i,a in enumerate(final) if a==peg)
            visitors=[i for i in range(case['n']) if any(s[i]==peg for s in history)]
            assert bottom==max(visitors)
            first=next(t for t,s in enumerate(history) if s[bottom]==peg)
            assert all(s[bottom]==peg for s in history[first:])
        sums=[sum(case['counts'][d] for d in group) for group in case['bottom_groups']]
        assert sums==case['group_counts']
        out.update(final_bottoms_frozen=True,group_counts=sums,
                   serial_group_costs=case['serial_group_costs'])
    if 'Gamma' in case:
        assert all(c==2 for c in case['counts'])
        assert len(case['moves'])<2*case['Gamma']
        out.update(each_disk_moves=2,two_times_Gamma=2*case['Gamma'])
    print(json.dumps(out))
