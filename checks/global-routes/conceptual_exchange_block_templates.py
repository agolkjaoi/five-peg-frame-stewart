"""Optimize all positive integer block sizes for fixed legal move templates.

Each meta disk is a consecutive rank block. Smaller blocks stay stationary
while one block is transferred by Frame--Stewart on the unoccupied pegs.
This gives a genuine constructive upper bound for every positive block size.
For a fixed template the cost separates by block and each block cost is
(discretely) convex, so merging its marginal-cost streams solves the allocation
problem for every total size. These computations seek improved algorithms;
they are not lower-bound verifications of the ordinary conjecture.
"""
from functools import lru_cache
from pathlib import Path
import json,heapq,math,sys

@lru_cache(None)
def increment(p,a):
    # F_p(a+1)-F_p(a), including a=0.
    if p==2:return 1 if a==0 else math.inf
    if a==0:return 1
    k=0
    while math.comb(k+p-2,p-2)<=a:k+=1
    return 1<<k
@lru_cache(None)
def fs(p,a):
    return sum(increment(p,j) for j in range(a))

def profile(template,pegs=None):
    p=pegs or template['p'];n=template['n'];board=[0]*n
    coefficients=[[0]*(p+1) for _ in range(n)]
    for d,src,dst in template['moves']:
        assert board[d]==src and src!=dst
        assert all(board[s] not in (src,dst) for s in range(d))
        available=p-len(set(board[:d]))
        coefficients[d][available]+=1;board[d]=dst
    assert len(set(board))==1
    return p,coefficients

def optimize(template,Nmax,pegs=None):
    p,c=profile(template,pegs);m=len(c);sizes=[1]*m;cost=sum(sum(row) for row in c)
    def marginal(i,a):return sum(q*increment(k,a) for k,q in enumerate(c[i]) if q)
    heap=[]
    for i in range(m):heapq.heappush(heap,(marginal(i,1),i))
    best=(cost-fs(p,m),m,tuple(sizes),cost,fs(p,m));failures=[];zero=[]
    for N in range(m,Nmax+1):
        gap=cost-fs(p,N)
        if gap<best[0]:best=(gap,N,tuple(sizes),cost,fs(p,N))
        if gap==0:zero.append(N)
        if gap<0:failures.append(dict(N=N,sizes=sizes.copy(),cost=cost,FS=fs(p,N)))
        if N<Nmax:
            delta,i=heapq.heappop(heap)
            if math.isinf(delta):break
            cost+=delta;sizes[i]+=1
            heapq.heappush(heap,(marginal(i,sizes[i]),i))
    return dict(meta_pegs=template['p'],pegs=p,meta_disks=m,
                coefficients=[{str(k):q for k,q in enumerate(row) if q} for row in c],
                total_sizes_checked=Nmax,best=dict(gap=best[0],N=best[1],sizes=best[2],cost=best[3],FS=best[4]),
                equal_sizes=zero,counterexamples=failures)

if __name__=='__main__':
    Nmax=int(sys.argv[1]) if len(sys.argv)>1 else 1000
    templates=[]
    for name in ['conceptual_exchange_weighted4_7.jsonl','conceptual_exchange_weighted5_7.jsonl']:
        templates.extend(json.loads(line) for line in Path(__file__).with_name(name).read_text().splitlines())
    seen=set()
    for t in templates:
        p,c=profile(t,5);key=tuple(tuple(row) for row in c)
        if key in seen:continue
        seen.add(key)
        print(json.dumps(optimize(t,Nmax,5)))
