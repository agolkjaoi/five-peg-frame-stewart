"""Finite obstruction search for a path-dependent cost-one outside shadow.

Physical r disks on q+1 pegs, parking peg q, at least j outside at all
times. Virtual j disks use q pegs and may move at most once per actual
move. Virtual occupied pegs must be occupied by physical outside disks.
The BFS keeps *all* currently possible virtual configurations, so failure
excludes even an offline, history-dependent shadow, not just a static map.
"""
import collections, itertools, json, sys

r = int(sys.argv[1]) if len(sys.argv)>1 else 3
j = int(sys.argv[2]) if len(sys.argv)>2 else 2
q = int(sys.argv[3]) if len(sys.argv)>3 else 4

def neighbors(s, p):
    top=[len(s)]*p
    for d,a in enumerate(s): top[a]=min(top[a],d)
    for a,d in enumerate(top):
        if d==len(s): continue
        for b,e in enumerate(top):
            if d<e:
                t=list(s);t[d]=b
                yield tuple(t),(d,a,b)

phys=[s for s in itertools.product(range(q+1),repeat=r) if s.count(q)<=r-j]
pi={s:i for i,s in enumerate(phys)}
virt=list(itertools.product(range(q),repeat=j));vi={s:i for i,s in enumerate(virt)}
domain=[]
for s in phys:
    support=set(s)-{q}
    domain.append(sum(1<<i for i,t in enumerate(virt) if set(t)<=support))
vadj=[]
for s in virt:
    mask=1<<vi[s]
    for t,_ in neighbors(s,q):mask|=1<<vi[t]
    vadj.append(mask)
padj=[[(pi[t],mv) for t,mv in neighbors(s,q+1) if t in pi] for s in phys]
cache={0:0}
def expand(mask):
    if mask not in cache:
        low=mask&-mask
        cache[mask]=expand(mask-low)|vadj[low.bit_length()-1]
    return cache[mask]

start=(pi[(0,)*r],1<<vi[(0,)*j])
todo=collections.deque([start]);parent={start:None};failure=None
while todo and failure is None:
    state=todo.popleft();a,mask=state;possible=expand(mask)
    for b,mv in padj[a]:
        nxt=(b,possible&domain[b])
        if nxt not in parent:
            parent[nxt]=(state,mv)
            if not nxt[1]:failure=nxt;break
            todo.append(nxt)
    if len(parent)%100000==0: print("states",len(parent),"queue",len(todo),flush=True)
result={"r":r,"j":j,"outside_pegs":q,"states":len(parent),"failure":failure is not None}
if failure:
    steps=[];state=failure
    while parent[state] is not None:
        prev,mv=parent[state]
        steps.append({"move":mv,"physical":phys[state[0]],"virtual_options":[virt[i] for i in range(len(virt)) if state[1]>>i&1]})
        state=prev
    result["path"]=list(reversed(steps))
print(json.dumps(result,indent=2))
