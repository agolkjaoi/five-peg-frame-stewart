"""Exact cap-3 essential Hanoi encoding using ordered disk events.

Two largest disks are normalized to one move each. Time reversal permits
the largest move before the second largest; peg symmetry then sets the
largest move to 0->1 and the second largest initial peg to 2.
"""
import sys,json,itertools
from pathlib import Path
p,n=map(int,sys.argv[1:3]);prefix=Path(sys.argv[3])
branch=int(sys.argv[4]) if len(sys.argv)>4 else -1
minimal='minimal' in sys.argv[5:]
padded='padded' in sys.argv[5:]
supported='supported' in sys.argv[5:]
count_args=[x for x in sys.argv[5:] if x.startswith('counts=')]
counts=tuple(map(int,count_args[0].split('=',1)[1].split(','))) if count_args else None
if counts is not None:assert len(counts)==3 and sum(counts)==n
assert not((minimal or supported) and padded)
nextvar=1; clauses=[(1,)]
def fresh():
 global nextvar
 nextvar+=1;return nextvar
def clause(*xs):
 if 1 in xs:return
 vals=set(xs);vals.discard(-1)
 if any(-x in vals for x in vals):return
 clauses.append(tuple(sorted(vals,key=lambda x:(abs(x),x))))
def amo(xs):
 for a,b in itertools.combinations(xs,2):clause(-a,-b)
def exactly_k(xs,k):
 # c[j] means at least j of the processed literals are true.
 prev=[1]+[-1]*(k+1)
 for x in xs:
  cur=[1]+[fresh() for _ in range(k+1)]
  for j in range(1,k+2):
   clause(-prev[j],cur[j])
   clause(-prev[j-1],-x,cur[j])
   clause(-cur[j],prev[j],prev[j-1])
   clause(-cur[j],prev[j],x)
  prev=cur
 clause(prev[k]);clause(-prev[k+1])
caps=[3]*(n-2)+[1,1]
pos=[[[fresh() for _ in range(p)] for j in range(caps[d]+1)] for d in range(n)]
events=[];bydisk=[];act=[]
for d in range(n):
 ee=[]
 for i in range(caps[d]):
  ee.append(len(events));events.append((d,i));act.append(1 if i==0 else fresh())
 bydisk.append(ee)
E=len(events);order={}
if counts is not None:
 exactly_k([act[bydisk[d][1]] for d in range(n-2)],counts[1]+counts[2])
 exactly_k([act[bydisk[d][2]] for d in range(n-2)],counts[2])
for e,f in itertools.combinations(range(E),2):
 order[e,f]=1 if events[e][0]==events[f][0] else fresh()
def before(e,f):
 return order[e,f] if e<f else -order[f,e]
for d in range(n):
 for j in range(caps[d]+1):clause(*pos[d][j]);amo(pos[d][j])
 if padded and d<n-2:clause(act[bydisk[d][1]])
 for i,e in enumerate(bydisk[d]):
  if i>0:clause(-act[e],act[bydisk[d][i-1]])
  for q in range(p):
   clause(act[e],-pos[d][i][q],pos[d][i+1][q])
   clause(-act[e],-pos[d][i][q],-pos[d][i+1][q])
for a,b,c in itertools.combinations(range(E),3):
 ab,bc,ac=before(a,b),before(b,c),before(a,c)
 clause(-ab,-bc,ac);clause(ab,bc,-ac)
for e,f in itertools.combinations(range(E),2):
 ef=before(e,f)
 clause(act[e],-act[f],-ef)
 clause(act[f],-act[e],ef)
 clause(act[e],act[f],ef)
for e,(d,i) in enumerate(events):
 for s in range(d):
  ss=bydisk[s]
  for j in range(caps[s]+1):
   # Negation of: exactly j events of s precede event e.
   negstage=[]
   if j>0:negstage.append(-before(ss[j-1],e))
   if j<len(ss):negstage.append(before(ss[j],e))
   for q in range(p):
    clause(-act[e],*negstage,-pos[d][i][q],-pos[s][j][q])
    clause(-act[e],*negstage,-pos[d][i+1][q],-pos[s][j][q])
L=bydisk[n-1][0];M=bydisk[n-2][0]
clause(before(L,M))
clause(pos[n-1][0][0]);clause(pos[n-1][1][1]);clause(pos[n-2][0][2])
if branch>=0:clause(pos[n-2][1][branch])
else:
 for q in range(p):
  if q not in (0,1,3):clause(-pos[n-2][1][q])
if minimal:
 for d in range(n-2):
  first=bydisk[d][0];second=bydisk[d][1]
  clause(-act[second],*[before(bydisk[s][0],first) for s in range(n) if s!=d])
 for e,(d,i) in enumerate(events):
  if i==0:continue
  after=[]
  for f in range(E):
   if f==e:continue
   ef=before(e,f)
   if act[f]==1:after.append(ef)
   else:
    z=fresh();after.append(z);clause(-z,act[f]);clause(-z,ef)
  clause(-act[e],*after)
if supported:
 # In a shortest cap-3 essential path, a repeated disk's first destination
 # must have been touched by a larger disk earlier. Otherwise start this
 # disk there and omit its first move. Reverse time for the last source.
 for d in range(n-2):
  first=bydisk[d][0];second=bydisk[d][1]
  larger=[f for f,(s,j) in enumerate(events) if s>d]
  for q in range(p):
   witnesses=[]
   for f in larger:
    s,j=events[f];z=fresh();witnesses.append(z)
    clause(-z,act[f]);clause(-z,before(f,first))
    clause(-z,pos[s][j][q],pos[s][j+1][q])
   clause(-act[second],-pos[d][1][q],*witnesses)
  for i,e in enumerate(bydisk[d][1:],1):
   next_active=act[bydisk[d][i+1]] if i+1<caps[d] else -1
   for q in range(p):
    witnesses=[]
    for f in larger:
     s,j=events[f];z=fresh();witnesses.append(z)
     clause(-z,act[f]);clause(-z,before(e,f))
     clause(-z,pos[s][j][q],pos[s][j+1][q])
    clause(-act[e],next_active,-pos[d][i][q],*witnesses)
prefix.with_suffix('.cnf').write_text(f'p cnf {nextvar} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
prefix.with_suffix('.meta.json').write_text(json.dumps(dict(p=p,n=n,caps=caps,pos=pos,events=events,act=act,order=[[e,f,v] for (e,f),v in order.items()],branch=branch,minimal=minimal,padded=padded,supported=supported,counts=counts)))
print(json.dumps(dict(prefix=str(prefix),variables=nextvar,clauses=len(clauses),events=E,branch=branch,minimal=minimal,padded=padded,supported=supported,counts=counts)))
