import sys, json, itertools
from pathlib import Path
p,n=map(int,sys.argv[1:3]); T=int(sys.argv[4]) if len(sys.argv)>4 else 3*n
prefix=Path(sys.argv[3])
clauses=[]; nextvar=0
def fresh():
 global nextvar
 nextvar+=1
 return nextvar
def clause(*xs): clauses.append(tuple(xs))
def amo(xs):
 for a,b in itertools.combinations(xs,2):clause(-a,-b)
def cap(xs,k):
 prev=None
 for x in xs:
  cur=[fresh() for _ in range(k)]
  clause(-x,cur[0])
  if prev:
   for j in range(k):clause(-prev[j],cur[j])
   for j in range(1,k):clause(-x,-prev[j-1],cur[j])
   clause(-x,-prev[-1])
  prev=cur
pos=[[[fresh() for q in range(p)] for t in range(T+1)] for d in range(n)]
move=[[fresh() for t in range(T)] for d in range(n)]
act=[fresh() for t in range(T)]
for d in range(n):
 for t in range(T+1):
  clause(*pos[d][t]);amo(pos[d][t])
 clause(*move[d]);cap(move[d],1 if d==n-1 else 3)
 for t in range(T):
  for q in range(p):
   clause(move[d][t],-pos[d][t][q],pos[d][t+1][q])
   clause(-move[d][t],-pos[d][t][q],-pos[d][t+1][q])
   for s in range(d):
    clause(-move[d][t],-pos[d][t][q],-pos[s][t][q])
    clause(-move[d][t],-pos[d][t+1][q],-pos[s][t][q])
for t in range(T):
 ms=[move[d][t] for d in range(n)];amo(ms)
 clause(-act[t],*ms)
 for m in ms:clause(-m,act[t])
 if t+1<T:clause(-act[t+1],act[t])
clause(pos[n-1][0][0]);clause(pos[n-1][T][1])
for d in range(n-1):
 for q in range(n-d+1,p):clause(-pos[d][0][q])
for t in range((T+1)//2,T):clause(-move[n-1][t])
if len(sys.argv)>5 and sys.argv[5]=='minimal':
 for d in range(n):
  for t in range(1,T):clause(-move[d][0],-move[d][t])
  for t in range(T):
   for u in range(t):
    clause(-move[d][t],-move[d][u],*([act[t+1]] if t+1<T else []))
prefix.with_suffix('.cnf').write_text(f'p cnf {nextvar} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
prefix.with_suffix('.json').write_text(json.dumps(dict(p=p,n=n,T=T,pos=pos,move=move)))
print(prefix,nextvar,len(clauses),flush=True)
