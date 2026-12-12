import sys,json
from pathlib import Path
root=Path(sys.argv[1]);meta=json.loads(root.with_suffix('.json').read_text());out=root.with_suffix('.out').read_text().split()
if not out or out[0]!='SAT':print('No SAT model',out[:1]);sys.exit()
truth=set(int(x) for x in out[1:] if int(x)>0)
p,n,T=meta['p'],meta['n'],meta['T'];pos=meta['pos'];move=meta['move']
states=[]
for t in range(T+1):
 state=[]
 for d in range(n):
  pegs=[q for q in range(p) if pos[d][t][q] in truth]
  assert len(pegs)==1
  state.append(pegs[0])
 states.append(state)
moves=[];counts=[0]*n
for t in range(T):
 changes=[d for d in range(n) if states[t][d]!=states[t+1][d]]
 assert len(changes)<=1
 assert changes==[d for d in range(n) if move[d][t] in truth]
 if changes:
  d=changes[0];f=states[t][d];q=states[t+1][d]
  assert all(states[t][s] not in [f,q] for s in range(d))
  counts[d]+=1;moves.append([d,f,q])
assert min(counts)>=1 and max(counts)<=3
result=dict(p=p,n=n,length=len(moves),initial=states[0],final=states[-1],counts=counts,moves=moves)
root.with_suffix('.witness.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result))
