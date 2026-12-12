import sys,json,functools
from pathlib import Path
prefix=Path(sys.argv[1]);model=Path(sys.argv[2])
m=json.loads(prefix.with_suffix('.meta.json').read_text())
raw=model.read_text();lines=raw.splitlines()
if any(l=='SAT' for l in lines):
 vals=[int(x) for l in lines if l!='SAT' for x in l.split()]
elif any(l.startswith('s SATISFIABLE') for l in lines):
 vals=[int(x) for l in lines if l.startswith('v ') for x in l[2:].split()]
else:raise SystemExit('No SAT model')
truth={x for x in vals if x>0}
def val(l):return (l in truth) if l>0 else (-l not in truth)
order={(e,f):v for e,f,v in m['order']}
def before(e,f):return val(order[e,f]) if e<f else not val(order[f,e])
E=len(m['events']);ev=sorted(range(E),key=functools.cmp_to_key(lambda e,f:-1 if before(e,f) else 1))
assert all(before(ev[i],ev[j]) for i in range(E) for j in range(i+1,E))
p,n=m['p'],m['n'];pos=m['pos'];states=[]
for d in range(n):
 row=[]
 for cell in pos[d]:
  q=[q for q in range(p) if val(cell[q])];assert len(q)==1;row.append(q[0])
 states.append(row)
board=[row[0] for row in states];initial=board.copy();counts=[0]*n;moves=[];inactive=False
for e in ev:
 d,i=m['events'][e]
 if not val(m['act'][e]):
  inactive=True;assert states[d][i]==states[d][i+1];continue
 assert not inactive
 assert board[d]==states[d][i]
 f,q=board[d],states[d][i+1];assert f!=q
 assert all(board[s] not in (f,q) for s in range(d))
 board[d]=q;counts[d]+=1;moves.append([d,f,q])
assert all(1<=x<=3 for x in counts)
assert counts[-2:]==[1,1]
assert board==[row[-1] for row in states]
w=dict(p=p,n=n,length=len(moves),initial=initial,final=board,counts=counts,moves=moves)
prefix.with_suffix('.witness.json').write_text(json.dumps(w,indent=2))
print(json.dumps(w))
