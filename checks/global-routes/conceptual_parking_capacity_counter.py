"""Construct and independently replay a counterexample to peak-capacity splitting.

All moves use five pegs A=0,X=1,C=2,D=3,P=4.  P holds at most one
disk at every time, and its largest visitor ends there permanently.
No optimality claim for this (deliberately nonoptimal) evacuation is made.
"""
import json, sys
from pathlib import Path

level=int(sys.argv[1]) if len(sys.argv)>1 else 5
j=level*(level+1)//2
k=level+1
r=j+1
n=r+k

F=[[10**100]*(n+2) for _ in range(6)]
arg=[[0]*(n+2) for _ in range(6)]
for p in range(3,6):F[p][0]=0
for z in range(1,n+2):F[3][z]=2**z-1
for p in range(4,6):
    for z in range(1,n+2):F[p][z],arg[p][z]=min((2*F[p][a]+F[p-1][z-a],a) for a in range(z))
V=[0]*(j+1)
U=[0]*(j+1);usplit=[0]*(j+1)
for z in range(1,j+1):V[z]=1 if z==1 else 2*V[z-2]+3
for z in range(1,j+1):U[z],usplit[z]=min((2*U[a]+V[z-a],a) for a in range(z))

moves=[]
def move(d,a,b):moves.append([d,a,b])

def transfer3(ds,a,b,pegs):
    if not ds:return
    c=next(x for x in pegs if x not in (a,b))
    transfer3(ds[:-1],a,c,pegs)
    move(ds[-1],a,b)
    transfer3(ds[:-1],c,b,pegs)

def transfer4_unit(ds,a,b,pegs):
    assert 4 in pegs and a!=4 and b!=4
    if not ds:return
    if len(ds)==1:move(ds[0],a,b);return
    c=next(x for x in pegs if x not in (a,b,4))
    transfer4_unit(ds[:-2],a,c,pegs)
    transfer3(ds[-2:],a,b,[a,b,4])
    transfer4_unit(ds[:-2],c,b,pegs)

def transfer5_unit(ds,a,b):
    assert a!=4 and b!=4
    if not ds:return
    z=usplit[len(ds)]
    c=next(x for x in range(4) if x not in (a,b))
    transfer5_unit(ds[:z],a,c)
    transfer4_unit(ds[z:],a,b,[x for x in range(5) if x!=c])
    transfer5_unit(ds[:z],c,b)

def transfer(ds,a,b,pegs):
    if not ds:return
    if len(pegs)==3:transfer3(ds,a,b,pegs);return
    z=arg[len(pegs)][len(ds)]
    c=next(x for x in pegs if x not in (a,b))
    transfer(ds[:z],a,c,pegs)
    transfer(ds[z:],a,b,[x for x in pegs if x!=c])
    transfer(ds[:z],c,b,pegs)

stages=[]
def stage(label,fn):
    start=len(moves);fn();stages.append({"label":label,"start":start,"end":len(moves),"length":len(moves)-start})

stage("small j tower A to X, P has capacity one",lambda:transfer5_unit(list(range(j)),0,1))
stage("final bottom b parks on P",lambda:move(j,0,4))
stage("k-1 large disks A to D on three pegs",lambda:transfer3(list(range(j+1,n-1)),0,3,[0,2,3]))
stage("largest disk A to C",lambda:move(n-1,0,2))

# Four-peg evacuation j disks: choose two contiguous terminal blocks.
e4j=(F[4][j+1]-1)//2
split=min(range(j+1),key=lambda a:F[4][a]+F[3][j-a])
assert F[4][split]+F[3][j-split]==e4j
def final_evac():
    transfer(list(range(split)),1,2,[0,1,2,3])
    transfer3(list(range(split,j)),1,3,[0,1,3])
stage("small j tower X evacuates onto C,D using four pegs",final_evac)

# Independent direct replay: no solver or recurrence is used for legality.
pos=[0]*n
counts=[0]*n
max_P=0
minoutside=r
b_parked=False
for t,(d,a,b) in enumerate(moves,1):
    assert pos[d]==a,(t,"source",d)
    assert all(pos[x] not in (a,b) for x in range(d)),(t,"legality",d,a,b)
    assert not (d>=r and (a==4 or b==4)),(t,"large P use")
    assert not (d==r-1 and b_parked),(t,"bottom leaves P")
    pos[d]=b;counts[d]+=1
    if d==r-1 and b==4:b_parked=True
    occupancy=pos.count(4)
    assert occupancy<=1,(t,"P capacity")
    max_P=max(max_P,occupancy)
    minoutside=min(minoutside,sum(pos[d]!=4 for d in range(r)))
assert all(a in (2,3,4) for a in pos)
assert pos[r-1]==4
assert all(any(pos[d]==a for d in range(r,n)) for a in (2,3))
rhs=F[5][r-minoutside]+(F[4][k+minoutside+1]-1)//2
result={"level":level,"r":r,"k":k,"n_evacuated":n,"j_min_outside":minoutside,"max_P_height":max_P,"U_j":U[j],"e4_j":e4j,"length":len(moves),"proposed_lower_bound":rhs,"deficit":rhs-len(moves),"stages":stages,"final_pegs":[[d for d in range(n) if pos[d]==a] for a in range(5)],"disk_move_counts":counts,"moves":moves,"verified_legal":True}
out=Path(f"conceptual_parking_capacity_counter_L{level}.json")
out.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({key:value for key,value in result.items() if key!="moves"},indent=2))
assert rhs>len(moves),("chosen level gives no counterexample",level)
