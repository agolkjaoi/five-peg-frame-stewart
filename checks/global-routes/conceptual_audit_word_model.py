"""Check the exact edge-word model and once-cut folding on an existing witness.

This is a validation of structural maps, not a new disk-size search.
"""
from collections import Counter
from math import comb
from pathlib import Path
import json

HERE=Path(__file__).parent

def section(word, start):
    state=start
    retained=[]
    consumed=[]
    for key,a,b in word:
        if state==a or state==b:
            state=a+b-state
            consumed.append(key)
        else:
            retained.append((key,a,b))
    return retained,consumed,state

def play(initial,moves):
    pos=initial[:]
    snapshots=[pos[:]]
    for d,a,b in moves:
        assert pos[d]==a and a!=b
        assert all(pos[e] not in (a,b) for e in range(d))
        pos[d]=b
        snapshots.append(pos[:])
    return snapshots

data=json.loads((HERE/'next_sat_cap6_36_witness.json').read_text())
moves=[tuple(row) for row in data['moves']]
states=play(data['initial'],moves)
assert states[-1]==data['final']
word=[(i,min(a,b),max(a,b)) for i,(d,a,b) in enumerate(moves)]
word_layers=[]
for d,start in enumerate(data['initial']):
    word,consumed,end=section(word,start)
    assert consumed==[i for i,(disk,a,b) in enumerate(moves) if disk==d]
    assert end==data['final'][d]
    word_layers.append(len(consumed))
assert word==[]

counts=Counter(d for d,a,b in moves)
folds=[]
for d in range(data['n']):
    if counts[d]!=1:
        continue
    tau=next(i for i,row in enumerate(moves) if row[0]==d)
    _,A,B=moves[tau]
    UA={e for e in range(d+1,data['n']) if states[tau][e]==A}
    UB={e for e in range(d+1,data['n']) if states[tau][e]==B}
    V=set(range(d+1,data['n']))-UA-UB
    assert all(moves[i][0] not in UA for i in range(tau))
    assert all(moves[i][0] not in UB for i in range(tau+1,len(moves)))
    assert all(states[t][e]!=A for e in V for t in range(tau+1))
    assert all(states[t][e]!=B for e in V for t in range(tau+1,len(states)))
    swap=lambda peg: B if peg==A else A if peg==B else peg
    selected=sorted(V)
    rank={disk:i for i,disk in enumerate(selected)}
    folded=[]
    for i,(disk,a,b) in enumerate(moves):
        if disk not in V:
            continue
        if i>tau:
            a,b=swap(a),swap(b)
        assert A not in (a,b)
        folded.append((rank[disk],a,b))
    folded_initial=[data['initial'][e] for e in selected]
    folded_states=play(folded_initial,folded)
    assert set(disk for disk,a,b in folded)==set(range(len(V)))
    assert folded_states[-1]==[swap(data['final'][e]) for e in selected]
    folds.append(dict(once_disk=d,source=A,target=B,source_tower=len(UA),
                      target_tower=len(UB),folded_disks=len(V),folded_length=len(folded)))

def target(p,L):
    return sum((1<<i)*comb(i+p,p-2) for i in range(L))
targets=[]
for L in range(8):
    B=1<<L
    K=target(5,L)
    assert K==B*(comb(L+3,3)+L+1)-2
    if L:
        assert K==2*target(5,L-1)+target(4,L)+4
    targets.append(dict(B=B,K5=K))

result=dict(word_model_verified=True,word_layers=word_layers,
            once_folds=folds,dyadic_targets=targets)
(HERE/'conceptual_audit_word_model.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(word_model_verified=True,once_folds=len(folds),dyadic_targets=targets),indent=2))
