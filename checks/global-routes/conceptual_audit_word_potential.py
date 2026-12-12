"""Probe a triangle-based all-n potential in the exact Hanoi edge-word model."""
import itertools
import json
import random

def potential(p, word):
    value=3*len(set(word))
    for triple in itertools.combinations(range(p),3):
        alphabet={tuple(e) for e in itertools.combinations(triple,2)}
        projected=[e for e in word if e in alphabet]
        runs=sum(i==0 or e!=projected[i-1] for i,e in enumerate(projected))
        value += min(2,runs-len(set(projected)))
    return value

def section(word, start):
    state=start
    out=[]
    count=0
    for edge in word:
        if state in edge:
            state=edge[0]+edge[1]-state
            count+=1
        else:
            out.append(edge)
    return out,count,state

def main():
    rng=random.Random(20261212)
    for p in (3,4,5):
        alphabet=list(itertools.combinations(range(p),2))
        for iteration in range(200000):
            state=rng.randrange(p)
            start=state
            c=rng.randrange(1,4)
            word=[]
            for phase in range(c+1):
                allowed=[e for e in alphabet if state not in e]
                word.extend(rng.choice(allowed) for _ in range(rng.randrange(10)))
                if phase<c:
                    target=rng.choice([i for i in range(p) if i!=state])
                    word.append(tuple(sorted((state,target))))
                    state=target
            out,actual,end=section(word,start)
            assert actual==c
            before,after=potential(p,word),potential(p,out)
            if before-after<4-c:
                result=dict(valid=False,p=p,iteration=iteration,start=start,end=end,
                            count=c,before=before,after=after,word=word,section=out)
                print(json.dumps(result))
                return result
        print(json.dumps(dict(p=p,random_checks=200000,valid_in_sample=True)))
    return dict(valid_in_sample=True)

if __name__=='__main__':
    result=main()
    from pathlib import Path
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
