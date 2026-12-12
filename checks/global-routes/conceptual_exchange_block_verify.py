"""Exact all-size certificates, using only the Python standard library.

Polynomial arithmetic is over fractions.Fraction. No numerical fitting,
floating-point optimization, SAT result, or claimed five-peg optimality is
used. Each emitted certificate proves C(a)>=F5(sum(a))+2 for all positive
integer block sizes in its fixed template.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
from conceptual_exchange_block_templates import profile,fs,increment

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def add(a,b):
    out=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):out[i]+=x
    for i,x in enumerate(b):out[i]+=x
    return trim(out)
def scale(a,c):return trim([x*c for x in a])
def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return trim(out)
def evaluate(a,s):return sum(x*s**i for i,x in enumerate(a))
def shifted(a,s):
    return [sum(a[i]*comb(i,j)*s**(i-j) for i in range(j,len(a)))
            for j in range(len(a))]
def Tp(k,l):
    l2=mul(l,l)
    if k==3:return l
    if k==4:return scale(add(l2,l),Q(1,2))
    if k==5:return scale(add(add(mul(l2,l),scale(l2,3)),scale(l,2)),Q(1,6))
    raise ValueError(k)
def Pp(k,l):
    if k==3:return [Q(1)]
    if k==4:return add(l,[Q(-1)])
    if k==5:return scale(add(add(mul(l,l),scale(l,-1)),[Q(2)]),Q(1,2))
    raise ValueError(k)

def exact_conjugate(row,L):
    if row[2]:return L-sum(row)
    a=1
    while sum(c*increment(k,a) for k,c in enumerate(row) if c)<L:a+=1
    return L*a-sum(c*fs(k,a) for k,c in enumerate(row) if c)

def certificate(template):
    p,coeff=profile(template,5)
    assert p==5 and len(coeff)==7
    indeterminate=[Q(0),Q(1)]
    delta=add(Tp(5,indeterminate),scale(Pp(5,indeterminate),-1))
    constant=1;threshold=0
    for row in coeff:
        k=next(k for k,c in enumerate(row) if c)
        c=row[k]
        if k==2:
            delta=add(delta,[Q(-1)]);constant+=sum(row)
            continue
        b=(c-1).bit_length();threshold=max(threshold,b)
        l=[Q(1-b),Q(1)]
        ratio=Q(c,2**(b-1)) if b else Q(2*c)
        rhs=add(Tp(k,l),scale(Pp(k,l),-ratio))
        delta=add(delta,scale(rhs,-1));constant+=c*((-1)**k)
    tail=None
    for t in range(threshold,100):
        translated=shifted(delta,t)
        if min(translated)>=0 and 2**t*translated[0]+constant>=2:
            tail=t;break
    assert tail is not None,'No symbolic tail certificate'
    finite=[]
    for s in range(tail):
        L=2**s;T=comb(s+2,3)
        finite.append(L*T-fs(5,T)-sum(exact_conjugate(row,L) for row in coeff))
    assert min(finite,default=2)>=2,'Finite slope check failed'
    return dict(coefficients=[{str(k):c for k,c in enumerate(row) if c}
                              for row in coeff],
                polynomial_coefficients_low_to_high=[str(q) for q in delta],
                constant=constant,tail_starts=tail,
                translated_polynomial_coefficients=[str(q) for q in shifted(delta,tail)],
                tail_initial_lower_bound=str(2**tail*evaluate(delta,tail)+constant),
                exact_finite_power_slope_defects=finite,
                guaranteed_additive_margin=2,verified=True)

if __name__=='__main__':
    seen=set();number=0
    for file in ['conceptual_exchange_weighted4_7.jsonl',
                 'conceptual_exchange_weighted5_7.jsonl']:
        for line in Path(__file__).with_name(file).read_text().splitlines():
            template=json.loads(line);_,coeff=profile(template,5)
            key=tuple(tuple(row) for row in coeff)
            if key in seen:continue
            seen.add(key);number+=1
            print(json.dumps(certificate(template)))
    assert number==6
