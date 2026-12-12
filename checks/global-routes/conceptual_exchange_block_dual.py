"""All-size convex-conjugate certificates for atomic-block templates.

Mixed F3/F4 block costs are relaxed to their F3 contribution. A successful
certificate proves that every positive integer size assignment costs at
least F5(total size), rather than checking finitely many total sizes.
"""
import json
from pathlib import Path
import sympy as sp
from conceptual_exchange_block_templates import profile, fs, increment
s=sp.symbols('s',integer=True,nonnegative=True)

def T(k,l):
    if k==3:return l
    if k==4:return l*(l+1)/2
    if k==5:return l*(l+1)*(l+2)/6

def P(k,l):
    return {3:sp.Integer(1),4:l-1,5:(l*l-l+2)/2}[k]

def pure_conjugate(k,c,L):
    a=1
    while c*increment(k,a)<L:a+=1
    return L*a-c*fs(k,a)

def certify(template,pegs=5):
    p,coeff=profile(template,pegs)
    terms=[]
    for row in coeff:
        k=next(k for k,c in enumerate(row) if c)
        terms.append((k,row[k],sum(row)))
    rhs_poly=0;rhs_const=0;threshold=0
    for k,c,ctot in terms:
        if k==2:
            rhs_poly+=1;rhs_const-=ctot;continue
        b=(c-1).bit_length();threshold=max(threshold,b)
        l=s-b+1
        r=sp.Rational(c,2**(b-1)) if b else sp.Integer(2*c)
        rhs_poly+=T(k,l)-r*P(k,l)
        rhs_const-=c*((-1)**k)
    delta=sp.expand(T(5,s)-P(5,s)-rhs_poly)
    constant=1-rhs_const
    # Nonnegative coefficients after translating s=t+u give an exact
    # symbolic positivity certificate for all integer s>=t.
    u=sp.symbols('u',nonnegative=True);tail=None
    for t in range(threshold,100):
        q=sp.Poly(sp.expand(delta.subs(s,t+u)),u)
        if all(x>=0 for x in q.all_coeffs()) and 2**t*q.TC()+constant>=2:
            tail=t;break
    finite=[]
    if tail is not None:
        for j in range(tail):
            L=2**j;a=int(T(5,sp.Integer(j)))
            lhs=L*a-fs(5,a)
            rhs=0
            for row in coeff:
                if row[2]:rhs+=L-sum(row);continue
                a=1
                while sum(c*increment(k,a) for k,c in enumerate(row) if c)<L:a+=1
                rhs+=L*a-sum(c*fs(k,a) for k,c in enumerate(row) if c)
            finite.append(lhs-rhs)
    return dict(coefficients=[{str(k):v for k,v in enumerate(row) if v}
                              for row in coeff],
                relaxed_terms=terms,
                large_s_defect=f'2^s * ({delta}) + ({constant})',
                tail_starts=tail,finite_power_slope_defects=finite,
                guaranteed_additive_margin=2,
                all_positive_block_sizes_proved=(tail is not None and
                                                min(finite,default=2)>=2))

if __name__=='__main__':
    seen=set()
    for file in ['conceptual_exchange_weighted4_7.jsonl',
                 'conceptual_exchange_weighted5_7.jsonl']:
        for line in Path(__file__).with_name(file).read_text().splitlines():
            template=json.loads(line);p,coeff=profile(template,5);key=str(coeff)
            if key in seen:continue
            seen.add(key);print(json.dumps(certify(template)))
