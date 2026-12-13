"""Rational certificates for the improved five-peg Grosu cutoff.

Run with python checks/verify-grosu-levels.py.  This checks the numerical
inequalities in the manuscript.  It does not enumerate Hanoi paths.
"""
from bisect import bisect_right
from math import isqrt
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("verify-grosu-cut.py")))
tet, tri, f4, f5, g4, g5 = (base[name] for name in
    ("tet", "tri", "f4", "f5", "g4", "g5"))

P = 1 << 160  # upper bounds in units of 1/P
FIRST = 21
UNIFORM = 28
END = 128


def ceildiv(a, b):
    return -(-a // b)


def up(a, b):
    return ceildiv(a * P, b)


def make_tail():
    # For w=U_220, sum_{i>=w} 1/G4(i) <= 16/2^220.
    out = [0] * (tri(220)+1)
    out[-1] = up(16, 1 << 220)
    for i in range(len(out)-2, 0, -1):
        out[i] = out[i+1] + up(1, g4(i))
    return out


tail = make_tail()
price = [f4(i) for i in range(tri(170)+1)]


def gathering_tables():
    # Merge the marginal prices of B+F5 with those of 2 F4.
    # B(0)=0. 2 F4 supplies the first move, so the recursive stream is ready.
    end = tet(END)
    f = [f5(i) for i in range(end+1)]
    b = [0]
    i = j = 0
    for n in range(1, end+1):
        if i < n-1 and b[i+1]+f[i+1]-b[i]-f[i] <= 2*(price[j+1]-price[j]):
            i += 1
        else:
            j += 1
        b.append(b[i]+f[i]+2*price[j])
        assert i+j == n and f[n] <= b[n] <= 2*f[n]
        if n >= 2:
            assert b[n]-b[n-1] >= max(f[n]-f[n-1], b[n-1]-b[n-2])
    return f,b


def target_table(f,b):
    # Twice the cost with the 3 F4 / 2 price when the target is occupied.
    n=len(f)-1
    out=[0]
    i=j=0
    where=[0]
    for w in range(1,n+1):
        if 2*(f[i+1]+b[i+1]-f[i]-b[i])<=3*(price[j+1]-price[j]):
            i+=1
        else:j+=1
        out.append(2*(f[i]+b[i])+3*price[j])
        assert j >= where[-1] and i+j == w
        where.append(j)
        assert out[w]-out[w-1]>=2*(f[w]-f[w-1])
    return out,where


def slope_choices(cost, target):
    """A witness j with j - cost/P * F4(j) >= target/P."""
    assert cost > 0
    j = min(100, max(1,tri((ceildiv(P,cost)-1).bit_length())))
    return j*P-price[j]*cost >= target


def one_level_errors(level, beta, shift, size):
    """E(u, max(0,u-shift)), with beta scaled by P."""
    lam = 1 << (level-2)
    t = bisect_right(B, beta*lam//P)-1
    assert t >= 10 and B[t]*P <= beta*lam < B[t+1]*P
    ans = []
    for u in range(size+1):
        cap = (max(0,u-shift)*P//2+3*beta)*lam//P+1
        v = bisect_right(F,cap)-1
        assert v >= t and v+u < len(B)-1
        if level < UNIFORM:
            # Below either threshold we allow the unrestricted B.
            p = min(v+u, max(t+u,bisect_right(SPLIT,u)-1))
            cost = max(2*(B[p]-F[p-u]), TARGET[v+u]-2*F[v])
            ans.append(up(cost+2,2*lam))
        else:
            ans.append(up(B[v+u]-F[v]+1,lam))
    return ans


def uniform_errors(beta, size):
    # Above END, j>=100 at the largest admissible v+u.
    assert (1 << (END-2))*3*beta >= P*f5(tet(100)+1)
    ans = []
    for u in range(size+1):
        num = u*P//2+3*beta+ceildiv(2*P,1 << (END-2))
        ans.append(ceildiv(num*(u+400),1+tri(99)-u) + up(1,1 << (END-2)))
    for l in range(UNIFORM,END):
        ans = list(map(max,ans,one_level_errors(l,beta,0,size)))
    return ans


def charge(mass, a, b):
    """Upper bound for mass * (1/a - 1/b)."""
    assert 1 <= a <= b
    return ceildiv(max(0,mass)*(b-a), a*b)


def local_check(l, D, step, beta, errors, shifted):
    """Small deficits. For l=UNIFORM check all levels >= UNIFORM together."""
    uniform = l == UNIFORM
    lam = 1 << (l-2)
    K = 145 if uniform else ((1+tri(l-3))*P//2+D-2*beta)//P-1
    assert 1 <= K < len(errors) and D <= (K+1)*P//2
    assert K*P <= (1+tri(l-3))*P//2 + D - 2*beta - P
    clock = (l*l+4)*P//2-D
    if uniform:
        # Bounds for all L >= 28, using a separate sum for i>K.
        assert beta <= P and clock > (l+1)*P
        G = [max(1,g4(i)) for i in range(K+2)]
        outer = up(4*l+25,lam)+ceildiv(12*clock*P,beta*lam)
        outer += tail[K+2]+ceildiv((K+1)*P-2*D+2*beta,G[K+1])
    else:
        t = bisect_right(B,beta*lam//P)-1
        limit = g5(t)
        assert 10 <= t and 1 <= limit <= 1 << l
        G = [max(1,min(g4(i),limit)) for i in range(K+2)]
        outer = up(2*l+20,lam)+ceildiv(clock,limit)
        i = K+1
        while g4(i)<limit:
            outer += charge(i*P-2*D+2*beta,g4(i),min(g4(i+1),limit))
            i += 1
    def joint_errors(a):
        return one_level_errors(l,beta,a,len(errors)-1)
    return check_schedules(D,step,beta,K,G,outer,errors,shifted,
                           None if uniform else joint_errors)


def check_schedules(D,step,beta,K,G,outer,errors,shifted,joint_errors):
    """Check ordinary placements and tracking, given the cumulative bounds."""
    uniform = joint_errors is None
    upper = D+step
    if not slope_choices(outer,upper):
        return False
    min_i = max(0,ceildiv(2*(D-beta),P))
    bounds = [min(u*P//2+beta,2*beta+errors[u]) for u in range(K+1)]

    rows = {}

    def row(a, joint=False):
        # Entry p of this row bounds the charge for thresholds i>=p.
        key = a,joint
        if key in rows:
            return rows[key]
        if joint and a not in shifted:
            assert not uniform
            shifted[a] = joint_errors(a)
        r = [0]*(K+2)
        r[K+1] = outer
        for i in range(K,a-1,-1):
            loss = (min((i-a)*P//2+beta,2*beta+shifted[a][i])
                    if joint else bounds[i-a])
            r[i] = r[i+1]+charge(a*P//2+loss-D,G[i],G[i+1])
        rows[key] = r
        return r

    # If the elementary bound works for i, it also works for larger minima.
    crude = [outer]*(K+2)
    for i in range(K,min_i-1,-1):
        crude[i] = crude[i+1]+charge(i*P//2+beta-D,G[i],G[i+1])
    for i in range(min_i,K+1):
        if slope_choices(crude[i],upper):
            return True
        normal = row(i)
        if slope_choices(normal[i],upper):
            continue
        for k in range(i,K+1):
            # k works only if we handle EVERY possible persistent count.
            for y in range(i,-1,-1):
                if y*P//2+bounds[k-y]<D:
                    continue
                other = row(y)
                if slope_choices(normal[i]-normal[k]+other[k],upper):
                    continue
                if y:
                    loss = 2*beta+errors[k-y]
                    if any(j*(y*P//2+loss-upper)+y*(upper+price[j]*other[k+1]) <= y*j*P
                           for j in range(1,y+1)):
                        continue
                    if not uniform:
                        # Subtract the tracked moves from the budget for exterior gaps.
                        R = row(y,True)[k+1]
                        a, b = G[k+1], G[K+1]
                        if any(y*(price[j]*R+upper-j*P)*a*b +
                               max(0,j*a*b-y*price[j]*(b-a))*max(0,y*P//2+loss-upper)<=0
                               for j in range(1,y+1)):
                            continue
                break
            else:
                break
        else:
            return False
    return True


def large_check(l, D, step, beta, uniform):
    """Larger deficits. All trials use the same schedule on the whole arm."""
    lam = 1 << (l-2)
    h = ceildiv(2*(D-beta),P)
    assert 1 <= h < len(tail)
    clock = (l*l+4)*P//2-D
    assert clock > (l+1)*P and 0 < beta <= D//4
    if uniform:
        # Only the original slope is used, so this holds for all L>=l.
        cost = tail[h]+up(4*l+25,lam)+ceildiv(12*clock*P,beta*lam)
    else:
        t = bisect_right(B,beta*lam//P)-1
        limit = g5(t)
        assert t >= 10 and limit>0 and B[t]<=beta*lam//P<B[t+1]
        K = ((1+tri(l-3))*P//2+D-2*beta)//P-1
        # Sum only up to saturation. No bandwidth or asymptotic estimates.
        overhead = 5+2*(ceildiv(limit,g4(h))-1).bit_length()
        cost = ceildiv(clock,limit)+up(overhead,lam)
        i = h
        while g4(i)<limit:
            cost += charge((i*P//2-D+beta)*(1 if i<=K else 2),
                           g4(i),min(g4(i+1),limit))
            i += 1
        # Alternatively charge every gap the same lower bound.
        cost = min(cost,up(3,lam)+ceildiv(clock,min(g4(h),limit)))
    for a in range(1 if uniform else 6):
        j = tri((ceildiv(P<<a,cost)-1).bit_length())
        if 0 < j < len(price):
            gain = (1<<a)*(j+(1-2*a)*l-2-a*a+2*a) - (l-2)
            if P*gain-price[j]*cost >= D+step:
                return True
    return False


def small_ranges():
    cases = 0
    for l in range(FIRST,UNIFORM+1):
        uniform = l == UNIFORM
        ranges = ([(0,4,16,128),(4,10,8,32),(10,20,2,8),(20,40,1,1)]
                  if uniform else
                  [(0,2,64,64),(2,4,16,32),(4,10,8,16),(10,20,4,4),
                   (20,35,4,1),(35,40,8,1)])
        cache = {}
        for lo,hi,den,scale in ranges:
            step = P//den
            betas = [P//scale]
            if not uniform:
                betas.extend([P//v for v in (128,64,32,16,8,4,2,1,256,512,1024,192,96,80,40)])
                betas.extend(v*P//8 for v in range(9,33))
            for D in range(lo*P,hi*P,step):
                for beta in dict.fromkeys(betas):
                    if beta not in cache:
                        err = (uniform_errors(beta,145) if uniform
                               else one_level_errors(l,beta,0,200))
                        cache[beta] = err, {}
                    if local_check(l,D,step,beta,*cache[beta]):
                        break
                else:
                    raise AssertionError(('small',l,D/P))
                cases += 1
        print("Small deficits checked at",l if not uniform else "all levels >= 28")
    return cases


def large_ranges():
    cases = 0
    step = P//2
    for start in range(FIRST,45):
        uniform = start == 44
        stop = 5000 if uniform else ceildiv(start*start+4,2)
        for twice in range(80,stop):
            D = twice*step
            l = max(start,isqrt(2*twice-4)) if uniform else start
            for den in (32,8,16,4,64,128,256,6,10,12,20,24,40,48,80):
                if large_check(l,D,step,D//den,uniform):
                    break
            else:
                raise AssertionError(('large',start,l,D/P))
            cases += 1
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions are required")
    F,B = gathering_tables()
    TARGET,SPLIT = target_table(F,B)
    small = small_ranges()
    large = large_ranges()
    print(f"Checked {small} short intervals and {large} large-deficit intervals.")
    print("For deficits >= 2500 use the analytic tail in the manuscript.")
    print(f"First excluded level {FIRST}, disk bound {tet(FIRST)}.")
