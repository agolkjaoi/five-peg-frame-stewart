"""Check the 1,140-disk bound on the first failure of Grosu's five-peg conjecture.

Run python checks/verify-grosu-gaps.py with assertions enabled. The earlier
checker supplies the tables and verifies the inequalities above level 20.
"""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("assertions are required")
here = Path(__file__).parent
base = run_path(str(here / "verify-grosu-levels.py"), run_name="__main__")
tet, tri, f4, g4, g5 = (base[k] for k in ("tet", "tri", "f4", "g4", "g5"))
P, up, ceildiv, charge = (base[k] for k in ("P", "up", "ceildiv", "charge"))
F, B, target, split = (base[k] for k in ("F", "B", "TARGET", "SPLIT"))
schedules = base["check_schedules"]
G = [max(1, g4(i)) for i in range(2001)]


def advantage(level, count, b):
    """Gain at slope b excluding its constant term, in units of 1/P."""
    assert count > 0
    j = tri((ceildiv(P << b, count)-1).bit_length())
    if j == 0:
        j = 1
    return ((j-2*b*(level-1)-b*b)*P << b) - count*f4(j)


def pay(level, count, need, m):
    extra = (m-level**2+2*level-3)*P
    return any(advantage(level, count, b)+((1 << b)-1)*extra >= need
               for b in range(8))


def error_table(lam, t, K, shift):
    """Intersection of the two bounds in the bracket estimate."""
    beta = up(B[t], lam)
    ans = []
    for u in range(K+1):
        v = max(0, u-shift)
        cap = (v*P//2-beta)*lam
        if cap <= 0:
            ans.append(0)
            continue
        end = max(t+u, bisect_right(split, u)-1)
        best = 0
        for table, scale, last in ((B, 1, end), (target, 2, len(target)-1)):
            i = min(last, bisect_right(table, cap*scale//P)-1)
            assert 0 <= i < len(F)-1
            best = max(best, up(table[i]-scale*(F[max(0,i-u)]-1), scale*lam))
            if i < last:
                best = max(best, ceildiv(cap-(F[max(0,i+1-u)]-1)*P, lam))
        ans.append(best)
    return ans


class GapBounds:
    def __init__(self, level, lower):
        self.l = level
        self.lam = 1 << (level-2)
        self.base = (1+tri(level-3))*P//2-P
        self.lower = lower
        self.ts = [bisect_left(lower, G[i+1]) for i in range(len(G)-1)]
        self.end = bisect_right(self.ts, min(tet(level), len(lower)-1))
        assert 2 < self.end < len(self.ts)
        self.beta = [up(B[t], self.lam) for t in self.ts[:self.end]]
        self.cache = {}

    def windows(self, D, clock):
        """(mass per end, allowed at just one end) for the length classes."""
        out = []
        for i in range(1, self.end):
            beta = self.beta[i]
            if 2*beta > self.base+D:
                break
            mass = i*P//2-D+beta
            one = i*P+2*beta <= self.base+D
            if mass*(1 if one else 2) >= clock:
                break
            out.append((mass, one))
        return out

    def short(self, D, step, clock):
        """A fixed small-index table followed by variable length classes."""
        win = self.windows(D, clock)
        end = len(win)+1
        out = [0]*(end+1)
        out[end] = ceildiv(clock,G[end])
        overhead = up(10,self.lam)
        for i in range(end-1,0,-1):
            mass, one = win[i-1]
            out[i] = out[i+1]+charge(mass*(1 if one else 2),G[i],G[i+1])
            overhead += up(2*(G[i+1]-G[i]),self.lam*G[i+1])
        for K in range(12, end, 2):
            if not win[K-1][1]:
                break
            outer = out[K+1]+overhead
            if not base["slope_choices"](outer,D+step):
                continue
            t = self.ts[K]
            assert t <= tet(self.l) and self.lower[t] >= G[K+1]
            if K not in self.cache:
                self.cache[K] = error_table(self.lam,t,K,0), {}
            errors, shifted = self.cache[K]
            if schedules(D,step,self.beta[K],K,G,outer,errors,shifted,
                         lambda a: error_table(self.lam,t,K,a)):
                return True
        return False

    @lru_cache(None)
    def exact_window(self, i):
        """Split a gap at its highest small rank touching the blocked peg."""
        val = G[i+1]
        width = 0
        for f in range(i+1):
            # q=0 is always allowed here. For q>0, h(q-1)+1+G4(f)<val.
            q = bisect_left(self.lower, val-g4(f)-1)
            assert q <= self.ts[i]
            width = max(width, f*self.lam//2+B[q])
        return up(width,self.lam)

    def ordinary(self, D, clock):
        """Count all gaps, conditioning on the class of the shortest one."""
        widths = []
        for i in range(1,self.end):
            if 2*self.beta[i] > self.base+D:
                break
            mass = self.exact_window(i)-D
            if mass >= clock:
                break
            widths.append(mass)
        end = len(widths)+1
        cap = ceildiv(clock,G[end])+up(3,self.lam)
        worst = cap
        for h in range(1,end):
            if widths[h-1] < 0:
                continue
            count = cap
            for i in range(h,end):
                sides = 1 if (i+h)*P+4*self.beta[i] <= 2*(self.base+D) else 2
                count += charge(sides*widths[i-1],G[i],G[i+1])
                count += up(sides*(G[i+1]-G[i]),self.lam*G[i+1])
            worst = max(worst,count)
            if h*P+2*self.beta[h] > self.base+D:
                # Every later h has two windows at every remaining threshold.
                break
        return worst


def full_price(l, lower, max_p, max_d, m):
    gaps = GapBounds(l,lower)
    def verify(D,step):
        clock = max_p-D
        if D >= 12*P and pay(l,gaps.ordinary(D,clock),D+step,m):
            return 1
        if D < 40*P and gaps.short(D,step,clock):
            return 1
        if step <= P//128:
            raise AssertionError((l,D/P,step/P))
        return verify(D,step//2)+verify(D+step//2,step//2)
    cases = sum(verify(D,P//2) for D in range(0,max_d,P//2))
    print(f"level {l}, {cases} intervals, full price from m={m}",flush=True)


def four_peg_checks(l):
    # The only small-level numerical conditions in the common-cut argument.
    assert g4((tet(l)+1)//2) > g5(tet(l+1))
    assert g4(tri(l-1)-2) > 1 << (l-2)
    assert 1+(1 << (l-2))*(2-tri(l-1)+l-2) < 0


def first_grosu():
    for l in range(base["FIRST"]-1, 17, -1):
        four_peg_checks(l)
        lower = [g5(n) for n in range(tet(l)+1)]
        full_price(l, lower,(l*l+4)*P//2,(l*l+4)*P//4,l*l-l+1)
    print("First Gamma5 failure <=", tet(18))


if __name__ == "__main__":
    assert base["FIRST"] == 21 and tet(18) == 1140
    first_grosu()
