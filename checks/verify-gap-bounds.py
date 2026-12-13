"""Rational gap bounds for five-peg essential paths and successive clearings.

Run python checks/verify-gap-bounds.py, without -O. Only the finite levels
between this result and the previous cutoffs require new certificates.
"""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("assertions are required")
here = Path(__file__).parent
# The preceding two reductions supply both infinite tails. Run them first.
prior = run_path(str(here / "verify-r5-cutoff.py"), run_name="__main__")
base = prior["old"]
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
    for l in (20,19,18):
        four_peg_checks(l)
        lower = [g5(n) for n in range(tet(l)+1)]
        full_price(l, lower,(l*l+4)*P//2,(l*l+4)*P//4,l*l-l+1)
    print("First Gamma5 failure <=", tet(18))


class ArmPrices(GapBounds):
    """Tables using only the lower bounds proved before the present level."""
    def __init__(self, level, lower):
        assert len(lower) == tet(level)+1
        assert all(a <= b for a,b in zip(lower,lower[1:]))
        super().__init__(level, tuple(lower))
        self.width = [self.exact_window(i) for i in range(1,self.end)]
        assert self.width == sorted(self.width)
        self.prefix = {}
        self.dmax = [0]
        for R in range(1,len(lower)):
            p = (1+tri(level-3)+R-tet(level-2))*P//2
            self.dmax.append(max(self.dmax[-1], p-lower[R-1]*P//self.lam))

    def rate(self, D, clock):
        """A choice of truncation point, returning an upper bound on C/(lambda F4)."""
        assert 0 < clock <= self.l**2 * P
        if D not in self.prefix:
            end = bisect_right(self.beta, (self.base+D)//2)
            assert 1 <= end <= self.end
            first = min(end, 1+bisect_left(self.width,D))
            rows = []
            extra = up(3,self.lam)
            for i in range(first,end):
                sides = 1 if i*P+2*self.beta[i] <= self.base+D else 2
                mass = (self.width[i-1]-D+up(G[i],self.lam))*sides
                rows.append((mass,extra,i))
                extra += charge(mass,G[i],G[i+1])
            rows.append((self.l**2*P,extra,end))
            # The last entry is always a valid cap. Larger windows are unnecessary.
            self.prefix[D] = [r for r in rows[:-1] if r[0] < self.l**2*P]+rows[-1:]
        rows = self.prefix[D]
        _,extra,i = rows[bisect_left(rows,(clock,))]
        return extra + ceildiv(clock,G[i])

    def threshold(self, top, w):
        """Find sufficient m by binary search. Only successful trials are used."""
        l = self.l
        u = 1+tri(l-1)+top-tet(l)
        a = l*l-2*l+3
        m = tri(l+1)+1
        limit = l*l-l+1
        assert 0 < top-m < len(self.dmax)
        assert (u+a-m)*2 <= 3*l*l
        assert w > 0 or l >= 19
        for d in range(w or 40, l*l):
            D = d*P
            need = (d+1-w)*P

            def enough(k):
                clock = (u+a-k)*P//2-D
                if clock <= 0 or self.dmax[top-k] < D:
                    return True
                return pay(l,self.rate(D,clock),need,k)

            if self.dmax[top-m] < D or 2*d >= u+a-m:
                break
            if enough(m):
                continue
            low,high = m+1,limit+1
            while low < high:
                mid = (low+high)//2
                if enough(mid):
                    high = mid
                else:
                    low = mid+1
            if low > limit:
                return None
            assert enough(low)
            m = low
        return m


def first_r5():
    # The old theorem leaves n=L+4 <= 5847. T_32 exceeds that size.
    assert tet(32) >= 5847 and tet(19) == 1330
    raw = prior["elementary"](tet(32))
    h = raw[:tet(9)+1]
    for l in range(9,32):
        four_peg_checks(l)
        gaps = ArmPrices(l,h)
        if l >= 19:
            full_price(l, gaps.lower, 3*l*l*P//4, 40*P, tri(l+1)+1)
        for band in range(1,21):
            top = tet(l)+band*tri(l+1)//20
            u = 1+tri(l-1)+top-tet(l)
            slacks = {max(1,u*k//48) for k in range(1,24)}
            slacks.update((1,2,3,4,5,6,8,10,12,16,24,30))
            if l >= 19:
                slacks.add(0)
            if l >= 23:
                slacks = {0}
            bounds = []
            for w in sorted(slacks,reverse=True):
                if g5(top)-2*w*gaps.lam <= h[-1]:
                    continue
                m = gaps.threshold(top,w)
                if m is not None:
                    bounds.append((m,w))
            for n in range(len(h),top+1):
                best = max(h[-1],raw[n])
                for m,w in bounds:
                    target_n = g5(n)-2*w*gaps.lam
                    if best < target_n:
                        best = max(best,min(target_n,prior["cut"](h,n,m)))
                assert best <= g5(n)
                h.append(best)
        assert len(h) == tet(l+1)+1
        print(f"level {l}, h({len(h)-1})={h[-1]}, G={g5(len(h)-1)}",flush=True)
    last = max(i for i,x in enumerate(h) if x < g5(i))
    print(f"Last lower-bound gap at {last}, first R5 failure <= {last-4}")
    assert last == 1330 and all(h[n] == g5(n) for n in range(1331,5985))


if __name__ == "__main__":
    first_grosu()
    first_r5()
