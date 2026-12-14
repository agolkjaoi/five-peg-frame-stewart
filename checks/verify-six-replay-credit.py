"""Exact scalar checks for docs/en/six-replay-credit.md.

No Hanoi board enumeration. The two implications from actual trajectories
to these scalar inequalities are proved in the manuscript.
"""
from bisect import bisect_left
from collections import Counter
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

prev = run_path(str(Path(__file__).with_name("verify-six-replay-covers.py")))
E, E4, T, F, g4 = (prev[s] for s in ("E", "E4", "T", "frame4", "g4"))
G = prev["old"]["G"]


def gathering(n):
    # Four common pegs. Use the two passes of the level-12 proof.
    A = [0]
    for s in range(1, n+1):
        A.append(min([F(s) if s <= 5 else 2*F(s)] +
                     [A[s-w] + F(s-w) +
                      max(2**w-1, F(s-w)+2**(w-1)+2**max(0, w-2)-2)
                      for w in range(1, s+1)]))
    return A


class Certificate:
    def __init__(self, l):
        self.l = l
        mu = self.mu = 2**(l-3)
        C = self.C = mu*T(l)-E(T(l))
        J = self.J = 2*l-1
        K = self.K = T(l+1)+J
        self.L = mu*K-C
        self.A = gathering(J)
        self.h = [E(i) for i in range(K+1)]
        self.gamma = [G(i) for i in range(K+1)]
        U = self.U = [max(2, E(i)) if i <= T(l)
                      else E(T(l))+(i-T(l))*(mu//2) for i in range(K+1)]
        assert all(U[i] <= U[i+1] <= U[i]+mu//2 for i in range(K))
        self.M = [max(max(2, E(a))-G(a)-E(max(0, a-e))
                      for a in range(K+1)) for e in range(J+1)]
        # Independent check of the reserve at every rank. For s <= T(l+1)
        # use zero slack. At larger ranks sigma(k+e) >= sigma(s).
        for s in range(1, K+1):
            excess = max(0, E(s)-mu*s+C) if s > T(l+1) else 0
            for a in range(s):
                assert E(s)-E4(s-a)-1 <= 2*(U[a]+excess)
        self.gap = min(E(k)+G(k+g)-mu*(k+g)+C
                       for g in range(1, J+1) for k in range(K-g+1)
                       if E(k) < mu*(k+g)-C
                       and E(k)-mu*k+C < (2*l-g)*mu-2)
        assert self.gap >= 0
        self.tested = 0

    def ordered(self, g, m, cross, j, low):
        mu, f = self.mu, F(j)
        S, V = self.A[j]+(1+cross)*f, mu*(2*j-g)
        q, r = divmod(V+low-S, f)
        if q < 0:
            return False
        y = low+f-r-1
        cap = y+self.L//(1+cross)-mu*g
        d, total = F(m), 0
        e = g-j
        for _ in range(q+1):
            d = max(d, (total-y+mu*e-self.M[e]+1)//2)
            total += d
            if total > cap:
                return True
        return False

    def chronological(self, g, m, cross, j, low, high, report=False):
        mu, f = self.mu, F(j)
        S, V = self.A[j]+(1+cross)*f, mu*(2*j-g)
        # Failures need N >= first. At last the bound y has saturated.
        first, last = (V+low-S)//f+1, (V+high-S)//f+1
        if first <= 0:
            return False
        for N in range(first, last+1):
            self.tested += 1
            y = min(high, S+f*N-V-1)
            if y < self.gamma[g]:
                continue
            cap = min(y+self.L-mu*g, self.L//(1+cross))
            p, d = 0, 0
            for i in range(1, N+1):
                b = max((b for b in range(j) if i*g4(b)+2*(g-b) <= y),
                        default=-1)
                if b < 0:
                    break
                e = g-b
                d = max(d, bisect_left(self.U, p+mu*e-y)-e)
                if d+g >= self.K:
                    break
                ordinary = self.h[d]+int(d > 0)
                p = max(p+F(m), min(ordinary+self.gamma[d+g-j],
                                     p+self.gamma[d+g]))
                if report:
                    print("N,y,i,b,d,p,cap", N, y, i, b, d, p, cap)
                if p > cap:
                    break
            else:
                return False
        return True

    def plan(self, g, m, cross):
        e = g-m
        low = max(0, self.mu*e-self.M[e]-2*(F(m+1)-1))
        high = min(g*self.mu-1, (2*self.l-g)*self.mu-3)
        if low > high:
            return "empty", 0
        for j in range(1, m+1):
            if self.ordered(g, m, cross, j, low):
                return "ordered", j
        for j in range(m, 0, -1):
            if self.chronological(g, m, cross, j, low, high):
                return "chronological", j
        raise AssertionError((self.l, g, m, cross))

    def check(self):
        tally = Counter(self.plan(g, m, cross)[0]
                        for g in range(1, self.J+1) for m in range(1, g+1)
                        for cross in (0, 1))
        print(self.l, self.K, self.gap, dict(tally), self.tested)
        assert sum(tally.values()) == self.J*(self.J+1)


if __name__ == "__main__":
    for level in (9, 10, 11):
        Certificate(level).check()
