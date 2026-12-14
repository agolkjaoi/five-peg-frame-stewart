"""Price Q6(8) by halving the slope at successive request intervals.

This verifies integer inequalities only. See docs/en/six-replay-slopes.md.
"""
from collections import Counter
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

v = run_path(str(Path(__file__).with_name("verify-six-replay-credit.py")))
E, E4, T, F, G, g4 = (v[s] for s in ("E", "E4", "T", "F", "G", "g4"))
A = v["gathering"](21)
L = 8
mu, J, K = 32, 15, 99
C = [(1 << i)*T(i+3)-E(T(i+3)) for i in range(6)]
Lstar = mu*K-C[-1]
stats = Counter()
old = v["Certificate"](8)
H = old.U


def check_lines():
    assert C == [1, 5, 25, 105, 385, 1281] and Lstar == 1887
    assert K == T(L+1)+J
    assert max(A) <= 480 and max(A[:18]) <= 256
    gap = min(E(k)+G(k+g)-mu*(k+g)+C[-1]
              for g in range(1, J+1) for k in range(K-g+1)
              if E(k) < mu*(k+g)-C[-1]
              and E(k)-mu*k+C[-1] < (16-g)*mu-2)
    assert gap == 18
    assert min(2*e+g4(15-e) for e in range(16)) == 24
    for i in range(1, 6):
        w = 1 << i
        for s in range(1, K+1):
            assert E(s) >= w*s-C[i]
            for r in range(1, s):
                rhs = w*s-C[i]-(w//2)*r+C[i-1]
                if s < 4:
                    assert rhs <= s-r-1
                else:
                    assert 2*rhs <= E(s)+E4(s-r)+1


@lru_cache(None)
def switch(e, b, f, remaining):
    """Credit for a new choice at this endpoint. Keep the same e."""
    credit = [e]*6
    best = e
    for i in range(min(7, remaining)):
        extra = G(b) if i == 0 else 0
        R = [e]+[(1 << (h-1))*e+credit[h-1]+extra for h in range(1, 6)]
        best = max(best, R[-1])
        credit = [min(x+f, r) for x, r in zip(credit, R)]
    return best


def survives(g, m, c, j, N, y):
    """Can a suffix of N intervals fit the upper budget y?"""
    stats["suffixes"] += 1
    if y < G(g):
        return False
    cap = min(y+Lstar-mu*g, Lstar//(1+c))
    states = {0: ([0]*6, 0, 0)}
    for i in range(1, N+1):
        next_states = {}
        for e in range(g-j+1, g+1):
            b = g-e
            if i*g4(b)+2*e > y:
                continue
            # A new plan starting here would already pay for the rest.
            lower = switch(e, b, F(m), N-i)
            if any(A[z]+(N-i+1+c)*F(z) <= mu*(2*z-g)+lower for z in range(1, b+1)):
                continue
            choices = []
            for a, (Z, d, p) in states.items():
                if a > e:
                    continue
                stats["transitions"] += 1
                raw = i*g4(b)+e
                if i == 1:
                    R = [raw]*6
                else:
                    extra = max(G(g-a), g4(b)+e-a)
                    R = [raw]+[max(raw, Z[h-1]+(1 << (h-1))*a+extra)
                               for h in range(1, 6)]
                if R[-1] > y:
                    continue
                D = max(d, bisect_left(H, p+mu*e-y+g4(b))-e)
                if D+g >= K:
                    continue
                credit = [max(raw, min(R[h], Z[h]+F(m))) for h in range(6)]
                P = max(p+F(m), min(E(D)+int(D > 0)+G(D+g-j), p+G(D+g)),
                        max((1 << h)*D-C[h]+credit[h] for h in range(6)))
                if P <= cap:
                    choices.append(credit+[D, P])
            if choices:
                # Only lower bounds propagate. Separate minima relax feasibility.
                row = list(map(min, zip(*choices)))
                next_states[e] = (row[:6], row[6], row[7])
        if not next_states:
            return False
        states = next_states
    return True


def plan(g, m, c):
    lo = max(0, mu*(g-m)-old.M[g-m]-2*(F(m+1)-1))
    hi = min(mu*g-1, (16-g)*mu-3)
    if g == 8:
        hi = min(hi, 243)
    if g == 15:
        hi = min(hi, 22)
    if lo > hi:
        return 0
    for j in range(1, m+1):
        if old.ordered(g, m, c, j, lo):
            stats['ordered'] += 1
            return j
    for j in range(m, 0, -1):
        f = F(j)
        S, V = A[j]+(1+c)*f, mu*(2*j-g)
        first, last = (V+lo-S)//f+1, (V+hi-S)//f+1
        if first < 1:
            continue
        if not any(survives(g, m, c, j, N, min(hi, S+N*f-V-1))
                   for N in range(first, last+1)):
            stats['chronological'] += 1
            return j
    raise AssertionError((g, m, c))


if __name__ == "__main__":
    check_lines()
    for g in range(1, 16):
        rows = [tuple(plan(g, m, c) for c in (0, 1)) for m in range(1, g+1)]
        print(g, " ".join(f"{a}/{b}" for a, b in rows))
        for row in rows:
            for j in row:
                stats["paid" if j else "empty"] += 1
    assert stats["empty"]+stats["paid"] == 240
    print(dict(stats))
