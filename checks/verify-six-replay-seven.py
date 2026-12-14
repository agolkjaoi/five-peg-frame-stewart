"""Numerical portion of docs/en/six-replay-seven.md. No path enumeration."""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

v = run_path(str(Path(__file__).with_name("verify-six-replay-credit.py")))
E, E4, T, F, G, g4 = (v[s] for s in ("E", "E4", "T", "F", "G", "g4"))
A = v["gathering"](21)
mu, J, K, Lstar = 16, 13, 69, 719
C = [1, 5, 25, 105, 385]
H = [max(2, E(i)) if i <= 35 else E(35)+8*(i-35) for i in range(K+1)]
stats = Counter()


def hi(g):
    a = next(a for a in range(g, 22) if A[a] > mu*g)
    return min(mu*g-1, mu*(14-g)-3-(a-g))


def check_lines():
    assert [hi(g) for g in range(10, 14)] == [56, 41, 25, 9]
    assert all(H[i] <= H[i+1] <= H[i]+8 for i in range(K))
    assert [max(2**i*n-E(n) for n in range(K+1)) for i in range(5)] == C
    for s in range(1, K+1):
        excess = E(s)-mu*s+C[-1] if s > 56 else 0
        for a in range(s):
            assert E(s)-E4(s-a)-1 <= 2*(H[a]+excess)
        for r in range(1, s):
            for h in range(1, 5):
                need = 2**h*s-C[h]-2**(h-1)*r+C[h-1]
                assert (need <= s-r-1 if s < 4 else 2*need <= E(s)+E4(s-r)+1)
    for g in range(1, J+1):
        assert hi(g) >= 0
        for k in range(K-g+1):
            if E(k) >= mu*(k+g)-C[-1] or E(k)-mu*k+C[-1] > hi(g):
                continue
            assert k > 0
            gap = E(k)+G(k+g)-mu*(k+g)+C[-1]
            if gap < 0:
                assert g in (12, 13) and gap >= -14
                assert gap+min(2*e+g4(g-e) for e in range(g+1)) >= 0
    assert min(2*e+g4(13-e) for e in range(14)) > hi(13)
    assert A[10]+F(10) <= 16*(20-13)
    assert A[9]+F(9) <= 16*(18-13)+G(13)+1-1
    for g in (10, 11, 12):
        j = g-4
        V = mu*(2*j-g)
        assert A[j+1]+F(j+1) <= V+32
        assert A[j]+F(j) <= V+8
        assert A[j]+2*F(j) <= V+4+32+G(j)
        if g >= 11:
            assert 4+32+G(j) > hi(g)
        else:
            assert A[j]+3*F(j) <= V+4+32+G(j)
            assert min(10+8*a+G(10-a) for a in range(5, 11)) >= 55
            assert A[j]+4*F(j) <= V+55
            assert min(20-a+8*a+G(10-a) for a in range(5, 11)) > hi(g)


@lru_cache(None)
def budget(g, m, j):
    if m == g:
        return 0
    lower = mu*g
    for b in range(m+1):
        e, omitted = g-b, max(0, j-b)
        x = F(m+1)-1-g4(b)
        if x < 0:
            continue
        for d in range(K-g):
            a = d+e
            ordinary = E(d)+int(d > 0)
            before = (max(0, ordinary-x) if G(a) <= x else
                      ordinary+max(0, G(a-omitted)-x))
            lower = min(lower, mu*e-H[a]+before)
    return max(0, lower)


def order(g, j, c, low):
    # Here j=m. Retain one of the copied shares in the suffix bound.
    e, f = g-j+1, F(j)
    assert e >= 4
    B = max(H[a]-G(a-1)-E(a-e) for a in range(e, K))
    assert all(H[a]-2*G(a) <= -5 for a in range(e, K))
    q, r = divmod(mu*(2*j-g)+low-A[j]-(1+c)*f, f)
    assert q >= 0
    y = low+f-r-1
    s, d = 0, f
    for _ in range(q+1):
        d = max(d, min(s+mu*e-B-y, (s+mu*e+5-y+1)//2))
        s += d
    assert s > y+Lstar//(1+c)-mu*g

@lru_cache(None)
def switch(e, b, f, remaining):
    """Credit for a new choice at this endpoint. Keep the same e."""
    credit = [e]*5
    best = e
    for i in range(min(7, remaining)):
        extra = G(b) if i == 0 else 0
        R = [e]+[(1 << (h-1))*e+credit[h-1]+extra for h in range(1, 5)]
        best = max(best, R[-1])
        credit = [min(x+f, r) for x, r in zip(credit, R)]
    return best


def survives(g, m, c, j, N, y, Y):
    """Can a suffix of N intervals fit the upper budget y?"""
    stats["suffixes"] += 1
    if y < G(g):
        return False
    cap = min(y+Lstar-mu*g, Y+Lstar//(1+c)-mu*g)
    states = {0: ([0]*5, 0, 0)}
    for i in range(1, N+1):
        next_states = {}
        for e in range(g-j+1, g+1):
            b = g-e
            if i*g4(b)+2*e > y:
                continue
            # A new plan starting here would already pay for the rest.
            lower = switch(e, b, F(m), N-i+c)+c
            if any(A[z]+(N-i+1+c)*F(z) <= mu*(2*z-g)+lower for z in range(1, b+1)):
                continue
            choices = []
            for a, (Z, d, p) in states.items():
                if a > e:
                    continue
                stats["transitions"] += 1
                raw = i*g4(b)+e
                if i == 1:
                    R = [raw]*5
                else:
                    extra = max(G(g-a), g4(b)+e-a)
                    R = [raw]+[max(raw, Z[h-1]+(1 << (h-1))*a+extra)
                               for h in range(1, 5)]
                if R[-1] > y:
                    continue
                D = max(d, bisect_left(H, p+mu*e-y+g4(b))-e)
                if D+g >= K:
                    continue
                credit = [max(raw, min(R[h], Z[h]+F(m))) for h in range(5)]
                if i == N and c and credit[-2]+8*e+G(b)+1 > Y:
                    continue
                P = max(p+F(m), min(E(D)+int(D > 0)+G(D+g-j), p+G(D+g)),
                        max((1 << h)*D-C[h]+credit[h] for h in range(5)))
                if P <= cap:
                    choices.append(credit+[D, P])
            if choices:
                # Only lower bounds propagate. Separate minima relax feasibility.
                row = list(map(min, zip(*choices)))
                next_states[e] = (row[:5], row[5], row[6])
        if not next_states:
            return False
        states = next_states
    return True



def plan(g, m, c):
    if (g in (5, 6, 7) and m == 1) or (g == 7 and m == 2):
        order(g, m, c, budget(g, m, m))
        stats["ordered"] += 1
        return m
    for j in range(m, 0, -1):
        lo = budget(g, m, j)
        if lo > hi(g):
            stats["empty"] += 1
            return 0
        f = F(j)
        S, V = A[j]+(1+c)*f, mu*(2*j-g)
        first, last = (V+lo-S)//f+1, (V+mu*g-1-S)//f+1
        if first < 1:
            continue
        for N in range(first, last+1):
            Y = min(mu*g-1, S+N*f-V-1)
            y = min(hi(g), Y-c)
            if y < lo or (c and Y < G(g)+1):
                continue
            if survives(g, m, c, j, N, y, Y):
                break
        else:
            stats["chronological"] += 1
            return j
    raise AssertionError((g, m, c))


if __name__ == "__main__":
    check_lines()
    for g in range(1, 10):
        rows = [tuple(plan(g, m, c) for c in (0, 1)) for m in range(1, g+1)]
        print(g, " ".join(f"{a}/{b}" for a, b in rows))
    assert stats["empty"]+stats["chronological"]+stats["ordered"] == 90
    print(dict(stats))
