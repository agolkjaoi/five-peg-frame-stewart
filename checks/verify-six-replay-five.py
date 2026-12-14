"""Level 5. Scalar tests and the nine-share lemma in docs/en/six-replay-five.md."""

from bisect import bisect_left
from collections import Counter, deque
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

v = run_path(str(Path(__file__).with_name("verify-six-replay-credit.py")))
E, E4, T, F, G, g4 = (v[s] for s in ("E", "E4", "T", "F", "G", "g4"))
A = v["gathering"](21)
mu, J, K, Lstar = 4, 9, 29, 91
C = [1, 5, 25]
H = [max(2, E(i)) if i <= 10 else E(10)+2*(i-10) for i in range(K+1)]
stats = Counter()


def start(g):
    return (0, 0, 0, 0, 1, 2, 4)[g]


def limit(g):
    return min(g, g-start(g)+1)


def hi(g):
    a = next(a for a in range(g, 22) if A[a] > mu*g)
    return min(mu*g-1, mu*(10-g)-3-(a-g))


@lru_cache(None)
def budget(g, m, j):
    if m == limit(g):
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


@lru_cache(None)
def switch(e, b, f, remaining):
    """Credit for a new choice at this endpoint. Keep the same e."""
    credit = [e]*3
    best = e
    for i in range(min(7, remaining)):
        extra = G(b) if i == 0 else 0
        R = [e]+[(1 << (h-1))*e+credit[h-1]+extra for h in range(1, 3)]
        best = max(best, R[-1])
        credit = [min(x+f, r) for x, r in zip(credit, R)]
    return best


def survives(g, m, c, j, N, y, Y):
    """Can a suffix of N intervals fit the upper budget y?"""
    stats["suffixes"] += 1
    if y < G(g):
        return False
    cap = min(y+Lstar-mu*g, Y+Lstar//(1+c)-mu*g)
    a = start(g)
    states = {a: ([a]*3, 0, a)}
    for i in range(1, N+1):
        next_states = {}
        for e in range(max(start(g),g-j+1), g+1):
            b = g-e
            if i*g4(b)+2*e > y:
                continue
            # A new plan starting here would already pay for the rest.
            lower = switch(e, b, F(m), N-i+c)+c
            if any(A[z]+(N-i+1+c)*F(z) <= mu*(2*z-g)+lower+G(g-z) for z in range(1, b+1)):
                continue
            choices = []
            for a, (Z, d, p) in states.items():
                if a > e:
                    continue
                stats["transitions"] += 1
                raw = i*g4(b)+e
                extra = max(G(g-a), g4(b)+e-a)
                R = [raw]+[max(raw, Z[h-1]+(1 << (h-1))*a+extra)
                           for h in range(1, 3)]
                if R[-1] > y:
                    continue
                D = max(d, bisect_left(H, p+mu*e-y+g4(b))-e)
                if D+g >= K:
                    continue
                credit = [max(raw, min(R[h], Z[h]+F(m))) for h in range(3)]
                if i == N and c and credit[-2]+2*e+G(b)+1 > Y:
                    continue
                P = max(p+F(m), min(E(D)+int(D > 0)+G(D+g-j), p+G(D+g)),
                        max((1 << h)*D-C[h]+credit[h] for h in range(3)))
                if P <= cap:
                    choices.append(credit+[D, P])
            if choices:
                # Only lower bounds propagate. Separate minima relax feasibility.
                row = list(map(min, zip(*choices)))
                next_states[e] = (row[:3], row[3], row[4])
        if not next_states:
            return False
        states = next_states
    return True


def plan(g, m, c):
    for j in range(m, 0, -1):
        lo = max(budget(g, m, j), 2*start(g))
        if lo > hi(g):
            stats["empty"] += 1
            return 0
        f = F(j)
        S, V = A[j]+(1+c)*f, mu*(2*j-g)+G(g-j)
        first, last = max(1,(V+lo-S)//f+1), (V+mu*g-1-S)//f+1
        if S-V > max(lo, (3*start(g)+G(g-start(g)) if c else 0))+c:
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


def val(g, j):
    return mu*(2*j-g)+G(g-j)


def single(g, b):
    """One distinct pair. Choose x, then see the less occupied allowed peg."""
    def cost(x, r):
        ways = [A[x]+F(x)+2*(2**(j-x)-1)-val(g, j)
                for j in range(max(1, x), b-r+1)]
        if 2*r == b-x:
            ways.append(A[x]+A[b]-val(g, b))
            if r == 1:
                ways.append(A[x]+2*F(x)+2-val(g, b))
        return min(ways)

    return min(max(cost(x, r) for r in range((b-x)//2+1)) for x in range(b+1))


def post(g, e, k):
    b = g-e
    if g < 9:
        assert min(A[j]-val(g, j) for j in range(1, b+1)) <= 2*e
    else:
        assert e == 0  # nine-share lemma
    # One distinct post-t pair. Count first visits up to the last request.
    for r in range(b+1):
        if g == 9 and r == 0:
            continue  # same nine-share lemma
        extra = int(2*E(k-1)+1 > mu*k-C[-1]+hi(g))
        y = 2*e+1+extra+r
        if single(g, b) <= y+int(r > 4):
            continue
        assert any(A[j]-val(g, j) <= y for j in range(1, b-r+1)), (g,e,r,k)
    for h in range(k+1):
        ordinary = E(k)
        if h >= 2:
            ordinary = max(ordinary, 2*E(h)+1+E(k-h))
        z = ordinary+2*e-mu*k+C[-1]
        if z > hi(g):
            continue
        for m in range(b+1):
            # h ordinary and m untouched shares are on the missed peg just after t.
            Y = z+1+G(k-h+b-m)
            need = min([A[j]+F(j)-val(g, j) for j in range(1, b+1)] +
                       [F(j)-val(g, j) for j in range(1, m+1)])
            assert Y >= need
            stats["post_rows"] += 1


def neighbors(board):
    top = [len(board)]*4
    for i in range(len(board)-1, -1, -1):
        top[board[i]] = i
    for i in top:
        for peg, other in enumerate(top):
            if i < other:
                yield board[:i]+(peg,)+board[i+1:]


def nine():
    # Gathering to peg 0 on six retained disks, in order of increasing size.
    target = (0,)*6
    dist, queue = {target: 0}, deque([target])
    while queue:
        board = queue.popleft()
        for child in neighbors(board):
            if child not in dist:
                dist[child] = dist[board]+1
                queue.append(child)
    assert len(dist) == 4**6 and max(dist.values()) == 17
    bad = {s for s, d in dist.items() if d > 15}
    assert len(bad) == 156
    for n in range(7, 10):
        # Each deletion must itself have no six-disk choice costing <=15.
        bad = {s+(peg,) for s in bad for peg in range(4)
               if all(s[:i]+s[i+1:]+(peg,) in bad for i in range(n-1))}
        assert len(bad) == 60
    assert all(len(set(s)) <= 2 or max(s.count(i) for i in range(4)) >= 6
               for s in bad)
    print("corner", len(dist), "hard nine", len(bad))


def check_lines():
    assert [hi(g) for g in range(1, 10)] == [3, 7, 11, 15, 15, 12, 8, 5, 1]
    assert all(H[i] <= H[i+1] <= H[i]+2 for i in range(K))
    assert [max(2**i*n-E(n) for n in range(K+1)) for i in range(3)] == C
    assert all(G(i) == i for i in range(10))
    for s in range(1, K+1):
        excess = E(s)-mu*s+C[-1] if s > 20 else 0
        for a in range(s):
            assert E(s)-E4(s-a)-1 <= 2*(H[a]+excess)
        for r in range(1, s):
            for h in range(1, 3):
                need = 2**h*s-C[h]-2**(h-1)*r+C[h-1]
                assert (need <= s-r-1 if s < 4 else 2*need <= E(s)+E4(s-r)+1)
    for g in range(1, J+1):
        for k in range(K-g+1):
            z = E(k)-mu*k+C[-1]
            if z > hi(g):
                continue
            assert k >= 2
            gap = z+G(k+g)-mu*g
            if gap < 0:
                assert gap+min(2*e+g4(g-e) for e in range(g+1)) >= 0
                assert 2*mu+gap-1+G(g-1) >= 3
            # Cases with too few pre-t touches for the time-order test.
            for e in range(g+1):
                if z+2*e > hi(g):
                    break
                if g >= 7 or e < start(g):
                    post(g, e, k)


if __name__ == "__main__":
    nine()
    check_lines()
    for g in range(1, 7):
        rows = [tuple(plan(g, m, c) for c in (0, 1)) for m in range(1, limit(g)+1)]
        print(g, " ".join(f"{a}/{b}" for a, b in rows))
    print(dict(stats))
