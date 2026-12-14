"""Small independent checks for the three-shared-disk manuscript.
Run without -O. No verification here of the unbounded slope induction.
"""
from collections import Counter, deque
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

base = run_path(str(Path(__file__).with_name("verify-replay-detour.py")))
step, moves, transfer = (base[k] for k in ("step", "moves", "transfer"))
I, J, K, P = range(4)


def bfs(n, p, target):
    root = (target,)*n
    data = {root: ()}
    queue = deque(data)
    while queue:
        u = queue.popleft()
        for d, v in moves(u, p):
            if v not in data:
                queue.append(v)
                data[v] = data[u] + ((d, u[d], v[d]),)
    assert len(data) == p**n
    return data


def run(board, ops):
    for d, x, y in ops:
        assert board[d] == x
        board = step(board, d, y)
    return board


def reverse(ops):
    return [(d, y, x) for d, x, y in reversed(ops)]


def encode(ops):
    return "".join(str(3-x-y) for _, x, y in ops)


def gather(u, target):
    if not u:
        return []
    if u[-1] == target:
        return gather(u[:-1], target)
    k = len(u)-1
    aux = 3-target-u[-1]
    return [*transfer(k, target, aux), (k, target, u[-1]), *gather(u[:-1], aux)]


# Normalization interchanges the last two pegs according to the largest
# disk off 0. The two paired templates have length 7 and 8.
types = {
    "01": (1, "0121"),
    "001": (3, "02102012"),
    "010": (1, "0121"),
    "101": (2, "0210201"),
    "121": (1, "021020"),
    "201": (2, "02102010"),
    "211": (1, "02102101"),
}


def packet_check():
    seen = set()
    counts = [0]*4
    preps = 0
    for n in range(1, 4):
        data = [bfs(n, 3, j) for j in range(3)]
        for u in data[0]:
            w = gather(u, I)
            assert run((I,)*n, w) == u
            k = min((1, 2), key=lambda i: len(data[i][u]))
            h = len(data[k][u])
            assert len(w) == len(data[I][u])
            gap = len(w) + h - (2**n-1)
            assert 0 <= gap <= 3
            counts[gap] += 1
            if gap:
                j = next(x for x in reversed(u) if x != 0)
                name = "".join(str(x if j == 1 else (3-x) % 3) for x in u)
                seen.add(name)
                pattern = "0"+encode(w)
                if j == 2:
                    pattern = pattern.translate(str.maketrans("12", "21"))
                assert types[name] == (gap, pattern)
            for peg in (J, K):
                # The right prefix starts with one new disk larger than the packet.
                ops = [(n, 3-peg, peg)] + w
                assert run((I,)*n+(3-peg,), ops) == u+(peg,)
            for l in range(max(n+2, 4), 11):
                s = l-1
                lam = 2**(l-2)
                # Pick the target of the full tower so that the first n
                # disks are initially transferred to the cheaper of J,K.
                dest = k if (s-n) % 2 == 0 else 3-k
                path = list(transfer(s, I, dest))
                assert path[:2**n-1] == list(transfer(n, I, k))
                prep = reverse(data[k][u]) + path[2**n-1:lam]
                end = run(u+(I,)*(s-n), prep)
                assert end[-1] == dest
                assert set(range(n, s)) <= {d for d, _, _ in prep}
                assert run(end, reverse(prep)) == u+(I,)*(s-n)
                assert len(prep) == h+lam-(2**n-1)
                assert lam*s-len(prep)+lam-1-len(w)+gap == lam*(l-1)-1
                preps += 1
    assert seen == set(types)
    return counts, preps


def pairs():
    checked = 0
    for n in range(3, 7):
        # a and b are low. Allow arbitrary other ranks and initial pegs,
        # including stationary obstacles and coincident d and c.
        for a in range(n):
            for b in range(a+1, n):
                for d, c in product([None]+list(range(b+1, n)), repeat=2):
                    if d is not None and c is not None:
                        continue
                    for rest in product(range(4), repeat=n-b-1):
                        for mid in product([J, P], repeat=b-a-1):
                            start = (P,)*a+(I,)+mid+(I,)+rest
                            for q in (2, 3):
                                ops = []
                                if d is not None:
                                    if start[d] not in (J, K):
                                        continue
                                    ops += [(d, start[d], 3-start[d])]
                                ops += [(a,I,J), (b,I,K), (a,J,K)]
                                if c is not None:
                                    if start[c] not in (I, J):
                                        continue
                                    ops += [(c, start[c], 1-start[c])]
                                ops += [(a,K,J), (b,K,I)]
                                if q == 3:
                                    ops += [(a,J,I)]
                                try:
                                    end = run(start, ops)
                                except AssertionError:
                                    continue
                                if d is None:
                                    shorter = ops[3:]
                                    new = run(start, ops[:3])
                                else:
                                    # Work backwards to a free new start.
                                    shorter = [(b,K,I), (a,J,I), ops[0]]
                                    if q == 2:
                                        shorter += [(a,I,J)]
                                    new = run(end, reverse(shorter))
                                assert run(new, shorter) == end
                                assert len(ops)-len(shorter) >= q
                                assert {m[0] for m in shorter} == {m[0] for m in ops}
                                checked += 1
    return checked


def transfer_check():
    # For minimum smallest-disk count on 3 pegs, exclude both bad
    # starting histories and a reversal anywhere in the itinerary.
    counts = []
    for n in range(1, 9):
        start = ((0,)*n, 0)
        dist = {start: 0}
        queue = deque([start])
        while queue:
            u, direction = state = queue.popleft()
            for d, v in moves(u, 3):
                turn = direction
                if d == 0:
                    sign = (v[0]-u[0]) % 3
                    turn = sign if direction in (0, sign) else 3
                candidate = dist[state]+(d == 0)
                if candidate < dist.get((v, turn), 10**9):
                    dist[v, turn] = candidate
                    (queue.append if d == 0 else queue.appendleft)((v, turn))
        h = 2**(n-1)
        assert min(dist.get(((1,)*n, t), 10**9) for t in range(4)) == h
        assert dist[(1,)*n, 3] > h
        counts.append((h,dist[(1,)*n, 3]))
    return counts


def local_arithmetic():
    # The four-peg gathering cost for three small disks never exceeds 5.
    data = bfs(3, 4, 0)
    assert max(map(len, data.values())) == 5
    bad = {u for u, path in data.items() if len(path) == 5}
    assert bad == {(a,b,x) for x in (1,2,3) for a,b in product((0,x), repeat=2)}
    for q, state in [(2,(1,0,1)),(3,(0,0,1))]:
        size = 5+q
        assert min(len(bfs(3, 3, j)[state]) for j in (1,2)) == 3
        assert size+3 == 8+q
        # Check the 5-letter cyclic replay on four disks.
        ops = [(3,1,2), *transfer(2,0,2), (2,0,1)]
        assert run((0,0,0,1), ops)
        assert encode(ops) == '02102'
        assert {x[0] for x in ops} == set(range(4))
    for l in range(4, 81):
        mu = 2**(l-3)
        for k in range(l-1,l+10):
            assert 2**(k-2) >= mu*(k-l+2)
            if k>l:
                assert 2**(k-3) >= mu*(k-l+1)
            if k==4:
                assert 4*mu+3 >= 8*mu-mu*(l-2)-1
            if k==5 and k>l:
                assert 4*mu+4 >= 10*mu-mu*l
    return len(bad)


def bridge():
    # Section 6. Local labels Y=0,X=1,Z=2,I=3. Disk 3 is h.
    # Use the actual h on both sides, with independent preparations.
    starts = ((3, 1, 1), (1, 3, 1))
    lengths = {}
    checked = 0
    for start in starts:
        a = start.index(3)
        left = [(3, 0, 2)] + reverse(bfs(3, 4, 2)[start])
        assert len(left) == 5
        assert run(start+(0,), left) == (2,)*4
        for peg in range(3):
            if peg in start[:a]:
                continue
            c = run(start+(0,), [(3, 0, 2), (a, 3, peg)])
            right = gather(c, 0)
            assert len(right) == len(bfs(4, 3, 0)[c])
            assert len(right) <= 11
            lengths["".join(map(str, c))] = len(right)
            for j in (1, 2):
                assert run((0,)*4+(3-j,), [(4, 3-j, j)]+right) == c+(j,)
            for l in range(6, 12):
                lam, height = 2**(l-2), l-1
                dest = 2 if (height-4) % 2 == 0 else 1
                path = list(transfer(height, 0, dest))
                assert path[:15] == list(transfer(4, 0, 2))
                prep = left+path[15:lam]
                origin = start+(0,)*(height-3)
                end = run(origin, prep)
                assert run(end, reverse(prep)) == origin
                assert set(range(3, height)) <= {d for d, _, _ in prep}
                gain = lam*(height-3)-len(prep)+3*lam+2+lam-1-len(right)
                assert gain-(lam*(l-1)-1) == 12-len(right) >= 1
                checked += 1
    assert lengths == {'0112':9, '1112':8, '2112':9, '1012':11, '1212':11}
    return lengths, checked


def second_price():
    costs = bfs(4, 4, 0)
    histogram = Counter(map(len, costs.values()))
    assert max(histogram) == 9
    assert histogram[8] == 30 and histogram[9] == 6
    assert all(len(set(u[:3])) <= 2 for u, w in costs.items() if len(w) >= 8)
    # Last arrival on B. Disk r is stationary up to this point.
    # All smaller disks except d are already on B. Re-route them
    # so that r ends up below all of them before higher moves resume.
    tested = 0
    for r in (1, 2):
        for d in range(r):
            for B, src, peg in product(range(4), repeat=3):
                if B in (src, peg):
                    continue
                start = tuple(src if i == d else B for i in range(r))+(peg,)
                # The actual last arrival must be legal.
                if d and B in start[:d]:
                    continue
                assert step(start, d, B) == (B,)*r+(peg,)
                ops = reverse(bfs(r+1, 4, B)[start])
                assert len(ops) <= 1+4
                assert run(start, ops) == (B,)*(r+1)
                tested += 1
    return sorted(histogram.items()), tested


if __name__ == '__main__':
    print('Gap counts 0..3 and left preparations:', packet_check())
    print('Legal paired shortenings:', pairs())
    print('Minimum smallest moves, unrestricted and turning:', transfer_check())
    print('Four-peg starts costing five:', local_arithmetic())
    print('Two independent preparations, right costs and cases:', bridge())
    print('Four-disk distances and last arrivals:', second_price())
