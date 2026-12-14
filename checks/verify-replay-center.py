"""Exact checks for two-sided visits to peg 0. Standard library only.
No imposed move cap. Peg permutations fix 0.
"""
from collections import deque
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def canonical(c):
    names = {0: 0}
    return tuple(names.setdefault(x, len(names)) for x in c)


def two_arm_minimum(p, n):
    """Independent check of the cut lemma. No tower or size split imposed.
    At a vertex a ternary digit per disk requires 0 (nothing), 1 (a move)
    or 2 (an incident edge OR two moves). A reverse step increases the
    digit by one, or directly to two for an edge at peg 0.
    """
    boards = [c for c in product(range(p), repeat=n) if c == canonical(c)]
    ids = {c:i for i,c in enumerate(boards)}
    powers = [3**i for i in range(n)]
    adj = [[] for _ in boards]
    for j,c in enumerate(boards):
        for i,x in enumerate(c):
            for y in range(p):
                if x == y or x in c[:i] or y in c[:i]:
                    continue
                v = canonical(c[:i]+(y,)+c[i+1:])
                adj[j].append((ids[v],powers[i],x*y == 0))
    dist = [[-1]*(3**n) for _ in boards]
    todo = deque()
    for j in range(len(boards)):
        dist[j][0] = 0
        todo.append((j,0))
    while todo:
        j,m = todo.popleft()
        for k,b,incident in adj[j]:
            digit = (m//b)%3
            for diff in range(1+min(2-digit,1+incident)):
                t = m+diff*b
                if dist[k][t] == -1:
                    dist[k][t] = dist[j][m]+1
                    todo.append((k,t))
    best = None
    for c,row in zip(boards,dist):
        off = sum(2*b for x,b in zip(c,powers) if x)
        all_active = off+sum(b for x,b in zip(c,powers) if not x)
        assert row[off] >= 0 and row[all_active] >= 0
        total = row[off]+row[all_active]
        assert total+p*p >= 4*n+1 and total+p-1 >= 2*n
        if best is None or total < best:
            best = total
    return best, len(boards)


def incident_cost(p, n):
    """Minimum cost to traverse an edge incident to peg 0 for each required rank.
    Reverse one legal edge, recording that it can discharge a requirement.
    """
    boards = [u for u in product(range(p), repeat=n) if u == canonical(u)]
    ids = {b: i for i, b in enumerate(boards)}
    N = len(boards)
    edges = [[] for _ in boards]
    off = []
    for j, u in enumerate(boards):
        off.append(sum((x != 0) << i for i, x in enumerate(u)))
        free = set(range(p))
        for i, x in enumerate(u):
            if x not in free:
                continue
            free.remove(x)
            for y in free:
                v = u[:i]+(y,)+u[i+1:]
                edges[j].append((ids[canonical(v)], 1 << i if 0 in (x,y) else 0))
    distance = [[-1]*N for _ in range(1 << n)]
    distance[0] = [0]*N
    todo = deque((j, 0) for j in range(N))
    while todo:
        x, m = todo.popleft()
        for y, b in edges[x]:
            if distance[m][y] < 0:
                distance[m][y] = distance[m][x]+1
                todo.append((y,m))
            if b and not m & b and distance[m|b][y] < 0:
                distance[m|b][y] = distance[m][x]+1
                todo.append((y,m|b))
    # On one side all off-peg disks must visit 0. On the side moving the
    # largest resident, every disk must also move, hence every disk has
    # an incident edge. Both minima start from the very same board.
    total = [distance[-1][i] + distance[off[i]][i] for i in range(N)]
    assert all(x >= 0 for row in distance for x in row)
    assert min(total) + p*p >= 4*n+1
    if (p,n) == (3,6):
        i = total.index(min(total))
        print("Best central board (smallest first):", boards[i],
              "arm costs:",distance[-1][i],distance[off[i]][i])
    return min(total), N


def check_construction(r):
    """Expand disk 1 of a 3-peg witness to a tower of height r."""
    arms = ("101 402 112 210 120 312 101 202 112 501 120 221 101 "
            "320 112 210 120 421 101 202 112 301 120 221 101 602",
            "212 102 310 121 220")
    moved = set()
    center = [0]*r + [1,1,0,0,0]

    def transfer(k, x, y):
        if k:
            yield from transfer(k-1,x,3-x-y)
            yield k-1,x,y
            yield from transfer(k-1,3-x-y,y)

    def expand(arm):
        for move in arm.split():
            d,x,y = map(int,move)
            if d == 1:
                yield from transfer(r,x,y)
            else:
                yield d+r-2,x,y

    total = 0
    for arm in arms:
        c = center.copy()
        visits = {d for d,x in enumerate(c) if x == 0}
        for d,x,y in expand(arm):
            assert x != y and c[d] == x and x not in c[:d] and y not in c[:d]
            c[d] = y
            total += 1
            moved.add(d)
            if y == 0:
                visits.add(d)
        assert len(visits) == len(center)
    assert len(moved) == len(center)
    assert total == 15*2**r+1 < 2**(r+4)


def check_heights(limit):
    heights = range(comb(limit,2)+1)
    row = [2**n-1 for n in heights]
    for p in range(3,limit+1):
        if p > 3:
            prev, row = row, [0]
            for n in heights[1:]:
                row.append(min(2*row[n-i]+prev[i] for i in range(1,n+1)))
        t = comb(p,2)
        assert (row[t]+1)//2 == (p-1)**2
        assert 4*t-(p-1)**2 == p*p-1


if __name__ == "__main__":
    for p,stop in ((3,6),(4,6),(5,5),(6,5)):
        values, boards = zip(*(two_arm_minimum(p,n) for n in range(stop+1)))
        for n,v in enumerate(values):
            if n <= comb(p,2):
                assert v == max(n,2*n-(p-1))
        print("Cut lemma",p,"pegs",sum(boards),"boards, lengths",values)
    expected = {3:(0,1,2,4,8,16,31,61,121), 4:(0,1,2,3,5,7,9,13),
                5:(0,1,2,3,4,6,8), 6:(0,1,2,3,4,5,7)}
    for p, row in expected.items():
        values, boards = zip(*(incident_cost(p,n) for n in range(len(row))))
        assert values == row
        print("pegs",p,"boards",sum(boards),"min lengths",values)
    for r in range(1,13):
        check_construction(r)
    check_heights(30)
    print("Three-peg constructions through 17 disks and activation heights through 30 pegs OK")
