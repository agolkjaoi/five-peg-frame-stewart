"""Independent shortest-path replay checks for the prefix-stripping lemma.

No repository modules or precomputed search data are used.
"""
from array import array
from collections import deque
import random
import json

RNG = random.Random(20261212)

def graph(p, n):
    powers = [p ** d for d in range(n)]
    def decode(s):
        board = []
        for _ in range(n):
            board.append(s % p)
            s //= p
        return board
    def edges(s):
        top = [n] * p
        t = s
        for d in range(n):
            peg = t % p
            t //= p
            if top[peg] == n:
                top[peg] = d
        for a, d in enumerate(top):
            if d == n:
                continue
            for b, e in enumerate(top):
                if d < e:
                    yield s + (b - a) * powers[d], d, a, b
    return decode, edges

def apply_move(board, move):
    d, a, b = move
    assert a != b and board[d] == a
    assert all(board[e] not in (a, b) for e in range(d))
    board[d] = b

def strip(p, moves, n):
    old = [0] * n
    boards = [old[:]]
    for move in moves:
        apply_move(old, move)
        boards.append(old[:])
    assert 0 not in old and 1 not in old
    bottoms = sorted(max(d for d in range(n) if old[d] == peg)
                     for peg in set(old))
    assert len(bottoms) <= p - 2
    initial = [0] * n
    deleted = set()
    previous = -1
    cuts = []
    for anchor in bottoms:
        cut = next(t for t, move in enumerate(moves) if move[0] == anchor)
        cuts.append(cut)
        for d in range(previous + 1, anchor):
            initial[d] = boards[cut][d]
        deleted.update(t for t, move in enumerate(moves)
                       if t < cut and previous < move[0] < anchor)
        previous = anchor
    assert cuts == sorted(cuts)
    current = initial[:]
    moved = set()
    for t, move in enumerate(moves):
        if t not in deleted:
            apply_move(current, move)
            moved.add(move[0])
    assert current == old
    assert moved == set(range(n))
    # Add the new largest disk under A and perform A -> X at the end.
    current.append(0)
    apply_move(current, (n, 0, 1))
    moved.add(n)
    assert moved == set(range(n + 1))
    E, g, D = len(moves), len(bottoms), len(deleted)
    assert 2 * D >= E - g
    assert 2 * (E - D + 1) <= E + g + 2
    assert 4 * (E - D + 1) <= 2 * E + 1 + 2 * p - 1
    return D, E - D + 1, g

def check(p, n, samples=100):
    decode, edges = graph(p, n)
    distance = array('h', [-1]) * p ** n
    distance[0] = 0
    queue = deque([0])
    goals = []
    optimum = None
    visited = 1
    while queue:
        s = queue.popleft()
        level = distance[s]
        if optimum is not None and level > optimum:
            break
        board = decode(s)
        if 0 not in board and 1 not in board:
            optimum = level
            goals.append(s)
            continue
        if optimum is not None and level >= optimum:
            continue
        for t, *_ in edges(s):
            if distance[t] < 0:
                distance[t] = level + 1
                queue.append(t)
                visited += 1
    assert goals
    deletions, lengths, groups = [], [], []
    for i in range(samples):
        s = goals[i % len(goals)]
        reversed_moves = []
        while s:
            candidates = [edge for edge in edges(s) if distance[edge[0]] == distance[s] - 1]
            t, d, a, b = RNG.choice(candidates)
            reversed_moves.append((d, b, a))
            s = t
        moves = list(reversed(reversed_moves))
        D, L, g = strip(p, moves, n)
        deletions.append(D)
        lengths.append(L)
        groups.append(g)
    return dict(pegs=p, evacuation_disks=n, E=optimum,
                shortest_goal_count=len(goals), bfs_visited=visited,
                replayed=samples, deleted_min=min(deletions), deleted_max=max(deletions),
                essential_length_min=min(lengths), essential_length_max=max(lengths),
                group_counts=sorted(set(groups)))

if __name__ == '__main__':
    rows=[]
    for p in (4,5):
        for n in range(1,10):
            row=check(p,n)
            rows.append(row)
            print(json.dumps(row),flush=True)
    with open('essential_transfer_probe_results.json','w') as f:
        json.dump(rows,f,indent=2)
    print('All 1,800 sampled shortest paths passed.')
