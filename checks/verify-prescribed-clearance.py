"""Prescribed clearances at slope four. Run from the repository root.

The five negative profiles use the existing CaDiCaL + Lean LRAT pipeline.
The implication from the path problem is a manuscript argument. See
docs/en/prescribed-clearance.md, including the separate FiveTest premise.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Use Python without -O")

driver = runpy.run_path(str(Path(__file__).with_name("verify-offset-local.py")))
Formula = driver["profiles"]["Formula"]


def routes(label):
    # The letters are the exact support. A star asks for three moves
    # on three pegs. A plus requires at least one crossing of BC.
    support = label.rstrip("*+")
    length = len(support) + int("*" in label)
    return [word for word in product(support, repeat=length)
            if set(word) == set(support)
            and all(a != b for a, b in zip(word, word[1:]))
            and ("+" not in label or any({a, b} == {"B", "C"}
                                          for a, b in zip(word, word[1:])))]


def formula(observations, labels):
    """Two independent total orders, on disk sizes and on all events."""
    f = Formula()
    options = [routes(label) for label in labels.split()]
    assert all(options)
    bits = [f.one_of(len(words)) for words in options]
    moves = []
    count = 0
    for words in options:
        moves.append(list(range(count, count + len(words[0])-1)))
        count += len(words[0])-1
    monitors = list(range(count, count + len(observations)))
    before = f.order(count + len(observations))
    smaller = f.order(len(options))
    for seq in [*moves, monitors]:
        for x, y in zip(seq, seq[1:]):
            f.add(before[x][y])

    pegs = set("".join(observations)).union(*(set(words[0]) for words in options))

    def uses(d, j, width, peg):
        return f.union([bit for bit, word in zip(bits[d], options[d], strict=True)
                        if peg in word[j:j+width]])

    positions = [[{p: uses(d, j, 1, p) for p in pegs}
                  for j in range(len(seq)+1)] for d, seq in enumerate(moves)]

    def require_free(event, endpoints, mover=None):
        for d, seq in enumerate(moves):
            if d == mover:
                continue
            for j, stage in enumerate(positions[d]):
                # Unless d is larger than the mover or the event is
                # outside stage j, d must be off every required peg.
                guard = [] if mover is None else [-smaller[d][mover]]
                if j > 0:
                    guard.append(before[event][seq[j-1]])
                if j < len(seq):
                    guard.append(before[seq[j]][event])
                for p, used in endpoints.items():
                    if used != -f.true and stage[p] != -f.true:
                        f.add(-used, -stage[p], *guard)

    for d, seq in enumerate(moves):
        for j, event in enumerate(seq):
            require_free(event, {p: uses(d, j, 2, p) for p in pegs}, d)
    for event, obs in zip(monitors, observations, strict=True):
        require_free(event, {p: f.true for p in obs})
    return f


def exclusions():
    yield "I", formula(["AB", "AC", "AB"], "ABD ACD BCD ABCD")
    yield "II", formula("BCB", "BD CD BCD BCD")
    yield "III", formula("BCBCB", "BCD BCD+")
    yield "IV", formula("BCBCB", "BD CD BCD BCD*")
    yield "V", formula("BCBCB", "BD CD BE CE DE BCD BCE BDE CDE BCDE")


X, Y = (0, 1), (0, 2)


def check(initial, sequence, word):
    # None = observe one requested pair. Disk indices increase with size.
    board = list(initial)
    used = Counter()
    i = 0
    for action in sequence:
        if action is None:
            assert set(word[i]).isdisjoint(board)
            i += 1
        else:
            disk, target = action
            source = board[disk]
            assert source != target
            assert source not in board[:disk] and target not in board[:disk]
            board[disk] = target
            used[disk] += 1
    assert i == len(word) and len(used) == len(board)
    return Counter(used.values())


def singles(p, word):
    start, end = [], []
    for x in range(p):
        times = [i for i, pair in enumerate(word) if x in pair]
        start.append(min(times, default=x-p))
        end.append(max(times, default=x-p))
    feasible = [(x, y) for x in range(p) for y in range(p) if end[y] < start[x]]
    events = sorted(feasible, key=lambda xy: (end[xy[1]], start[xy[0]], xy))
    rank = sorted(feasible, key=lambda xy: (end[xy[1]]-start[xy[0]], xy[1], -xy[0]))
    initial = [x for x, y in rank]
    sequence = []
    for i in range(-p, len(word)):
        if i >= 0:
            sequence.append(None)
        for x, y in events:
            if end[y] == i:
                sequence.append((rank.index((x, y)), y))
    count = check(initial, sequence, word)
    assert count[1] == len(feasible)
    return initial, sequence


def brute_pairs(p, word):
    # Direct test of each single move in each gap, with either orientation.
    return sum(any(all(x not in pair for pair in word[:i]) and
                   all(y not in pair for pair in word[i:])
                   for i in range(len(word)+1)
                   for x, y in ((a, b), (b, a)))
               for a, b in combinations(range(p), 2))


def bundle(q):
    # Clear a tower onto q-2 pegs and move the bottom. Reverse this path.
    n = comb(q, 2)
    t = q-1
    board, steps = [t]*n, []

    def move(d, b):
        a = board[d]
        assert a != b and a not in board[:d] and b not in board[:d]
        board[d] = b
        steps.append((d, a))

    s = 0
    for i in range(q-2):
        peers = list(range(i+1, q-1))
        for j, b in enumerate(peers):
            move(s+j, b)
        move(s+len(peers), i)
        for j in reversed(range(len(peers))):
            move(s+j, i)
        s += len(peers)+1
    assert s == n-1
    move(n-1, q-2)
    steps.reverse()
    assert check(board, steps, ()) == {1: q-1, 2: comb(q-1, 2)}
    return board, steps


def core(r, word):
    # One 3-peg witness for each sequence of distinct successive requests.
    if r == 0:
        u, ops = bundle(3)
        return u+[1], ops+[(3, 0)]
    if r == 1:
        # For the canonical first letter 01, gather on 2.
        u, ops = bundle(3)
        return u, ops+[None]
    pegs = [next(iter(set(range(3))-set(edge))) for edge in word]
    if r == 2:
        a, b = pegs
        c = 3-a-b
        return [a, a], [None, (0, c), (1, b), (0, b), None]
    if r < 5:
        return [pegs[0]], [None]+[s for p in pegs[1:] for s in ((0, p), None)]
    return [], [None]*r


def constructions():
    n = 0
    for p in range(3, 7):
        for k in range(5):
            for w in product(combinations(range(p), 2), repeat=k):
                assert len(singles(p, w)[0]) == brute_pairs(p, w)
                n += 1
    print("Simultaneous single-move constructions checked:", n, flush=True)

    for r, target in enumerate([85, 82, 79, 76, 75, 74]):
        count = 0
        for w in product(combinations(range(3), 2), repeat=r):
            if (w and w[0] != X) or any(a == b for a, b in zip(w, w[1:])):
                continue
            u, ops = core(r, w)
            for q in range(3, 7):
                if q > 3:
                    start, steps = bundle(q)
                    u = start+u
                    ops = steps+[None if t is None else (t[0]+len(start), t[1]) for t in ops]
                assert all(0 <= peg < q for peg in u)
                assert all(t is None or 0 <= t[1] < q for t in ops)
                check(u, ops, w)
                gain = 4*len(u)-(len(ops)-r)
                assert gain == target-sum(i*i-1 for i in range(q+1, 7))
            count += 1
        print(f"runs {r}: {count} patterns up to the first letter, gain {target}", flush=True)

    # At 33 disks the 3-run example uses two consecutive 2-disk transfers.
    w = (X, Y, X)
    u, ops = [2, 2], [None, (0, 0), (1, 1), (0, 1), None,
                      (0, 0), (1, 2), (0, 2), None]
    for q in range(4, 7):
        start, steps = bundle(q)
        u = start+u
        ops = steps+[None if t is None else (t[0]+len(start), t[1]) for t in ops]
    assert len(u) == 33 and len(ops)-len(w) == 56
    print("33 disks at AB AC AB: 56 moves", check(u, ops, w), flush=True)


def lifted_example():
    # Insert a prescribed gathering on 5 pegs and then on 4 pegs.
    # Each group consists of smaller disks than all subsequent groups.
    u, ops = [], []
    for q in (5, 4):
        start, steps = bundle(q)
        ops.extend((i+len(u), t) for i, t in steps)
        u.extend(start)
    assert len(u) == 16 and len(ops) == 25 and 4*len(u)-len(ops) == 39
    assert check(u, ops, ()) == {1: 7, 2: 9}
    board = u.copy()
    w = []
    for i, t in ops:
        w.append(tuple(sorted((board[i], t))))
        board[i] = t
    assert board == [4]*10+[3]*6
    # AB AC AB AC AB is physically playable by two further disks.
    tail = [(16, 0), (16, 2), (17, 1), (16, 0), (16, 1)]
    board += [1, 0]
    assert check(u+[1, 0], ops+tail, ()) == {1: 8, 2: 9, 4: 1}
    for i, t in tail:
        w.append(tuple(sorted((board[i], t))))
        board[i] = t
    assert w[25:] == [X, Y, X, Y, X]
    assert len(set(w)) == 10
    print("5-peg example:", " ".join("ABCDE"[a]+"ABCDE"[b] for a, b in w))
    # The first four letters of the tail replay on three larger disks.
    alt = [(17, 1), (16, 0), (16, 1), (18, 0)]
    assert check(u+[2, 0, 2], ops+alt, ()) == {1: 9, 2: 10}
    board = u+[2, 0, 2]
    for (d, target), pair in zip(ops+alt, w[:29], strict=True):
        assert set(pair) == {board[d], target}
        board[d] = target
    assert 4*len(board)-len(ops+alt) == 47

    # Savings >=48 need all ten single marks and >=9 distinct triples.
    # Ignore directions and allow different triples to reuse the same
    # letters. Even with these relaxations there are only eight.
    pairs = list(combinations(range(5), 2))
    triples = list(combinations(range(5), 3))
    times = [[i for i, e in enumerate(w) if e == pair] for pair in pairs]
    counts = Counter()
    for selection in product(*times):
        mark = dict(zip(pairs, selection, strict=True))
        fits = 0
        for triple in triples:
            first, middle, last = sorted(combinations(triple, 2), key=mark.get)
            if (last in w[mark[first]+1:mark[middle]] and
                    first in w[mark[middle]+1:mark[last]]):
                fits += 1
        counts[fits] += 1
    assert max(counts) == 8
    print("Single mark choices:", sum(counts.values()), "maximal triple count:", max(counts))
    # For each small size through 15 keep the singles first.
    start, steps = bundle(6)
    freq = Counter(i for i, t in steps)
    for j in range(16):
        keep = sorted(range(15), key=freq.get)[:j]
        rank = {d: k for k, d in enumerate(sorted(keep))}
        sub = [(rank[d], t) for d, t in steps if d in rank]
        check([start[i] for i in sorted(keep)], sub+[None]*len(w), w)
        assert len(sub) == max(j, 2*j-5, 4*j-35)
    print("All small witnesses at j=0..15 verified", flush=True)


if __name__ == "__main__":
    constructions()
    lifted_example()
    driver["verify_formulas"](exclusions())
