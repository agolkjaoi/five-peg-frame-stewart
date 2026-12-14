"""Independent examples for the multi-observation argument.

The mathematical proofs use no random sampling. This test creates paths
with an actual departure in the middle of the sample, and checks both
branches of the rank update including the tail allowed in gate_profile.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path
from sys import argv

if not __debug__:
    raise RuntimeError("Run without -O")

root = Path(__file__).parent
boards = run_path(str(root/"verify-six-replay-paths.py"))["boards"]
rng = Random(615092)
stats = Counter()
common = {1, 2, 3, 4}


@lru_cache(None)
def fs(q, n):
    if n == 0:
        return 0
    if q == 3:
        return 2**n-1
    return min(2*fs(q, i)+fs(q-1, n-i) for i in range(n))


def gamma(q, n):
    return n if n < q-1 else (fs(q, n)+2*q-1)//4


def step(state, cap):
    options = [(i, y) for i, x in enumerate(state[:cap]) if x not in state[:i]
               for y in range(5) if y != x and y not in state[:i]]
    i, y = rng.choice(options)
    return i, y, state[:i]+(y,)+state[i+1:]


def check_switches(levels, t, moves, states, first, departure):
    """Test actual charges at a switch. Keep configurations outside the
    failure caps as well, since these lower bounds hold unconditionally.
    """
    g, k = len(first), len(departure)
    for v in levels:
        if g > v["J"] or g == 0 or k < 2:
            continue
        mu = v["mu"]
        if (mu == 4 and g >= 7) or (mu == 8 and g >= 9):
            continue
        a = v["start"](g) if mu in (4, 8) else 0
        shares = sorted(first, key=first.get)
        if a and first[shares[a-1]] > t:
            continue
        cut = first[shares[a-1]] if a else 0
        intervals, seen = [], set()
        for i in range(cut, t+1):
            pairs = list(combinations(sorted(common-set(states[i])), 2))
            if not pairs:
                continue
            if not seen:
                start = i
            pair = rng.choice(pairs)
            seen.update(pair)
            if seen == common:
                intervals.append((start, i))
                start, seen = i, set(pair)
        if not intervals or any(not any(board) for board in states[:t+1]):
            continue
        limit = min(g, g-a+1)
        F, H = v["F"], v["H"]

        def untouched(x):
            return sum(u > x for u in first.values())

        def last(m):
            return max([cut-1]+[end for start, end in intervals if end-start < F(m)])

        m = max(u for u in range(1, limit+1) if untouched(last(u)) >= u)
        for j in range(1, m+1):
            sw = max([max(0, cut-1)]+[end for _, end in intervals if untouched(end) >= j])
            selected = set(shares[-j:])
            assert all(first[i] > sw for i in selected)
            copied = sum(r in selected for r, _ in moves[:sw])
            y = t-copied-mu*k+v["C"][-1]
            assert y >= 2*a
            assert y >= v["budget"](g, m, j)
            stats["budgets verified"] += 1
            stats["short interval"] += m < limit
            for start, end in intervals:
                if start < sw:
                    continue
                assert end-start >= F(m) and untouched(end) < j
                e = g-untouched(end)
                d = sum(x < end for x in departure)
                assert H[d+e] >= start-copied+mu*e-y+gamma(4, g-e)
                stats["prefix test"] += 1


def trial(levels=()):
    n = rng.randrange(4, 18) if levels else rng.randrange(5, 13)
    state = tuple(rng.choices([2, 3, 4], k=n-1)) + (0,)
    back = []
    for _ in range(rng.randrange(10, 65)):
        i, _, nxt = step(state, n-1)
        back.append((i, state[i]))
        state = nxt
    initial = state
    t = len(back)
    moves = back[::-1]+[(n-1, 1)]
    state = list(boards(initial, moves))[-1]
    assert 0 not in state
    for _ in range(rng.randrange(7, 39)):
        i, y, state = step(state, n)
        moves.append((i, y))
    states = list(boards(initial, moves))
    ordinary = [i for i, x in enumerate(initial) if x == 0]
    k = len(ordinary)
    first = {i: next((j for j, u in enumerate(states) if u[i] == 0), len(states))
             for i, x in enumerate(initial) if x != 0}
    departure = [next(j for j, (i, _) in enumerate(moves) if i == r) for r in ordinary]
    assert departure == sorted(departure) and departure[-1] == t
    g = len(first)
    if levels:
        check_switches(levels, t, moves, states, first, departure)
    # Start counting immediately after the crossing entry, with any
    # choice among the shares that could be copied one move earlier.
    start = rng.choice([0]+[v for v in first.values() if v <= t])
    copied = {i for i, v in first.items() if v >= start and rng.randrange(2)}
    charge = sum(i in copied for i, _ in moves[:max(0, start-1)])
    used, left = set(), start
    profile = [fs(5, x) for x in range(k+1)]
    den = 1
    credit = sum(v <= start for v in first.values())
    for right in range(start, len(states)):
        pairs = sorted(combinations(sorted(common.difference(states[right])), 2))
        if not pairs:
            continue
        used.update(rng.choice(pairs))
        if used != common:
            continue
        touched = {i for i, v in first.items() if v <= left}
        e = len(touched)
        outside = set(first)-touched
        assert outside <= {i for i, _ in moves[left:right]}
        w = gamma(5, g-e)
        assert sum(i in outside for i, _ in moves[left:right]) >= w
        d = sum(x < left for x in departure)
        if d+e < 3:
            # Restart at the ordinary estimate outside the sharp range.
            left = right
            used = set()
            if right > t:
                break
            continue
        final = sum(x < right for x in departure)
        pay = left-charge
        assert 2*den*pay+den >= profile[d]+2*den*credit
        new = [v+den*fs(5, u+e) for u, v in enumerate(profile)]
        for u in range(d+1, k+1):
            if u < final:
                continue
            rank = ordinary[u-1]
            stop = max(right, departure[u-1]+1)
            eligible = set(ordinary[:u]) | touched
            assert max(eligible) == rank
            cost = pay + sum(i in eligible for i, _ in moves[left:stop])-1
            assert 2*den*(2*cost+1) >= new[u]+4*den*credit
            stats["departures"] += 1
        stats["crossed"] += right > t
        stats["advanced"] += final > d
        stats["held"] += final == d
        stats["nonzero entry"] += bool(start)
        if right > t:
            break
        # Both inputs are needed at the following observation.
        profile = [min(x+4*den*w, 2*y+4*den*(right-left))
                   for x, y in zip(new, profile)]
        den *= 2
        assert (2*(right-charge)+1)*den >= profile[final]+2*den*credit
        stats["repeated"] += den >= 4
        left = right
        used = set()


def corner_cross_check():
    # Independent backwards expansion using two-bit integer states,
    # choosing each pair of pegs and flipping its smallest disk.
    reached = {0}
    for count in range(1, 18):
        updated = reached.copy()
        for code in reached:
            for a, b in combinations(range(4), 2):
                for shift in range(0, 12, 2):
                    if (code >> shift) & 3 in (a, b):
                        updated.add(code ^ ((a ^ b) << shift))
                        break
        reached = updated
        if count == 15:
            cheap = reached
    assert len(reached) == 4096 and len(cheap) == 3940
    # Directly inspect the six-subsets. Do not grow the list by deletion.
    subsets = list(combinations(range(9), 6))
    for board in product(range(4), repeat=9):
        if len(set(board)) < 3 or max(board.count(i) for i in range(4)) > 5:
            continue
        assert any(sum(board[i] << (2*j) for j, i in enumerate(subset)) in cheap
                   for subset in subsets)
        stats["nine boards"] += 1


if __name__ == "__main__":
    if argv[1:] == ["--switches"]:
        levels = [run_path(str(root/f"verify-six-replay-{x}.py"))
                  for x in ("five", "six", "seven")]
        for _ in range(8000):
            trial(levels)
        assert stats["short interval"] and stats["prefix test"]
    else:
        for _ in range(2500):
            trial()
        corner_cross_check()
    assert min(stats[k] for k in ("held", "advanced", "crossed", "repeated")) > 0
    print(dict(stats))
