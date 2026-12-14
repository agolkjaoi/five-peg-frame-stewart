"""Test the observation and loop erasure on actual paths.
Also check a family of counterexamples to an exact price with touch alone.
No enumeration here is a premise of the large-level result.
"""
from collections import Counter
from itertools import chain
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

tail = run_path(str(Path(__file__).with_name("verify-six-replay-tail.py")))
E, E4 = tail["E"], tail["E4"]
P = 0


def boards(start, moves):
    # A move is (rank, destination), both zero based.
    c = start
    yield c
    for i, y in moves:
        assert y != c[i] and {y, c[i]}.isdisjoint(c[:i])
        c = c[:i] + (y,) + c[i+1:]
        yield c


def touch_only(q):
    """One outsider. All disks visit P. The ordinary price fails by one."""
    if q == 4:
        states = ["000200", "100200", "120200", "123200", "133200", "333200",
                  "333210", "333110", "333112", "333012", "333022", "333222"]
        c = tuple(map(int, states[0])) + (P,)
        path = []
        for a, b in zip(states, states[1:]):
            [(i, v)] = [(i, int(y)) for i, (x, y) in enumerate(zip(a, b)) if x != y]
            path.append((i, v))
    else:
        small = q-1
        d, right = touch_only(q-1)
        c = (P,)*small + d
        path = ([(i, i+1) for i in range(small-1)] +
                [(small-1, q-1)] + [(i, q-1) for i in reversed(range(small-1))] +
                [(i+small, y) for i, y in right])
    n = q*(q-1)//2+1
    assert len(c) == n and sum(x != P for x in c) == 1 and c[-1] == P
    assert all(i < n-1 and 0 <= y < q for i, y in path)
    seen = list(boards(c, path + [(n-1, 1)]))
    assert all(P in positions for positions in zip(*seen[:-1]))
    assert set(seen[-2][:-1]).isdisjoint({0, 1})
    assert len(path) == q*(q-2)+3
    if q <= 5:
        assert len(path)+1 == (E4 if q == 4 else E)(n)
    return c, path


def erase(c, moves):
    """Delete upper loops, leaving lower moves unaltered inside each loop."""
    states = list(boards(c, moves))
    keep = set(range(len(moves)))
    events = {t for t, (i, _) in enumerate(moves) if all(x == P for x in states[t][i+1:])}
    for r in range(len(c)):
        walk = [c[r:]]
        steps = []
        for t, (i, _) in enumerate(moves):
            if i < r or t not in keep:
                continue
            assert walk[-1] == states[t][r:]
            nxt = states[t+1][r:]
            if nxt in walk:
                k = walk.index(nxt)
                keep.difference_update(steps[k:])
                keep.remove(t)
                del steps[k:]
                del walk[k+1:]
            else:
                walk.append(nxt)
                steps.append(t)
    assert len(events & keep) <= 5*len(c)
    reduced = [moves[t] for t in sorted(keep)]
    assert list(boards(c, reduced))[-1] == states[-1]
    return reduced, len(events)


def check(start, moves, beta, stats):
    n = len(start)
    states = list(boards(start, moves + [(n-1, 1)]))[:-1]
    origin = [i for i in range(n) if start[i] == P]
    touched = {i for i in range(n) if any(c[i] == P for c in states[:beta+1])}
    active = sorted(touched)
    m = len(active)
    omitted = set(range(n))-touched
    assert all(start[i] != P for i in omitted)
    assert all(y != P for i, y in moves[:beta] if i in omitted)
    e = m-len(origin)
    post = {i for i, _ in moves[:beta]}
    d = sum(i in post for i in origin)
    assert d < len(origin) and all(i in post for i in origin[:d])
    assert all(i < origin[d] for i in touched.difference(origin))
    assert active[d+e:] == origin[d:]
    V = sum(states[beta][i] != P for i in active)
    W = lambda k: next(w for w in range(1, k+1) if E4(w) >= E(k))
    U = max(E(k)-E(max(0, k-W(k)-e))-E(max(0, k-V)) for k in range(1, m+1))
    steps = ([0] if not d else [0, 1+next(t for t,(i,_) in enumerate(moves) if i == origin[d-1])])
    steps.extend([beta, len(moves)])
    pieces = []
    N = events = 0
    for l, r in zip(steps, steps[1:]):
        part = [(active.index(i), y) for i, y in moves[l:r] if i in touched]
        reduced, cost = erase(tuple(states[l][i] for i in active), part)
        pieces.append(reduced)
        N += len(part)
        events += cost
    mini = list(chain.from_iterable(pieces))
    small = tuple(start[i] for i in active)
    final = list(boards(small, mini + [(m-1, 1)]))[-2]
    assert final == tuple(states[-1][i] for i in active)
    seen = {active[i] for i, _ in chain.from_iterable(pieces[:-1])}
    assert seen.intersection(origin) == set(origin[:d])
    assert E(m) <= len(mini)+U
    assert events <= N-E(m)+U+15*m
    stats["observations"] += 1
    stats["shortened"] += N > len(mini)
    stats["touched outsider"] += bool(e)
    stats["all touched"] += e > 0 and not omitted
    stats["mixed"] += bool(e and omitted)
    stats["three pieces"] += bool(d > 0 and steps[1] < beta < len(moves))


if __name__ == "__main__":
    for q in range(4, 13):
        start, moves = touch_only(q)
        print("pegs", q, "disks", len(start), "moves", len(moves), "ordinary", len(moves)+1)
    stats = Counter()
    rng = Random(113709)
    for _ in range(1800):
        n = rng.randrange(3, 11)
        c = tuple(rng.choices(range(2, 5), k=n-1)) + (P,)
        path = []
        for step in range(rng.randrange(5, 66)):
            i, y = rng.choice([(i, y) for i, x in enumerate(c[:-1]) if x not in c[:i]
                               for y in range(5) if y != x and y not in c[:i]])
            path.append((i, c[i]))
            c = c[:i] + (y,) + c[i+1:]
        path.reverse()
        for beta in (0, rng.randrange(len(path)), len(path)):
            check(c, path, beta, stats)
    assert all(stats[k] for k in ("mixed", "shortened", "all touched", "three pieces"))
    print(stats)
