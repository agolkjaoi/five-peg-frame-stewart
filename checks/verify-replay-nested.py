"""Optimize nested replay intervals. Disk IDs increase with size, starting at 1.
Windows [lo,hi) use zero-based move indices. Python 3.10+, standard library.
"""
from collections import Counter
from itertools import product
from functools import cache

if not __debug__:
    raise RuntimeError("Run without -O")


def nested(word, mu, ranks=None, core=None):
    """Maximize gain, optionally enclosing [a,b) on every retained rank.
    O(n*T^2) for n candidate ranks and T move slots. Return a witness.
    Use core=(tau,len(word)) for the one-sided O(n*(tau+1)+n*T) version.
    """
    t = len(word)
    ranks = sorted(set(word) if ranks is None else ranks)
    a, b = (t, 0) if core is None else core
    assert core is None or 0 <= a <= b <= t
    assert len(set(ranks)) == len(ranks)
    previous = {}
    back = []
    # Previous entries use larger enclosing windows on smaller disks.
    for i in ranks:
        prefix = [0]
        for d in word:
            prefix.append(prefix[-1] + (d == i))
        current = {}
        choices = {}
        for l in range(a+1):
            for r in range(t, max(l, b)-1, -1):
                count = prefix[r] - prefix[l]
                take = count > 0 and mu > count
                best = previous.get((l, r), 0) + (mu-count if take else 0)
                choice = "keep" if take else "skip"
                if l > 0 and current[l-1, r] > best:
                    best, choice = current[l-1, r], "left"
                if r < t and current[l, r+1] > best:
                    best, choice = current[l, r+1], "right"
                current[l, r] = best
                choices[l, r] = choice
        previous = current
        back.append(choices)
    if not ranks:
        return 0, {}
    l, r = max(previous, key=previous.get)
    best = previous[l, r]
    selected = {}
    for i, choices in zip(reversed(ranks), reversed(back)):
        while choices[l, r] in ("left", "right"):
            if choices[l, r] == "left":
                l -= 1
            else:
                r += 1
        if choices[l, r] == "keep":
            selected[i] = l, r
    inner = core
    cost = 0
    for i, (l, r) in selected.items():
        if inner is not None:
            assert l <= inner[0] <= inner[1] <= r
        inner = l, r
        cnt = word[l:r].count(i)
        assert cnt > 0
        cost += cnt
    assert best == len(selected)*mu-cost
    return best, selected


def brute(word, mu, core):
    # Independent enumeration on small words, allowing omitted ranks.
    @cache
    def rec(i, a, b):
        if i > max(word, default=0):
            return 0
        score = rec(i+1, a, b)
        for l in range(a, b):
            for r in range(l+1, b+1):
                if core is not None and (l > core[0] or r < core[1]):
                    continue
                c = word[l:r].count(i)
                if c:
                    score = max(score, mu-c+rec(i+1, l, r))
        return score
    return rec(1, 0, len(word))


def play(board, moves):
    trace = [board.copy()]
    for disk, x, y in moves:
        assert board[disk] == x and x != y
        assert all(d >= disk or pos not in (x, y) for d, pos in board.items())
        board[disk] = y
        trace.append(board.copy())
    return trace


def example(moves, expected):
    word = [i for i, _, _ in moves]
    trace = play(dict.fromkeys(word, 0), moves)
    gain, windows = nested(word, 2, core=(len(word), len(word)))
    fixed = max(sum(max(0, 2-c) for c in Counter(word[u:]).values())
                for u in range(len(word)+1))
    whole = sum(max(0, 2-c) for c in Counter(word).values())
    board = {i: trace[l][i] for i, (l, _) in windows.items()}
    subseq = [m for t, m in enumerate(moves) if m[0] in windows
              and windows[m[0]][0] <= t < windows[m[0]][1]]
    play(board, subseq)
    assert (whole, fixed, gain) == expected
    print("whole, common suffix, nested suffix:", expected, "replay:", subseq)


@cache
def fs(q, n):
    if n == 0:
        return 0
    if q == 3:
        return 2**n-1
    return min(2*fs(q, n-i)+fs(q-1, i) for i in range(1, n+1))


if __name__ == "__main__":
    example([(1,0,2),(2,0,1),(1,2,1),(3,0,2),(4,0,3),(3,2,3),(5,0,2)],
            (3,4,5))
    example([(1,0,2),(2,0,3),(3,0,1),(2,3,1),(1,2,1),
             (4,0,2),(5,0,3),(4,2,3),(6,0,2)], (3,5,6))
    trials = 0
    for t in range(6):
        for word in product(range(1, 4), repeat=t):
            for core in (None, (t//2, t), (t//3, 2*t//3)):
                for mu in (2, 4):
                    assert nested(word, mu, core=core)[0] == brute(word, mu, core)
                    trials += 1
    print("DP versus brute force:", trials)
    slack = [25-4*k+fs(5, k)//2 for k in range(36)]
    assert [k for k, s in enumerate(slack) if s < 4] == list(range(9, 21))
    assert slack[9] == 2 and all(s == 0 for s in slack[10:21])
    print("slack, k=8..21:", slack[8:22])
    for k in range(9, 21):
        for j in range(3):
            b = k-j
            gap = fs(4, b)//2 - fs(5, b)//2
            assert gap >= 2 and fs(5, j+1)//2 == j
            for r in range(j+2, 5):
                assert 4+3*r-4*j+slack[b]+min(j, gap) >= 10
    print("Four shares, k=9..20: r_0 <= 1, r_1 <= 2, r_2 <= 3")
