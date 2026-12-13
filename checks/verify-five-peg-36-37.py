"""Check the integer deductions, finite marker lemmas and 38-disk lower bound.

The path transformations and the four-peg theorem are mathematical inputs.
No five-peg distance as large as the current case is used as a lower bound.
"""

from functools import lru_cache
from itertools import product


def frame_stewart(limit):
    costs = {3: [2**i - 1 for i in range(limit + 1)]}
    for p in (4, 5):
        row = [0]
        for i in range(1, limit + 1):
            row.append(min(2 * row[j] + costs[p - 1][i - j] for j in range(i)))
        costs[p] = row
    return costs


F = frame_stewart(38)
TRANSFER_LOWER = {36: 383, 37: 415, 38: 439}


def prep(r, s, h):
    return F[5][r] // 2 + F[4][s] // 2 + F[3][h] // 2


def e4(k):
    return F[4][k + 1] // 2


def rank_splits(n):
    budget = TRANSFER_LOWER[n] // 2 - 1
    # The appended largest disk costs one move. Each extra move beyond
    # four of a disk in the last, three-peg tower adds to the lower bound.
    limit = budget + 1 - (4 * n - 50)
    assert (budget, limit) == {36: (190, 97), 37: (206, 109), 38: (218, 117)}[n]
    cases = []
    for r in range(1, n):
        for s in range(n - r):
            h = n - 1 - r - s
            if not s and h:
                continue
            extra = sum(max(0, 2**i - 4) for i in range(h - 1))
            if prep(r, s, h) + extra > limit:
                continue
            cases.append((r, s, h))
            assert s >= 2 and h >= 2
            assert prep(r + s, 0, h) + extra > limit and prep(r, s + h, 0) + extra > limit
            if n == 36:
                assert prep(r, s + 1, h - 1) + 1 > limit
            at_next = prep(r + 1, s - 1, h) + 1
            spare = limit - extra - at_next
            assert spare <= {36: 2, 37: 6, 38: 6}[n]
            for d in range(spare + 1):
                # d disks above b and on its eventual peg must move again.
                # The other r-1-d disks have already made a tower. Besides
                # it, d+1 disks have been evacuated to two pegs.
                tower = r - 1 - d
                prefix = limit - extra - 1 - prep(0, s - 1, h) - d
                assert 1 <= tower < n and F[5][tower] + 2*d > prefix
    if n == 36:
        assert cases == [(20, 11, 4), (21, 10, 4)]
    elif n == 37:
        assert len(cases) == 11 and {r for r, _, _ in cases} == set(range(19, 24))
    else:
        assert len(cases) == 14 and {r for r, _, _ in cases} == set(range(19, 25))
    print(n, "rank splits before tracking:", cases)
    return cases


def check_tracking(n, r):
    k = n - 1 - r
    after_bottom = TRANSFER_LOWER[n] // 2 - 2 - F[5][r] // 2
    # A single disk outside P throughout with just one move gives a
    # two-placement marker. Even the trivial small cost suffices here.
    j = 4 if n == 36 else 6
    assert after_bottom - (r - 1) + 2 * F[4][j] < e4(k + j)
    counts = dict(average=0, stack=0, finite=0)
    for w, v, z in product(range(4), range(r), range(r)):
        # counts of disks making respectively one, two and three moves
        y = w + v + z
        if y >= r:
            continue
        t = y - 9
        base = w + 2 * v + 3 * z + 4 * (r - 1 - y)
        for excess in range(after_bottom - base - e4(k) + 1):
            if y == r - 1 and excess:
                continue
            large = after_bottom - base - excess
            if t > 0 and n == 36:
                marker = 3 + z // t
                height = 1 if t < 5 else 3
                counts["average"] += 1
            elif t > 0:
                marker = min(5, 3 + z // t)
                height = 3 if t <= 8 else 4 if t <= 12 else 5
                counts["average"] += 1
            elif n == 36:
                assert r == 21 and excess <= 3
                # 1 + c_x + visits + 2 + sum_{i != x} (c_i - 4)_+
                # with c_x <= 4 + excess and visits <= ceil(c_x / 2).
                marker = 7 + excess + (5 + excess) // 2
                height = 1
                counts["stack"] += 1
            elif k >= 14:
                marker = 8 + excess
                height = 1
                counts["stack"] += 1
            else:
                assert (n, r) in ((37, 23), (38, 24)) and excess <= 3
                if r - 1 - excess < 20:
                    assert (w, v, z, large) == (3, 6, 0, 56)
                    # If exactly three disks move >4 times, each moves
                    # five times. The other 19 have no moves to spare.
                    assert base + excess - 15 == F[5][20] // 2 == 55
                    assert 55 + 5 < F[5][21] // 2
                marker = 7
                height = 3
                counts["finite"] += 1
            assert large + marker * F[4][height] < e4(k + height), (
                r, w, v, z, excess, large, marker, height
            )
    print("r =", r, "excluded count profiles", counts)


def marker_bound(caps, special=None):
    """Worst shortest marker in the relaxed stack model, including setup.

    Special disk: its first move must be horizontal, and the terminal
    outside set must consist of that disk. No minimum-move counts needed.
    Any unselected disks and any large moves can be suppressed here.
    """
    num = len(caps)
    full = (1 << num) - 1
    inf = sum(caps) + 3

    @lru_cache(None)
    def worst(inside, used, costs):
        best = min(costs)
        assert best < inf
        answer = best if special is None or inside == (full ^ (1 << special)) else 0
        for i in range(num):
            if used[i] == caps[i]:
                continue
            bit = 1 << i
            nxt = list(used)
            nxt[i] += 1
            # A horizontal move may occur on any outside disk. A change
            # of membership requires P to contain no smaller disk.
            for toggle in (False, True):
                if toggle:
                    if (inside & (bit - 1)) or (i == special and used[i] == 0):
                        continue
                    mask = inside ^ bit
                    if mask == full:
                        continue
                else:
                    if inside & bit:
                        continue
                    mask = inside
                new = tuple(inf if mask & (1 << j) else
                            min(best + 1, costs[j] + int(j == i and not toggle))
                            for j in range(num))
                answer = max(answer, worst(mask, tuple(nxt), new))
        return answer

    answer = worst(0, (0,) * num, (1,) * num)
    states = worst.cache_info().currsize
    worst.cache_clear()
    print("marker", caps, "special", special, "states", states, "maximum", answer)
    return answer


def verify_marker_lemmas():
    # The two smallest members of an inclusion-minimal set of size s
    # each need at least 2*s-3 moves for s>=2.
    for size in (1, 2, 3):
        assert marker_bound((3,) * size) <= 5
    for size in (1, 2, 3):
        assert marker_bound((4,) * size) <= 7
        for special in range(size):
            caps = tuple(5 if i == special else 4 for i in range(size))
            assert marker_bound(caps, special) <= 7


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify_marker_lemmas()
    for n in (36, 37, 38):
        for first in sorted({r for r, _, _ in rank_splits(n)}):
            check_tracking(n, first)
        assert F[5][n] == 2 * (F[5][20] + e4(n - 21)) + 1 == {36: 383, 37: 415, 38: 447}[n]
        print(n, "disks: lower bound under the path lemmas", TRANSFER_LOWER[n],
              "FS upper bound", F[5][n])
