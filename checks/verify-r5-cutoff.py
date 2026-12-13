"""Integer checks for docs/r5-cutoff.md. No Hanoi state search.

Run without -O. The imported checker first verifies the placement inequalities
used for small deficits and for the infinite tail.
"""

from bisect import bisect_right
from pathlib import Path
from runpy import run_path


if not __debug__:
    raise RuntimeError("assertions are required")

old = run_path(str(Path(__file__).with_name("verify-grosu-levels.py")),
               run_name="__main__")
tet, tri, f4, f5, g4, g5 = (old[key] for key in
                            ("tet", "tri", "f4", "f5", "g4", "g5"))
P, up, ceildiv, tail, gather = (old[key] for key in
                                 ("P", "up", "ceildiv", "tail", "B"))
FIRST, EXACT, STOP, TAIL = 21, 31, 34, 52
assert (old["FIRST"], old["UNIFORM"], P) == (FIRST, 28, 2**160)


def elementary(end):
    """Each split is a lower bound by Grosu, Lemma 11."""
    out = [0, 1]
    j = 1
    for n in range(2, end + 1):
        while j < n - 1 and g4(j) < out[n-j]:
            j += 1
        values = [n, 2*n-10, out[-1]]
        for k in (j-1, j):
            if 0 < k < n:
                values.append(2*min(g4(k), out[n-k]))
        out.append(max(values))
        assert out[n] <= g5(n)
    return out


def small_deficits(level, raw):
    """Dominate the normalized base term by the old level-28 test."""
    lam = 1 << (level-2)
    assert level >= EXACT
    assert 145 <= (1+tri(level-3))//2 - 3
    assert (4*level+25)*2**26 <= (4*28+25)*lam
    for hi, inv_beta in [(4, 128), (10, 32), (20, 8), (40, 1)]:
        t = bisect_right(gather, lam//inv_beta)-1
        assert 10 <= t <= tet(level) and raw[t] <= lam//inv_beta
        # p <= 3 level^2/4. The old clock uses (28^2+4)/2 = 394.
        assert 3*level**2 * 2**26 <= 4*raw[t]*12*(394-hi)*inv_beta


def trial(level, lower, left, step, clock, beta, slack):
    """Sufficient m for this interval and this beta. Costs rounded UP."""
    lam = 1 << (level-2)
    assert 0 < beta <= left//3 and left < clock <= level**2*P
    t = bisect_right(gather, beta*lam//P)-1
    assert 10 <= t <= tet(level) and gather[t]*P <= beta*lam
    cap = lower[t]
    assert 1 <= cap <= gather[t] <= level**2*lam
    first_index = ceildiv(2*(left-beta), P)
    assert 1 <= first_index < len(tail)
    # The minimum of two upper bounds for placements divided by lambda.
    mass = clock-left
    cost = min(tail[first_index]+up(4*level+25, lam)+ceildiv(mass, cap),
               up(3, lam)+ceildiv(mass, min(g4(first_index), cap)))
    assert cost > 0
    need = left+step-slack*P
    choices = []
    for b in range(8):
        slope = 1 << b
        # The triangular index is just a trial tower size.
        j = tri((ceildiv(slope*P, cost)-1).bit_length())
        if j == 0:
            continue
        extra = need + cost*f4(j)
        if not b:
            if extra <= j*P:
                return 0
            continue
        shift = 2*b*(level-1)+b*b
        diff = ceildiv(extra-slope*(j-shift)*P, (slope-1)*P)
        assert extra <= ((slope-1)*diff + slope*(j-shift))*P
        choices.append(level**2-2*level+3+diff)
    return min(choices, default=level**2+1)


def threshold(level, lower, top, slack, start_m):
    """Increase the threshold as needed. Earlier witnesses stay valid."""
    assert slack >= 40 or (slack == 0 and level >= EXACT)
    assert tet(level) < top <= tet(level+1)
    lam = 1 << (level-2)
    u = 1 + tri(level-1) + top-tet(level)
    assert g5(top) == 2+u*lam
    a = level**2-2*level+3
    m = start_m
    assert m >= tri(level+1)+1
    assert 2*(u+a-m) <= 3*level**2
    step = P if slack else P//2
    left = max(40, slack)*P
    while True:
        clock = (u+a-m)*P//2
        if left >= clock:
            return m
        divisors = (4, 8, 16, 32, 64, 128, 256) if left <= 80*P else (3, 4, 6, 8, 16)
        required = min(trial(level, lower, left, step, clock, left//v, slack)
                       for v in divisors)
        m = max(m, required)
        left += step


def cut(lower, n, m):
    """If there are <m large disks, the two rank losses sum to <=m+1."""
    assert len(lower) == n and 2 <= m < n
    total = m+1
    return min(lower[n-i] + lower[n-total+i] for i in range(1, total//2+1))


def bootstrap(raw):
    lower = raw[:tet(FIRST)+1]
    for level in range(FIRST, STOP):
        lam = 1 << (level-2)
        slacks = [level**2//k for k in (3, 4, 5, 6, 8)] + [80, 40]
        if level >= EXACT:
            slacks = [level**2//6, 80, 0]
        for band in range(1, 6):
            top = tet(level)+band*tri(level+1)//5
            bounds = []
            for w in slacks:
                m = threshold(level, lower, top, w, tri(level+1)+1)
                if m <= level**2-level+1:
                    bounds.append((m, w))
            for n in range(len(lower), top+1):
                best = max(lower[-1], raw[n])
                for m, w in bounds:
                    target = g5(n)-2*w*lam
                    if target > best:
                        best = max(best, min(target, cut(lower, n, m)))
                assert best <= g5(n)
                lower.append(best)
        assert len(lower) == tet(level+1)+1
        print(f"level {level}: h({len(lower)-1}) = {lower[-1]}, G = {g5(len(lower)-1)}")
    last = max(n for n, val in enumerate(lower) if val < g5(n))
    assert all(lower[n] == g5(n) for n in range(last+1, tet(STOP)+1))
    print(f"last gap at {last}, size {g5(last)-lower[last]}")
    return last


def main():
    raw = elementary(tet(TAIL))
    for level in range(EXACT, TAIL):
        small_deficits(level, raw)
    last = bootstrap(raw)
    # A small-m cut now has both arms past the last gap. Convexity
    # and the supporting lines apply at every subsequent level.
    assert tet(STOP)+1-(STOP**2-STOP+2) > last
    for level in range(STOP, TAIL):
        m = level**2-level+1
        assert threshold(level, raw, tet(level+1), 0, m) == m
    # The smallest uniform beta in the previous proof is 1/128.
    assert 2*f5(last+1)*128 <= 1 << (TAIL-2)
    assert tet(TAIL)-2*tri(TAIL+TAIL//4)-1 > last
    print(f"Full-price thresholds checked through level {TAIL-1}.")
    print(f"First R5 failure, if any: L <= {last-4}.")
    assert last == 5847


if __name__ == "__main__":
    main()
