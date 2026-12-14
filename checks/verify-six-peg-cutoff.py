"""Integer and rational certificates for docs/en/six-peg-cutoff.md.

Run with Python 3.10+ from the repository root, with assertions enabled.
This checks scalar inequalities. It does not enumerate Hanoi paths.
"""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def S(v):
    return comb(v + 3, 4)


def T(v):
    return comb(v + 2, 3)


def U(v):
    return comb(v + 1, 2)


def base4(v):
    return ((v - 1) << v) + 1


def base5(v):
    return ((1 + comb(v, 2)) << v) - 1


def base6(v):
    return (((v**3 + 5*v)//6 - 1) << v) + 1


LIMIT = 4096
SIX = [S(i) for i in range(LIMIT + 100)]
FIVE = [T(i) for i in range(LIMIT + 100)]
FOUR = [U(i) for i in range(LIMIT + 100)]


def cost(n, starts, base):
    assert 0 <= n < starts[-1]
    v = bisect_right(starts, n) - 1
    return base(v) + ((n - starts[v]) << v)


def f4(n):
    return cost(n, FOUR, base4)


def f5(n):
    return cost(n, FIVE, base5)


def f6(n):
    return cost(n, SIX, base6)


def gamma5(n):
    return (f5(n) + 9)//4 if n >= 4 else n


def level_checks():
    for v in range(LIMIT + 90):
        for starts, base in ((U, base4), (T, base5), (S, base6)):
            assert base(v+1) - base(v) == (starts(v+1) - starts(v)) << v
        assert base6(v+1) == 2*base6(v) + base5(v+1)
        assert base5(v+1) == 2*base5(v) + base4(v+1)


def endgame(lo, hi, j, error, fee):
    """lo <= d/2^L <= hi, virtual tower cap j. Check every possible y."""
    assert 1 <= j
    if max(hi, error) + fee(j) > Fraction(j+1, 4):
        return False
    if lo <= error and error + fee(1) > 1:
        return False
    # Convex fee versus a piecewise affine lower bound.
    split = int(4*(lo-error)-1)
    for y in (1, j, split, split+1):
        if 1 <= y <= j and error + fee(y) > max(Fraction(y+1, 4), lo-error):
            return False
    return True


def intermediate(v, extra, gamma, debug=False):
    a, width = 1 << v, T(v)
    start, top = base6(v), base6(v+1)
    sigma = max((start-1-2*gamma[v]+a-1)//a, (top-1-2*gamma[v]+2*a-1)//(2*a))
    assert 0 < sigma < width
    b, fixed = common(v, extra, gamma)
    p = (start-8*b-2)//(6*a)
    assert 64*b <= a and p > 0
    cut = width//15
    assert max(T(101), (T(120)+2)//2) < cut < sigma
    assert (fixed+top//gamma5(p))*f5(cut+1) <= a//8
    # At least cut+1 missing increments. Use one virtual tower
    # per band and a preparation chosen for the left endpoint.
    x = cut+1
    while x <= sigma:
        right = min(sigma, x+min(x//8, width//64))
        i = v-1
        while 16*(base6(i)+extra[i]) > x*a:
            i -= 1
        b = base6(i)+extra[i]
        # To the left of S(v) the backward increments are at most a/2.
        pre = x-1+(start-8*b-2)//(3*a)
        post = 2*(x-1-(2*b+a-1)//a)+1
        assert min(pre, post) > 0 and 1 <= i < v and start > 8*b+2
        m = 12 + top//gamma[i] + top//gamma5(min(pre, post))
        j = min(width, right + U(v))
        assert right < j <= width and 16*b <= x*a
        if 2*m*f5(j) > (j-right)*a:
            if debug:
                print("Band failure", v, x/width, right/width, i,
                      "ratio", 2*m*f5(j)/((j-right)*a))
            return False
        x = right+1
    return True


def analytic_tail():
    # For v = level_5(2z-3), bound all z in the cell by its right endpoint.
    for v in range(35, 120):
        z_hi = (T(v+1)+2)//2
        j = T((5*v+5)//6 + 1)
        assert z_hi < j <= T(101)
        assert 32*f5(j) <= (j-z_hi) << v
    assert T(35) <= 2*4096-3
    # For v >= 120 the comparison uses 16 v^2 * 2^(-19v/100).
    assert (64*120**2)**100 < 1 << (19*120)
    assert 121**200 < (120**200 << 19)
    # Each row here is independent of L for every L >= LIMIT.
    levels = (6, 7, 7, 8, 9, 11, 12, 14, 16, 19, 23, 29, 35, 43, 54)
    lo = 0
    for i, v in enumerate(levels):
        hi = Fraction(2**i, 4)
        j = int(6*hi) + 1
        c = (T(v)+1)//2 + 1
        k = 3*S(v+4)
        assert c >= hi and 2*c-1 >= T(v) and k <= 2_000_000 and j <= 24577
        m = Fraction(4*(v+1)*(v+2), (v*v-v+2) << v)
        m += Fraction(2*c, base6(v+4)-1)
        error = Fraction(7*(c+1)*(k+4*(LIMIT+1)**2), LIMIT**3) + Fraction(1, 256)
        assert endgame(lo, hi, j, error, lambda y: m*f5(y) + Fraction(1, 2**20)), i
        lo = hi
    assert lo == 4096
    print("Analytic tail: 85 intermediate bands and 15 final rows verified.")


# Gathering upper bounds at knots. Slopes in between are bounded by convexity.
def preparations():
    # Unrestricted gathering on four pegs costs sum_{i=0}^{m-1}(1+F4(i)).
    total4 = [0]
    for v in range(LIMIT):
        width = v+1
        total4.append(total4[-1]+width*(base4(v)+1)+(comb(width, 2) << v))
    one_empty = 0
    overhead = [0]
    near = [0]
    for v in range(1, LIMIT+1):
        stride = U(v)
        # One free peg on five pegs. Use a triangular large group.
        increment = []
        direct = []
        for r in range(max(1, v-2*v.bit_length()-5), v+1):
            k = U(r)
            rest = base5(v) - (k << (v-1))
            charge = 2*rest + total4[r] + base4(r)
            increment.append((stride*charge+k-1)//k)
            direct.append((k, rest+total4[r]))
        delta = min(increment)
        one_empty += delta
        short = min(one_empty - (delta*k)//stride + cost for k, cost in direct)
        near.append(overhead[-1] + short-base5(v))
        assert one_empty >= base5(v)
        overhead.append(overhead[-1] + one_empty - base5(v))
    return overhead, near


def check_small_gathering(extra, near):
    """Independently evaluate (3) through S(8), including the interiors."""
    four, five, direct, six, star = [0], [0], [0], [0], [0]
    for n in range(1, S(8)+1):
        four.append(four[-1] + 1 + f4(n-1))
        five.append(min(five[u]+2*f5(u)+four[n-u]+f4(n-u) for u in range(n)))
        direct.append(min(five[u]+f5(u)+four[n-u] for u in range(n)))
        six.append(min(six[u]+f6(u)+five[n-u] for u in range(n)))
        star.append(min(six[u]+f6(u)+direct[n-u] for u in range(n)))
        i = bisect_right(SIX, n)-1
        for costs, excess in ((six, extra), (star, near)):
            width = T(i+1)
            chord = (S(i+1)-n)*excess[i] + (n-S(i))*excess[i+1]
            assert width*(costs[n]-f6(n)) <= chord
    for seq in (four, five, direct, six, star):
        assert all(2*y <= x+z for x, y, z in zip(seq, seq[1:], seq[2:]))


def essential_table(extra):
    # Lower bounds at S(v) assuming optimality of smaller six-peg towers.
    gamma = [0]
    for v in range(1, LIMIT+1):
        lower = max(S(v), 2*min(gamma[-1], gamma5(T(v))))
        scale = T(v) << v
        if v >= 16:
            b = v + v.bit_length()
            q = v + 2*v.bit_length()
            h = T(v)//2
            w = S(v)-h-T(b)
            cap = min(gamma5(T(b)), (base4(q)+7)//4)
            for i in range(v-2, max(v-9, 0), -1):
                if w > S(i):
                    lower = max(lower, min(cap, h//U(q)*gamma[i],
                                           (f6(w)+1)//2-base6(i)-extra[i]))
        # Try a short list of target lower bounds, using only earlier levels.
        for n in (24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 1):
            d = (n*scale)//100 - 1
            if d < lower:
                break
            b = v
            while gamma5(T(b)) <= d:
                b += 1
            q = v
            while (base4(q)+7)//4 <= d:
                q += 1
            assert b >= 2 and q >= 2
            for i in range(v-1, max(v-12, 0), -1):
                marked = d//gamma[i] + 1
                h = marked*(U(q)-1)+1
                w = S(v)-h-(T(b)-1)
                if w > S(i) and f6(w)+1 > 2*(d+base6(i)+extra[i]):
                    lower = d+1
                    break
            if lower > d:
                break
        gamma.append(lower)
    return gamma


def inverse6(bound, v):
    """Largest q with F6(q) <= bound, given bound <= F6(S(v))."""
    assert 0 <= bound <= base6(v)
    while base6(v) > bound:
        v -= 1
    return S(v) + ((bound-base6(v)) >> v)


def excursion(extra, level, window, k):
    # Max over q <= K + F6^{-1}(window+1). Bound the monotone overhead
    # by the chord between consecutive S knots.
    last = inverse6(window+1, level) + k
    i = bisect_right(SIX, last)-1
    assert i+1 < len(extra)
    part = (last-S(i))*(extra[i+1]-extra[i])
    delta = (part+T(i+1)-1)//T(i+1)
    return extra[i] + delta + f6(last)-f6(last-k)+1


# Directed rounding for reciprocal sums. The unenumerated part is
# bounded by the same geometric sum used in the analytic tail.
BITS = 180
TAIL_LEVEL = 86


@lru_cache(maxsize=1)
def reciprocals():
    top = T(TAIL_LEVEL)
    result = [0]*(top+1)
    result[top] = 16 << (BITS-TAIL_LEVEL)
    for y in range(top-1, 0, -1):
        g = gamma5(y+2)-2
        assert g >= gamma5(y) > 0
        result[y] = result[y+1] + ((1 << BITS)+g-1)//g
    return result


def rare_count(v, x):
    assert 1 <= x <= T(TAIL_LEVEL)
    return (reciprocals()[x] << (v-1)) >> BITS


def common(v, extra, gamma):
    a = 1 << v
    i = v-1
    while 64*(base6(i)+extra[i]) > a:
        i -= 1
    b = base6(i)+extra[i]
    p = (base6(v)-4*b-1)//(3*a)
    assert p > 0 and i > 0 and 64*b <= a
    maximum = base6(v+1)
    m = 12 + maximum//gamma[i] + maximum//gamma5(p)
    return b, m


def late(v, extra, shared, lo, hi, j, x, w, left=1, right=None):
    """Integer comparison, with d in the closed interval [lo,hi]."""
    a = 1 << v
    b, ordinary = shared
    narrow = right is not None and x > right
    window = ((x+right)*(a//4) if narrow else x*(a//2))+b
    k = 3*S(w)
    assert k < S(v) and 1 <= j <= T(v) and x >= 1
    assert 1 <= left <= T(v+1) and (right is None or left <= right)
    if window < lo:
        return False
    err = excursion(extra, v, window-lo, k)
    pile = (base6(w)-1)//2
    m = ordinary+(rare_count(v, x) >> int(narrow))+(window-lo)//pile

    def fee(y):
        return (m+4*y)*f5(y)

    def gain(y):
        return (y + min(left, y))*(a//4)

    if max(hi, err)+fee(j) > gain(j):
        return False
    if lo <= err and err + fee(1) > a:
        return False
    split = (lo-err)//(a//4)
    for y in (1, j, left, split//2, split//2+1, split-left, split-left+1):
        if 1 <= y <= j and err+fee(y) > max(gain(y), lo-err):
            return False
    return True


START = 256
# Closed bands of d/a. Each row gives (upper endpoint, J, X, w).
# The EDGE and BODY endpoints are expressed in units of 1/256.
EDGE = ((742,20,68,10), (1024,86,227,13))
BODY = ((154,4,24,8), (216,4,28,8), (230,4,29,9), (266,4,32,9),
        (417,8,39,9), (800,10,66,11), (1024,35,128,11))
REST = ((6,35,157,10), (8,35,241,12), (16,80,314,12), (32,160,523,13),
        (64,286,828,16), (128,560,1870,18), (256,1140,2236,22),
        (512,2300,4209,26), (1024,4495,7591,32))


def final_checks(v, extra, near, gamma):
    a = 1 << v
    shared = common(v, extra, gamma)
    for table, left, right in ((EDGE, 1, 7), (BODY, 8, None)):
        lo = 0
        for h, j, x, w in table:
            hi = (a//256)*h
            assert lo < hi
            assert late(v, near, shared, lo, hi, j, x, w, left, right), (v, left, h)
            lo = hi
        assert lo == 4*a
    for h, j, x, w in REST:
        hi = a*h
        assert lo < hi
        assert late(v, near, shared, lo, hi, j, x, w), (v, h)
        lo = hi
    assert lo == a*1024


def short_bands():
    # With d > 1024a we have z >= 1025. The remaining cells with
    # u >= 35 are treated uniformly in analytic_tail().
    assert T(22) <= 2*1025-3
    for u in range(22, 35):
        lo, hi = (T(u)+4)//2, (T(u+1)+2)//2
        j = T((19, 20, 21, 21, 22, 23, 24, 24, 25, 26, 27, 27, 28)[u-22])
        assert T(u) <= 2*lo-3 and 2*hi-3 < T(u+1)
        assert hi < j <= T(101)
        assert 4*f5(j)*reciprocals()[2*lo-3] <= (3*(j-hi)) << BITS


def disk_cutoff():
    # For n >= S(START+1), the gap is nonincreasing with n.
    r = S(START)
    lo, hi = S(START+1), S(START+2)

    def gap(n):
        return f6(n)-base6(START)-f5(n-r)

    assert gap(lo) > 0 >= gap(hi)
    while hi > lo+1:
        mid = (lo+hi)//2
        if gap(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert gap(lo) == (27 << START)+1 and gap(lo+1) == 1-(35 << START)
    return lo


def main():
    assert START == 256 and LIMIT == 4096
    level_checks()
    analytic_tail()
    short_bands()
    extra, near = preparations()
    for prices in (extra, near):
        assert all(0 <= x <= y for x, y in zip(prices, prices[1:]))
    check_small_gathering(extra, near)
    gamma = essential_table(extra)
    for v in range(START, LIMIT):
        assert intermediate(v, extra, gamma, True), v
        final_checks(v, extra, near, gamma)
    print(f"Finite levels: all {LIMIT-START} levels {START}..{LIMIT-1} passed.")
    print(f"First-failure upper bound from the manuscript: {disk_cutoff():,} disks.")


if __name__ == "__main__":
    main()
