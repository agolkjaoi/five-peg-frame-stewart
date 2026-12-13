"""Arithmetic for the two-part lower bound in HanoiGrosuCut.lean.

These are necessary numerical conditions, not a search of legal paths.
Run under Python 3 without -O. No external packages are required.
"""
from math import comb, isqrt


def tet(i):
    return comb(i + 2, 3)


def tri(i):
    return comb(i + 1, 2)


def level5(n):
    """T_l < n <= T_(l+1). Left-hand increment at n."""
    assert n >= 1
    lo, hi = 0, 1
    while tet(hi) < n:
        lo, hi = hi, 2 * hi
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if tet(mid) < n:
            lo = mid
        else:
            hi = mid
    return lo


def f5(n):
    if not n:
        return 0
    l = level5(n)
    return ((n - tet(l) + 1 + comb(l, 2)) << l) - 1


def f4(n):
    if not n:
        return 0
    l = (isqrt(8 * (n - 1) + 1) - 1) // 2
    return 1 + ((n - tri(l) + l - 1) << l)


def g5(n):
    return n if n <= 3 else (f5(n) + 9) // 4


def g4(n):
    return n if n <= 2 else (f4(n) + 7) // 4


def critical(n, k):
    """Smallest possible RHS of (1) by convexity, ignoring path shape."""
    u = (k - 1) // 2
    return 2 * g5(n - k) + 1 + g4(u) + g4(k - 1 - u)


def keep(j):
    if j <= 2:
        return j
    return 1 + 6 * 5 ** (j - 3)


def small_price(n, k):
    # Only one side is guaranteed to have ceil(k/2) different large disks.
    r = n - k
    m = (k + 1) // 2
    price = g5(r)
    ceiling = g5(n)
    for j in range(1, m + 1):
        c = keep(j)
        if c >= ceiling:
            break
        price = max(price, g5(r + j) - c)
    return price + g5(r + 1) - 1


def strengthened(n, k):
    assert 3 <= k <= n
    return critical(n, k) - 2 * g5(n - k) + small_price(n, k)


def allowed(n, strong=False):
    for k in range(1, n + 1):
        cost = critical(n, k)
        if cost < g5(n) and (not strong or strengthened(n, k) < g5(n)):
            yield k
        # The four-peg term is nondecreasing.
        if cost - 2 * g5(n - k) >= g5(n):
            break


def surviving_family(l):
    """A numerical obstruction for every l >= 5 at n=T_l+1, k=U_l+1."""
    n, k = tet(l) + 1, tri(l) + 1
    scale = 1 << (l - 2)
    assert 2 * g5(n - k) + g4(k - 1) == g5(n) + 4 - scale
    assert critical(n, k) <= 2 * g5(n - k) + 1 + g4(k - 1) < g5(n)
    if l >= 64:
        assert strengthened(n, k) < g5(n)
        b = (l - 1) // 5
        s = l + l.bit_length() + 1
        assert g4(tri(s)) > g5(tet(l + 1))
        assert 2 * tri(s) < tet(l) - tet(l - 3)
        assert 4 * b <= tri(l - 1) + 2
        assert keep(2 * b) <= 1 << (l - 6)
        assert keep(l - 1) >= (l - 1) * scale
        assert tri(3 * l // 4) >= (tri(l) + 1) // 2
        assert 1 + 2 * g4(tri(3 * l // 4)) < scale
        assert 2 * g5(n - k) + (l - 2) * scale + 1 + 2 * g4(tri(3 * l // 4)) < g5(n) - 1
        assert g5(n) - 2 * g5(n - k) == l * scale - 2
        r = tet(l - 3)
        assert g5(r + 2 * b) - keep(2 * b) + g5(r + 1) - 1 >= (f5(r + b) + 1) // 2


def visitor_bounds(l):
    """Check the stronger all-level estimate on the least-used peg."""
    b = max(1, (l - 1) // 5)
    assert 4 * b <= tri(l - 1) + 2
    if l >= 11:
        s = (5 * l) // 4
        d = tet(l) - tet(l - 4)
        assert 2 * tri(s) <= d
        assert 2 * g4(d // 2) > g5(tet(l + 1))
        if l >= 12:
            assert 2 * g4(tri(s)) > g5(tet(l + 1))
        assert keep(2 * b) <= 1 << (l - 6)
        r = tet(l - 4)
        assert g5(r + 1) - g5(r) == 1 << (l - 6)
        assert g5(r + 2 * b) - keep(2 * b) + g5(r + 1) - 1 >= (f5(r + b) + 1) // 2
    assert 5 * (b + 1) >= l


def time_bounds(l):
    """Sample all window sizes without constructing an exponential path."""
    assert l >= 2048
    lam = 1 << (l - 2)
    b = (l - 1).bit_length()
    m = l + 2 * b + 1
    cap = 2 * (1 + 32 * b) * m
    budget = g5(tet(l + 1))
    assert 1 + (1 << (m - 1)) > budget
    assert cap + 1 <= tri(l)
    assert (l << b) * lam * 2 >= budget
    # Compare the full widths of the dyadic windows with G5(T_(l-1)).
    for i in range(b):
        a = (l << i) * lam
        width = a // 32
        assert 16 * width <= a // 2
        assert width < g5(tet(l - 1))
    assert l * lam < g5(tet(l - 1))
    return cap


def check():
    if not __debug__:
        raise RuntimeError("assertions are required")
    for n in range(1, 320):
        assert f4(n) == min(2 * f4(n - k) + (1 << k) - 1 for k in range(1, n + 1))
        assert f5(n) == min(2 * f5(n - k) + f4(k) for k in range(1, n + 1))
        assert g4(n) - g4(n - 1) <= g4(n + 1) - g4(n)
        if n >= 11:
            assert 3 * f5(n) <= 4 * f5(n - 1)
        if n >= 36:
            assert g5(n) - g5(n - 1) == 1 << (level5(n) - 2)
        assert critical(n, n) == min(1 + g4(u) + g4(n - 1 - u) for u in range(n))
    for l, gap in enumerate((11, 115, 931, 5251, 26883, 135427), start=5):
        assert min(critical(n, n) - g5(n) for n in range(tet(l) + 1, tet(l + 1) + 1)) == gap
    for n in (36, 39, 40, 42, 56, 100, 1000, 23652, tet(100) + 1):
        ks = list(allowed(n))
        assert ks and ks == list(range(min(ks), max(ks) + 1))
        l = level5(n)
        assert min(ks) >= tri(l - 1) + 2
        ks = list(allowed(n, strong=True))
        assert ks and ks == list(range(min(ks), max(ks) + 1))
        for k in ks:
            r = n - k
            assert small_price(n, k) >= (f5(r + 1) + 1) // 2
        print(f"n={n:6d}  G5={g5(n)}  k={min(ks)}..{max(ks)}  "
              f"r={n - max(ks)}..{n - min(ks)}")
    for l in range(5, 4097):
        visitor_bounds(l)
        if l <= 192 or l in (512, 1024, 2048, 4096):
            surviving_family(l)
        if l >= 32:
            assert g4(l * l + 1) > g5(tet(l + 1))
        if l >= 2048:
            time_bounds(l)
    print("Visitor bounds checked at levels 5..4096.")
    print("Obstruction sampled through level 4096. Window constants checked at 2048..4096.")
    print("All tests passed. Surviving numbers do not certify the existence of a path.")


if __name__ == "__main__":
    check()
