"""Integer checks for the common-cut note. These do not certify any path."""
from pathlib import Path
from runpy import run_path
from math import comb, isqrt

base = run_path(str(Path(__file__).with_name("verify-grosu-cut.py")))
tet, tri, f4, f5, g4, g5, allowed = (base[name] for name in
    ("tet", "tri", "f4", "f5", "g4", "g5", "allowed"))


def level_checks(l):
    w, prev = tri(l), tri(l - 1)
    scale = 1 << (l - 2)

    def a(r):
        return f5(tet(l - 2)) + scale * (r - tet(l - 2))

    def p(u):
        return 2 + scale * (u - w + l - 1)

    def q(v):
        return 1 + scale * (v - prev + l - 2)

    def line(v):
        return g5(tet(l - 1)) + (scale // 2) * (v - tet(l - 1))

    assert a(tet(l - 2)) == f5(tet(l - 2))
    assert p(w) == g4(w)
    assert q(prev) == (f4(prev) + 1) // 2
    for count in (1, 2, 3, w-1, w, w+1, prev-1, prev, prev+1, 2*w):
        assert p(count) <= g4(count)
        assert q(count) <= (f4(count)+1)//2
        assert p(count+1) + q(count-1) == p(count) + q(count)
        assert p(count+l-1) == q(count)+1
    for n in (tet(l)+1, tet(l)+w//2, tet(l+1)):
        assert a(n-w-prev) + p(w) + q(prev) == g5(n)
        for k in (w+1, 2*prev+2, 2*prev+3):
            left, right = n-k//2, n-(k+1)//2
            assert line(left)+line(right) == g5(n)+2+(scale//2)*(2*prev+2-k)
            assert line(left) <= g5(left) and line(right) <= g5(right)
            if k <= 2*prev+2:
                assert g5(left)+g5(right) >= g5(n)+2
    assert w+1 < 2*prev+3
    assert (1 << (l-2))-1-(l-2) < scale
    assert (f4(prev-2)+1)//2 == q(prev-2)+scale
    assert (f4(prev-1)+1)//2 == q(prev-1)+scale//2
    assert (f4(w+1)+1)//2 == q(w+1)+scale
    a = l - (l-1).bit_length() - 5
    if a >= 1:
        assert 3*f4(tri(a)) < scale
    # Worst possible h and w of section 7. The difference is increasing
    # in v on this level in the linear lower estimate used there.
    for z in range(2, l-2):
        if 2*(tri(z+2)+z+1) > l-2:
            break
        assert g4(tri(z+2)) > 1 << z
        # h=z+2 would already require too many runs.
        min_runs = 1 + (1 << ((z+2) - 2))
        max_shared_moves = (1 << z) - 2
        assert min_runs > max_shared_moves+2
        loss = tri(z+2)-1+z
        assert f4(prev)-loss*(scale*2) > (f4(prev)+1)//2 + (1 << z)
        assert f4(prev-loss) >= f4(prev)-loss*(scale*2)
    if l >= 28:
        assert 2*(tri(4)+3) <= l-2
        # A temporary visit requires at least three shared moves at z=2.
        assert (1 << 2) - 2 < 3



def sampled_counts(n):
    # For a given k, the common prefix implies a+b >= 2*n-k.
    # The minimum at fixed sum is the balanced split.
    old = list(allowed(n, strong=True))
    new = [k for k in old if g5(n-k//2)+g5(n-(k+1)//2) < g5(n)]
    assert new and new == list(range(min(new), max(new)+1))
    print(f"n={n:7}  previous k={min(old)}..{max(old)}  common cut k={min(new)}..{max(new)}")




def weights(d, n):
    """Sum of capped weights on [n], independently of the supporting lines."""
    if n < tri(d):
        return f4(n)
    return f4(tri(d)) + (n-tri(d)) * (1 << d)


def weighted_checks(d):
    lam = 1 << d
    # The complete arithmetic comparison used at the largest member of A.
    for k in range(tri(d+2)+3):
        a = min(d, (isqrt(8*(k+1)+1)-1)//2-1)
        c = 1 << a
        price = (1-a)*c-1+weights(a, k)
        assert 2*price+1 >= weights(d, k+1)
        for t in range(3):
            assert weights(a, k+t) == weights(a, k)+t*c
            gap = weights(d,k+t+1)-weights(d,k+1)
            assert gap <= t*(c+lam//2)
            assert 2*price+1+t*c+t*(lam//2) >= weights(d,k+t+1)
    for h in range(1,d+6):
        for s in (1, tri(d)-1, tri(d), tri(d+1), tri(d+2)):
            v = h+s-1
            target = 2+lam*(v-tri(d)-1)
            for q in (1,2):
                if h == 1:
                    charged = weights(d,s-1+q)+(1-d)*lam-1+2
                else:
                    runs = 1 << (h-2)
                    cm = min(runs*((1<<j)-1)-j*lam for j in range(d+2))
                    charged = weights(d,s+q)+cm+runs+1
                assert charged-q*(lam//2) >= target+q*(lam//2)
    assert (1 << (d-1))-1+1 == lam//2


def gathering_checks():
    """Exact distance-to-tower recursion, with disk zero the smallest."""
    from itertools import product

    def gather(board, target):
        if not board:
            return 0
        largest = board[-1]
        if largest == target:
            return gather(board[:-1], target)
        return (1 << (len(board)-1)) + gather(board[:-1], 3-largest-target)

    for n in range(1, 10):
        for board in product(range(3), repeat=n):
            h = gather(board, 0)
            other = gather(board[1:], 0)
            assert h <= 2*other+1 <= other+(1 << (n-1))


def cutoff_checks():
    """Use rational bounds. No number with 2**1024 binary digits is built."""
    from fractions import Fraction as F
    start = 1 << 14
    assert F(768*start, 1 << (isqrt(start)//4)) < F(1, 256)
    assert 4*(1 << 17)*(1 << 512) >= f4(1 << 17)
    assert (1 << 17)*(1+f4(1 << 17)) < 1 << 600
    c, big_k = 1 << 24, 1 << 768
    for bit in (1024, 1025, 2048, 4096):
        l = 1 << bit
        for size, ell in ((l,bit), (l+1,bit+1)):
            l2 = size**2
            assert ell**4 <= size
            assert tri(size+2*ell) < tri(size)+3*size*ell
            assert tri(size)-5*size*ell + l2//32 > tri(size+2*ell)
            assert tet(size-2)-10*size*ell > tet(size-3)+2*big_k+2
            assert 4*(1+comb(size-2,2)-10*size*ell-1) >= l2
            assert 1+comb(size-6*ell-1,2) >= l2//4
            assert tri(size-8*ell)*4 >= tri(size)
            assert tri(size)-tri(size-8*ell) <= 10*size*ell
            assert 10*ell+10 < size//3
            # Replace 1/lambda by 1/L^20 in the two explicit error terms.
            placement = (1 << 600)*(F(size**10+20,size**20) +
                F(64, 1 << isqrt(2*(2*c-2))) + F(2*c,big_k))
            gather = F(1,size**20) + F(16*c*big_k,l2) + F(1,size**3) + \
                32*ell*(F(320*c*ell,size) + F(1,size**5))
            assert placement < F(1,32)
            assert gather < F(1,128)
            assert 2*c+1 < l2//8-big_k


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    for d in range(3,81):
        weighted_checks(d)
    gathering_checks()
    cutoff_checks()
    print("Weighted inequalities, three-peg lift and cutoff constants checked.")
    for l in range(5, 4097):
        level_checks(l)
    print("Common cut, supporting lines, rank and temporary visit bounds checked at levels 5..4096.")
    for n in (36, 39, 42, 56, 100, 1000, 23652, tet(100)+1):
        sampled_counts(n)
