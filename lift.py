"""Exact arithmetic for Note V. Python 3.9+ standard library.

--tail N obtains the optimizing size in O(1) integer operations, then
evaluates just two ceilings at that size. --order m never constructs a
permutation longer than 183 letters. --check B is a separate finite test.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial, floor, lcm

import general
from verify import order

C = F(8 * 3**14, 77**2)
H = F(170, 77)*C


def action(m):
    """Invert the chronological permutation from Note IV."""
    pair = general.maps(3*m+2)[3]
    perm = pair(2*m*m+3*m-1, 2*m*(m+1)-2)
    inv = [0]*len(perm)
    for i, j in enumerate(perm):
        inv[j] = i
    return inv


def periods(m):
    p = action(m)
    out = []
    for i in range(1, 13):
        count, j = 1, p[i]
        while j != i:
            count += 1
            j = p[j]
        out.append(count)
    return out


@lru_cache(None)
def lines(a):
    """Infer the affine functions independently at quotient 0 and 1."""
    if not 5 <= a <= 32:
        raise ValueError("The base size must be between 5 and 32.")
    result = sorted({(b, y-b) for b, y in zip(periods(a), periods(a+28))})
    assert len(result) <= 4 and all(0 < b <= 3*a+2 and 0 <= r <= 84 for b, r in result)
    return tuple(result)


def peak_order(m):
    if m < 4:
        raise ValueError("Use m >= 4 for the peak branch.")
    if m == 4:
        return 20
    t, rem = divmod(m-5, 28)
    return lcm(*(b+r*t for b, r in lines(5+rem)))


def minimizer(start):
    if start < 15:
        raise ValueError("The tail theorem starts at N = 15.")
    return 65+36*max(0, (start-30)//36)


def tail(start):
    """Return p, exact difference and exact best coefficient for n >= start.

    The common integer part of the two transfer bounds cancels. Ceilings
    must be taken separately. The extremizing residue forces the full
    product of the two factors in the return, without a gcd correction.
    """
    p = minimizer(start)
    s, m = p-1, p//3
    assert m % 12 == 9
    r = (7*m+3)*(11*m+3)//36
    d = F(r-1)
    e = d-F(1, 2*m*m+4*m)
    f = factorial(s)

    def rounded(y, z):
        price = m*(2*m+1)+z/(2*y)
        slope = 2*(m*m+m-1)-1/y
        num = ((s-2)*slope-2)*f-2*(s-1)*slope-4*price
        den = (s*s-2*s-2)*slope-2*s
        assert den > 0
        return ceil(num/den)

    gap = rounded(e, 9)-rounded(d, 3)
    return p, gap, F(gap*s**14, f)


def bracket(p):
    """Enclose the normalized gain on the minimizing progression.

    The principal term has error at most 2*s**14/s! <= 1/s**2 by
    Lift.growth16. The two individually rounded fractions stay separate.
    """
    if p < 65 or p % 36 != 29:
        raise ValueError("Expected a member of 65, 101, 137, ...")
    m, s = p//3, p-1
    d = F((7*m+3)*(11*m+3), 36)-1
    q = 2*m*m+4*m
    e = d-F(1, q)
    v = 2*m*m+2*m-2

    def den(y):
        return (s*s-2*s-2)*(v-1/y)-2*s

    center = 4*s**14/(q*d*e*den(d)*den(e))
    return center-F(1, s*s), center+F(1, s*s)


def cutoffs():
    """For each target find the first N whose entire tail meets it."""
    target = 6314
    previous = None
    for p in range(65, 21558, 36):
        left, right = bracket(p)
        assert floor(left) == floor(right)
        while target <= left:
            assert previous is None or previous < target
            yield target, (15 if p == 65 else p-35), p
            target += 1
        previous = right
    assert target == floor(C)+1


def verify_crossings():
    """Independently check all 598 progression points using integer division.

    For y = X/Y, clear X in the transfer with slope v - 1/y and
    endpoint price b + z/(2*y). Update the factorial by 36 factors.
    """
    table = list(cutoffs())
    assert len(table) == 140 and table[-1] == (6453, 21522, 21557)
    f, index = 1, 0
    for p in range(65, 21558, 36):
        m, s = p//3, p-1
        for j in range(1 if p == 65 else s-35, s+1):
            f *= j
        d = general.efficient_return(m)-1
        b, v, q = m*(2*m+1), 2*(m*m+m-1), 2*m*m+4*m

        def result(x, y, z):
            t = v*x-y
            num = ((s-2)*t-2*x)*f - 2*(s-1)*t - 4*b*x - 2*z*y
            den = (s*s-2*s-2)*t-2*s*x
            assert den > 0
            return -((-num)//den)

        diff = result(q*d-1, q, 9)-result(d, 1, 3)
        lo, hi = bracket(p)
        scaled = diff*s**14
        assert lo.numerator*f <= scaled*lo.denominator
        assert scaled*hi.denominator <= hi.numerator*f
        while index < len(table) and table[index][0]*f <= scaled:
            assert table[index] == (6314+index, 15 if p == 65 else p-35, p)
            index += 1
    assert index == 140 and f == factorial(21556)


def check(bound):
    """Compare explicit permutations, uncompressed prices and all tail choices."""
    if bound < 101:
        raise ValueError("Use --check 101 or higher.")
    for m in range(4, bound+1):
        r = peak_order(m)
        assert r == order(action(m)) and r <= (3*m+2)**4, m
        if m % 56 == 3 and m >= 59:
            k = (m-59)//56
            assert r == (15+14*k)*(17+16*k)*(32+30*k)*(49+46*k)
    end = minimizer(bound)
    scores = {}
    for n in range(15, end+1):
        _, r, _, _, gap = general.evaluate(n)
        s = n-1
        value = scores[n] = F(gap*s**14, factorial(s))
        if n % 3 == 0:
            assert r == peak_order(n//3-1)
        if n == 65:
            assert 6314 < value < 6315
        else:
            assert value >= 6316
        if n >= 68:
            error = (value-C)*s*s+H*s
            assert error >= 290000
            if n % 36 == 29:
                assert error <= 500000 and value < C
        if n >= 65 and n % 36 == 29:
            assert tail(n) == (n, gap, value)
            lo, hi = bracket(n)
            assert lo <= value <= hi
    best = end
    for start in range(end, 14, -1):
        if start != best:
            assert scores[start] != scores[best]
        if scores[start] < scores[best]:
            best = start
        assert best == minimizer(start), (start, best)
    print(f"Verified exact orders against explicit permutations for 4 <= m <= {bound}.")
    print(f"Verified both rounded bounds for 15 <= n <= {end}.")
    print(f"Verified every suffix minimum in this interval, ending at {end}.")
    verify_crossings()
    print("Checked both integer ceilings at all 598 progression points through n = 21557.")
    print("Checked the rational enclosures for all 140 integer targets, 6314 through 6453.")
    print("All comparisons used exact integers or fractions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--order", type=int, metavar="M")
    group.add_argument("--tail", type=int, metavar="N")
    group.add_argument("--check", type=int, metavar="B")
    group.add_argument("--cutoffs", action="store_true")
    group.add_argument("--table", action="store_true")
    args = parser.parse_args()
    try:
        if args.order is not None:
            print(peak_order(args.order))
        elif args.tail is not None:
            n, gap, coefficient = tail(args.tail)
            print("Unique minimizing size", n)
            print("Best coefficient, approximate", format(float(coefficient), ".12f"))
            if n <= 1000:
                print("Integer gain at this size", gap)
                print("Exact coefficient", coefficient)
            else:
                print("Use lift.tail(N) for the exact integers and fraction.")
        elif args.cutoffs:
            print("coefficient,first_tail_start,first_minimizer")
            for row in cutoffs():
                print(*row, sep=",")
        elif args.check is not None:
            check(args.check)
        else:
            print("base,intercept,slope")
            for a in range(5, 33):
                for b, r in lines(a):
                    print(a, b, r, sep=",")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
