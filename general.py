"""Evaluate the three branches of Superviber.lower, n >= 15.

Only integer and rational arithmetic. The checks use inverse permutations
in chronological order, complementary to Lean's left-action convention.
This finite calculation is independent of the proof of the inequalities.
"""
import argparse
from fractions import Fraction as F
from math import factorial, lcm

import continued
from verify import check, mul, order, power, product, slot, transfer

if not __debug__:
    raise SystemExit("Assertions are part of this verification. Omit -O.")


def maps(s):
    g = (0, s, s-2, s-1, 2, 1, *range(3, s-2))
    h = (0, 1, s, *range(2, s))
    identity = tuple(range(s+1))
    assert sorted(g) == sorted(h) == list(identity)

    def pair(x, y):
        return product(power(g, x), h, power(g, y), h)

    return identity, g, h, pair


def efficient_return(m):
    r = m % 6
    if r in (0, 2):
        return 3*m+1
    if r == 1:
        return lcm((2*m+1)//3, (7*m+2)//3)
    if r == 3:
        return lcm((7*m+3)//6, (11*m+3)//6)
    if r == 4:
        return lcm((2*m+1)//3, (7*m+2)//6)
    return lcm((7*m+1)//6, (11*m+5)//6)


def peak(m):
    s = 3*m+2
    b, c = 2*m*m+3*m, 2*m*(m+1)-2
    identity, g, _, pair = maps(s)
    assert power(g, b+1) == identity
    a = pair(b-1, c)
    r = order(a)
    assert 1 <= r <= 2**(s+1) and power(a, r) == identity
    t = b+c-1
    old = transfer(s, b+F(3, 2), F(t))
    new = transfer(s, F(b+3), t-F(1 if m == 4 else 2, 2*r))
    assert (new-old)*r*s**8 >= 6*factorial(s)
    return old, new, r


def strip(m):
    s = 3*m+1
    identity, g, _, pair = maps(s)
    b, c = m*(2*m+1)-1, m-1
    e, a, z = pair(b, c), pair(b-1, c), pair(b, c-1)
    r = efficient_return(m)
    assert r >= 9 and power(e, r) == identity
    assert power(g, b+1) == identity
    near = power(e, r-2)
    # A E^(r-2) B E. The second slot is in the initial cell of the last E.
    assert mul(power(g, b-2), slot(s, 0, s-4)) == product(a, near, z, slot(s, 1, 0))
    u, v = b+1, 3*m
    assert power(mul(near, a), u) == identity
    assert power(mul(near, z), v) == identity
    d = F(r-1)
    w = d-1/F(u+v)
    old = transfer(s, b+1+3/(2*d), b+c-1/d)
    new = transfer(s, b+1+9/(2*w), b+c-1/w)
    if m >= 6:
        assert (new-old)*s**14 >= 240*factorial(s)
    return old, new, r


def sixteen():
    s = 15
    current, g, h, _ = maps(s)
    first = second = None
    index = 0
    for length in ([8, 9]*6+[8])*6+[8, 9, 8]:
        for j in range(length):
            if index == 0:
                first = mul(current, slot(s, 1, 1))
            if index == 677:
                second = mul(current, slot(s, 0, 0))
            current = mul(current, g)
            if j == length-1:
                current = mul(current, h)
            index += 1
    assert index == 685 and first is not None and first == second
    old = transfer(s, F(944, 89), F(1506, 89))
    new = transfer(s, F(809, 76), F(643, 38))
    assert (old, new) == (22318554324833, 22318554324981)
    return old, new, 7


def evaluate(n):
    if n < 15:
        raise ValueError("This comparison starts at n = 15.")
    s = n-1
    if n % 3 == 0:
        old, new, r = peak(n//3-1)
    elif n % 3 == 2:
        old, new, r = strip(n//3)
    elif n == 16:
        old, new, r = sixteen()
    else:
        _, r, _, _, _, old, new, _ = check(n//3)
        if n != 22:
            alpha = continued.period(s)-F(1, r-1)
            new = max(new, continued.rational_value(s, r, alpha))
    assert new > old and (new-old)*(2**n)*s**8 >= factorial(s)
    return n, r, old, new, new-old


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--n", type=int)
    mode.add_argument("--through", type=int, default=30)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args()
    start = args.n if args.n is not None else 15
    end = args.n if args.n is not None else args.through
    if start < 15 or end < start:
        parser.error("Use n >= 15.")
    if not args.quiet:
        print("n,return_parameter,formula_65,lower,gain")
    for size in range(start, end+1):
        row = evaluate(size)
        if not args.quiet:
            print(*row, sep=",")
    if args.quiet:
        print(f"Verified {end-start+1} sizes from {start} to {end}.")
