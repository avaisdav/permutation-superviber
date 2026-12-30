"""Note VI. Exact comparisons and slot certificates for ordinary superpermutations."""
import argparse
from fractions import Fraction as F
from math import factorial

from general import efficient_return, evaluate, maps
from verify import mul, power, product, slot, transfer


def improved(m):
    """Check the two collisions without expanding N, then compute the new price."""
    if m < 5:
        raise ValueError("The cross-block calculation needs m >= 5.")
    s = 3*m + 1
    b, c = m*(2*m+1)-1, m-1
    ident, g, _, pair = maps(s)
    e, a, z = pair(b, c), pair(b-1, c), pair(b, c-1)
    r = efficient_return(m)
    assert r >= 9 and power(e, r) == ident
    near = power(e, r-2)
    k = (m-1)//2
    x = k-1
    y = x + m*(m + m%2)
    row, other, j, other_j = 3*k+3, 3*k+1, 0, 2
    if m%2:
        x, y, row, other, j, other_j = y, x, other, row, other_j, j
    assert 0 <= x < b-1 and 0 <= y < b-1
    left = mul(power(g, x), slot(s, row, j))
    right = product(power(mul(a, near), m), power(g, y), slot(s, other, other_j))
    assert left == right
    assert 0 <= 2*m-2 < b
    left = mul(power(g, 2*m-2), slot(s, 3*m-5, 0))
    right = product(power(mul(z, near), 3), z, slot(s, 1, 0))
    assert left == right
    d = r-1-F(1, m+6)
    return transfer(s, b+1+9/(2*d), b+c-1/d)


def compare(n):
    _, _, old, prior, _ = evaluate(n)
    best = max(prior, improved(n//3)) if n%3 == 2 else prior
    ratio = F((best-old)*(n-1)**13, factorial(n-1))
    if n == 29:
        assert 3004 < ratio < 3005
    else:
        assert ratio >= 3005
    return old, prior, best, ratio


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=29)
    parser.add_argument("--check", type=int, metavar="N", help="check sizes 15 through N")
    opt = parser.parse_args()
    if opt.check is None:
        baseline, prev, value, coefficient = compare(opt.n)
        print(f"n={opt.n}  B65={baseline}  IV={prev}  VI={value}")
        print(f"VI-IV={value-prev}  VI-B65={value-baseline}  coefficient={coefficient}")
    else:
        if opt.check < 15:
            parser.error("N must be at least 15")
        least, n = min((compare(n)[3], n) for n in range(15, opt.check+1))
        print(f"Checked 15 through {opt.check}. Minimum at n={n}, coefficient={least}")
