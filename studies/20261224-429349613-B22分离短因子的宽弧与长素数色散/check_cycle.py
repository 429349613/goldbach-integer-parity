"""Exact checks for the four-edge B22 example and the small-sample cutoffs."""

from fractions import Fraction
from math import factorial, isqrt


def is_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def run():
    n = 21565644100
    p = (48663691, 45537607)
    q = (1343941, 960251)
    a = ((389, 409), (399, 422))
    b = ((1961, 1731), (2527, 2446))
    delta = ((1, -1), (-1, 1))
    indices = range(2)
    edges = tuple((i, j) for i in indices for j in indices)

    # e is bounded by six series terms and a geometric bound on the tail.
    lo, hi = Fraction(27, 10), Fraction(28, 10)
    partial = sum(Fraction(1, factorial(j)) for j in range(6))
    assert lo < partial < partial + Fraction(7, 6 * factorial(6)) < hi
    # exp((1 + log n)^(3/50)) < exp(4/3) < 4.
    assert n < lo**32 and 33**3 < Fraction(4, 3)**50 and hi**4 < 4**3
    assert n % 2 == 0 and 4**16 <= n < 5**16
    assert len(set(p + q)) == 4
    assert all(x * x > n and is_prime(x) for x in p + q)
    for i, j in edges:
        x, y = a[i][j], b[i][j]
        assert x * p[i] + y * q[j] == n
        assert y**3 <= n < x**4 and y > 4 * x
        assert abs(p[i] - q[j])**5 > n**2
    det = (a[0][0] * b[0][1] * a[1][1] * b[1][0]
           - a[0][1] * b[0][0] * a[1][0] * b[1][1])
    assert det == -64696932300 == -3 * n

    mu = (0, 1, -1, -1, 0)
    divisors = range(1, 5)

    def c(x):
        return -sum(mu[d] for d in divisors if x % d == 0)

    def changes(f):
        rows = tuple(sum(delta[i][j] * f(a[i][j]) for j in indices) for i in indices)
        cols = tuple(sum(delta[i][j] * f(b[i][j]) for i in indices) for j in indices)
        return rows, cols

    for i, j in edges:
        assert (c(a[i][j]), c(b[i][j])) == (i - 1, j - 1)
    zero = ((0, 0), (0, 0))
    assert changes(lambda x: 1) == changes(c) == zero
    assert sum(delta[i][j] * c(a[i][j]) * c(b[i][j]) for i, j in edges) == 1
    by_divisor = {d: changes(lambda x: x % d == 0) for d in divisors}
    assert by_divisor == {1: zero, 2: ((0, 1), (0, 1)),
                          3: ((0, -1), (0, -1)), 4: zero}
    assert [d for d in divisors if is_prime(d) and n % d] == [3]

    # Wide arcs already cover [0,1] on this finite target.
    upper = 2783
    assert upper**3 <= n < (upper + 1)**3
    h = 256 * upper * ((n + 2).bit_length() - 1)**2
    assert h * upper >= n

    # The original sample range was b > a, with a sixth-root cutoff.
    assert hi**11 < 200002 and Fraction(23, 20)**50 < 12**3
    assert lo**23 > Fraction(25, 8)**20
    for m, amin, bmax, z in ((200002, 22, 58, 7), (500002, 27, 79, 8),
                             (1000002, 32, 100, 10)):
        assert m >= 200002 and (amin - 1)**4 <= m < amin**4
        assert bmax**3 <= m < (bmax + 1)**3
        assert z**6 <= m < (z + 1)**6
        assert 8 * bmax <= 25 * amin < 32 * amin
    print("B22: four prime edges, score change 1, detected by d=2,3; three cutoff checks passed")


if __name__ == "__main__":
    run()
