"""Exact six-factor negative parts and arithmetic witnesses for the reflected strip."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, isqrt, prod

from half_log_reflection import half_product


def subset_numerator(weights):
    """Return sum(weights) times the half-log score using all subsets."""
    total = sum(weights)
    return sum(
        (-1)**size * max(total - 2*sum(subset), 0)
        for size in range(len(weights) + 1)
        for subset in combinations(weights, size)
    )


def six_negative_numerator(weights):
    delta_twice = sum(weights) - 2*weights[-1]
    singletons = sum(max(delta_twice - 2*x, 0) for x in weights[:-1])
    return 2*max(max(delta_twice, 0) - singletons, 0)


def check_shapes():
    counts = Counter()
    for weights in combinations_with_replacement(range(1, 12), 6):
        score = subset_numerator(weights)
        negative = max(-score, 0)
        assert negative == six_negative_numerator(weights)
        assert 2*negative <= sum(weights)
        if negative:
            assert 2*weights[-1] < sum(weights) < 3*weights[-1]
        counts[(score > 0) - (score < 0)] += 1
    assert counts == {-1: 342, 0: 994, 1: 6672}
    assert subset_numerator((1, 1, 1, 1, 1, 3)) == -4
    assert subset_numerator((2, 6, 6, 6, 7, 20)) == -8
    assert subset_numerator((2, 2, 2, 10, 11, 20)) == 4
    for k in range(6, 17, 2):
        assert subset_numerator([1]*(k-1) + [k-2]) == -2
        assert subset_numerator([1]*(k-1) + [k-4]) == 2*(k-4)
        expected = (-1)**(k//2-1) * 2 * comb(k-2, k//2-1)
        assert subset_numerator([1]*k) == expected
    print("Six-factor shapes (negative, zero, positive):", *(counts[s] for s in (-1, 0, 1)))


def prime(p):
    return p == 2 or (p > 2 and p % 2 == 1
                      and all(p % d for d in range(3, isqrt(p) + 1, 2)))


def check_strip_witnesses():
    first = [11, 13, 17, 19, 23]
    mid = [9001, 9007, 9011, 9013, 9029]
    cases = [
        (first, 101, (89, 179, 7159), 1),
        (first, 65537, (401, 1087, 160159), -1),
        (mid, 81018013, (4404107, 56385271, 19396017731011), 1),
        (mid, 1458486054041, (46252307, 876305407, 2139274454103757), -1),
    ]
    for small, b, source, sign in cases:
        v = prod(small)
        reflected = small + [b]
        r, s, q = source
        assert all(prime(p) for p in [*reflected, *source])
        assert len(set(reflected)) == 6
        n, m = prod(reflected), prod(source)
        N = m+n
        assert N % 2 == 0 and N < 3*m < 2*N
        assert r < s < q and r**5 > N
        assert q**20 > m**9 and q*q < m and gcd(r*s, N) == 1
        exact = half_product(n, reflected)
        if small == mid:
            assert 11**9 < 4**9*small[0] and N < small[0]**9
            assert small[0]**5 <= N
        if sign > 0:
            assert b*small[-1]**2 < v < b*(small[0]*small[1])**2
            assert exact == Fraction(v, b*b)**4 and exact > 1
        else:
            assert b < v < b*small[0]**2
            assert exact == Fraction(b, v)**2 and exact < 1
        print(f"N={N}, m={m}, n={n}, n^T={exact}")


if __name__ == "__main__":
    check_shapes()
    check_strip_witnesses()
