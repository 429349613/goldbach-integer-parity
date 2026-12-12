"""Replay the finite Euler-factor separation at modulus 30030.

All assertions use only integer arithmetic and rational bounds.  The analytic
micro-window identities and the comparison with the original operator are in
the accompanying note; this script does not approximate any L-function zero.
"""
from fractions import Fraction
from math import gcd, isqrt

from prime_multiplicity_orientation import prime_table


def prime_power_bases(n, primes):
    base = [0] * n
    for p in range(2, n):
        if primes[p]:
            value = p
            while value < n:
                base[value] = p
                value *= p
    return base


def verify():
    n = 30030
    primes = prime_table(n)
    base = prime_power_bases(n, primes)
    center = [r for r in range(1, n) if 3*n < 8*r < 5*n and gcd(r, n) == 1]
    pairs = [r for r in center if r < n-r and primes[r] and primes[n-r]]
    removed = {r if r % 3 == 2 else n-r for r in pairs}
    assert len(pairs) == len(removed) == 209
    assert all(p % 3 == 2 for p in removed)

    remaining = [(r, n-r) for r in center if r < n-r and base[r] and base[n-r]
                 and base[r] not in removed and base[n-r] not in removed]
    assert remaining == [(11881, 18149), (12167, 17863), (13901, 16129)]
    additional = set()
    for left, right in remaining:
        assert bool(primes[left]) != bool(primes[right])
        additional.add(left if primes[left] else right)
    removed.update(additional)
    assert len(removed) == 212 and gcd(n, 3) == 3
    assert all(primes[p] and gcd(p, n) == 1 and p*p > n for p in removed)
    assert all(not (base[r] and base[n-r]) or
               base[r] in removed or base[n-r] in removed for r in center)

    # On the inner half-window F_0 >= 2 exp(-1/3) > 1.  All central
    # primes satisfy 9 < log(p) < 11, using 5/2 < e < 11/4.
    assert Fraction(11, 4)**9 < Fraction(3*n, 8)
    assert Fraction(5, 2)**11 > Fraction(5*n, 8)
    inside = sum(7*n <= 16*r <= 9*n for r in center if primes[r] and primes[n-r])
    assert inside == 202
    parseval_lower = Fraction(inside * 9**2, n)
    assert parseval_lower > Fraction(54, 100)

    # At z = 1/2 + 1/log N, p^z <= e sqrt(N) and p^z >= sqrt(p).
    # Only removed primes with chi_{-3}(p)=+1 contribute negatively.
    positive = sum(p % 3 == 2 for p in removed)
    negative = len(removed) - positive
    assert (positive, negative) == (211, 1)
    outer_lower = (Fraction(positive * 9, 3*(isqrt(n)+1)+1)
                   - Fraction(negative * 11, isqrt(3*n//8)-1))
    assert outer_lower > Fraction(7, 2)
    print(f"N={n}; unordered prime pairs={len(pairs)}; removed primes={len(removed)}")
    print(f"Additional primes={sorted(additional)}; remaining Mangoldt pairs=0")
    print(f"Inner coefficient separation squared > {parseval_lower} > 0.54")
    print(f"Outer log-derivative separation > {outer_lower} > 3.5")
    print("All changed Euler primes exceed sqrt(N); short Euler polynomials agree.")


if __name__ == "__main__":
    verify()
