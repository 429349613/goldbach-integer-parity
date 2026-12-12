"""Finite checks of the multiplier variance and the capped composite-companion weight."""
from fractions import Fraction
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt

import numpy as np

from reflected_divisor_block_check import distinct_factors, least_factors


def chebyshev_scaled(x, scale, degree):
    # scale**d * T_d(x/scale), evaluated over the integers.
    old, current = 1, x
    for _ in range(1, degree):
        old, current = current, 2*x*current-scale*scale*old
    return current


def calibrated_window(n, sieve, modulus):
    primes = [p for p in range(n//3+1, (2*n-1)//3+1) if sieve[p] == p]
    # A finite calibration of the proof uses this stated interval, not its asymptotic one.
    factors_by_prime = {p: set(distinct_factors(n-p, sieve)) for p in primes}
    miss = dict.fromkeys(primes, 1)
    denominator = 1
    for start, stop in ((7, 48), (49, 500)):
        markers = {s for s in range(start, stop+1) if sieve[s] == s and gcd(s, n*modulus) == 1}
        hits = {p: len(factors_by_prime[p] & markers) for p in primes}
        bound = max(2, max(hits.values()))
        degree = 3*(isqrt(bound)+1)
        den = chebyshev_scaled(bound+1, bound-1, degree)**2
        nums = [chebyshev_scaled(bound+1-2*z, bound-1, degree)**2 for z in range(bound+1)]
        assert nums[0] == den and all(0 <= x < den for x in nums[1:])
        denominator *= den
        for p in primes:
            miss[p] *= nums[hits[p]]
    scores = {p: denominator-miss[p] for p in primes}
    groups = {}
    for p in primes:
        groups.setdefault(p % modulus, []).append(p)
    weights = {}
    for members in groups.values():
        total = sum(scores[p] for p in members)
        assert total > 0
        for p in members:
            weights[p] = Fraction(len(members)*scores[p], total)
        assert sum(weights[p] for p in members) == len(members)
    assert all(not weights[p] or sieve[n-p] != n-p for p in primes)
    return primes, weights


def test(n, auxiliary_moduli, modulus):
    sieve = least_factors(max(auxiliary_moduli))
    primes, weights = calibrated_window(n, sieve, modulus)
    maximum = max(weights.values())
    n_pairs = sum(sieve[n-p] == n-p for p in primes)
    for q in auxiliary_moduli:
        assert n < q < 2*n and sieve[q] == q
        order = q-1
        factors = list(distinct_factors(order, sieve))
        generator = next(a for a in range(2, q) if all(
            pow(a, order//r, q) != 1 for r in factors))
        logs = {}
        x = 1
        for j in range(order):
            logs[x] = j
            x = x*generator % q
        slots = [logs[(p*pow(n-p, -1, q)) % q] for p in primes]
        for label, mass, expected in [
            ("prime", [1]*len(primes), n_pairs),
            ("weighted", [float(weights[p]) for p in primes], 0),
            ("residual", [float(1-weights[p]) for p in primes], n_pairs)
        ]:
            vector = np.zeros(order)
            vector[slots] = mass
            coeff = np.fft.fft(vector)/len(primes)
            # Ordered product counts on the multiplicative group, relative to the mean.
            relative = np.fft.ifft(coeff**2)*order
            assert abs(relative[0] - order*expected/len(primes)**2) < 1e-9
            baseline = 0 if label == "residual" else 1
            assert abs(coeff[0] - baseline) < 1e-10
            variance = np.mean(abs(relative-baseline)**2)
            fourth_sum = sum(abs(coeff[1:])**4)
            assert abs(variance-fourth_sum) < 1e-9
            assert abs(sum(coeff[1:]**2) - (order*expected/len(primes)**2-baseline)) < 1e-9
            if label == "residual":
                assert sum(abs(coeff)**2) <= order*(float(maximum)-1)/len(primes)+1e-9
            peak = max(abs(y) for y in mass)
            print(f"N={n} q={q} {label}: P={len(primes)} pairs={expected} "
                  f"variance={variance:.7f} max_weight={peak:.4f}")


def check_sign_law(n):
    sieve = least_factors(n)
    middle = [p for p in range(n//3+1, (2*n-1)//3+1) if sieve[p] == p]
    g = sum(sieve[n-p] == n-p for p in middle)
    fixed = int(n//2 in middle)
    observed = Counter()
    for signs in product((-1, 1), repeat=len(middle)):
        central = dict(zip(middle, signs))
        z = 0
        for p in middle:
            m, term = n-p, central[p]
            while m > 1:
                prime = sieve[m]
                # Fix one small-prime sign profile throughout the enumeration.
                term *= central.get(prime, 1 if prime % 4 == 1 else -1)
                m //= prime
            z += term
        observed[z] += 1
    pairs = (g-fixed)//2
    coefficients = [1] * (len(middle)-g) + [2] * pairs
    expected = Counter()
    for s in product((-1, 1), repeat=len(coefficients)):
        expected[fixed + sum(a*b for a,b in zip(coefficients, s))] += 2**(pairs+fixed)
    assert observed == expected
    assert sum(z*z*c for z,c in observed.items()) == (len(middle)+g-fixed)*2**len(middle)
    print(f"N={n}: exact real-sign law; P={len(middle)} g={g} midpoint={fixed}")


if __name__ == "__main__":
    # For per-bin Bonferroni caps, even cutoffs dominate the zero-hit indicator.
    for count in range(45):
        for cutoff in (2, 4, 8, 16):
            upper = sum((-1)**j * comb(count, j) for j in range(cutoff+1))
            assert upper == (1 if not count else comb(count-1, cutoff))
    test(60000, (65537, 65539), 13)
    for n in (58, 60, 72):
        check_sign_law(n)
