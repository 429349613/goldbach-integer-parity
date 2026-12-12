"""Check the reciprocity expansion on the unchanged finite calibration."""
from fractions import Fraction
from math import floor

import numpy as np

from reflected_divisor_block_check import distinct_factors, least_factors
from reflected_phase_variance_check import calibrated_window


def check(n, q):
    sieve = least_factors(q)
    assert n < q < 2 * n and sieve[q] == q
    primes, weights = calibrated_window(n, sieve, 13)
    h = q - 1
    factors = list(distinct_factors(h, sieve))
    generator = next(g for g in range(2, q) if all(pow(g, h // s, q) != 1 for s in factors))
    logs = np.zeros(q, dtype=np.int64)
    x = 1
    for k in range(h):
        logs[x] = k
        x = x * generator % q
    assert x == 1
    slots = np.array([logs[p * pow(n - p, -1, q) % q] for p in primes])
    exact_residual = [1 - weights[p] for p in primes]
    residual = np.array([float(d) for d in exact_residual])
    # Enclose the genuine rational residual, preserving the definition of each mode.
    scale = 10**6
    rounded = np.array([floor(scale * d) for d in exact_residual], dtype=np.int64)
    assert max(abs(int(v)) for v in rounded) * len(primes) < 2**63
    real_vectors = (rounded, rounded * (1 - 2 * (slots % 2)))
    real_totals = [0, 0]
    prime_array = np.array(primes)
    bins = np.zeros(h)
    pair_count = 0
    for i, p in enumerate(primes):
        # Generate the row of the Legendre table exactly, including its zero.
        roots = np.arange(1, (p + 1) // 2, dtype=np.int64)
        symbol = np.full(p, -1, dtype=np.int8)
        symbol[roots * roots % p] = 1
        symbol[0] = 0
        row = symbol[n % p] * symbol[prime_array % p]
        for j, vector in enumerate(real_vectors):
            real_totals[j] += int(vector[i]) * int(row @ vector)
        indices = (slots[i] + slots) % h
        on_target = prime_array + p == n
        assert np.array_equal(indices == 0, on_target)
        assert np.all(row[on_target] == int(p != n - p))
        if on_target.any():
            assert weights[p] == weights[n-p] == 0
            pair_count += 1
        np.add.at(bins, indices, residual[i] * residual * row)
    mid = int(n // 2 in weights)
    P = len(primes)
    modes = np.fft.fft(bins) / P**2
    expected = h * (pair_count-mid) / P**2
    error = 2 * max(map(abs, exact_residual)) / scale + Fraction(1, scale**2)
    real_centers = [Fraction(total, (scale * P)**2) for total in real_totals]
    if n == 65536:
        for center, (low, high) in zip(real_centers, ((530, 560), (-160, -145))):
            assert Fraction(low, 10**6) < center-error <= center+error < Fraction(high, 10**6)
    ordinary = np.zeros(h)
    ordinary[slots] = residual
    ordinary_modes = np.fft.fft(ordinary) / P
    assert abs(modes.sum() - expected) < 1e-9
    assert abs((ordinary_modes**2).sum() - modes.sum() - h * mid / P**2) < 1e-9
    assert modes.real.min() < 0 < modes.real.max()
    print(f"N={n} q={q} P={P} ordered_pairs={pair_count} midpoint={mid} "
          f"min_real={modes.real.min():.9f} max_real={modes.real.max():.9f} "
          f"sum_real={modes.sum().real:.9f}")


if __name__ == "__main__":
    check(60000, 65537)  # Exact same example, parameters and weights as in the phase check.
    check(60022, 65537)  # 60022 = 2 * 30011, to exercise the midpoint correction.
    check(65536, 65537)  # Dyadic sign test for the principal and quadratic character.
