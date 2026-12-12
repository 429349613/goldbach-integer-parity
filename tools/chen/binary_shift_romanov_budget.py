"""Finite local-factor bounds for two primes and sparse, positive binary shifts."""

from fractions import Fraction
from math import prod


def odd_squarefree_weight(modulus):
    """Coefficient in the odd singular multiplier, or zero at a square factor."""
    n = modulus
    factors = []
    for prime in range(3, modulus + 1, 2):
        if n % prime:
            continue
        n //= prime
        if n % prime == 0:
            return Fraction(0)
        factors.append(prime - 2)
    return Fraction(1, prod(factors))


def power_residues(modulus):
    residue = 1 % modulus
    values = [residue]
    residue = 2 * residue % modulus
    while residue != values[0]:
        values.append(residue)
        residue = 2 * residue % modulus
    return values


def convolve_step(counts, steps):
    result = [0] * len(counts)
    for index, count in enumerate(counts):
        if count:
            for step in steps:
                result[(index + step) % len(counts)] += count
    return result


def local_constants(cutoff=105):
    # Pintz--Ruzsa, equation (8.14): sum_d k(d)/ord_d(2) < 1.94.
    fourth_upper = Fraction(194, 100)
    main_lower = {k: Fraction(0) for k in (6, 7, 8)}
    for modulus in range(1, cutoff + 1, 2):
        weight = odd_squarefree_weight(modulus)
        if not weight:
            continue
        steps = power_residues(modulus)
        period = len(steps)
        counts = [1] + [0] * (modulus - 1)
        for k in range(1, 9):
            counts = convolve_step(counts, steps)
            assert sum(counts) == period**k
            if k == 2:
                collision = Fraction(sum(c*c for c in counts), period**4)
                assert collision <= Fraction(1, period)
                fourth_upper -= weight * (Fraction(1, period) - collision)
            if k in main_lower:
                main_lower[k] += weight * Fraction(min(counts), period**k)
    return fourth_upper, main_lower


if __name__ == "__main__":
    fourth_upper, main_lower = local_constants()
    cutoff = Fraction(717, 1000)
    # The zero-difference probability is at most 2/J^2, with J >= 20 sqrt(log N).
    diagonal = Fraction(1, 200)
    assert fourth_upper < Fraction(16478, 10000)
    for k, twin, weight_mass, margin in (
        (7, Fraction(33907, 10000), Fraction(996, 1000), Fraction(37, 1000)),
        (7, Fraction(100, 29), Fraction(1), Fraction(10, 1000)),
        (8, Fraction(4), Fraction(1), Fraction(197, 1000)),
    ):
        # twin/weight_mass is the constant measured relative to integral w^2.
        cost = cutoff**(k-4) * ((twin/weight_mass - 1)*fourth_upper + diagonal)
        residual = main_lower[k] - cost
        assert residual > margin
        print(f"k={k}: main >= {float(main_lower[k]):.8f}, upper cost <= {float(cost):.8f}, margin > {float(margin):.3f}")
    print(f"R4 <= {float(fourth_upper):.8f}")
