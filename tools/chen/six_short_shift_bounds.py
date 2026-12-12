"""Exact budgets for the signed six-power kernel, in units of 2*C2*x*I_w."""
from fractions import Fraction
from math import isqrt

from binary_shift_romanov_budget import local_constants
from signed_six_residue_budget import local, prime_factors, square_root_upper


def twin_constant_lower(prime_limit):
    sieve = bytearray([1]) * (prime_limit + 1)
    for p in range(2, isqrt(prime_limit) + 1):
        if sieve[p]:
            for multiple in range(p*p, prime_limit + 1, p):
                sieve[multiple] = 0
    product = Fraction(1)
    for p in range(3, prime_limit + 1, 2):
        if sieve[p]:
            product *= 1 - Fraction(1, (p-1)**2)
    # At omitted p, n=p-1 >= prime_limit. Taking every n only lowers the product.
    return product * Fraction(prime_limit - 1, prime_limit)


def signed_main_uniform():
    fourth_used = sixth_used = signed_sum = Fraction(0)
    for modulus in range(3, 512, 2):
        factors = prime_factors(modulus)
        if factors is None:
            continue
        fourth, sixth, smallest = local(modulus, factors, 1, 0)
        fourth_used += fourth
        sixth_used += sixth
        signed_sum += smallest
    fourth_tail = Fraction(555, 10000) - fourth_used
    sixth_tail = Fraction(136, 10000) - sixth_used
    assert min(fourth_tail, sixth_tail) >= 0
    a, b = Fraction(286, 1000), Fraction(39, 1000)
    tail = sixth_tail + a*square_root_upper(fourth_tail*sixth_tail) + b*fourth_tail
    return 1 - a - b + signed_sum - tail


def run():
    twin = twin_constant_lower(20000)
    assert twin > Fraction(66012, 100000)
    fourth = Fraction(105549, 100000) / twin  # Khalfalah--Pintz A(2) < .05549.
    assert fourth < Fraction(1599, 1000)
    fourth = Fraction(1599, 1000)
    _, main = local_constants(105)
    assert main[6] > Fraction(149898, 100000)
    mass = Fraction(99999, 100000)
    poly = Fraction(27121, 100000)
    negative = Fraction(325, 1000)
    signed = main[6] - negative * fourth
    # All constants below are upper bounds except for mass and signed.
    radius = Fraction(71635, 100000)
    log_two = Fraction(693148, 1000000)
    order_sum = Fraction(193656, 100000)
    ordinary = Fraction(33907, 10000)
    small_shift = Fraction(32561, 10000)
    ordinary_minor_cost = (ordinary / mass - 1) * order_sum + log_two / (4*twin*Fraction(1,8))
    costs = {
        "plain six, total shift <= N^(1/4)": (
            main[6] - radius**4 * ((ordinary / mass - 1) * order_sum + log_two / twin),
            Fraction(1, 1000),
        ),
        "signed six, total shift <= N^(1/8)": (
            signed - poly * radius**2 * ordinary_minor_cost, Fraction(2, 100)),
        "signed six, subpower shift, if difference constant is 3.2561": (
            signed - poly * ((small_shift / mass - 1) * fourth + Fraction(1, 20000)),
            Fraction(8, 10000),
        ),
    }
    for name, (residual, floor) in costs.items():
        assert residual > floor, (name, float(residual))
        print(f"{name}: normalized residual > {float(floor):.4f} (calculation {float(residual):.8f})")

    # Joint Ramanujan coefficients now use units of 2*x*I; q=1 contributes .675.
    uniform_main = signed_main_uniform()
    assert uniform_main > Fraction(66538, 100000)
    local_sieve = Fraction(330, 100)
    cost = poly*((local_sieve/mass - 1)*Fraction(10555, 10000) + Fraction(1, 40000))
    assert uniform_main - cost > Fraction(69, 10000)
    print(f"all residues, difference constant 3.30: main {float(uniform_main):.9f}, cost {float(cost):.9f}, certified margin > .0069")


if __name__ == "__main__":
    run()
