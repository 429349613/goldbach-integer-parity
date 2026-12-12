"""Exact arithmetic for a signed degree-six short binary shift."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import gcd, isqrt, prod

from binary_shift_romanov_budget import convolve_step, power_residues


def prime_factors(q):
    original = q
    factors = []
    for p in range(3, isqrt(original) + 1, 2):
        if q % p:
            continue
        q //= p
        if q % p == 0:
            return None
        factors.append(p)
    if q > 1:
        factors.append(q)
    return factors


def local(q, factors, modulus, residue):
    """Gauss-period moments and the additive coefficients for one modulus."""
    divisors = [(1, 1)]
    for p in factors:
        divisors = [(d, -sign) for d, sign in divisors] + [
            (p*d, sign) for d, sign in divisors
        ]
    steps = power_residues(q)
    t = len(steps)
    phi_sq = prod(p - 1 for p in factors)**2
    counts = [1] + [0]*(q-1)
    moments = []
    signed_terms = [0]*q
    common = gcd(q, modulus)
    allowed = range(residue % common, q, common)
    for k in range(1, 7):
        counts = convolve_step(counts, steps)
        if k < 2:
            continue
        numerator = 0
        for d, sign in divisors:
            if k < 4:
                bins = [sum(counts[r::d]) for r in range(d)]
                value = sum(v*v for v in bins)
                numerator += d*sign*value
            else:
                bins = [sum(counts[r::d]) for r in range(d)]
                coefficient = {4: -39*t*t, 5: -286*t, 6: 1000}[k]
                for r in allowed:
                    signed_terms[r] += coefficient*d*sign*bins[r % d]
        if k < 4:
            assert numerator >= 0
            moments.append(F(numerator, phi_sq*t**(2*k)))
    minimum = min(signed_terms[r] for r in allowed)
    return moments + [F(minimum, 1000*phi_sq*t**6)]


def square_root_upper(v, denominator=10**10):
    integer = v.numerator*denominator**2 // v.denominator
    return F(isqrt(integer) + 1, denominator)


def verify(cutoff, modulus, residue):
    a, b = F(286, 1000), F(39, 1000)
    sums = [F(0) for _ in range(3)]
    for q in range(3, cutoff + 1, 2):
        factors = prime_factors(q)
        if factors is None:
            continue
        sums = [x+y for x, y in zip(sums, local(q, factors, modulus, residue))]
    a22, a33, signed_terms = sums
    e4, e6 = F(555, 10000)-a22, F(136, 10000)-a33
    assert e4 >= 0 and e6 >= 0
    signed_major = 1-a-b+signed_terms
    tail = e6 + a*square_root_upper(e4*e6) + b*e4
    # Normalize all terms by 2*x*I.  J = ceil(200*sqrt(log x)).
    support_mass = F(99999, 100000)
    twin = F(33907, 10000)/support_mass
    # The 'mod3' profile at 4096 states gives |Q| <= 0.270060688349.
    minor = F(270061, 10**6)*((twin-1)*(1+F(555,10000)) + F(1,200**2))
    gap = signed_major-tail-minor
    for name, value in zip(
        ("A22 part", "A33 part", "signed major", "tail", "minor", "net"),
        (a22, a33, signed_major, tail, minor, gap),
    ):
        floor = value*10**10 // 1
        print(f"{name}: [{floor}/10^10, {floor+1}/10^10]")
    print("modulus:", modulus, "residue:", residue % modulus)
    assert gap > 0
    return gap


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=511)
    parser.add_argument("--modulus", type=int, default=3)
    parser.add_argument("--residue", type=int, default=0)
    args = parser.parse_args()
    verify(args.cutoff, args.modulus, args.residue)
