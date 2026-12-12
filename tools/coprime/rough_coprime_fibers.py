"""Exact finite checks for the primitive-shift reflection kernel."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random

from sympy import factorint, isprime, mobius, primerange, primitive_root, totient


def units(modulus):
    return [x for x in range(modulus) if gcd(x, modulus) == 1]


def check_fibers():
    checks = 0
    for n, q in product((6, 10, 14, 18, 30), (1, 2, 3, 4, 5, 6, 7)):
        m = q * n
        group = units(m)
        prime = m + 1
        while not isprime(prime):
            prime += m
        root = pow(int(primitive_root(prime)), (prime - 1) // m, prime)
        rows = [a for a in range(2, 11) if gcd(a, m) == 1]
        signal = {x: x % 7 - 3 for x in group}
        for h in units(q):
            def phase(k):
                return pow(root, (h * k) % m, prime)

            direct = sum(
                a * b * signal[x] * signal[y] * phase(b*x - a*y)
                for a, b in product(rows, repeat=2) for x, y in product(group, repeat=2)
                if (b*x - a*y) % n == 0
            )
            fibers = sum(
                a * b * signal[a*r % m] * signal.get(b*(r - n*shift) % m, 0)
                * phase(a*b*n*shift)
                for a, b in product(rows, repeat=2) for r in group for shift in range(q)
            )
            assert (direct - fibers) % prime == 0
            t, s = group[-1], group[len(group)//2]
            uniform = sum(phase(b*t - a*s) for a, b in product(group, repeat=2)
                          if (b*t - a*s) % n == 0)
            expected = Fraction(0)
            if gcd(q, n) == 1:
                expected = Fraction(int(mobius(q))**2, int(totient(n))*int(totient(q))**2)
            assert (uniform*expected.denominator - expected.numerator*len(group)**2) % prime == 0
            checks += 1
    return checks


def check_target():
    n = 100_004  # The fixed center used in the other tests.
    rng_f, rng_r = Random(1205), Random(1206)
    signs = {p: rng_f.choice((-1, 1)) for p in primerange(n)}
    layers = Counter()
    af = ar = 0
    for p in primerange(n//3 + 1, (2*n + 2)//3):
        factors = factorint(n - p)
        if min(factors)**5 <= n:
            continue
        layers[sum(factors.values())] += 1
        af += prod(signs[q]**e for q, e in factors.items())
        ar += rng_r.choice((-1, 1))
    total = sum(layers.values())
    signed = sum((-1)**i * count for i, count in layers.items())
    assert [layers[i] for i in range(1, 5)] == [396, 456, 104, 5]
    assert Fraction(signed + layers[1]) - Fraction(2, 5)*(total - layers[1]) == 131
    return signed, total, Fraction(af, total), Fraction(ar, total)


if __name__ == "__main__":
    print("fiber and projected-kernel checks:", check_fibers())
    print("true signed sum, mass, Af/mass, Ar/mass:", *check_target())
