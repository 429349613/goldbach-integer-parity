"""Portable finite certificates for the two Chen studies.

Default execution reads only the sibling Python sources. Fixed numerical
inputs to the density and Gibbs models are hypotheses, not derived here.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O to retain certificate assertions.")

HERE = Path(__file__).resolve().parent


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def central_window():
    """Perturb the unit density on a single central, N-coprime support."""
    n = 10000
    # Every factor is checked. The six values are distinct and squarefree.
    signed_factors = (
        (+1, (11, 13, 29)), (-1, (11, 307)), (-1, (13, 257)),
        (-1, (29, 127)), (+1, (3343,)), (+1, (3347,)),
    )
    delta = {}
    response = Q(0)
    for sign, primes in signed_factors:
        assert len(set(primes)) == len(primes) and all(map(is_prime, primes))
        m = prod(primes)
        assert n < 3 * m < 2 * n and gcd(m, n) == 1
        assert m not in delta and 1 + sign >= 0 and 1 - sign >= 0
        delta[m] = sign
        response += sign * Q(1, 2) ** len(primes)
    for d in range(1, isqrt(n) + 1):
        assert sum(s for m, s in delta.items() if m % d == 0) == 0
    assert response == Q(3, 8)
    print("SV-88 central perturbation N=10000, d=1..100: all zero, response +/-3/8")


def overlap_boundary():
    """A nonzero k=2 overlap for squarefree e and 4|N."""
    n, e, m = 10004, 14, 92
    assert n % 4 == 0 and e == 2 * 7
    assert 25**20 < n**7 < 26**20 and 10**4 < n < 11**4
    assert 25 // 2 < e <= 25 and n // 142 <= m < n // 71
    assert all(map(is_prime, (29, 71, 131, 31)))
    assert n - 29 * m == 4 * e * 131 and n - 71 * m == 8 * e * 31
    print("SV-87 k=2 overlap at N=10004, e=14, m=92, v2(N)=2")


def ln_interval(x):
    """Enclose ln(x) by a rational atanh series for 1 <= x <= 2."""
    assert 1 <= x <= 2
    x = Q(x)
    y = (x - 1) / (x + 1)
    z = y
    lo = Q(0)
    for i in range(1, 65, 2):
        lo += 2 * z / i
        z *= y * y
    return lo, lo + 2 * z / (65 * (1 - y * y))


def ladder():
    """The finite 11-dimensional box, with e^gamma cancelled symbolically."""
    a = [Q(x, 100000) for x in (16120, 11165, 7444, 4963, 3309, 2206, 1471, 981, 552, 494, 434)]
    b = [Q(x, 100000) for x in (16158, 11203, 7481, 5000, 3346, 2243, 1508, 1018, 590, 531, 477)]
    delta, varpi = Q(67, 10000), Q(201, 50000)
    assert 168 * varpi + 48 * delta == Q(6231, 6250) < 1
    assert all(x > y for x, y in zip(b, a, strict=True))
    assert all(x > y for x, y in zip(a[:-1], b[1:], strict=True))
    assert all(sum(b[:i]) + 3 * b[i] < Q(1, 2) for i in range(0, 9, 2))
    assert sum(a[:-1]) + 3 * a[-1] >= Q(1, 2)
    assert all(t <= delta or 2 * t <= delta + sum(a[i + 1:]) for i, t in enumerate(b))
    cap = Q(1, 2) + 2 * varpi - sum(b) - Q(1, 10**8)
    s1, s2 = cap / a[-1], (cap - b[-1]) / a[-1]
    assert 2 < s1 < 4 and 1 < s2 < 3

    def endpoint(side):
        logs = [ln_interval(y / x) for x, y in zip(a, b, strict=True)]
        bracket = 2 * ln_interval(s1 - 1)[side] / s1 - logs[-1][1 - side] / s2
        v = bracket * prod(pair[side] for pair in logs) / a[-1]
        assert 0 < v < 1
        return v * (1 - v / 4)

    low, high = endpoint(0), endpoint(1)
    assert Q("2.01855e-18") < low < high < Q("2.01856e-18")
    print("SV-87 finite ladder: 2.01855e-18 < C_hyb < 2.01856e-18")


def main():
    overlap_boundary()
    central_window()
    ladder()
    for name in ("sieve_repair.py", "gibbs_repair.py", "block_parseval.py"):
        run_path(str(HERE / name))["main"]()
    print("PASS: finite cases and conditional numerical bounds; no distribution theorem.")


if __name__ == "__main__":
    main()
