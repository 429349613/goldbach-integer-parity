"""Finite checks for the 2026-12-26 literature corrections.

No network, imported source code, data files, or asymptotic assertions.
"""
from fractions import Fraction
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def wu_pair_b():
    """Pair B, term 15 (zero-based i=14). Compare the actual integer gates."""
    n = 10**10
    p, q, r, u = 7, 11, 13, 17033
    assert Fraction(1, 2) - 2 * Fraction(2, 25) == Fraction(17, 50)
    assert Fraction(1, 2) - 3 * Fraction(2, 25) == Fraction(13, 50)
    for s, source, narrow in ((197, 6641143499, False), (191, 6743443697, True)):
        m = prod((p, q, r, s, u))
        assert all(prime(t) for t in (p, q, r, s, u, source))
        assert 0 < m < n and n - m == source and gcd(m, n) == 1
        assert p**25 >= n**2 and p < q < r
        assert r**32 < n**5 <= s**32 and s**50 < n**13
        assert divmod(m, p * q * r * s) == (u, 0) and u > q
        assert ((r * s) ** 50 <= n**17) == narrow
        if not narrow:
            assert (m, r * s) == (3358856501, 2561)
            assert n < 3 * m < 2 * n
        print(f"Wu i=14: N={n}, m={m}, source={source}, rs={r*s}, wide=True, narrow={narrow}")


def anderson():
    """Check a finite prefix independently of the congruence proof in the card."""
    for k in range(5000):
        n = 30 * k + 28
        assert n % 2 == 0 and n % 3 == 1
        assert n - 3 > 5 and (n - 3) % 5 == 0
        if k < 100:
            # p1=1 is not prime. The smallest possible p1 is at least 4.
            assert not any(prime(p) and prime(n - p) for p in range(4, n, 3))
    assert 28 == 5 + 23 and prime(5) and prime(23)
    assert 10 == 7 + 3 and prime(7) and prime(3) and 7 % 3 == 1
    print("Anderson (a,q)=(1,3): 5000 congruence cases, first 100 searched exhaustively")


def wakid_thresholds():
    """Check implications between the numerical thresholds, not the unproved inputs."""
    main = Fraction("0.344740")
    constant = Fraction("0.011934")
    target = Fraction("0.330")
    residual = (main - constant - target) / 2
    assert residual == Fraction("0.001403")
    assert residual - Fraction("0.0014") == Fraction("0.000003")
    assert target / 2 == Fraction("0.165")
    # A strict bound on C is needed for a strict bound on C+2L.
    assert Fraction("0.004") + 2 * Fraction("0.163") == target
    print("Wakid: conditional lower constant 0.001403, full 0.165, restricted 0.163")


if __name__ == "__main__":
    wu_pair_b()
    anderson()
    wakid_thresholds()
    print("PASS finite support, congruences and threshold arithmetic only.")
