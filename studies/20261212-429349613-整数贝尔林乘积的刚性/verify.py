"""Finite sanity checks only: exact log-derivative coefficients and Gram packing."""
from collections import defaultdict
from fractions import Fraction
from math import isqrt


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % u for u in range(2, isqrt(p) + 1))]


def powers(base, n):
    k, x = 1, base
    while x <= n:
        yield k, x
        k += 1
        x *= base


def bcoef(gens, limit):
    # Coefficient of log product, i.e. of minus log derivative / log(n).
    out = defaultdict(Fraction)
    for g in gens:
        for k, x in powers(g, limit):
            out[x] += Fraction(1, k)
    return out


def coefficients(n, seed):
    P = primes(n)
    pp = {x: (p, j) for p in P for j, x in powers(p, n)}
    D = {p for p in P if (13*p + seed) % 17 < 7}
    A = {x for x, (p, j) in pp.items()
         if j > 1 and (7*j + 17*p + seed) % 13 < 8}
    M = {x for x in range(2, n+1) if x not in pp and (x + seed) % 71 == 0}
    S = set(P) - D | A | M
    actual_S, true = bcoef(S, n), bcoef(P, n)
    # Compute the main identity and every remainder independently.
    h, shifted, R, mixed = [defaultdict(Fraction) for _ in range(4)]
    for p in P:
        if p in D:
            h[p] = 1
            for k, x in powers(p, n):
                if k >= 2:
                    R[x] -= Fraction(1, k)
        if p*p <= n and p*p not in A:
            h[p*p] = 1
        for j, x in powers(p*p, n):
            shifted[x] += Fraction(1, j)
            if j >= 2:
                R[x] -= Fraction(1, j)
    for g in A:
        p, j = pp[g]
        for k, x in powers(g, n):
            if j*k >= 3:
                R[x] += Fraction(1, k)
    for g in M:
        for k, x in powers(g, n):
            mixed[x] += Fraction(1, k)
    assert all(h[x] == true[x]-actual_S[x]+shifted[x]+R[x]+mixed[x]
               for x in range(2, n+1))
    return n-1


def gram_packing():
    # c = 1_{89Z} + 1_{97Z} is positive definite (sum of two character averages).
    # Near-coincidences occur away from 0; global uniform separation is NOT required.
    limit = 2*89*97
    c = lambda j: int(j % 89 == 0) + int(j % 97 == 0)
    assert c(0) == 2 and all(c(j) == 0 for j in range(1,89))
    assert c(12*89) and c(11*97) and 12*89-11*97 == 1
    mx = 0
    for u in range(limit):
        mass = sum(c(j)**2 for j in range(u, u+89))
        assert mass <= c(0)**2
        mx = max(mx,mass)
    return limit, mx


if __name__ == '__main__':
    n = sum(coefficients(2**13, seed) for seed in range(12))
    windows, mx = gram_packing()
    print(f"PASS: {n} coefficient identities; {windows} Gram control windows, max square mass {mx}.")
    print("These tests do not verify a functional equation or the analytic theorem.")
