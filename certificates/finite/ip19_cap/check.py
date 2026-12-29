"""Exact reoptimization for a fixed signed score on two full windows."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, gcd, isqrt, prod


def census(n):
    d = isqrt(n)
    z = d//2
    sieve = bytearray([1]) * (n+1)
    sieve[:2] = bytes(2)
    for p in range(2, d+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    if n == 9699690:
        assert n == prod(p for p in range(2, 20) if sieve[p])
    else:
        assert n == 9699722 and sieve[n//2]
    small = prod(p for p in range(2, d+1) if sieve[p] and p**5 <= n)
    primes = [p for p in range(2, d+1) if sieve[p] and p**5 > n]
    assert (z+1)**5 > n*n and 4*z*z <= n

    def factors(m):
        if sieve[m]:
            return (m,)
        fs = []
        for p in primes:
            if p*p > m:
                break
            if m % p == 0:
                m //= p
                if m % p == 0:
                    return ()  # not squarefree
                fs.append(p)
                if sieve[m]:
                    break
        return (*fs, m)

    M = K = V = P = 0
    counts = [0]*5
    for m in range(n//4+1, (3*n-1)//4+1):
        if not sieve[n-m] or gcd(m, small) > 1:
            continue
        fs = factors(m)
        if not fs:
            continue
        r = len(fs)
        b = sum(p <= z for p in fs)
        v = sum(a*c <= z for a, c in combinations(fs, 2))
        signed = (-1)**r * (b-2)
        cost = 2 - signed + v
        assert 1 <= r <= 4 and all(p**5 > n for p in fs)
        assert prod(fs) == m and len(set(fs)) == r
        if r == 1:
            assert cost == 0 and sieve[m]
            P += 1
        else:
            if r == 2:
                assert b in (0, 1) and v == 0 and cost == 4-b
            elif r == 3:
                assert b in (2, 3) and v <= 3-b and cost == b+v
            else:
                assert b == 4 and 0 <= v <= 3 and cost == v
                a, c, e, f = fs
                if v <= 1:
                    assert a*e > z and c*f*z*z < a*e*n
            counts[cost] += 1
        M += 1
        K += signed
        V += v
    assert sum(counts) + P == M
    assert sum(i*t for i, t in enumerate(counts)) == 2*M - K + V
    return M, K, V, P, counts


def capacity(counts, j):
    return sum((j-d)*counts[d] for d in range(j))


def optimum(M, score, counts, cap):
    """Check a primal optimizer against all four dual bounds."""
    assert cap >= 1
    budget = 2*M - score
    lower = max([F(0)] + [F(j*M-budget-cap*capacity(counts, j), j)
                          for j in range(1, 5)])
    rest = F(budget)
    comp = [cap*counts[0]]
    for d in range(1, 5):
        x = min(rest/d, cap*counts[d])
        comp.append(x)
        rest -= d*x
    assert rest == 0
    if sum(comp) > M:
        t = F(M-sum(counts), sum(comp)-sum(counts))
        comp = [a + t*(b-a) for a, b in zip(counts, comp, strict=True)]
    p = M - sum(comp)
    assert all(0 <= x <= cap*counts[d] for d, x in enumerate(comp))
    assert sum(d*x for d, x in enumerate(comp)) == budget
    assert 0 <= p <= cap*(M-sum(counts)) and p == lower
    return p


def check(n, expected, at_two, threshold):
    M, K, V, P, counts = census(n)
    assert (M, K, V, P, counts) == expected
    score = K-V
    critical = max([F(1)]+[F((j-2)*M+score, capacity(counts, j)) for j in range(1, 5)])
    assert critical == threshold and counts[0] > 0
    assert optimum(M, score, counts, F(1)) == P
    assert optimum(M, score, counts, F(2)) == at_two
    assert optimum(M, score, counts, threshold - F(1, 1000)) > 0
    assert optimum(M, score, counts, threshold) == 0
    assert optimum(M, score, counts, threshold+1) == 0
    print(f"N={n} M={M} K={K} V={V} score={score} P={P} counts={counts} "
          f"minimum_at_2={at_two} first_zero_cap={threshold}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    check(9699690, (299041, 56372, 2608, 118980, [29, 139, 5122, 165149, 9622]),
          F(341831, 3), F(53764, 197))
    check(9699722, (68162, 12767, 648, 27081, [8, 45, 1138, 37676, 2214]),
          F(77777, 3), F(12119, 61))
    assert sum(F(7, 5)**j/factorial(j) for j in range(6)) > 4
    assert F(2, 25)*F(125, 3)/factorial(3) == F(5, 9)
    assert F(1, 750)*F(625, 2)/factorial(4) == F(5, 288)
    assert 2 - F(7, 5) - F(5, 9) - F(5, 288) == F(13, 480)
    print("PASS: two finite windows, exact primal/dual checks and rational constants.")
