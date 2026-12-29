"""Exact reoptimization for a fixed signed score on two full windows."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import runpy

marks = runpy.run_path(str(Path(__file__).with_name("marks.py")))


def census(n, hist=None):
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
        if hist is not None:
            hist[r, b, v] += 1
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
                # The two least products are a*c and a*e, in that order.
                assert max(0, 2-cost) == int(a*e > z) + int(a*c > z)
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


def transition(M, score, counts):
    """Verify the high-cap face and return an integral composite-only solution."""
    n0, n1, n2 = counts[:3]
    floor_cap = F(M, n2)
    threshold = F(score, 2*n0+n1)
    assert 0 < score <= M and n1 > 0 and floor_cap <= threshold
    for cap in (floor_cap, (floor_cap+threshold)/2, threshold, threshold+1):
        b = min(cap, threshold)
        x0, x1 = b*n0, b*n1
        p = (score-2*x0-x1)/2
        x2 = M-x0-x1-p
        assert 0 <= x2 <= cap*n2 and 0 <= p <= cap*(M-sum(counts))
        assert 2*p + 2*x0 + x1 == score and p == optimum(M, score, counts, cap)
    limit = -(-threshold.numerator//threshold.denominator)
    x0 = max(0, (score-limit*n1+1)//2)
    x1 = score-2*x0
    x2 = M-x0-x1
    assert all(0 <= x <= limit*c for x, c in zip((x0, x1, x2), counts[:3], strict=True))
    assert 2*x0+x1 == score and x0+x1+x2 == M
    assert (limit-1)*(2*n0+n1) < score
    return limit, (x0, x1, x2)


def small_integer_checks():
    """Enumerate aggregate integer masses independently of the optimizer."""
    tested = 0
    for a, b, c, d, e, p in product(range(2), (1, 2), (1, 2), range(2), range(2), range(1, 6)):
        counts = [a, b, c, d, e]
        M = p+sum(counts)
        score = 2*p+2*a+b-d-2*e
        if not (0 < score <= M and M*(2*a+b) <= score*c):
            continue
        limit, _ = transition(M, score, counts)
        for cap in (limit-1, limit):
            possible = any(sum(xs) == M and sum((2-i)*x for i, x in enumerate(xs)) == score
                           for xs in product(*(range(cap*v+1) for v in counts)))
            assert possible == (cap == limit)
        tested += 1
    assert tested > 0
    print(f"Exhaustive integer checks on {tested} small admissible histograms.")


def local_identities():
    """Finite checks of the residue convolution and the four-factor change of variables."""
    for q in range(1, 41):
        unit = [a for a in range(q) if gcd(a, q) == 1]
        def ram(n):
            t = q//gcd(q, n)
            mu, v = 1, t
            for p in range(2, t+1):
                if v % p == 0:
                    v //= p
                    if v % p == 0:
                        return 0
                    mu = -mu
            return mu*len(unit)//sum(gcd(a, t) == 1 for a in range(t))
        for n in range(q):
            assert sum(ram(n-a) for a in unit) == ram(1)*ram(n)

    # Twice the matrix from (log a, u, w, log m) to the four prime logarithms.
    mat = ((2, 0, 0, 0), (2, 2, 0, 0), (-2, -1, -1, 1), (-2, -1, 1, 1))
    determinant = sum((-1)**sum(s[i] > s[j] for i, j in combinations(range(4), 2))
                      * prod(mat[i][s[i]] for i in range(4)) for s in permutations(range(4)))
    assert F(abs(determinant), 2**4) == F(1, 2)
    # After clearing denominators the partial fraction identity has degree <= 2.
    for x in (F(1, 5), F(2, 9), F(1, 4)):
        y = F(1, 2)-x
        assert 4*(x*x+y*y) + 16*x*y*(x+y) == 1
    assert F(67, 100)**2 > F(9, 10)**2/2


def check(n, expected, at_two, threshold, integer_solution):
    hist = Counter()
    M, K, V, P, counts = census(n, hist)
    assert marks["readings"](hist)[:3] == (M, K, V)
    marks["check"](n, hist, threshold)
    assert (M, K, V, P, counts) == expected
    score = K-V
    critical = max([F(1)]+[F((j-2)*M+score, capacity(counts, j)) for j in range(1, 5)])
    assert critical == threshold and counts[0] > 0
    assert optimum(M, score, counts, F(1)) == P
    assert optimum(M, score, counts, F(2)) == at_two
    assert optimum(M, score, counts, threshold - F(1, 1000)) > 0
    assert optimum(M, score, counts, threshold) == 0
    assert optimum(M, score, counts, threshold+1) == 0
    assert transition(M, score, counts) == integer_solution
    print(f"N={n} M={M} K={K} V={V} score={score} P={P} counts={counts} "
          f"minimum_at_2={at_two} first_zero_cap={threshold} integer={integer_solution}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    marks["constants"]()
    small_integer_checks()
    local_identities()
    check(9699690, (299041, 56372, 2608, 118980, [29, 139, 5122, 165149, 9622]),
          F(341831, 3), F(53764, 197), (273, (7909, 37946, 253186)))
    check(9699722, (68162, 12767, 648, 27081, [8, 45, 1138, 37676, 2214]),
          F(77777, 3), F(12119, 61), (199, (1582, 8955, 57625)))
    assert sum(F(7, 5)**j/factorial(j) for j in range(6)) > 4
    assert F(2, 25)*F(125, 3)/factorial(3) == F(5, 9)
    assert F(1, 750)*F(625, 2)/factorial(4) == F(5, 288)
    assert 2 - F(7, 5) - F(5, 9) - F(5, 288) == F(13, 480)
    print("PASS: two finite windows, exact primal/dual checks and rational constants.")
