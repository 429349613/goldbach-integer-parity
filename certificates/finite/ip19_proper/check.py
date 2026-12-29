"""Exact certificates for proper short divisor readings. No floating point or solver."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def sieve(n):
    table = bytearray([1])*(n+1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if table[p]:
            table[p*p::p] = bytes((n-p*p)//p+1)
    return table


def squarefree_factors(m, primes, table):
    if table[m]:
        return (m,)
    factors = []
    for p in primes:
        if p*p > m:
            break
        if m % p == 0:
            m //= p
            if m % p == 0:
                return ()
            factors.append(p)
            if table[m]:
                break
    return (*factors, m)


def coefficients(n, k, primes, z):
    # floor(5k log_N d) and ceil(5k log_N d), including exact powers.
    powers = [n**i for i in range(1, 3*k+2)]
    singles = {p: bisect_right(powers, p**(5*k))-2*k
               for p in primes if p <= z and p**5 > n}
    pairs = {a*b: 3*k-1-bisect_left(powers, (a*b)**(5*k))
             for a, b in combinations(singles, 2) if a*b <= z}
    assert all(-k <= value <= k for value in singles.values())
    assert all(0 <= value <= k for value in pairs.values())
    return singles, pairs


def check(n):
    D, k = isqrt(n), (n-1).bit_length()
    z = D//2
    table = sieve(n)
    assert (z+1)**5 > n*n and 4*z*z <= n
    if n % 3 == 0:
        assert prod(p for p in range(2, (19 if n > 10**6 else 17)+1) if table[p]) == n
    else:
        assert table[n//2]
    primes = [p for p in range(2, D+1) if table[p]]
    blocked = prod(p for p in primes if p**5 <= n)
    single, pair = coefficients(n, k, primes, z)
    C, H = Counter(), Counter()
    M = P = U = T = S0 = S01 = S10 = 0
    for m in range(n//4+1, (3*n-1)//4+1):
        if not table[n-m] or gcd(m, blocked) != 1:
            continue
        fs = squarefree_factors(m, primes, table)
        if not fs:
            continue
        M += 1
        if len(fs) == 1:
            assert m > D and table[m]
            P += 1
            T += k
            continue
        assert 2 <= len(fs) <= 4 and fs[0]**5 > n and prod(fs) == m
        mu = (-1)**len(fs)
        low = [p for p in fs if p <= z]
        high = sum(z < p <= D for p in fs)
        visible = [a*b for a, b in combinations(fs, 2) if a*b <= D]
        pairs = [u for u in visible if u <= z]
        shell = len(visible)-len(pairs)
        C.update(low)
        C.update(pairs)
        for p in low:
            H[p] += mu
        value = k + sum(-k if mu == 1 else single[p] for p in low)
        value += sum(pair[d] for d in pairs)
        invisible = len(fs) == 2 and not low
        assert value <= k*invisible and value <= k*high
        # Twice k times the pointwise loss. 5*log_N(4) <= 10/(k-1).
        loss = 2*(k*high-value)
        coarse = k*(3*(len(fs) == 4) + 3*high + 2*shell)
        floor_cost = 2*(len(low)*(mu == -1) + len(pairs))
        height_cost = 22*(len(fs) == 3 and len(low) == 3)
        assert 0 <= loss <= coarse+floor_cost+height_cost, (n,m,fs,pairs,high,loss,coarse,floor_cost,height_cost)
        if invisible:
            assert value == k and not pairs
            S0 += 1
            S01 += high == 1
        if len(fs) == 2 and len(low) == 1 and not high:
            assert value == 0
            S10 += 1
        U += high
        T += value

    # Reconstruct exclusively from the short rows, without the sign row at 1.
    t = k*M + sum(pair[d]*C[d] for d in pair)
    for p in single:
        assert (C[p]+H[p]) % 2 == 0
        t += single[p]*((C[p]-H[p])//2) - k*((C[p]+H[p])//2)
    assert t == T and 1 not in C and 1 not in H
    phi0 = Fraction(T, k)
    phi = phi0 - U
    assert 0 < phi <= P and 0 < U < phi0 < M
    assert S0 >= S01 > 0 and S10 > 0 and M-phi <= 2*S10
    # With the core score alone, and separately with the upper band observed.
    cap0 = phi0/S0
    assert 2 < cap0 <= 1+Fraction(P, S0)
    for B in (Fraction(2), (2+cap0)/2, cap0, cap0+1):
        p = max(0, phi0-B*S0)
        x, y = phi0-p, M-phi0
        assert 0 <= p <= B*P and 0 <= x <= B*S0 and 0 <= y <= B*S10
        assert p+x+y == M and p+x == phi0 and (p == 0) == (B >= cap0)
    for e in (0, phi/2, phi, phi+1):
        p = max(0, phi-e)
        x = phi0-p
        cap = max(Fraction(1), x/S01, (M-phi0)/S10)
        assert 0 <= p <= P and 0 <= x <= cap*S01 and abs(x-U) <= e
        assert p+x+(M-phi0) == M and p+x == phi0
    # S0 and prime positions both have empty short signatures.
    unbounded_cap = 1+Fraction(P, S0)
    assert M-P-S0 + unbounded_cap*S0 == M
    assert phi0-P-S0 + unbounded_cap*S0 == phi0
    print(f"N={n} M={M} P={P} k={k} kPhi0={T} U={U} Phi={phi} "
          f"S0={S0} S01={S01} S10={S10} cap0={cap0}")
    return (M, P, T, U, S0, S01, S10)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    expected = {
        510510: (20302, 9048, 178938, 2117, 918, 306, 8520),
        510518: (5229, 2217, 42583, 543, 214, 72, 2228),
        9699690: (299041, 118980, 2820134, 25753, 9622, 3223, 133537),
        9699722: (68162, 27081, 642072, 5890, 2214, 751, 30418),
    }
    for n, row in expected.items():
        assert check(n) == row
    print("PASS: exact proper-row certificates on four complete finite windows.")
