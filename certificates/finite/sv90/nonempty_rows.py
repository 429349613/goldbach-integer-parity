"""A nonempty finite instance of SV90.Sieve.direct_pairs and split_pairs.

Both inequalities permit arbitrary positive H and mu. No singular-series
normalization and no asymptotic moment estimate is inferred here.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, prod

N, H, MU = 3690**2, 2_700_000, Q(18, 5)
SCALE, TERMS, BLOCKS = 10**15, 54, 1 << 14


def sieve():
    """Return prime indicators and (base, exponent) for every proper prime power."""
    prime = bytearray(b"\1") * N
    prime[:2] = b"\0\0"
    powers = {}
    for p in range(2, isqrt(N - 1) + 1):
        if not prime[p]:
            continue
        prime[p * p::p] = bytes(1 + (N - 1 - p * p) // p)
        x, e = p * p, 2
        while x < N:
            assert not prime[x] and x not in powers
            powers[x] = (p, e)
            x, e = x * p, e + 1
    return prime, powers


def log_enclosure():
    """Integer bounds for SCALE * log p, without a floating-point log."""
    # For r in [1,2], put y=1-1/r <= 1/2. Sum -log(1-y) term by term.
    # The recurrence loses <2 scaled units per power. Each floor(t/j)
    # loses <3 relative to its exact term; the remaining tail is <1 unit.
    assert SCALE < 2**TERMS

    def base(a):
        assert BLOCKS <= a <= 2 * BLOCKS
        t, lo = SCALE, 0
        for j in range(1, TERMS + 1):
            t = (t * (a - BLOCKS)) // a
            lo += t // j
        return lo

    table = [base(a) for a in range(BLOCKS, 2 * BLOCKS + 1)]
    err = 3 * TERMS + 1

    def logs(p):
        assert p >= 2
        e = p.bit_length() - 1
        a, r = divmod(p * BLOCKS, 1 << e)
        # p = 2^e * (a/BLOCKS) * (1 + r/(a*2^e)).
        # Use t/(1+t) <= log(1+t) <= t for the last factor.
        u = a << e
        c = e * table[-1] + table[a - BLOCKS]
        return c + SCALE * r // (u + r), c + (e + 1) * err + (SCALE * r + u - 1) // u

    return logs


def totals(prime, powers, logs):
    """Sum the Mangoldt weights by generating primes and proper powers first."""
    # 8 < z < 9, hence the rough factors b>1 are exactly the units mod 210.
    rough = sum((-1)**k * ((N - 1) // prod(t))
                for k in range(5) for t in combinations((2, 3, 5, 7), k)) - 1
    qcount = prime.count(1, 11)
    sl = su = gl = gu = el = eu = ordered = genuine = 0
    loss = []
    x = prime.find(b"\1")
    while x != -1:
        b = N - x
        ordered += prime[b]
        if b > 1 and gcd(b, 210) == 1:
            lo, hi = logs(x)
            sl += lo
            su += hi
            if prime[b]:
                gl += lo
                gu += hi
                genuine += 1
        x = prime.find(b"\1", x + 1)
    for x, (p, e) in powers.items():
        b = N - x
        if b > 1 and gcd(b, 210) == 1:
            lo, hi = logs(p)
            sl += lo
            su += hi
            if prime[b]:
                loss.append((p, e))
                el += lo
                eu += hi
    assert (rough, qcount, ordered, genuine) == (3112250, 886711, 208384, 208384)
    assert sorted(loss) == [(11, 5), (13, 5), (17, 3), (19, 5), (59, 3), (73, 3), (139, 3)]
    tl, tu = logs(prod(p for p, e in loss))
    assert max(tl, el) <= min(tu, eu)
    assert Q(sl, SCALE) > 11345614 > Q("4.15403") * H
    assert 0 < el <= eu < Q("24.042967772") * SCALE < SCALE * Q("0.00001") * H
    assert ordered * logs(N)[0] > gu >= gl > Q("0.0049") * H * SCALE
    return rough - qcount, sl - gl - el, su - gu - eu


def composite_rows(prime, powers, logs):
    """At row p, active[m] means m has no prime divisor below p."""
    limit = (N - 1) // 11
    active = bytearray(b"\1") * (limit + 1)
    rows = {}
    for p in range(2, isqrt(N - 1) + 1):
        if not prime[p]:
            continue
        if p >= 11:
            last = (N - 1) // p
            count = lo = hi = proper = 0
            m = active.find(b"\1", p, last + 1)
            assert m == p  # Keep the diagonal m=p.
            while m != -1:
                x = N - p * m
                assert p <= m and x > 0 and gcd(x, 30) == 1
                if p**3 >= N:
                    assert prime[m]
                count += 1
                if prime[x] or x in powers:
                    l, u = logs(x if prime[x] else powers[x][0])
                    lo += l
                    hi += u
                    proper += 1 - prime[x]
                m = active.find(b"\1", m + 1, last + 1)
            assert count > 0
            rows[p] = (count, lo, hi, proper)
            if p**3 >= N:
                assert prime.count(1, p, last + 1) == count
        active[p::p] = bytes(limit // p)
    return rows


def run():
    if not __debug__:
        raise RuntimeError("This certificate requires assertions.")
    assert N == 13616100 and N % 30 == 0 and MU > 0 and H > 0
    assert 8**153 < N**20 < 9**153 and 238**3 < N < 239**3
    prime, powers = sieve()
    logs = log_enclosure()
    expected = totals(prime, powers, logs)
    rows = composite_rows(prime, powers, logs)
    assert tuple(sum(r[i] for r in rows.values()) for i in range(3)) == expected
    assert sum(r[3] for r in rows.values()) == 381

    def band(name, ps, cap, ceiling):
        t = sum(rows[p][0] for p in ps)
        assert t > 0 and ps
        lower, upper = (sum(Q(rows[p][i]**2, rows[p][0]) for p in ps)
                        / (t * MU**2 * SCALE**2) for i in (1, 2))
        assert 0 < lower <= upper < Q(ceiling) < cap
        assert sum(rows[p][2] for p in ps)**2 <= t**2 * upper * MU**2 * SCALE**2
        print(name, "rows", len(ps), "cells", t, "certified upper bound", ceiling)
        return t, lower, upper

    mixed = {p for p in rows if p**3 < N}
    high = set(rows) - mixed
    assert (len(mixed), len(high)) == (47, 463)
    a = band("mixed", mixed, Q(5, 4), "1.0716393092")
    b = band("high", high, Q(16, 5), "1.0062375396")
    c = band("total", set(rows), Q(15892, 10000), "1.0568257374")
    assert (a[0], b[0], c[0]) == (1721452, 504087, 2225539)
    assert all(a[0] * a[i] + b[0] * b[i] == c[0] * c[i] for i in (1, 2))
    assert MU * c[0] <= Q("3.29517") * H and MU * b[0] <= Q(".69315") * H
    print("PASS N=13616100, H=2700000, mu=18/5, 208384 ordered pairs, 7 loss terms")


if __name__ == "__main__":
    run()
