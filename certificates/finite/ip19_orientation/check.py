"""Exact finite checks for the IP-19 complementary-divisor test. No optimizer."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[2] / ".agents/skills/integer-goldbach-parity/examples/signed.json"


def factors(m):
    """Prime factors with multiplicity, by trial division."""
    out = []
    p = 2
    while p*p <= m:
        while m % p == 0:
            out.append(p)
            m //= p
        p = 3 if p == 2 else p + 2
    if m > 1:
        out.append(m)
    return out


def prime_table(n):
    prime = bytearray([1]) * (n+1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-p*p)//p+1)
    return prime


class Column(NamedTuple):
    P: int
    M: int
    S: int
    V: int
    J: int
    low: int
    high: int
    R: int


def support(n, D):
    top = (3*n-1)//4
    assert n >= 4 and n % 2 == 0 and 0 < D <= n//4 and D*D >= top
    prime = prime_table(n)
    columns = {}
    double_hits = 0
    for m in range(n//4+1, top+1):
        if not prime[n-m]:
            continue
        fs = factors(m)
        if fs[0]**5 <= n or len(fs) != len(set(fs)):
            continue
        assert len(fs) in (1, 2, 3, 4)
        odd = len(fs) % 2
        singles = [p for p in fs if p <= D]
        pairs = [p*q for p, q in combinations(fs, 2) if p*q <= D]
        S, V = odd*len(singles), odd*len(pairs)
        R = odd * (sum(p*D >= top and D < 2*p and 4*p <= 3*D for p in singles)
                   + sum(u*D >= top and 4*u > 3*D for u in pairs))
        # Measurement uses only semiprime divisors and integer comparisons.
        bins = [0, 0]
        hits = 0
        for u in pairs:
            v = m//u
            if v <= D:
                hits += 1
                assert v != u
                bins[2*min(u, v) > D] += 1 if u > v else -1
        if len(fs) == 4:
            double_hits += hits//2
            assert hits % 2 == 0 and bins == [0, 0]
        # Count overlaps independently from the prime side on triples.
        J = sum(m//p <= D for p in singles) if len(fs) == 3 else 0
        P = int(prime[m])
        assert J == S + V - 3*odd + 3*P
        assert abs(bins[0]) + abs(bins[1]) <= J
        assert bins[0] - bins[1] <= 3*J - 2*R
        assert J <= sum(4*D*u > n for u in pairs)
        columns[m] = Column(P, odd, S, V, J, *bins, R)
    print(f"N={n} D={D} W={len(columns)} balanced four-factor partitions={double_hits}")
    return columns, double_hits


def totals(columns, weights):
    assert all(m in columns and 0 < w <= 1 for m, w in weights.items())
    return Column(*(sum(w*columns[m][i] for m, w in weights.items())
                    for i in range(len(Column._fields))))


def rows(n, D, weights):
    """Replay every C and H directly, including zeros. No compressed columns."""
    C, H = [0]*(D+1), [0]*(D+1)
    for m, w in weights.items():
        fs = factors(m)
        assert len(factors(n-m)) == 1 and n < 4*m < 3*n
        assert fs[0]**5 > n and len(fs) == len(set(fs))
        mu = (-1)**len(fs)
        for d in range(1, D+1):
            if m % d == 0:
                C[d] += w
                H[d] += mu*w
    return C[1:], H[1:]


def interval_sums(D, weights):
    """A second evaluation from ordinary interval counts, without factoring m."""
    low = high = 0
    for u in range(2, D+1):
        fs = factors(u)
        if len(fs) != 2 or fs[0] == fs[1]:
            continue
        square = u*u
        for m, w in weights.items():
            if m % u or m > u*D:
                continue
            signed = w if m < square else -w
            if 2*u <= D or 2*m <= u*D:
                low += signed
            else:
                high += signed
    return low, high


def check_ip19(thirds):
    data = json.loads(ORIGINAL.read_text(encoding="utf-8"))
    n, D = data["N"], data["cutoff"]
    assert (n, D) == (60666, 280)
    columns, _ = support(n, D)
    assert len(columns) == 1787
    ref = Counter(data["reference"])
    zero = dict(data["weights"])
    middle = {int(m): Fraction(a, 3) for m, a in thirds.items()}
    assert all(columns[m].M for m in middle)
    middle.update({m: 1 for m in ref if not columns[m].M})
    base = rows(n, D, ref)
    for weights, e, bins, mass in ((ref, 0, (3, -2), 1),
                                   (middle, 1, (2, -2), Fraction(2, 3)),
                                   (zero, 7, (0, 2), 0)):
        assert rows(n, D, weights) == base
        z = totals(columns, weights)
        assert (z.M, z.S, z.V, z.R) == (10, 27, 5, 4)
        assert (z.low, z.high) == interval_sums(D, weights) == bins
        assert z.low-z.high == 5-e
        assert z.P == mass == max(0, 1-Fraction(e, 3), Fraction(7-e, 9))
        print(f"  e={e} F={z.low-z.high} optimum={mass} (all {2*D} rows exact)")


def check_zero(case):
    n, D = case["N"], case["D"]
    assert D == isqrt(n)
    if n == 510510:
        assert factors(n) == [2, 3, 5, 7, 11, 13, 17]
        expected = (18, 48, 6, 0, 0, 0)
    else:
        assert n == 510518 and factors(n) == [2, 255259]
        expected = (21, 57, 7, 1, 0, 1)
    columns, double_hits = support(n, D)
    assert (len(columns), double_hits) == ((20302, 0) if n == 510510 else (5229, 5))
    ref, zero = Counter(case["reference"]), Counter(case["zero"])
    assert ref.keys().isdisjoint(zero)
    x, y = totals(columns, ref), totals(columns, zero)
    assert x.P == 2 and y.P == 0
    assert sum(m for m in ref if columns[m].P) == n
    assert rows(n, D, ref) == rows(n, D, zero)
    assert interval_sums(D, ref) == interval_sums(D, zero) == (y.low, y.high)
    assert (y.M, y.S, y.V, y.J, y.low, y.high) == expected
    assert x.J-y.J == 6 and x.low == y.low and x.high == y.high
    print(f"  {len(ref)} vs {len(zero)} distinct points, P=2 vs 0, "
          f"{2*D} identical rows, F_low={y.low}, F_high={y.high}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    data = json.loads((HERE / "witnesses.json").read_text(encoding="utf-8"))
    check_ip19(data["ip19_thirds"])
    assert [c["N"] for c in data["cases"]] == [510510, 510518]
    for case in data["cases"]:
        check_zero(case)
    # Require an actual four-factor cancellation, even if other supports lack one.
    assert support(1_000_000, 1000)[1] > 0
    print("PASS: finite supports and exact rational witnesses only.")
