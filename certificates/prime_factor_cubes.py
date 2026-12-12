"""Enumerate SV-44 cubes with two prime labels on each of r<s<q.

Default inputs are the seven previously selected even numbers. Each cube uses
eight distinct original products. 'composite' means all eight reflections are
composite and pass fifth-root trial division. 'trade' means the four primes
and four such composites alternate along each axis. Replacing those four
primes by the four composites preserves all three unweighted two-axis margins.
On each fixed (r,s) line the two q's have different original logarithmic
weights, so the same unit swap changes that weighted margin.
The merged-column comparison counts ordinary 2-by-2 rectangles of q versus
the entire product rs, which need not supply a cube on the separate axes.

Run with --list prime, --list composite or --list trade to output every cube
of that kind. The default output gives exact totals and the lexicographically
first (r0,r1,s0,s1,q0,q1) certificate for each nonempty class and each N.
"""

import argparse
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from itertools import combinations, product
from math import comb, gcd, isqrt

from prime_partner_degrees import EXAMPLES, primes_to, survivors


KINDS = ("prime", "composite", "trade")

# Of the seven default inputs, 10,000,000 is the smallest N with a prime cube;
# it has exactly one. Reflections are in (r index, s index, q index) order.
FIRST_PRIME_N = 10_000_000
FIRST_PRIME_AXES = (41, 47, 83, 89, 1409, 1451)
FIRST_PRIME_REFLECTIONS = (
    5205173, 5062247, 4858559, 4705301,
    4503491, 4339649, 4106153, 3930467,
)


@dataclass
class Row:
    prime: int = 0
    composite: int = 0


def source_rows(n):
    """Return q-bitsets for each ordered pair (r,s) in the exact frozen strip."""
    if n < 10 or n % 2:
        raise ValueError("expected an even N >= 10")
    first, last = n//3 + 1, (2*n-1)//3
    prime = primes_to(last)
    small = [p for p in range(2, isqrt(last)+1) if prime[p] and p**5 <= n]
    rough = survivors(first, last, small)
    factors = [p for p in range(2, isqrt(last)+1) if prime[p] and p**5 > n]
    rows = {}
    for i, r in enumerate(factors):
        if r**3 >= last:
            break
        for s in factors[i+1:]:
            k = r*s
            if k*s >= last:
                break
            if gcd(k, n) != 1:
                continue
            a = bisect_left(factors, max(s+1, (first+k-1)//k))
            b = bisect_right(factors, min(k-1, last//k))
            row = Row()
            for q in factors[a:b]:
                m = k*q
                p = n-m
                if q**20 <= m**9 or not rough[p-first]:
                    continue
                if prime[p]:
                    row.prime |= 1 << q
                else:
                    row.composite |= 1 << q
            if row.prime or row.composite:
                rows.setdefault(r, {})[s] = row
    return rows


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def first_position(mask):
    return (mask & -mask).bit_length()-1


def merged_counts(rows):
    columns = [row for by_s in rows.values() for row in by_s.values()]
    counts = dict.fromkeys(KINDS, 0)
    for left, right in combinations(columns, 2):
        counts["prime"] += comb((left.prime & right.prime).bit_count(), 2)
        counts["composite"] += comb((left.composite & right.composite).bit_count(), 2)
        up = (left.prime & right.composite).bit_count()
        down = (left.composite & right.prime).bit_count()
        counts["trade"] += up*down
    return counts


def cube_counts(n, rows, list_kind=None):
    counts = dict.fromkeys(KINDS, 0)
    first = dict.fromkeys(KINDS)
    for r0, r1 in combinations(sorted(rows), 2):
        columns = sorted(rows[r0].keys() & rows[r1].keys())
        for s0, s1 in combinations(columns, 2):
            axes = (r0, r1, s0, s1)
            a, b = rows[r0][s0], rows[r0][s1]
            c, d = rows[r1][s0], rows[r1][s1]
            same_prime = a.prime & b.prime & c.prime & d.prime
            same_composite = a.composite & b.composite & c.composite & d.composite
            for kind, mask in (("prime", same_prime), ("composite", same_composite)):
                size = mask.bit_count()
                if size < 2:
                    continue
                counts[kind] += comb(size, 2)
                if first[kind] is None:
                    q0 = first_position(mask)
                    first[kind] = axes + (q0, first_position(mask ^ (1 << q0)))
                if list_kind == kind:
                    for q0, q1 in combinations(positions(mask), 2):
                        print(n, kind, *axes, q0, q1)
            diagonal = a.prime & b.composite & c.composite & d.prime
            opposite = a.composite & b.prime & c.prime & d.composite
            if diagonal and opposite:
                counts["trade"] += diagonal.bit_count() * opposite.bit_count()
                if first["trade"] is None:
                    qs = sorted((first_position(diagonal), first_position(opposite)))
                    first["trade"] = axes + tuple(qs)
                if list_kind == "trade":
                    for q0, q1 in product(positions(diagonal), positions(opposite)):
                        print(n, "trade", *axes, *sorted((q0, q1)))
    return counts, first


def trial_factors(n):
    factors = []
    divisor = 2
    while divisor*divisor <= n:
        while n % divisor == 0:
            factors.append(divisor)
            n //= divisor
        divisor = 3 if divisor == 2 else divisor+2
    if n > 1:
        factors.append(n)
    return factors


def verify_certificate(n, kind, axes):
    """Independent trial division and integer power tests for all eight corners."""
    r0,r1,s0,s1,q0,q1 = axes
    assert r0 < r1 < s0 < s1 < q0 < q1
    assert all(trial_factors(t) == [t] and t**5 > n for t in axes)
    reflections = []
    labels = []
    for i,j,h in product(range(2), repeat=3):
        r, s, q = axes[i], axes[2+j], axes[4+h]
        m = r*s*q
        assert n < 3*m < 2*n and gcd(r*s,n) == 1 and q**20 > m**9 and q*q < m
        p = n-m
        fs = trial_factors(p)
        assert fs[0]**5 > n
        labels.append(len(fs) == 1)
        reflections.append(p)
    assert len(set(reflections)) == 8
    if kind == "trade":
        assert all(label == (labels[0] ^ (index.bit_count() % 2))
                   for index, label in enumerate(labels))
    else:
        assert all(label == (kind == "prime") for label in labels)
    return reflections


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="*", type=int, default=EXAMPLES)
    parser.add_argument("--list", choices=KINDS, dest="list_kind")
    args = parser.parse_args()
    for n in args.N:
        rows = source_rows(n)
        counts, first = cube_counts(n, rows, args.list_kind)
        print(f"N={n} prime={counts['prime']} composite={counts['composite']} trade={counts['trade']}")
        merged = merged_counts(rows)
        print(f"  merged q vs rs rectangles: {merged}")
        if n == FIRST_PRIME_N:
            assert counts["prime"] == 1 and first["prime"] == FIRST_PRIME_AXES
            assert tuple(verify_certificate(n, "prime", FIRST_PRIME_AXES)) == FIRST_PRIME_REFLECTIONS
        for kind, axes in first.items():
            if axes:
                print(f"  {kind}: {axes} -> {verify_certificate(n, kind, axes)}")
