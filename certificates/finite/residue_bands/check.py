"""Exact coverage of central prime-pair counts by one or two relative bands."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt

if not __debug__:
    raise RuntimeError("verification requires assertions")

PRIMARY = (64, 512, 1024, 2048, 8192, 16384)
HOLDOUT = (128, 256, 4096, 32768)
CONTROLS = {2038: 29, 128: 2, 16384: 138, 2310: 106, 30030: 846,
            95: 0, 121: 0, 1001: 0, 1019: 0, 105: 0}
W = 30


def sieve(limit):
    mark = bytearray([1]) * (limit+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if mark[p]:
            mark[p*p::p] = bytes(limit//p-p+1)
    return mark


def count_table(limit):
    prime = sieve(limit)
    left = sum(1 << p for p in range(limit+1) if prime[p])
    right = sum(1 << (limit-p) for p in range(limit+1) if prime[p])

    def ordered(n):
        # The bit for p in right >> (limit-n) tests n-p.
        hits = left & (right >> (limit-n))
        lo, hi = n//4+1, (3*n-1)//4
        count = (hits >> lo & ((1 << (hi-lo+1))-1)).bit_count()
        assert count % 2 == (n % 2 == 0 and prime[n//2])
        return count

    for n, truth in CONTROLS.items():
        assert ordered(n) == truth
        assert sum(prime[p] * prime[n-p] for p in range(n)
                   if n < 4*p < 3*n) == truth
        if n % 2:
            assert sum(prime[p] * prime[n-p] for p in range(n)) == 2*(n == 105)
    return ordered


def optimum(values, levels):
    # A band beginning at v is [v, 11v/9]. Keep duplicates and discard zero.
    v = sorted(a for a in values if a > 0)
    m = len(v)
    end = []
    j = 0
    for x in v:
        while j < m and 9*v[j] <= 11*x:
            j += 1
        end.append(j)
    prev = [0]*(m+1)
    for _ in range(levels):
        curr = [0]*(m+1)
        for i in reversed(range(m)):
            curr[i] = max(curr[i+1], end[i]-i + prev[end[i]])
        prev = curr
    return prev[0]


def brute(values, levels):
    # Independent upper-end anchoring. Enumerate unions on small inputs.
    masks = {0}
    for x in values:
        if x > 0:
            masks.add(sum(1 << i for i, y in enumerate(values)
                          if 9*x <= 11*y and y <= x))
    if levels == 1:
        return max(m.bit_count() for m in masks)
    assert levels == 2
    return max((a | b).bit_count() for a, b in combinations_with_replacement(masks, 2))


def dual(values, k, t):
    """Exhibit a subset in which every band hits at most t entries."""
    v = sorted(x for x in values if x > 0)
    if not t:
        return len(v)
    kept = []
    for x in v:
        if len(kept) < t or 9*x > 11*kept[-t]:
            kept.append(x)
    assert all(9*y > 11*x for x, y in zip(kept, kept[t:]))
    return len(v) - len(kept) + k*t


def prefix():
    """Weighted optimum for the first five primes outside W."""
    law = [(Fraction(1), 1)]
    denom = 1
    for p in (7, 11, 13, 17, 19):
        law = [(x*factor, mass*mult) for x, mass in law
               for factor, mult in ((1, p-1), (Fraction(p-1, p-2), 1))]
        denom *= p
    assert sum(m for _, m in law) == denom

    def band(a, closed=True):
        return sum(1 << i for i, (x, _) in enumerate(law)
                   if a <= x and (9*x <= 11*a if closed else 9*x < 11*a))

    def mass(mask):
        return sum(v for i, (_, v) in enumerate(law) if mask >> i & 1)

    masks = {band(a) for a, _ in law}
    one = max(map(mass, masks))
    two = max(mass(a | b) for a, b in combinations_with_replacement(masks, 2))
    assert 0 < one < two < denom
    assert (one, two, denom) == (311352, 323288, 323323)
    assert mass(band(1)) == one
    assert mass(band(1) | band(Fraction(1152, 935))) == two
    opened = {band(a, False) for a, _ in law}
    assert max(mass(a | b) for a, b in combinations_with_replacement(opened, 2)) == two-12
    return Fraction(one, denom), Fraction(two, denom)


def check_local():
    # Count ordered unit residues adding to a, then compare equal sums.
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        hist = [0]*p
        for x in range(1, p):
            for y in range(1, p):
                hist[(x+y) % p] += 1
        local = [Fraction(p*c, (p-1)**2) for c in hist]
        assert local[0] == Fraction(p, p-1)
        assert all(v == 1-Fraction(1, (p-1)**2) for v in local[1:])
        assert sum(local) == p
        squares = sum(a*a for a in local) / p
        assert squares == 1 + Fraction(1, (p-1)**3)
        triples = sum((x+y-z) % p != 0 for x in range(1, p)
                      for y in range(1, p) for z in range(1, p))
        assert squares == Fraction(p*triples, (p-1)**4)


def window(X, ordered):
    classes = [[] for _ in range(W)]
    for n in range(X+2, 2*X+1, 2):
        classes[n % W].append(Fraction(ordered(n), n))
    assert sum(map(len, classes)) == X//2
    if X == 128:
        # The four preselected centres in class 8 modulo 30.
        row = classes[8]
        assert row == [Fraction(3, 158), Fraction(1, 47),
                       Fraction(7, 218), Fraction(3, 124)]
        assert len(set(row)) == 4 and all(9*x != 11*y for x in row for y in row)
        assert (optimum(row, 1), optimum(row, 2)) == (2, 3)
    counts = []
    previous = [0]*W
    for k in (1, 2):
        hits = [optimum(row, k) for row in classes]
        for row, h, old in zip(classes, hits, previous):
            assert dual(row, k, h-old) == h
        if X <= 1024:
            assert hits == [brute(row, k) for row in classes]
        counts.append(sum(hits))
        previous = hits
    assert 0 <= counts[0] <= counts[1] <= X//2
    zeros = sum(row.count(0) for row in classes)
    return (X//2, zeros, *counts)


def controls():
    for values, answers in (([0, 0], (0, 0)), ([0, 9, 9, 11, 11, 12], (4, 5)),
                            ([9, 11, 11, 13, 15], (3, 5)),
                            ([9, 11+Fraction(1, 10**30)], (1, 2))):
        for k, value in enumerate(answers, 1):
            assert optimum(values, k) == brute(values, k) == value


EXPECTED = {
    64: (32, 0, 23, 31),
    512: (256, 0, 151, 225),
    1024: (512, 0, 293, 458),
    2048: (1024, 0, 621, 923),
    8192: (4096, 0, 2781, 3903),
    16384: (8192, 0, 5944, 7936),
    128: (64, 0, 41, 61),
    256: (128, 0, 68, 104),
    4096: (2048, 0, 1328, 1928),
    32768: (16384, 0, 12336, 16007),
}


if __name__ == "__main__":
    check_local()
    controls()
    print("Prefix", prefix())
    ordered = count_table(2*max(PRIMARY+HOLDOUT))
    for X in PRIMARY+HOLDOUT:
        result = window(X, ordered)
        assert result == EXPECTED[X], (X, result)
        print(X, result)
