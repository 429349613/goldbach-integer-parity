"""Sharp upper and lower central Goldbach counts from separate rough-set marginals."""

from collections import Counter
from math import isqrt
from random import Random

from inverse_prime_reflection import integer_root, prime_flags


def count_bounds(capacities, left, right):
    lower = upper = 0
    for cell, size in capacities.items():
        a, b = left[cell], right[cell]
        assert 0 <= a <= size and 0 <= b <= size
        lower += max(0, a + b - size)
        upper += min(a, b)
    return lower, upper


def collect(n):
    if n < 30 or n % 2:
        raise ValueError("expected an even target at least 30")
    modulus, power = 1, 0
    while modulus < n:
        modulus *= 3
        power += 1
    divisor = 3**(power // 4)
    radius = min(modulus // 4, isqrt(isqrt((modulus * divisor)**2 * modulus.bit_length()**3)))

    flags = prime_flags(n)
    rough = bytearray([1]) * (n + 1)
    rough[:2] = bytes(2)
    for p in range(2, integer_root(n, 3) + 1):
        if flags[p]:
            rough[p::p] = bytes(n // p)
    lo, hi = n // 3 + 1, n // 2 - 1

    # Each pass has access to at most one endpoint's primality.
    support = [x for x in range(lo, hi + 1) if rough[x] and rough[n-x]]
    left = [p for p in range(lo, hi + 1) if flags[p] and rough[n-p]]
    right = [n-p for p in range(n-hi, n-lo + 1) if flags[p] and rough[n-p]]
    width = radius + 1
    coordinates = {x: (x % divisor, x // width, pow(x, -1, modulus)) for x in support}
    return modulus, width, coordinates, left, right


def recover_side(positions, tables, side):
    """Propagate exact zero/full cell counts; read one side's tables only."""
    known = {}
    for _ in range(len(positions) + 1):
        before = len(known)
        for groups, counts in tables:
            for cell, members in groups.items():
                missing = [x for x in members if x not in known]
                if not missing:
                    continue
                remaining = counts[side][cell] - sum(known.get(x, 0) for x in members)
                assert 0 <= remaining <= len(missing)
                if remaining == 0 or remaining == len(missing):
                    value = int(remaining > 0)
                    known.update((x, value) for x in missing)
            if len(known) == len(positions):
                return known
        if len(known) == before:
            return known
    return known


def audit(n, table_limit=128, *, use_inverse=True):
    if table_limit < 1:
        raise ValueError("expected at least one table")
    modulus, width, coordinates, left, right = collect(n)
    uncovered = set(coordinates)
    recovered = 0
    best_lower = 0
    observations = []
    rng = Random(20261204)
    for number in range(1, table_limit + 1):
        multiplier = 1 if number == 1 else rng.randrange(1, modulus)
        while multiplier % 3 == 0:
            multiplier = rng.randrange(1, modulus)
        labels = {x: (residue, block,
                      (multiplier * (inverse if use_inverse else x) % modulus) // width)
                  for x, (residue, block, inverse) in coordinates.items()}
        capacity = Counter(labels.values())
        left_counts = Counter(labels[x] for x in left)
        right_counts = Counter(labels[z] for z in right)
        groups = {}
        for x, label in labels.items():
            groups.setdefault(label, []).append(x)
        observations.append((groups, (left_counts, right_counts)))
        low, high = count_bounds(capacity, left_counts, right_counts)
        if number == 1:
            first_bounds = (low, high)
            collisions = sum(u * (u-1) // 2 for u in capacity.values())
            assert high - low <= collisions
        best_lower = max(best_lower, low)
        isolated = {x for x in uncovered if capacity[labels[x]] == 1}
        for x in isolated:
            cell = labels[x]
            recovered += left_counts[cell] * right_counts[cell]
        uncovered.difference_update(isolated)
        if not uncovered:
            break
    gap = len(left) + len(right) - len(coordinates)
    lbits = recover_side(coordinates, observations, 0)
    rbits = recover_side(coordinates, observations, 1)
    forced = sum(lbits.get(x, 0) * rbits.get(x, 0) for x in coordinates)
    possible = sum(lbits.get(x, 1) * rbits.get(x, 1) for x in coordinates)
    return gap, *first_bounds, best_lower, number, len(uncovered), recovered, forced, possible


if __name__ == "__main__":
    print("N gap lower1 upper1 best_lower tables unresolved isolated_hits forced possible exact")
    for n in (224, 10000, 30030, 100042, 1000018):
        result = audit(n)
        gap, low, high, best, tables, unresolved, recovered, forced, possible = result
        # Independent check after the certificate has been constructed.
        flags = prime_flags(n)
        exact = sum(flags[x] * flags[n-x] for x in range(n // 3 + 1, n // 2))
        assert max(0, gap) <= low <= best <= exact <= high
        assert recovered <= exact <= recovered + unresolved
        assert recovered <= forced <= exact <= possible
        print(n, *result, exact)
    # Fixed control with the inverse replaced by the ordinary coordinate.
    assert audit(224, use_inverse=False)[-2:] == (1, 1)
