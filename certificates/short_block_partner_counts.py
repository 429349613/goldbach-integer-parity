"""Enclose the frozen-strip pair count using only block totals from two passes."""

from collections import Counter
from math import isqrt

from prime_partner_degrees import EXAMPLES, column_geometry, primes_to, root_floor, survivors


def enclose(hits, screened, semiprimes):
    low = high = 0
    for cell, num_hits in hits.items():
        num_semi = semiprimes[cell]
        capacity = screened[cell]
        if not (0 <= num_hits <= capacity and 0 <= num_semi <= capacity):
            raise ValueError("inconsistent block marginals")
        low += max(0, num_hits + num_semi - capacity)
        high += min(num_hits, num_semi)
    return low, high


def measure(n):
    if n < 10 or n % 2:
        raise ValueError("expected an even N >= 10")
    first, last = n//3+1, (2*n-1)//3
    prime = primes_to(last)
    small = [p for p in range(2, root_floor(n, 5)+1) if prime[p]]
    qs, geometry = column_geometry(n, first, last, prime, small)
    width = isqrt((n.bit_length() - 1) ** 3)
    rough = survivors(first, last, small)

    # This pass tests the reflected primes and knows no long-factor type.
    hits = Counter()
    for k, begin, end in geometry:
        for q in qs[begin:end]:
            if prime[n-q*k]:
                hits[q, k//width] += 1

    # The second pass never inspects the reflected prime indicators.
    columns, semiprimes = Counter(), Counter()
    screened, screened_semis = Counter(), Counter()
    for k, begin, end in geometry:
        semi = not prime[k]
        for q in qs[begin:end]:
            cell = (q, k//width)
            columns[cell] += 1
            if semi:
                semiprimes[cell] += 1
            if rough[n-q*k-first]:
                screened[cell] += 1
                if semi:
                    screened_semis[cell] += 1
    basic_low, basic_high = enclose(hits, columns, semiprimes)
    low, high = enclose(hits, screened, screened_semis)
    occupied = sum(screened_semis[cell] > 0 for cell in hits)

    # Unblind only after fixing both endpoints.  This is a check, not an input.
    actual = sum(prime[n-q*k] for k, begin, end in geometry if not prime[k]
                 for q in qs[begin:end])
    mass = sum(prime[n-first-i] for i, ok in enumerate(rough) if ok)
    if not basic_low <= low <= actual <= high <= basic_high:
        raise AssertionError((n, low, actual, high))
    return (width, mass, basic_low, basic_high, low, actual, high,
            sum(screened_semis.values()), occupied)


if __name__ == "__main__":
    print("N width M unscreened_lo unscreened_hi screened_lo exact screened_hi sieve_only shared_cells")
    for n in EXAMPLES:
        print(n, *measure(n))
