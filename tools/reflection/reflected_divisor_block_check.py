"""Exact finite checks for the reflected divisor block (standard library only)."""
from array import array
from collections import Counter
from fractions import Fraction
from math import isqrt


def least_factors(limit):
    factors = array("I", range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime] == prime:
            for multiple in range(prime * prime, limit + 1, prime):
                if factors[multiple] == multiple:
                    factors[multiple] = prime
    return factors


def distinct_factors(number, least):
    while number > 1:
        prime = least[number]
        yield prime
        while number % prime == 0:
            number //= prime


def check(n):
    least = least_factors(2 * n // 3 + 1)
    middle = [p for p in range(n // 3 + 1, (2 * n - 1) // 3 + 1)
              if least[p] == p]
    rows = [r for r in range(2, isqrt(n) + 1) if least[r] == r and n % r]
    left = {r for r in rows if n**10 < r**50 <= n**11}
    right = {s for s in rows if n**11 < s**50 <= n**12}
    cross = Counter()
    raw_gram = Counter()
    columns = {}
    pairs = set()
    reserve = set()
    for p in middle:
        m = n - p
        divisors = {r for r in distinct_factors(m, least) if r <= isqrt(n) and n % r}
        columns[p] = divisors
        assert (not divisors) == (least[m] == m)
        if not divisors:
            pairs.add(p)
        elif divisors.isdisjoint(left | right):
            reserve.add(p)
        raw_gram.update((r, s) for r in divisors for s in divisors)
        cross.update((r, s) for r in divisors & left for s in divisors & right)

    # Count the same entries independently, directly in the progression N mod rs.
    for r in left:
        for s in right:
            first = n // 3 + 1
            first += (n - first) % (r * s)
            direct = sum(least[p] == p
                         for p in range(first, (2 * n - 1) // 3 + 1, r * s))
            assert cross[r, s] == direct

    assert reserve and pairs
    extra = Fraction(len(pairs), len(reserve))
    total = 0
    cut_gram = Counter()
    compensated = Counter()
    for p in middle:
        if p in pairs:
            continue
        divs = columns[p]
        cut_gram.update((r, s) for r in divs for s in divs)
        weight = 1 + extra if p in reserve else 1
        total += weight
        for r in divs & left:
            for s in divs & right:
                compensated[r, s] += weight
    assert total == len(middle) and cut_gram == raw_gram and compensated == cross
    print(n, len(left), len(right), len(middle), len(pairs), len(reserve),
          sum(cross.values()), 1 + extra)
    return sum(cross.values())


if __name__ == "__main__":
    print("N left right primes prime_partners reserve cross_paths reserve_weight")
    counts = [check(n) for n in (300300, 1000000, 1048576, 17 * 19 * 3120, 2**21)]
    assert any(counts) and 0 in counts
