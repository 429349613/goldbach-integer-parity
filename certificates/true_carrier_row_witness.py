"""Integer witnesses on central actual prime reflections for N=30,030,000."""

from collections import Counter, defaultdict
from math import gcd, isqrt

import numpy as np

from prime_partner_degrees import primes_to


def factorize(m, smallest):
    result = []
    while smallest[m]:
        r = int(smallest[m])
        result.append(r)
        m //= r
    return tuple(result + [m])


def short_label(m, factors, n):
    return next((q for q in factors if q**20 > m**9 and q*q < m
                 and gcd(m//q, n) == 1), None)


def score_floor(m, q):
    """Return 2000 times a rational lower bound for the physical weight."""
    left, right = 450, 500
    power = q**1000
    assert m**left < power < m**right
    while right-left > 1:
        middle = (right+left)//2
        if m**middle <= power:
            left = middle
        else:
            right = middle
    return 5*left-1000


def records(n):
    first, last = n//3+1, (2*n-1)//3
    primes = primes_to(last)
    smallest = np.zeros(last+1, dtype=np.int32)
    for r in range(isqrt(last), 1, -1):
        if primes[r]:
            smallest[r*r::r] = r
    rough_count, base_score = 0, 0
    doubles, semis, triples = [], [], []
    for p in range(first | 1, last+1, 2):
        if not primes[p]:
            continue
        m = n-p
        factors = factorize(m, smallest)
        if factors[0]**5 <= n:
            continue
        rough_count += 1
        if len(factors) == 1:
            doubles.append(m)
        elif len(factors) == 2:
            semis.append((m, *factors, short_label(m, factors, n)))
        elif len(factors) == 3:
            q = short_label(m, factors, n)
            if q is not None:
                score = score_floor(m, q)
                base_score += score
                if len(set(factors)) == 3:
                    assert q == factors[-1]
                    triples.append((score, *factors))
    return rough_count, base_score, doubles, semis, triples, smallest


def divisors_up_to(factors, limit):
    values = {1}
    for prime in factors:
        values.update([v*prime for v in values if v*prime <= limit])
    return values


def check(n, limit, cap, keep_short_rows, data):
    rough_count, base_score, doubles, semis, triples, smallest = data
    candidates = [(w, r, s, q) for w, r, s, q in triples if r*s > limit]
    short = {q for _, _, _, q in candidates}
    assert all(r not in short and s not in short for _, r, s, _ in candidates)
    pools = defaultdict(list)
    for m, r, t, label in semis:
        if t > limit and (not keep_short_rows or label == (r if r in short else None)):
            pools[r].append(m)
    changes = Counter()
    bonus = units = 0
    for score, r, s, q in sorted(candidates, reverse=True):
        count = min(cap, len(pools[r]), len(pools[s]), len(pools[q]))
        if count:
            changes[r*s*q] += count
            for v in (r, s, q):
                for _ in range(count):
                    changes[pools[v].pop()] -= 1
            bonus += count*score
            units += count
    assert 2*units <= len(doubles)
    changes.update(doubles[:2*units])
    assert min(changes.values()) >= -1 and sum(changes.values()) == 0

    delta_rows, delta_short = Counter(), Counter()
    checked_bonus = 0
    for m, delta in changes.items():
        factors = factorize(m, smallest)
        assert factors[0]**5 > n and not smallest[n-m]
        for d in divisors_up_to(factors, limit):
            delta_rows[d] += delta
        q = short_label(m, factors, n)
        if q is not None:
            delta_short[q] += delta
            if len(factors) == 3:
                checked_bonus += delta*score_floor(m, q)
    assert all(v == 0 for v in delta_rows.values())
    if keep_short_rows:
        assert all(v == 0 for v in delta_short.values())
    assert checked_bonus == bonus
    assert 10000*(base_score+bonus) > 585*2000*rough_count
    return len(candidates), units, bonus


if __name__ == "__main__":
    n = 30_030_000
    data = records(n)
    assert (data[0], data[1], len(data[2])) == (478072, 17290325, 188288)
    for limit, cap, keep, expected in (
        (isqrt(n), 800, False, (7678, 29229, 38891100)),
        (isqrt(n//3), 4, True, (12210, 36388, 50145380)),
    ):
        result = check(n, limit, cap, keep, data)
        assert result == expected
        print(n, limit, result, (data[1]+result[2])/(2000*data[0]))
