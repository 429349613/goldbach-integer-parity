"""Replay the finite orientation and residue-prefix identities in the Euler model."""

from collections import defaultdict
from math import exp, isqrt, log, log1p
from random import Random


def prime_table(limit):
    table = bytearray([1]) * (limit + 1)
    table[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            start = p * p
            table[start::p] = bytes((limit - start) // p + 1)
    return table


def stage(n, modulus, table, rng):
    groups = defaultdict(list)
    for p in range(2, n // 2):
        if table[p] and table[n - p]:
            groups[p % modulus].append(p)
    changes = {}
    quartet = None
    for group in groups.values():
        for i in range(0, len(group), 2):
            sign = rng.choice((-1, 1))
            pair = group[i:i + 2]
            for p, value in zip(pair, (sign, -sign)):
                changes[p], changes[n - p] = value, -value
            if len(pair) == 2:
                p, r = pair
                quartet = (p, r, n - r, n - p)
    prefix = defaultdict(int)
    bound = 0
    for p, value in sorted(changes.items()):
        prefix[p % modulus] += value
        bound = max(bound, abs(prefix[p % modulus]))
    assert bound <= 3
    return changes, quartet, bound


def audit():
    table = prime_table(120120)
    rng = Random(7410)
    changes = {}
    # 9240 is divisible by all primes <=12, so the two small stages are disjoint.
    for n, modulus in [(12, 2), (9240, 6)]:
        local, _, prefix = stage(n, modulus, table, rng)
        assert changes.keys().isdisjoint(local)
        changes.update(local)
        for p in range(2, n // 2 + 1):
            if table[p] and table[n - p]:
                assert (1 + changes.get(p, 0)) * (1 + changes.get(n - p, 0)) == 0
        print(f"N={n}: {len(local)//2} unordered pairs, residue prefix <= {prefix}")

    local, quartet, prefix = stage(120120, 30, table, rng)
    assert quartet is not None

    def block_contribution(s):
        vals = [-log1p(-exp(-s * log(p))) for p in quartet]
        return vals[0] - vals[1] + vals[2] - vals[3]

    assert block_contribution(0.25) > block_contribution(0.75) > 0
    print(f"N=120120: {len(local)//2} unordered pairs, residue prefix <= {prefix}")
    print("Single-block real-point inequality checked; analytic identity is proved in the note.")


if __name__ == "__main__":
    audit()
