"""Certify product collisions for every rough, equal-size, reflection-free replacement."""
import argparse
import json
from collections import defaultdict
from itertools import combinations
from math import comb, isqrt


def factor_sieve(n):
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] != p:
            continue
        for multiple in range(p*p, n + 1, p):
            if spf[multiple] == multiple:
                spf[multiple] = p
    return spf


def minimum_pairs(total, bins):
    if not bins:
        if total:
            raise ValueError('positive total with zero bins')
        return 0
    floor, extra = divmod(total, bins)
    return bins * comb(floor, 2) + extra * floor


def rectangles(moved, spf):
    smaller_factors = defaultdict(list)
    for site in moved:
        u = spf[site]
        smaller_factors[site // u].append(u)
    shared = {}
    multiplicities = defaultdict(int)
    total = 0
    witness = None
    for v, neighbors in smaller_factors.items():
        for u0, u1 in combinations(sorted(neighbors), 2):
            previous = shared.get((u0, u1))
            total += multiplicities[u0, u1]
            multiplicities[u0, u1] += 1
            if previous is not None and witness is None:
                witness = [u0*previous, u1*v, u0*v, u1*previous]
                assert len(set(witness)) == 4 and set(witness).issubset(moved)
                assert witness[0]*witness[1] == witness[2]*witness[3]
            shared[u0, u1] = v
    return total, witness


def certify(n, roughness=None):
    if n < 16 or n % 2:
        raise ValueError('N must be even and at least 16')
    low, high = (3*n + 7)//8, 5*n//8
    y = (n.bit_length()-1)**2//2 if roughness is None else roughness
    if not 2 <= y < low or y**3 < high:
        raise ValueError('the certificate needs 2 <= y < 3N/8 and y^3 >= floor(5N/8)')
    spf = factor_sieve(n)
    sites = range(low, high + 1)
    primes = {i for i in sites if spf[i] == i}
    removed = {p for p in primes if p <= n//2 and n-p in primes}
    candidates = [x for x in sites if y < spf[x] < x]
    u_values = {spf[x] for x in candidates}
    v_values = {x // spf[x] for x in candidates}
    assert all(spf[q] == q for q in v_values)
    empty_orbits = {}
    for x in candidates:
        if x != n//2 and n-x not in primes:
            empty_orbits.setdefault(min(x, n-x), x)

    required = len(removed)
    if required > len(candidates):
        lower_bound = None
    else:
        small_pairs = comb(len(u_values), 2)
        incidences = minimum_pairs(required, len(v_values))
        lower_bound = minimum_pairs(incidences, small_pairs) if small_pairs else 0
    tested_count, witness = None, None
    if len(empty_orbits) >= required:
        added = set(list(empty_orbits.values())[:required])
        test_set = (primes - removed) | added
        assert len(test_set) == len(primes)
        assert all(spf[x] > y for x in test_set)
        assert all(n-x not in test_set for x in test_set)
        tested_count, witness = rectangles(added, spf)
        assert tested_count >= lower_bound
    return dict(N=n, window=[low, high], y=y, real_mass=len(primes),
                required=required, all_eligible_composites=len(candidates),
                empty_orbits=len(empty_orbits), smaller_labels=len(u_values),
                larger_labels=len(v_values), universal_rectangles=lower_bound,
                example_canonical_rectangles=tested_count, example_rectangle=witness)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int, nargs='+')
    parser.add_argument('--y', type=int)
    args = parser.parse_args()
    for n in args.N:
        print(json.dumps(certify(n, args.y)))
