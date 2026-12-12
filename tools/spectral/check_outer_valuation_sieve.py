"""Finite, exact signed outer sums. Use --histogram to print the valuation bins.

The inner weight is a prime's bit length times a symmetric integer window.
The outer weight is bit_length(n), common to primes, powers and composites.
The finite test gives no asymptotic or spectral estimate.
"""

import argparse
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

from check_reflected_prime_shifts import primes_up_to


SMALL = (2, 3, 5, 7, 11)


def central_rows(n):
    target = [0] * n
    for p in primes_up_to(5*n//8):
        if 8*p >= 3*n and gcd(p, n) == 1:
            target[p] = p.bit_length() * (8*p-3*n) * (5*n-8*p)
    rows = [target[r]-target[-r % n] for r in range(n)]
    assert sum(rows) == 0
    assert all(rows[r] == -rows[-r % n] for r in range(n))
    assert all(rows[r] == 0 for r in range(n) if gcd(r, n) != 1)
    return rows


def smooth_numbers(limit):
    values = [1]
    for p in SMALL:
        previous = values.copy()
        power = p
        while power <= limit:
            values.extend(power*v for v in previous if power*v <= limit)
            power *= p
    return sorted(values)


def small_part(n):
    remainder = n
    for p in SMALL:
        while remainder % p == 0:
            remainder //= p
    return n//remainder


def sign(x):
    return (x > 0) - (x < 0)


def direct_histogram(n, end, rows, primes, powers):
    bins, kinds = Counter(), Counter()
    for r, inner in enumerate(rows):
        if not inner:
            continue
        for x in range(n+r, end+1, n):
            mode = small_part(x)  # encodes the entire valuation vector uniquely
            signed = inner*x.bit_length()
            bins[mode] += signed
            if mode == 1:
                kind = "prime" if x in primes else "power" if x in powers else "composite"
                kinds[kind] += signed
    return bins, kinds


def divisor_row(e, n, end, rows):
    """Sum over x=e*k by dyadic slabs, removing periods only at constant weight."""
    if gcd(e, n) != 1:
        return 0
    result = 0
    for bits in range(n.bit_length(), end.bit_length()+1):
        low, high = max(n, 1 << (bits-1)), min(end, (1 << bits)-1)
        first, last = (low+e-1)//e, high//e
        # When (e,N)=1, k -> e*k mod N permutes a whole period.
        length = max(0, last-first+1) % n
        result += bits*sum(rows[(e*k) % n] for k in range(first, first+length))
    return result


def squarefree_terms(primes):
    """Pairs (d, mu(d)) for all squarefree products of a given set."""
    terms = [(1, 1)]
    for p in primes:
        terms += [(p*d, -mu) for d, mu in terms]
    return terms


def audit(n, end, rows, primes, powers, show_histogram):
    bins, kinds = direct_histogram(n, end, rows, primes, powers)
    smooth = smooth_numbers(end)
    div = {e: divisor_row(e, n, end, rows) for e in smooth}
    masks = squarefree_terms(SMALL)
    supports = {e: tuple(p for p in SMALL if e % p == 0) for e in smooth}
    # Recover each exact bin, including all zero bins, from independently
    # computed divisibility rows. get(...,0) covers multiples above the cut.
    for e in smooth:
        assert bins[e] == sum(mu*div.get(e*d, 0) for d, mu in masks)
        if gcd(e,n) != 1:
            assert div[e] == bins[e] == 0
    assert sum(bins.values()) == div[1]
    assert bins[1] == kinds["prime"] + kinds["composite"] + kinds["power"]

    bool_bins = Counter()
    for e, mass in bins.items():
        bool_bins[supports[e]] += mass
    tv = sum(abs(v) for v in bins.values())
    bool_tv = sum(abs(v) for v in bool_bins.values())
    assert bool_tv <= tv

    def test(F, expected):
        # Integer-divisor Möbius coefficients for |F| <= 1; they reduce to
        # the Boolean subset coefficients when F depends only on support.
        direct = sum(mass*F(e) for e, mass in bins.items())
        via_divisors = 0
        for e in smooth:
            terms = squarefree_terms(supports[e])
            a = sum(mu*F(e//d) for d,mu in terms)
            assert abs(a) <= 2**len(supports[e])
            via_divisors += a*div[e]
        assert expected == direct == via_divisors

    test(lambda e: sign(bins[e]), tv)
    boolean_sign = lambda e: sign(bool_bins[supports[e]])
    test(boolean_sign, bool_tv)
    # Boolean inversion uses only the squarefree divisor rows.
    boolean_sum = 0
    for e,_ in masks:
        coeff = sum(mu*boolean_sign(e//d) for d,mu in squarefree_terms(supports[e]))
        assert abs(coeff) <= 2**len(supports[e])
        boolean_sum += coeff*div[e]
    assert boolean_sum == bool_tv
    test(lambda e: int(e == 1), kinds["prime"]+kinds["composite"]+kinds["power"])
    # Two independent ways to select a record for every unordered pair of
    # distinct small prime divisors, with no multiplicity for high valuations.
    pair_total = sum(div[p*q] for p,q in combinations(SMALL,2))
    direct_pairs = sum(mass*(len(s)*(len(s)-1)//2) for s,mass in bool_bins.items())
    assert pair_total == direct_pairs
    test(lambda e: int(len(supports[e]) >= 2),
         sum(mass for s,mass in bool_bins.items() if len(s) >= 2))

    print(f"N={n}, outer=[{n},{end}], nonunit small primes="
          f"{tuple(p for p in SMALL if n % p == 0)}, divisors checked={len(smooth)}")
    print(f"  nonzero exact bins={sum(v != 0 for v in bins.values())}, "
          f"TV=sign test=divisor sum={tv}, Boolean TV={bool_tv}")
    print(f"  rough net={bins[1]}: prime={kinds['prime']}, "
          f"ordinary composite={kinds['composite']}, higher prime power={kinds['power']}; "
          f"distinct-prime-pair net={pair_total}")
    if show_histogram:
        # Entries absent from this sparse display are exactly zero.
        print("  nonzero signed exact bins (small-prime part, net):",
              sorted((e,v) for e,v in bins.items() if v))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--histogram", action="store_true")
    args = parser.parse_args()
    for n in (30026, 30030):
        cuts = (9*n+n//2, 32*n+5*n//8-29)
        rows = central_rows(n)
        primes = set(primes_up_to(max(cuts)))
        powers = set()
        for p in primes:
            if p > isqrt(max(cuts)):
                continue
            x = p*p
            while x <= max(cuts):
                powers.add(x)
                x *= p
        assert not powers.intersection(primes)
        # Verify cancellation on an actual full period starting off the grid,
        # including modules which are not units. Partial periods remain in the cuts.
        for e in (1,2,3,5,7,11,25,27,35,77,121):
            start = 17
            period = n//gcd(e,n)
            assert sum(rows[e*k % n] for k in range(start, start+period)) == 0
        for end in cuts:
            audit(n, end, rows, primes, powers, args.histogram)


if __name__ == "__main__":
    main()
