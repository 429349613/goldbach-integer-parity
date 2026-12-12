"""Bounds from unlabeled prime-reflection column degrees in the frozen strip."""

from bisect import bisect_right
from fractions import Fraction
from functools import cache
from math import ceil, floor, gcd, isqrt
import sys

from marked_sieve_bounds import log_bounds


# Fixed comparison values chosen before computing the degree distribution.
EXAMPLES = (18012930, 2**20, 2**22, 2**24, 10000000, 10000002, 30030000)
SCALE = 10**9


def root_floor(n, exponent):
    lo, hi = 0, 1 << ((n.bit_length()+exponent-1)//exponent)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**exponent <= n:
            lo = mid
        else:
            hi = mid
    return lo


def primes_to(limit):
    prime = bytearray([1])*(limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d] = bytes((limit-d*d)//d+1)
    return prime


def survivors(first, last, small):
    flags = bytearray([1])*(last-first+1)
    for p in small:
        start = (-first) % p
        if first+start <= last:
            flags[start::p] = bytes((last-first-start)//p+1)
    return flags


def extreme_sums(degrees, number):
    ordered = sorted(degrees)
    if not 0 <= number <= len(ordered):
        raise ValueError("invalid partner count")
    return sum(ordered[:number]), sum(ordered[len(ordered)-number:])


def exposure_bounds(rows, target_exposure):
    """Fractional extremum with only an exposure total and unlabeled rows."""
    ordered = sorted((Fraction(hits, trials), trials) for hits, trials in rows if trials)
    if not 0 <= target_exposure <= sum(t for _, t in ordered):
        raise ValueError("inconsistent exposure")
    def fill(entries):
        remaining, result = target_exposure, Fraction(0)
        for rate, trials in entries:
            take = min(remaining, trials)
            result += rate*take
            remaining -= take
            if remaining == 0:
                break
        return result
    low, high = fill(ordered), fill(reversed(ordered))
    return -(-low.numerator//low.denominator), high.numerator//high.denominator


@cache
def scaled_log(n):
    power = n.bit_length()-1
    base = log_bounds(Fraction(2), 15)
    rest = log_bounds(Fraction(n, 2**power), 15)
    lo, hi = [SCALE*(power*b+r) for b, r in zip(base, rest)]
    return floor(lo), ceil(hi)


@cache
def twin_constant_bounds():
    limit = 8192
    primes = primes_to(limit)
    lo = hi = SCALE
    for p in range(3, limit+1):
        if primes[p]:
            d = (p-1)**2
            lo = lo*(d-1)//d
            hi = -(-hi*(d-1)//d)
    # The omitted product is >= 1 minus the sum of the omitted reciprocal squares.
    return Fraction(lo, SCALE)*(1-Fraction(1, limit-1)), Fraction(hi, SCALE)


def reference_bounds(n):
    value, d, local = n, 2, Fraction(1)
    while d*d <= value:
        if value % d == 0:
            if d > 2:
                local *= Fraction(d-1, d-2)
            while value % d == 0:
                value //= d
        d = 3 if d == 2 else d+2
    if value > 2:
        local *= Fraction(value-1, value-2)
    lo, hi = [local*c for c in twin_constant_bounds()]
    log_lo, log_hi = [Fraction(x, SCALE) for x in scaled_log(n)]
    return 2*lo/log_hi, 2*hi/log_lo, lo*n/log_hi**2


def weight_bounds(q, klog):
    x0, x1 = scaled_log(q)
    y0, y1 = klog
    lo = SCALE*(4*x0-y1)//(2*(x0+y1))
    hi = -(-SCALE*(4*x1-y0)//(2*(x1+y0)))
    return lo, hi


def column_geometry(n, first, last, prime, small):
    z = root_floor(n, 5)
    lower_k, upper_k = isqrt(first)+1, root_floor(last**11, 20)
    qs = [p for p in range(z+1, isqrt(last)+1) if prime[p]]
    ks = [k for k, ok in zip(range(lower_k, upper_k+1), survivors(lower_k, upper_k, small))
          if ok and gcd(k, n) == 1]
    geometry = []
    for k in ks:
        # N/3 < q*k < 2N/3 and k^(9/11) < q < k.
        bottom = max((first-1)//k, root_floor(k**9, 11))
        top = min(last//k, k-1)
        begin = bisect_right(qs, bottom)
        end = max(begin, bisect_right(qs, top))
        geometry.append((k, begin, end))
    return qs, geometry


def count(n, reference=False, diagnostics=None):
    if n < 10 or n % 2:
        raise ValueError("expected an even N >= 10")
    first, last = n//3+1, (2*n-1)//3
    prime = primes_to(last)
    z = root_floor(n, 5)
    small = [p for p in range(2, z+1) if prime[p]]
    rough = survivors(first, last, small)
    mass = sum(prime[n-first-i] for i, ok in enumerate(rough) if ok)
    qs, geometry = column_geometry(n, first, last, prime, small)
    ks = [k for k, _, _ in geometry]
    # Marginals only: neither computation reads a reflected prime indicator.
    semi_count = len(ks)-sum(prime[k] for k in ks)
    semi_exposure = sum(end-begin for k, begin, end in geometry if not prime[k])
    rows = []
    if diagnostics is not None:
        rho_lo, rho_hi, u_lo = reference_bounds(n)
        u_hi = rho_hi*n*SCALE/(2*scaled_log(n)[0])
        energy = positive_energy = Fraction(0)
        raw_square = off_diagonal = high_column_pairs = 0
        guaranteed_high_pairs = 0
    # Degree and energy pass: no prime[k] lookup or semiprime type mask.
    for k, begin, end in geometry:
        degree = sum(prime[n-q*k] for q in qs[begin:end])
        rows.append((degree, end-begin))
        if diagnostics is not None:
            l0 = l1 = d0 = d1 = diagonal = diagonal_lo = 0
            klog = scaled_log(k)
            for q in qs[begin:end]:
                low, high = weight_bounds(q, klog)
                l0 += low
                l1 += high
                if prime[n-q*k]:
                    d0 += low
                    d1 += high
                    diagonal += high**2
                    diagonal_lo += low**2
            raw_square += k*d1**2
            off_diagonal += k*(d1**2-diagonal)
            if 2*d1 > 3*rho_lo*l0:
                high_column_pairs += k*(d1**2-diagonal)
            if 2*d0 > 3*rho_hi*l1:
                guaranteed_high_pairs += k*(d0**2-diagonal_lo)
            dev_lo = (d0-rho_hi*l1)/(SCALE*u_lo)
            dev_hi = (d1-rho_lo*l0)/(SCALE*u_lo)
            energy += k*max(abs(dev_lo), abs(dev_hi))**2
            positive_energy += k*max(0, dev_hi)**2
    low, high = extreme_sums([degree for degree, _ in rows], semi_count)
    lower_exp, upper_exp = exposure_bounds(rows, semi_exposure)
    if diagnostics is not None:
        normalization = (SCALE*u_lo)**2
        diagnostics.update(energy_over_U_upper=energy, positive_over_U_upper=positive_energy,
                           raw_upper=raw_square/normalization,
                           off_diagonal_upper=off_diagonal/normalization,
                           high_column_pairs_upper=high_column_pairs/normalization,
                           high_column_pairs_lower=guaranteed_high_pairs/(SCALE*u_hi)**2)
    # Optional unmasking happens only after both bounds have already been fixed.
    actual = sum(degree for k, (degree, _) in zip(ks, rows) if not prime[k]) if reference else None
    return mass, len(ks), semi_count, (low, high), (lower_exp, upper_exp), actual


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--energy"]):
        raise SystemExit("usage: prime_partner_degrees.py [--energy]")
    print("N M columns semiprime-count count-bound exposure-bound exact max-weighted/M")
    for value in EXAMPLES:
        diagnostic = {} if sys.argv[1:] else None
        m, columns, semis, size_bounds, exp_bounds, actual = count(
            value, reference=True, diagnostics=diagnostic)
        lo = max(size_bounds[0], exp_bounds[0])
        hi = min(size_bounds[1], exp_bounds[1])
        assert lo <= actual <= hi
        print(value, m, columns, semis, size_bounds, exp_bounds, actual,
              float(Fraction(3*hi, 4*m)))
        if diagnostic is not None:
            print("  certified bounds:",
                  {k: (floor(v*10**6) if k.endswith("_lower") else ceil(v*10**6))/10**6
                   for k, v in diagnostic.items()})
