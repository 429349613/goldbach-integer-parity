"""Reference mass, collision threshold, and direct checks of the prime pairs."""

from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, gcd, isqrt

from marked_sieve_bounds import log_bounds
from prime_partner_degrees import EXAMPLES, primes_to, root_floor, survivors


def reference_integrals(steps=4096):
    # x is the exponent of the long partner.  All bounds are rounded outwards.
    width, scale = Q(1, 20*steps), 10**12
    j0 = j1 = c0 = c1 = 0
    for i in range(steps):
        a, b = Q(1, 2)+i*width, Q(1, 2)+(i+1)*width
        lo, _ = log_bounds(5*a-1, 16)
        _, hi = log_bounds(5*b-1, 16)
        j0 += floor(scale*lo/b)
        j1 += ceil(scale*hi/a)
        # 2 w(1-x)/(3(1-x)) decreases in x.
        f0 = (4-5*b)/(3*(1-b))
        f1 = (4-5*a)/(3*(1-a))
        c0 += floor(scale*f0*f0*(1+lo)/b)
        c1 += ceil(scale*f1*f1*(1+hi)/a)
    return tuple(width*s/scale for s in (j0, j1, c0, c1))


def supply_constants():
    log2_low, _ = log_bounds(Q(2), 24)
    lower_at_s3 = 2*log2_low/3
    upper_at_s3 = Q(2, 3)
    # Lower count surviving Q^(1/32), upper count surviving Q^(1/7).
    return 32*lower_at_s3, 7*upper_at_s3


def actual_collisions(n, cutoff=32):
    if cutoff < 1 or n < 10 or n % 2:
        raise ValueError("invalid cutoff or N")
    first, last = n//3+1, (2*n-1)//3
    prime = primes_to(last)
    z = root_floor(n, 5)
    small = [p for p in range(2, z+1) if prime[p]]
    qs = [p for p in range(z+1, isqrt(last)+1) if prime[p]]
    lower, upper = isqrt(first)+1, root_floor(last**11, 20)
    total = inherited = large = 0
    for k, allowed in zip(range(lower, upper+1), survivors(lower, upper, small)):
        if not allowed or gcd(n, k) != 1:
            continue
        begin = bisect_right(qs, max((first-1)//k, root_floor(k**9, 11)))
        end = bisect_right(qs, min(last//k, k-1))
        hits = [q for q in qs[begin:end] if prime[n-k*q]]
        common = gcd(k, n-1)
        for a, b in combinations(hits, 2):
            left, right = n-k*a-1, n-k*b-1
            extra = gcd(left//common, b-a)
            if gcd(left, right) != common*extra:
                raise ValueError("predecessor identity failed on a true pair")
            total += 1
            inherited += common > 1
            large += extra > cutoff
    return total, inherited, large


if __name__ == "__main__":
    j0, j1, c0, c1 = reference_integrals()
    threshold = Q(585, 10000)*Q(148035, 100000)
    assert Q(1628, 10000)*j1 < threshold**2
    assert Q(1314, 10000) < c0 <= c1 < Q(1316, 10000)
    lower, upper = supply_constants()
    assert lower > 3*upper and lower-upper > 10
    print("J:", float(j0), float(j1), "reference:", float(c0), float(c1))
    print("sufficient raw off-diagonal coefficient: 0.162")
    print("sieve certificates: lower > 3*upper; difference > 10")
    print("N, unordered true pairs, inherited gcd > 1, extra gcd > 32")
    for n in EXAMPLES:
        print(n, *actual_collisions(n))
