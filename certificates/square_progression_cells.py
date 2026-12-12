"""SV-44: compare raw prime occupancy of square progressions with the true pairing."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, log

from marked_sieve_bounds import log_bounds
from prime_partner_degrees import primes_to
from true_carrier_row_witness import divisors_up_to, factorize, records, score_floor, short_label


def compare(n):
    lo, hi = n//3+1, (2*n-1)//3
    prime = primes_to(hi)
    small = [p for p in range(2, isqrt(hi)+1) if prime[p] and p**5<=n]
    factors = [p for p in range(2, isqrt(hi)+1) if prime[p] and p**5>n]
    h = max(1, int(log(n)**0.5))

    @cache
    def occupied(r, digit, block):
        step = r*r
        lower = max(lo, block*step*h)
        upper = min(hi+1, (block+1)*step*h)
        residue = r*digit
        start = lower + (residue-lower) % step
        return any(prime[n-m] for m in range(start, upper, step))

    rough = covered = true = 0
    for i,r in enumerate(factors):
        if r**3 > hi:
            break
        for s in factors[i:]:
            k = r*s
            if k*s > hi:
                break
            if gcd(k,n) != 1:
                continue
            left = bisect_left(factors, max(s, (lo+k-1)//k))
            right = bisect_right(factors, min(k-1, hi//k))
            for q in factors[left:right]:
                m = k*q
                if q**20 <= m**9 or any((n-m)%d==0 for d in small):
                    continue
                seen = occupied(r,(m//r)%r,m//(r*r*h))
                hit = bool(prime[n-m])
                assert not hit or seen
                rough += 1
                covered += seen
                true += hit
    return h, rough, covered, true


def build(n, data, digit_cut, limit, cap):
    rough, base, prime_records, semis, triples, smallest = data
    chosen = [(w, r, s, q) for w, r, s, q in triples if r*s > limit]
    short = {q for _, _, _, q in chosen}

    def row(m, t):
        return t, (m // t) % t if t <= digit_cut else -1

    pools = defaultdict(list)
    for m, t, v, label in semis:
        if v > limit and label == (t if t in short else None):
            pools[row(m, t)].append(m)
    changes = Counter()
    units = 0
    for _, r, s, q in sorted(chosen, reverse=True):
        m = r*s*q
        bins = [pools[row(m, t)] for t in (r, s, q)]
        take = min(cap, *(len(pool) for pool in bins))
        if take:
            changes[m] += take
            for pool in bins:
                for _ in range(take):
                    changes[pool.pop()] -= 1
            units += take
    assert 2*units <= len(prime_records)
    changes.update(prime_records[:2*units])
    assert sum(changes.values())==0 and min(changes.values())>=-1
    divs, shorts, digits = Counter(), Counter(), Counter()
    bonus = 0
    for m, delta in changes.items():
        factors = factorize(m, smallest)
        assert not smallest[n-m] and factors[0]**5>n
        for d in divisors_up_to(factors,limit):
            divs[d]+=delta
        for t in set(factors):
            if t<=digit_cut:
                digits[t,(m//t)%t]+=delta
        q=short_label(m,factors,n)
        if q:
            shorts[q]+=delta
            if len(factors)==3:
                bonus+=delta*score_floor(m,q)
    assert not any(divs.values()) and not any(shorts.values()) and not any(digits.values())
    return units, base + bonus, 2000*rough, len(digits)


def verify_reweight():
    n = 30_030_000
    data = records(n)
    for cut, expected in ((isqrt(isqrt(n)), 67361310), (1000, 66617425)):
        units, numerator, denominator, bins = build(n,data,cut,isqrt(n//3),4)
        assert numerator == expected and denominator == 956144000
        assert 10000*(4*numerator+data[1]) > 585*5*denominator
        print("digit cutoff, added units, numerator, denominator, changed digit bins:",
              cut, units, numerator, denominator, bins)


def verify_uncovered_volume():
    cutoff = Fraction(249,1000)
    width = Fraction(1,20*1024)
    scale = 10**10
    area_sum = 0
    for i in range(1024):
        c = Fraction(9,20) + i*width
        _, upper_log = log_bounds((1-c-cutoff)/cutoff)
        upper = scale * (5*(c+width)-1) * upper_log / (2*c*(1-c))
        area_sum += -(-upper.numerator//upper.denominator)
    area = width * area_sum / scale
    bound = Fraction(6877,1000)*area/(3*Fraction(148035,100000))
    source_share = 1-area/Fraction(665219,10**7)
    assert bound < Fraction(2117,100000)
    assert source_share > Fraction(7945,10000)
    print("uncovered ratio upper, covered source share lower:", float(bound), float(source_share))


if __name__ == "__main__":
    verify_uncovered_volume()
    for n in (159842,2**20,10_000_000,18_012_930,30_030_000):
        print(n, *compare(n))
    verify_reweight()
