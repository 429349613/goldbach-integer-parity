"""Exact lower certificate for every even 10,000,000 <= N <= 12,000,000."""

from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt

import numpy as np


MOD = 998244353
LEFT, RIGHT = 10_000_000, 12_000_000


def primes_up_to(limit):
    mask = bytearray([1]) * (limit + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if mask[p]:
            mask[p*p::p] = bytes((limit-p*p)//p + 1)
    return [i for i in range(limit + 1) if mask[i]]


def root_powers(n):
    root = pow(3, (MOD-1)//n, MOD)
    assert pow(root, n//2, MOD) == MOD-1
    t = np.empty(n//2, dtype=np.int64)
    t[0] = 1
    length = 1
    while length < len(t):
        t[length:2*length] = t[:length] * pow(root, length, MOD) % MOD
        length *= 2
    return t


def transform(x, roots, inverse=False):
    # DIF forward and DIT inverse use the same bit-reversed spectral order.
    n = len(x)
    size = 2 if inverse else n
    while 2 <= size <= n:
        block = x.reshape(-1, size)
        left, right = block[:, :size//2], block[:, size//2:]
        w = roots[::n//size]
        if inverse:
            other = right * w % MOD
            right[:] = (left - other) % MOD
            left[:] = (left + other) % MOD
        else:
            difference = (left - right) % MOD
            left[:] = (left + right) % MOD
            right[:] = difference * w % MOD
        size = size*2 if inverse else size//2
    if inverse:
        x[:] = x * pow(n, -1, MOD) % MOD


def prime_row_check(n):
    # Full original window at one N. No common-interval restriction.
    primes = primes_up_to(n)
    mask = bytearray(n+1)
    for p in primes:
        mask[p] = 1
    short = primes[:bisect_right(primes,isqrt(n))]
    aligned = 0
    mod_two_main = Fraction(0)
    for a in short:
        if n%a == 0 or a**100 <= (n//4)**46 or a**100 >= (n//2)**48:
            continue
        eligible = [b for b in range(n//(4*a)+1,n//(2*a)+1)
                    if (a*b)**46 < a**100 < (a*b)**48]
        if not eligible:
            continue
        for c in short:
            if n%c == 0 or c == a or c**4 <= n:
                continue
            stop = min(eligible[-1],(n-c*c-1)//a)
            b_res = n*pow(a,-1,c) % c
            b0 = eligible[0] + (b_res-eligible[0])%c
            if b0%2 == 0:
                b0 += c
            b_count = d_count = pairs = length = 0
            for b in range(b0,stop+1,2*c):
                d = (n-a*b)//c
                first = bool(mask[b]) and n%b != 0
                second = bool(mask[d]) and n%d != 0
                b_count += first
                d_count += second
                pairs += first and second
                length += 1
            if length:
                mod_two_main += Fraction(b_count*d_count,length)
                aligned += pairs
    return aligned, mod_two_main


def exp_bounds(x):
    term = total = Fraction(1)
    for j in range(1, 91):
        term *= x/j
        total += term
    return total, total + term*x/91/(1-x/92)


def budget_certificate(counts):
    # The little sieve wheel and the lower bound log(t)>15 hold at both
    # endpoints. Taylor sums below use only exact rational arithmetic.
    assert exp_bounds(Fraction(12,5))[0] > 11
    assert exp_bounds(Fraction(51,20))[1] < 13
    assert Fraction(12,5)**3 < 15 and Fraction(51,20)**3 > 16
    assert exp_bounds(Fraction(15))[1] < LEFT//2
    assert exp_bounds(Fraction(16))[0] > RIGHT//2
    n = np.arange(LEFT,RIGHT+1,2,dtype=np.int64)
    prime = np.zeros(RIGHT//2+1,dtype=np.uint8)
    prime[primes_up_to(RIGHT//2)] = 1
    mu = {1:1}
    for p in (2,3,5,7,11):
        mu.update({d*p:-sign for d,sign in mu.items()})
    eligible = np.zeros(len(n),dtype=np.int64)
    for d,sign in mu.items():
        # Prefix counts for primes in each residue class modulo d.
        grid = np.pad(prime,(0,(-len(prime))%d)).reshape(-1,d)
        prefix = np.cumsum(grid,axis=0,dtype=np.int32)
        r = n%d
        eligible += sign*(prefix[(n//2-r)//d,r]-prefix[(n//4-r)//d,r])
    assert eligible.min() > 0
    scale = 100_000
    lower = scale*15*480*counts//(2310*eligible)
    i = int(lower.argmin())
    target = int(n[i])
    mask = [p for p in primes_up_to(target//2) if p > target//4]
    assert sum(gcd(target-p,2310) == 1 for p in mask) == eligible[i]
    print(f"weighted credit/W >= {lower[i]}/{scale}; witness N={target}, "
          f"certified records={counts[i]}, wheel count={eligible[i]}")


def factor_masks(m0,m1,t0,t1):
    primes = primes_up_to(t1//53)
    s = np.zeros((m1-m0)//2+1, dtype=np.uint8)
    t = np.zeros((t1-t0)//2+1, dtype=np.uint8)
    source_by_prime = defaultdict(list)
    other_by_prime = defaultdict(list)
    for a in primes:
        if a*a > m1:
            break
        if a**100 <= m0**46:
            continue
        for b in primes[bisect_right(primes, max(a,(m0-1)//a)):bisect_right(primes,m1//a)]:
            m = a*b
            if m**52 < b**100 < m**54:
                s[(m-m0)//2] = 1
                for p in (a,b):
                    source_by_prime[p].append(m)
    for c in primes:
        if c*c > t1:
            break
        if c**4 <= RIGHT:
            continue
        for d in primes[bisect_right(primes,max(c,(t0-1)//c)):bisect_right(primes,t1//c)]:
            t[(c*d-t0)//2] = 1
            for p in (c,d):
                if p in source_by_prime:
                    other_by_prime[p].append(c*d)
    return s,t,source_by_prime,other_by_prime


def edge_counts(m0,m1,t0,t1):
    source, other, source_factors, other_factors = factor_masks(m0,m1,t0,t1)
    result = np.zeros((RIGHT-LEFT)//2+1,dtype=np.int32)
    for offset in np.flatnonzero(source):
        m = m0 + 2*int(offset)
        # m<t is enough after enforcing gcd(m,N)=1, since m=t is never coprime.
        lo, hi = max(t0,LEFT-m,m+2), min(t1,RIGHT-m,3*m-2)
        if lo <= hi:
            result[(m+lo-LEFT)//2:(m+hi-LEFT)//2+1] += other[(lo-t0)//2:(hi-t0)//2+1]
    for p, matches in other_factors.items():
        values = np.array(sorted(matches),dtype=np.int64)
        for m in source_factors[p]:
            lo,hi = values.searchsorted([max(LEFT-m,m+2),min(RIGHT-m,3*m-2)+1])
            result[(m+values[lo:hi]-LEFT)//2] -= 1
    assert int(result.min()) >= 0
    return result


def count_interval():
    # Only odd products occur. Every selected m satisfies N/4 < m <= N/2
    # simultaneously throughout the target interval.
    m0, m1 = RIGHT//4 + 1, LEFT//2 - 1
    t0, t1 = LEFT-m1, RIGHT-m0
    s,t,source_by_prime,other_by_prime = factor_masks(m0,m1,t0,t1)
    n = 1 << (len(s)+len(t)-2).bit_length()
    assert (MOD-1) % n == 0 and int(s.sum()) < MOD
    a = np.zeros(n, dtype=np.int64)
    b = np.zeros_like(a)
    a[:len(s)], b[:len(t)] = s, t
    roots = root_powers(n)
    transform(a, roots)
    transform(b, roots)
    a[:] = a*b % MOD
    del b
    inverse_roots = np.concatenate((roots[:1], MOD-roots[:0:-1]))
    transform(a, inverse_roots, inverse=True)
    first = (LEFT-m0-t0)//2
    counts = a[first:first+(RIGHT-LEFT)//2+1]
    assert len(counts) == 1_000_001 and int(counts.max()) <= int(s.sum())
    assert int(a.sum()) == int(s.sum()) * int(t.sum())
    # Shared prime => it divides N. The disjoint m,t intervals rule out
    # sharing both distinct factors. Subtract each such collision exactly once.
    shared = np.zeros(len(counts), dtype=np.int64)
    for p, others in other_by_prime.items():
        other = np.array(sorted(others),dtype=np.int64)
        for m in source_by_prime[p]:
            lo, hi = other.searchsorted([LEFT-m,RIGHT-m+1])
            shared[(m+other[lo:hi]-LEFT)//2] += 1
    raw_counts = counts
    counts = raw_counts-shared
    assert counts.min() >= 0
    low_index = int(counts.argmin())
    # Independent SPF-free factorization of both sides at the minimum.
    trial = primes_up_to(isqrt(t1))

    def factors_2(value):
        for p in trial:
            if p*p > value:
                return None
            if value % p == 0:
                q = value//p
                if q > p and all(q%r for r in trial[:bisect_right(trial,isqrt(q))]):
                    return p, q
                return None
        return None

    target = LEFT + 2*low_index
    direct = 0
    for m in range(m0,m1+1,2):
        pair = factors_2(m)
        if pair and gcd(m,target) == 1 and m**52 < pair[1]**100 < m**54:
            other = factors_2(target-m)
            direct += int(bool(other and other[0]**4 > RIGHT))
    assert direct == counts[low_index]
    # Verify two endpoint coefficients directly on the masks as well.
    for i in (0,len(counts)-1):
        k = first+i
        lo, hi = max(0,k-len(t)+1), min(len(s)-1,k)
        assert raw_counts[i] == (s[lo:hi+1] * t[k-hi:k-lo+1][::-1]).sum()
    print(f"source={int(s.sum())} reflected={int(t.sum())} ntt={n}")
    print(f"minimum={direct} at N={target}; endpoints={counts[0]},{counts[-1]}")
    print("sha256(counts, uint32-le)="+sha256(counts.astype("<u4").tobytes()).hexdigest())
    actual, parity_projection = prime_row_check(target)
    # Recompute using factorization, now over the full window at the minimizer.
    full = 0
    for m in range((target//4+1)|1,target//2+1,2):
        if gcd(m,target) != 1:
            continue
        pair = factors_2(m)
        if pair and m**52 < pair[1]**100 < m**54:
            other = factors_2(target-m)
            full += int(bool(other and other[0]**4 > target))
    assert actual == full >= direct
    print(f"full window at minimum: actual={actual}, parity projection="
          f"{float(parity_projection):.6f}, centered={float(actual-parity_projection):.6f}")
    counts += edge_counts(LEFT//4+1,m0-2,t0,t1)
    counts += edge_counts(m1+2,RIGHT//2-1,t0,t1)
    assert counts[low_index] == full
    full_minimum = int(counts.argmin())
    n_min = LEFT+2*full_minimum
    assert prime_row_check(n_min)[0] == counts[full_minimum]
    print(f"exact full minimum={counts[full_minimum]} at N={n_min}; "
          f"endpoints={counts[0]},{counts[-1]}")
    print("sha256(full counts, uint32-le)="+sha256(counts.astype("<u4").tobytes()).hexdigest())
    budget_certificate(counts)


if __name__ == "__main__":
    count_interval()
