"""Exact candidate counts and an explicitly heuristic main term at fixed even targets."""
import math
from collections import defaultdict
from pathlib import Path
import numpy as np


def sieve(n):
    prime = np.ones(n + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if prime[p]:
            prime[p*p::p] = False
    return prime


def int_root(n, a):
    r = int(n ** (1 / a))
    while (r + 1) ** a <= n:
        r += 1
    while r ** a > n:
        r -= 1
    return r


def singular_n(n, prime):
    # Value of 2 C_2 rounded to 15 places. This enters the diagnostic only.
    value = 2 * 0.660161815846870
    m = n
    for p in range(2, math.isqrt(n) + 1):
        if prime[p] and m % p == 0:
            if p > 2:
                value *= (p-1)/(p-2)
            while m % p == 0:
                m //= p
    if m > 2:
        value *= (m-1)/(m-2)
    return value


def grouped(rows, key):
    bins = defaultdict(lambda: [0, 0., 0.])
    for r, s, count, mean, weight in rows:
        group = bins[key(r,s)]
        group[0] += count
        group[1] += mean
        group[2] += weight
    sum_weight = sum(w for a,b,w in bins.values())
    excess = sum(max(0,a-b) for a,b,w in bins.values())
    energy_bound = math.sqrt(sum_weight * sum(max(0,a-b)**2/w for a,b,w in bins.values()))
    return len(bins), excess, energy_bound


def study(n, prime):
    low, high = n//3+1, (2*n-1)//3
    cutoff = int_root(n, 5)
    rough = np.ones(high-low+1, dtype=bool)
    for q in np.flatnonzero(prime[:cutoff+1]):
        rough[int(-low % q)::q] = False
    # m = low,...,high; the admissible prime is n-m.
    mass = int(np.count_nonzero(rough & prime[n-high:n-low+1][::-1]))
    factor_primes = np.flatnonzero(prime[:math.isqrt(high)+1])
    small = factor_primes[factor_primes>cutoff]
    singular = singular_n(n, prime)
    outside, triple = 0, 0
    distinct_by_r = defaultdict(int)
    rows = []
    for rr in small:
        r = int(rr)
        if r**3 > high:
            break
        if n%r==0:
            continue
        for ss in small:
            s = int(ss)
            if s<r:
                continue
            if r*s*s>high:
                break
            if n%s==0:
                continue
            d = r*s
            lo, hi = max(s,(low+d-1)//d), high//d
            if lo>hi:
                continue
            ts = np.flatnonzero(prime[lo:hi+1])+lo
            hits = ts[prime[n-d*ts]]
            count = len(hits)
            triple += count
            repeated = int(bool(len(hits)) and int(hits[0])==s)
            if r != s:
                distinct_by_r[r] += count-repeated
            if r==s or d**200<=n**87 or d**20>=n**13:
                outside += count
                continue
            outside += repeated
            # Heuristic for distinct s<t, with the t=s boundary handled in the exact outside.
            left, right = max(s, n/(3*d)), 2*n/(3*d)
            if left>=right:
                assert count==repeated
                continue
            # Eight midpoint panels for the two distinct linear prime conditions.
            term = sum(1/(math.log(t)*math.log(n-d*t)) for t in
                       (left+(j+0.5)*(right-left)/8 for j in range(8)))
            mean = singular*(r-1)/(r-2)*(s-1)/(s-2)*(right-left)*term/8
            rows.append((r,s,count-repeated,mean,1/d))
    assert sum(row[2] for row in rows)+outside==triple
    mean = sum(row[3] for row in rows)
    slack = .30-(outside+mean)/mass
    results = []
    for name,key in (('pair',lambda r,s:(r,s)),('dyadic',lambda r,s:(r.bit_length(),s.bit_length())),
                     ('product',lambda r,s:(r*s).bit_length()),('pooled',lambda r,s:0)):
        bins,excess,bound = grouped(rows,key)
        results.append((n,mass,triple,outside,name,bins,round(mean/mass,6),round(slack,6),
                        round(excess/mass,6),round(bound/mass,6)))
    U = singular*n/(2*math.log(n)**2)
    sum_nu = clipped = far = second = 0.
    for p in small:
        r = int(p)
        if r**3>=n:
            break
        if n%r==0:
            continue
        a = math.log(r)/math.log(n)
        nu = (2*U/3)*math.log((1-2*a)/a)/(r*(1-a))
        assert nu>0
        tau = distinct_by_r[r]
        cap = min(max(0,tau-nu),3*nu)
        sum_nu += nu
        clipped += cap
        far += max(0,tau-4*nu)
        second += cap**2/nu
    return results,(n,mass,triple,triple-sum(distinct_by_r.values()),U,sum_nu/U,
                    clipped/U,far/U,second/U,mass/U)


if __name__ == '__main__':
    targets = sorted({val for k in (20,23,25) for val in
                   (2**k,2**k+2,2**k+12,2**k+720,(2**k//2310)*2310)})
    prime = sieve(max(targets))
    out = Path(__file__).with_name('fiber_experiment.tsv')
    extra = Path(__file__).with_name('min_fiber_budget.tsv')
    with out.open('w',encoding='utf8') as f, extra.open('w',encoding='utf8') as g:
        print('N','M','T3','repeated','U','model_over_U','clipped_excess_over_U',
              'above_4_over_U','clipped_second_over_U','M_over_U',sep='\t',file=g)
        print('N','M','T3','outside','group','bins','model_over_M','budget_over_M',
              'positive_excess_over_M','rms_bound_over_M',sep='\t',file=f)
        for n in targets:
            results,tail=study(n,prime)
            print(*tail,sep='\t',file=g)
            for row in results:
                print(*row,sep='\t',file=f)
