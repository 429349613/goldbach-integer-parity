"""Exact shape checks and rational budgets for the reflected half-log divisor sum."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod

from complementary_factor_probe import triple_strip_mass
from marked_sieve_bounds import log_bounds
from prime_partner_degrees import SCALE, scaled_log, weight_bounds
from reflection_layers import factors, least_divisors


def half_product(n, primes):
    """Return exp(log(n) * T(n)) as an exact rational number."""
    value = F(1)
    for size in range(len(primes)+1):
        for subset in combinations(primes, size):
            d = prod(subset)
            if d*d < n:
                factor = F(n, d*d)
                value = value/factor if size % 2 else value*factor
    return value


def shape_product(primes):
    n = prod(primes)
    if len(primes) == 1:
        return F(n)
    if len(primes) == 2:
        return F(min(primes)**2)
    if len(primes) == 3:
        return F(1)
    if len(primes) == 4:
        # exp(log(n) * (-T_*)) = min(min_prime^4, max(1,n^2/max_prime^4)).
        return 1/min(F(min(primes)**4), max(F(1), F(n*n,max(primes)**4)))
    raise ValueError("expected a squarefree shape with at most four primes")


def budgets():
    lo, hi = (F(2,3)*v for v in triple_strip_mass(2048))
    floor = F(148035,100000)
    ratio = F(585,10000)
    target = floor*ratio
    log4_lo, log4_hi = log_bounds(F(4),36)
    _, log85_hi = log_bounds(F(8,5),30)
    blind_lo = lo*(1+log4_lo)
    corrected_hi = hi*(1+2*log85_hi+F(3,5)*F(83,5472))
    assert blind_lo > F(10582,100000)
    assert blind_lo/ratio > F(1809,1000)
    assert (blind_lo-target)/(hi*log4_hi) > F(312,1000)
    assert 2*hi-target < F(212,100000)
    assert corrected_hi < F(86461,1000000) < target
    return target, blind_lo, 2*hi-target, corrected_hi


def check_shapes(limit=100000):
    least = least_divisors(limit)
    counts = [0]*5
    for n in range(3, limit+1, 2):
        if least[n]**5 <= n:
            continue
        fs = factors(n,least)
        if len(fs) != len(set(fs)):
            continue
        assert half_product(n,fs) == shape_product(fs)
        counts[len(fs)] += 1
    assert all(counts[1:])
    return counts[1:]


def finite_upper(n):
    """Sum the corrected half-divisor score, dropping recognized squares."""
    if n < 10 or n % 2:
        raise ValueError("expected an even N >= 10")
    first, last = n//3+1, (2*n-1)//3
    least = least_divisors(last)
    lower = upper = F(0)
    mass = 0
    for m in range(first,last+1):
        if least[m]**5 <= n:
            continue
        reflected = n-m
        mass += least[reflected] == reflected
        if least[reflected]**5 <= n:
            continue
        fs = factors(m,least)
        q = fs[-1]
        if len(fs) != 3 or q**20 <= m**9 or q*q >= m or gcd(m//q,n) != 1:
            continue
        reflected_factors = factors(reflected,least)
        if len(set(reflected_factors)) != len(reflected_factors):
            continue
        value = half_product(reflected,reflected_factors)
        if len(reflected_factors) == 4:
            value *= reflected
        assert value >= 1
        num = scaled_log(value.numerator)
        den = scaled_log(value.denominator)
        norm = scaled_log(reflected)
        w_lo, w_hi = weight_bounds(q,scaled_log(m//q))
        lower += F(w_lo*max(0,num[0]-den[1]), SCALE*norm[1])
        upper += F(w_hi*(num[1]-den[0]), SCALE*norm[0])
    return mass, lower, upper


if __name__ == "__main__":
    print("target, unweighted semiprime charge with primes (lower), needed net credit (upper), corrected reference (upper)")
    print(*(float(x) for x in budgets()))
    print("squarefree odd rough shapes checked up to 100000:", check_shapes())
    mass, lower, upper = finite_upper(159842)
    assert mass == 1483 and upper < F(585,10000)*mass
    print("N=159842 corrected score/M:", float(lower/mass),float(upper/mass))
