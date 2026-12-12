"""Outward bounds for the frozen strip and an independently factorized witness."""

from fractions import Fraction as F
from math import gcd, isqrt

from complementary_factor_probe import triple_strip_mass
from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds
from prime_partner_degrees import SCALE, scaled_log, weight_bounds


def constants():
    ib_lo, ib_hi = triple_strip_mass(2048)
    h2_lo, h2_hi = log_bounds(F(4), 36)
    h3_hi = triple_volume_upper(48)
    h3_lo = h3_hi - F(1, 2**48)
    h4_hi = F(83, 5472)
    total_lo = 1+h2_lo+h3_lo
    total_hi = 1+h2_hi+h3_hi+h4_hi
    return {
        "screened": (ib_lo, ib_hi),
        "prime": (ib_lo/total_hi, ib_hi/total_lo),
        "semiprime": (ib_lo*h2_lo/total_hi, ib_hi*h2_hi/total_lo),
        "delete triples only": (ib_lo*(1+h2_lo)/total_hi,
                                ib_hi*(1+h2_hi+h4_hi)/total_lo),
        "delete four-factor only": (ib_lo*(1+h2_lo+h3_lo)/total_hi, ib_hi),
    }


def least_divisors(limit):
    least = list(range(limit+1))
    for d in range(2, isqrt(limit)+1):
        if least[d] == d:
            for n in range(d*d, limit+1, d):
                if least[n] == n:
                    least[n] = d
    return least


def factors(value, least):
    out = []
    while value > 1:
        d = least[value]
        out.append(d)
        value //= d
    return out


def witness(n):
    if n < 10 or n % 2:
        raise ValueError("expected an even integer >= 10")
    first, last = n//3+1, (2*n-1)//3
    least = least_divisors(last)
    mass = 0
    records = [[0, 0, 0] for _ in range(5)]
    for m in range(first, last+1):
        if least[m]**5 <= n:
            continue
        p = n-m
        if least[p] == p:
            mass += 1
        if least[p]**5 <= n:
            continue
        fs = factors(m, least)
        if len(fs) != 3:
            continue
        q = fs[-1]
        k = m//q
        if q**20 <= m**9 or q*q >= m or gcd(k, n) != 1:
            continue
        lo, hi = weight_bounds(q, scaled_log(k))
        row = records[len(factors(p, least))]
        row[0] += 1
        row[1] += lo
        row[2] += hi
    return mass, records[1:]


if __name__ == "__main__":
    limits = constants()
    target = F(585, 10000)
    assert limits["screened"][0] > F(665, 10000)
    assert limits["prime"][1] < F(24, 1000)
    assert limits["delete triples only"][1] < target
    assert limits["delete four-factor only"][0] > target
    for name, (lo, hi) in limits.items():
        print(name, float(lo), float(hi))
    n = 159842
    mass, rows = witness(n)
    assert mass == 1483 and rows[0][0] == 44 and sum(r[0] for r in rows) == 127
    assert rows[0][2] < SCALE*mass*target < sum(r[1] for r in rows)
    print(n, mass, "counts by Omega", [r[0] for r in rows])
    for name, data in (("prime", [rows[0]]), ("screened", rows)):
        print(name, float(F(sum(r[1] for r in data), SCALE*mass)),
              float(F(sum(r[2] for r in data), SCALE*mass)))
