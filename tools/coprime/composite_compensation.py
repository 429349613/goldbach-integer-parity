"""Rational checks for the all-center composite certificates and the fixed witness."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys

from sympy import factorint, integer_nthroot, primerange


def constants():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "chen"))
    from central_sixth_certificate import log_bounds, SCALE as scale, buchstab_grid
    lo, hi = buchstab_grid(65536, 8*65536)
    B8_lo, B8_hi = F(lo[-1], scale), F(hi[-1], scale)
    # t = 2/(1-y) in integral_2^3 log(t-1) dt/t; all coefficients nonnegative.
    coeff = F(0)
    integral = F(0)
    for n in range(1, 25):
        if n % 2:
            coeff += F(2, n)
        integral += coeff / ((n+1)*3**(n+1))
    upper8 = 4*(1 + integral + F(1, 3**25))
    log4_lo, log4_hi = log_bounds(F(4))
    b_hi = log4_hi + F(83, 5472)
    epsilon24 = F(24)*(24-F(9, 20)*24)/factorial(10) + 1/(F(9,20)*factorial(9))
    eta = F(1,665)
    mass_floor = F(3,2)*F("1.48035")
    even_floor = (F(7,10) - eta/2)*mass_floor
    deficit8 = even_floor - b_hi*(1+upper8-B8_lo)
    deficit24 = even_floor - b_hi*(1+F("0.0001"))
    assert epsilon24 < F("0.000094") and upper8 < F("4.58889")
    assert deficit8 > F("0.0148") and deficit24 > F("0.151")
    assert even_floor/b_hi > F("1.1079")
    # Upper bound for the fraction of classes/weights that may concentrate the excess.
    assert (even_floor/b_hi - F("1.05"))/(F("4.446")-F("1.05")) > F(".017")
    assert 2*(b_hi*(1+F(".0001")) + F(".15"))/mass_floor - 1 < F(2,5)-eta
    # Integers with at least four factors on the eighth-root side.
    den = 4096
    step = F(5,24*den)
    fixed_scale = 10**12
    h3_lower_sum = 0
    for j in range(1, den+1):
        u = F(1,8) + j*step
        ratio = (1-2*u)/u
        y = (ratio-1)/(ratio+1)
        # Lower logarithm, sufficient for the decreasing-integrand right sum.
        log_lo = 2*sum(y**k/k for k in range(1,29,2))
        term = step*log_lo/(u*(1-u))
        h3_lower_sum += (term*fixed_scale).__floor__()
    h3_lo = F(h3_lower_sum, fixed_scale)
    tail_hi = B8_hi - 1 - log_bounds(F(7))[0] - h3_lo
    all_lower = 4*log_bounds(F(3))[0]*log4_lo - 4
    two_three_lower = all_lower - 4*tail_hi
    assert all_lower > F("2.09") and two_three_lower > F(".78")
    print("eighth-root composite lower, after removing 4+ (rounded down):",
          (all_lower*10**6).__floor__()/10**6, (two_three_lower*10**6).__floor__()/10**6)
    print("B(8) interval", float(B8_lo), float(B8_hi), "h3 lower", float(h3_lo))
    print("deficit lower bounds", float(deficit8), float(deficit24))


def fixed_center():
    n = 100004
    primes = list(map(int, primerange(n)))
    small = {u: tuple(primerange(2, int(integer_nthroot(n, u)[0])+1)) for u in (5, 8)}
    def rough(t, u):
        return all(t % q for q in small[u])
    # Build only positive composite witnesses; no primality test on n-t in the debit.
    witness = {}
    limit = (2*n-1)//3
    def extend(prefix, start, count):
        for i in range(start, len(primes)):
            p = primes[i]
            value = prefix*p
            if value > limit:
                break
            if count >= 2:
                witness[value] = count
            if count < 4 and value*p <= limit:
                extend(value, i, count+1)
    extend(1, len(small[8]), 1)
    mass = sum(1 for p in primes if n < 3*p < 2*n and rough(n-p, 5))
    receipts = Counter()
    residual_five = residual_seven = 0
    z = 0
    for t in range(n//3+1, (2*n+2)//3):
        if not rough(t, 5) or sum(factorint(t).values()) not in (2, 4):
            continue
        s = n-t
        if rough(s, 8):
            z += 1
            # Only accept a demonstrated two-, three- or four-factor decomposition.
            if s in witness:
                receipts[witness[s]] += 1
            elif s % 5 == 0:
                residual_five += 1
            elif s % 7 == 0:
                residual_seven += 1
    upper = 2*(z-sum(receipts.values()))-mass
    assert (mass,z,dict(receipts),upper)==(961,1841,{2:792,3:452,4:119},-5)
    print("unsigned certificate", mass,z,sorted(receipts.items()),upper)
    refined = upper - 2*(residual_five + residual_seven)
    assert (residual_five, residual_seven, refined) == (15, 2, -39)
    # A remaining composite would have at least five factors, all at least 11.
    assert 11**5 > limit
    print("disjoint addbacks on previously uncounted records:", residual_five, residual_seven, refined)


if __name__ == "__main__":
    constants()
    fixed_center()
