"""Enclose the density-limit ratio for SV-44 with a rough reflected vertex."""

from fractions import Fraction as F
from math import ceil, floor

from marked_sieve_bounds import log_bounds


SCALE = 10**15
STEPS = 32_768
LEFT, RIGHT = F(9, 20), F(1, 2)
TARGET = F(585, 10000)


def buchstab_enclosures():
    # H(u) = u*omega(u) is 1 up to u=2, then H'(u)=H(u-1)/(u-1).
    low = [SCALE] * (5*STEPS + 1)
    high = low.copy()
    for j in range(2*STEPS, 5*STEPS):
        i = j-STEPS
        low[j+1] = low[j] + low[i] // (i+1)
        high[j+1] = high[j] + (high[i+1] + i-1) // i
    return low, high


def shape_integrals(low, high, panels=2048):
    total_lo = total_hi = adaptive_lo = adaptive_hi = F(0)
    step = (RIGHT-LEFT) / panels
    for i in range(panels):
        a = LEFT + i*step
        b = a+step
        log_lo = log_bounds(4-5*b, 16)[0]
        log_hi = log_bounds(4-5*a, 16)[1]
        # Weight and c(1-c) both increase; log(4-5c) decreases.
        lo = floor(SCALE*(5*a-1)/2*log_lo/(b*(1-b)))
        hi = ceil(SCALE*(5*b-1)/2*log_hi/(a*(1-a)))
        total_lo += lo
        total_hi += hi
        adaptive_lo += lo * low[floor(2*STEPS/b)]
        adaptive_hi += hi * high[ceil(2*STEPS/a)]
    return ((total_lo*step/SCALE, total_hi*step/SCALE),
            (adaptive_lo*step/SCALE**2, adaptive_hi*step/SCALE**2))


def bounds_at(beta, mass, low, high):
    i = STEPS/beta
    return (mass[0]*low[floor(i)]/high[-1],
            mass[1]*high[ceil(i)]/low[-1])


def verify():
    low, high = buchstab_enclosures()
    mass, moving = shape_integrals(low, high)
    ratio = moving[0]*SCALE/high[-1], moving[1]*SCALE/low[-1]
    assert ratio[1] < TARGET
    print("sqrt(q) cutoff, density-limit ratio:", *(float(x) for x in ratio))
    last_fail, first_pass = None, None
    for i in range(22000, 24001):
        beta = F(i, 100_000)
        lo, hi = bounds_at(beta, mass, low, high)
        if lo > TARGET:
            last_fail = beta
        if hi < TARGET and first_pass is None:
            first_pass = beta
    assert last_fail is not None and first_pass is not None
    print("fixed exponent transition bracket:", last_fail, first_pass,
          float(last_fail), float(first_pass))
    for beta in (F(1,5), F(9,40), last_fail, first_pass, F(1,4)):
        print("beta", beta, *(float(x) for x in bounds_at(beta,mass,low,high)))


if __name__ == "__main__":
    verify()
