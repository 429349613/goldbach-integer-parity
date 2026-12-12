"""Complementary prime/semiprime divisor probe at exponent 11/20."""

from fractions import Fraction as Q
from itertools import combinations

from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds


CUTOFF = Q(11, 20)
ROUGH = Q(1, 5)


def weight(t):
    return (5*t-1)/2


def probe(exponents, cutoff=CUTOFF):
    if sum(exponents) != 1 or min(exponents) < ROUGH:
        raise ValueError("outside the rough simplex")
    singles = sum((weight(t) for t in exponents if t <= 1-cutoff), Q(0))
    pairs = sum((weight(1-x-y) for x, y in combinations(exponents, 2)
                 if x+y < cutoff), Q(0))
    return singles+pairs


def endpoint_lower_bounds():
    # Integral of w(t)/(t(1-t)) for 1/5 <= t <= 9/20.
    log4_low, _ = log_bounds(Q(4), 36)
    log_ratio_low, _ = log_bounds(Q(9, 4), 28)
    _, log_complement_high = log_bounds(Q(16, 11), 28)
    semiprime_cost = (-log_ratio_low + 4*log_complement_high)/2
    even = 3*log4_low - 10*semiprime_cost - 47*Q(83, 5472)
    odd = 3 - 7*triple_volume_upper()
    return odd, even


def separate_single_prime_upper_main_lower():
    """Lower bound on the cost of a *method*, not on an actual number of primes."""
    d = Q(5708, 10000)
    a, b = ROUGH, 1-CUTOFF
    # Integrate (5t-1)/(2t(d-t)) by partial fractions.
    _, first_hi = log_bounds(b/a, 28)
    second_lo, _ = log_bounds((d-a)/(d-b), 28)
    return Q(2, 3)*(-first_hi/d + (5-1/d)*second_lo)


def triple_strip_mass(steps=256):
    """Bounds for the switched density of triples with 9/20 < max(t_i) < 1/2."""
    low, high = Q(0), Q(0)
    width = (CUTOFF-Q(1, 2))/steps
    unit = 10**12
    for i in range(steps):
        a, b = Q(1, 2)+i*width, Q(1, 2)+(i+1)*width
        log_lo, _ = log_bounds(5*a-1)
        _, log_hi = log_bounds(5*b-1)
        val_lo = unit*weight(1-b)*log_lo/(a*(1-a))
        val_hi = unit*weight(1-a)*log_hi/(b*(1-b))
        low += val_lo.numerator//val_lo.denominator
        high += -(-val_hi.numerator//val_hi.denominator)
    return low*width/unit, high*width/unit


def half_level_separate_payment_ceiling():
    ratio = Q(6877, 1000)/(3*Q(148035, 100000))
    log4_lo, log4_hi = log_bounds(Q(4), 36)
    # Below t=.47 every transferred tag loses money against the uniform envelope.
    if ratio*log4_lo*log_bounds(Q(33, 20), 24)[0] <= 1:
        raise ValueError("sign cutoff failed")
    if 1-ratio*log4_lo*log_bounds(Q(3, 2), 24)[0] >= Q(15, 100):
        raise ValueError("last interval gain too large")
    # Ignore all four-layer detector charges; this favors the proposed shortcut.
    _, log_5_2_hi = log_bounds(Q(5, 2), 28)
    log_8_5_lo, _ = log_bounds(Q(8, 5), 28)
    singleton_lower = (-log_5_2_hi+4*log_8_5_lo)/2
    baseline = 3*(log4_hi+Q(83, 5472))-10*singleton_lower
    gain = 10*Q(3, 100)*Q(3, 4)*Q(15, 100)/Q(24, 100)
    return baseline+gain


if __name__ == "__main__":
    odd, even = endpoint_lower_bounds()
    if odd <= Q(15735, 100000) or even <= Q(67, 10000):
        raise ValueError("endpoint certificate failed")
    if separate_single_prime_upper_main_lower() <= Q(14813, 10000):
        raise ValueError("separate-row cost certificate failed")
    lo, hi = triple_strip_mass()
    ratio = Q(6877, 1000)/(3*Q(148035, 100000))
    i3_low = triple_volume_upper()-Q(1, 2**32)
    if not (Q(102, 1000) < ratio*lo <= ratio*hi < Q(104, 1000)):
        raise ValueError("triple strip cost")
    if Q(3, 10)-(i3_low-hi)/(1+i3_low) >= Q(59, 1000):
        raise ValueError("odd endpoint headroom")
    if half_level_separate_payment_ceiling() >= -Q(47, 100):
        raise ValueError("half-level partial payment obstruction failed")
    print("cutoff 11/20: odd > 0.15735, even > 0.0067")
    print("upper-sieve main term for singleton rows alone > 1.4813 U")
    print("triple strip: uniform switching main term between 0.102 and 0.104 M;"
          " odd model permits a separate payment below 0.059 M")
    print("any partial shift on [0.4,0.5] charged at this switching rate:"
          " even model score < -0.47")
