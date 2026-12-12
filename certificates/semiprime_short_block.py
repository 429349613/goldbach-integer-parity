"""Certify the extra switching credit when the two small primes form one block."""

from fractions import Fraction as Q
from math import floor

from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds


def short_block_credit(steps=256):
    start, end = Q(2, 5), Q(21, 50)
    width = (end-start)/steps
    base = 1-Q(1404395, 10**7)
    scale = 10**12
    total = 0
    for i in range(steps):
        low, high = start+i*width, start+(i+1)*width
        theta = min(1-high, (2-Q(7, 32)+3*low)/5)
        saving = max(Q(0), base-Q(1, 2)/theta)
        log_low, _ = log_bounds(5*low-1)
        total += floor(scale*saving*log_low/(high*(1-high)))
    return total*width/scale


def ratio_ceiling(extra_credit):
    single_credit = Q(117633, 10**8)
    source_mass = (1-Q(1404395, 10**7))*triple_volume_upper()
    return Q(8, 3)*(source_mass-single_credit-extra_credit)/Q(148035, 100000)


if __name__ == "__main__":
    credit = short_block_credit()
    if credit <= Q(29, 10**6) or ratio_ceiling(credit) >= Q(62662, 100000):
        raise ValueError("new box credit or ratio missed the claimed strict bound")
    print("additional unnormalized box credit >", Q(29, 10**6))
    print("old and new numerical ceilings", float(ratio_ceiling(0)),
          float(ratio_ceiling(credit)))
