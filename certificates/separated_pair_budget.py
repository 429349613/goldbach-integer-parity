"""Rational bounds for the two separated groups of true SV-44 reflections.

For c = log_m(q), the intervals are L = (0.45, 0.473], Z = (0.473, 0.475),
and H = [0.475, 0.5). Endpoints do not affect their integrals. Masses below
are divided by the original denominator M. The pointwise box coefficient is
from 20261212-429349613-固定偶数三因子中段的充分条件与分母改进.md and the density-one limit I_B/H_total is from
20261203-429349613-固定带五次根试除的失效与反射因子层.md.
"""

from fractions import Fraction as Q
from math import ceil

from complementary_factor_probe import weight
from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds


def integral_upper(left, right, cells=2048):
    """Upper sum for w(c) log(4-5c)/(c(1-c)) on [left,right]."""
    width = (right - left) / cells
    scale = 10**12
    total = 0
    for i in range(cells):
        a = left + i * width
        b = a + width
        # Weight and c(1-c) increase up to 1/2, while log(4-5c) decreases.
        _, log_upper = log_bounds(4 - 5*a, 12)
        total += ceil(scale * weight(b) * log_upper / (a * (1-a)))
    return width * Q(total, scale)


def verify():
    endpoints = [Q("0.45"), Q("0.473"), Q("0.475"), Q("0.5")]
    integrals = [integral_upper(a, b) for a, b in zip(endpoints, endpoints[1:])]
    coefficient = Q("6.877") / (3 * Q("1.48035"))
    low_cap, middle_cap, high_cap = Q("0.04927"), Q("0.00417"), Q("0.04965")
    for group, integral, cap in zip("LZH", integrals, (low_cap, middle_cap, high_cap)):
        bound = coefficient * integral
        assert bound < cap, (group, bound, cap)
        print(f"{group}/M upper certificate: {bound} < {cap}")

    # If L+Z+H >= 0.0585, then L+H >= s. Thus s-high_cap <= L <= low_cap
    # and LH >= L(s-L), whose minimum on this interval is at an endpoint.
    s = Q("0.0585") - middle_cap
    assert 0 < s-high_cap <= low_cap < s
    product_floor = min((s-high_cap)*high_cap, low_cap*(s-low_cap))
    assert product_floor > Q("0.00023")
    print(f"If B/M >= 0.0585, LH/M^2 >= {product_floor} > 0.00023")

    # H_total >= 1 + log(4) + h3 by positivity of the four-factor layer.
    # triple_volume_upper adds 2^-degree to a positive partial sum for h3.
    log_four_lower, _ = log_bounds(Q(4), 36)
    h3_lower = triple_volume_upper(48) - Q(1, 2**48)
    prime_fraction_upper = sum(integrals) / (1 + log_four_lower + h3_lower)
    density_cap = Q("0.02383")
    assert prime_fraction_upper < density_cap
    # B/M tends in density to I_B/H_total. Since L+H <= B, AM-GM applies.
    density_product_cap = (density_cap / 2)**2
    assert density_product_cap == Q("0.000141967225") < product_floor
    print(f"Density-one LH/M^2 <= (0.02383/2)^2 = {density_product_cap}")


if __name__ == "__main__":
    verify()
