"""Directed bounds for trimming the prime-modulus interval.

Z here uses the explicit upper bound log(b/a)^2 / (2*(1-2*b)) for the
omitted three-factor volume.  All analytic inputs to the budget are separate.
"""

from fractions import Fraction

from central_sixth_certificate import SCALE, buchstab_grid, log_bounds, print_interval
from rough_prime_modulus_bias import bias_interval


def certified_margins(mesh, low, high, b, level):
    a, c, half = Fraction(1, 5), Fraction(99, 200), Fraction(1, 2)
    assert a < b < c < half
    k = 2 / level
    denominator_lo, denominator_hi = (k * x for x in log_bounds(level / a - 1))
    assert denominator_lo > 0

    # w(a)-w(b)+w(c) combines into one logarithm with argument >1.
    v2_lo, v2_hi = log_bounds((1 - a) * b * (1 - c) / (a * (1 - b) * c))
    log_ba_lo, log_ba_hi = log_bounds(b / a)
    v3_bound_lo = log_ba_lo**2 / (2 * (1 - 2 * b))
    v3_bound_hi = log_ba_hi**2 / (2 * (1 - 2 * b))
    log_cb_lo, log_cb_hi = log_bounds(c / b)
    bias_lo, bias_hi = bias_interval(low, high, mesh, b, c)
    base_lo, base_hi = 1 - log_cb_hi - bias_hi, 1 - log_cb_lo - bias_lo
    trimmed = (
        base_lo - k * (v2_hi + v3_bound_hi) / denominator_lo,
        base_hi - k * (v2_lo + v3_bound_lo) / denominator_hi,
    )

    # Direct endpoint estimate. The upper-edge integral before multiplication
    # by k is H(5)*(D(c,1/2)+log((1/2)/c)), with H(u)=u*omega(u).
    left_lo, left_hi = log_bounds(b * (half - a) / (a * (half - b)))
    right_bias_lo, right_bias_hi = bias_interval(low, high, mesh, c, half)
    right_log_lo, right_log_hi = log_bounds(half / c)
    right_lo = Fraction(low[5 * mesh], SCALE) * (right_bias_lo + right_log_lo)
    right_hi = Fraction(high[5 * mesh], SCALE) * (right_bias_hi + right_log_hi)
    assert right_lo > 0
    direct = (
        base_lo - (4 * left_hi + k * right_hi) / denominator_lo,
        base_hi - (4 * left_lo + k * right_lo) / denominator_hi,
    )
    return trimmed, direct


def verify_ratio_floor(mesh, low, high):
    """Verify omega(5*(1-t))/omega(5) >= 0.99 throughout [1/5,1/2]."""
    assert mesh % 2 == 0
    # At u in [i/M,(i+1)/M], monotonicity of H gives omega(u)>=M*H(i/M)/(i+1).
    # Include both endpoint cells. The common integer scale cancels.
    denominator = 99 * high[5 * mesh]
    return all(500 * mesh * low[i] >= denominator * (i + 1)
               for i in range(5 * mesh // 2, 4 * mesh))


def adaptive_margin(level, h, bias):
    """Enclose the margin with the verified ratio floor and e=1/50."""
    e = Fraction(1, 50)
    mu_lo, mu_hi = log_bounds(Fraction(5, 2))
    level_lo, level_hi = (2 / level * v for v in log_bounds(5 * level - 1))
    assert level_lo > 0 and h > 0
    cost = 2 * h + Fraction(3, 2) * h**2 + Fraction(2, 3) * h**3
    intercept = 1 + (Fraction(99, 100) + e) * h
    return (
        intercept - (1 + e) * mu_hi - bias[1] - 4 * cost / level_lo,
        intercept - (1 + e) * mu_lo - bias[0] - 4 * cost / level_hi,
    )


if __name__ == "__main__":
    mesh = 400_000
    low, high = buchstab_grid(mesh, 5 * mesh)
    for b, level, target in [
        (Fraction(41, 200), Fraction(11, 20), Fraction(24, 1000)),
        (Fraction(203, 1000), Fraction(1, 2), Fraction(10, 1000)),
    ]:
        trimmed, direct = certified_margins(mesh, low, high, b, level)
        assert trimmed[0] > target
        print_interval(f"trimmed Z(b={b}, level={level})", *trimmed)
        if level == Fraction(11, 20):
            assert direct[1] < 0
            print_interval("direct endpoints, same band and level", *direct)

    assert verify_ratio_floor(mesh, low, high)
    print("omega(5*(1-t))/omega(5) >= 99/100 throughout [1/5,1/2]")
    bias = bias_interval(low, high, mesh, Fraction(1, 5), Fraction(1, 2))
    for level, h, target in [
        (Fraction(11, 20), Fraction(2, 100), Fraction(4, 1000)),
        (Fraction(1, 2), Fraction(15, 1000), Fraction(4, 1000)),
        (Fraction(11, 20), Fraction(21, 1000), Fraction(1, 1000)),
    ]:
        margin = adaptive_margin(level, h, bias)
        assert margin[0] > target
        print_interval(f"adaptive margin (level={level}, h={h})", *margin)
