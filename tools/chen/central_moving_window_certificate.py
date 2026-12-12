"""Directed rational bounds for the localized rough Chen counts."""

from fractions import Fraction

from central_sixth_certificate import SCALE, buchstab_grid, log_bounds, print_interval


def localized_bound(a, d_lower, d_switch, max_small_factor=Fraction(1, 2)):
    """Bound the normalized main term with a < log_N(r) <= max_small_factor."""
    # Make the endpoint 1/a an exact grid point in the Buchstab recurrence.
    grid = ((131072 + a.numerator - 1) // a.numerator) * a.numerator
    end = grid * a.denominator // a.numerator
    assert Fraction(end, grid) == 1 / a
    low, high = buchstab_grid(grid, end)
    log_pair_lo, log_pair_hi = log_bounds((1 - a) / a)
    high_types_lo = Fraction(low[-1], SCALE) - 1 - log_pair_hi
    high_types_hi = Fraction(high[-1], SCALE) - 1 - log_pair_lo
    edge_lo, edge_hi = log_bounds((1 - max_small_factor) / max_small_factor)
    sieve_lo, sieve_hi = log_bounds(d_lower / a - 1)
    return (
        2 / d_lower * sieve_lo - 2 / d_switch * (high_types_hi + edge_hi),
        2 / d_lower * sieve_hi - 2 / d_switch * (high_types_lo + edge_lo),
    )


if __name__ == "__main__":
    Q = Fraction
    cases = (
        ("fifth root, BV, full semiprime band", Q(1, 5), Q(11, 20), Q(1, 2), Q(1, 2), Q(351, 1000)),
        ("fifth root, BV, upper exponent 12/25", Q(1, 5), Q(11, 20), Q(1, 2), Q(12, 25), Q(3, 100)),
        ("fifth root, stronger switch, full band", Q(1, 5), Q(11, 20), Q(11, 20), Q(1, 2), Q(504, 1000)),
        ("fifth root, stronger switch, upper exponent 12/25", Q(1, 5), Q(11, 20), Q(11, 20), Q(12, 25), Q(21, 100)),
        ("fifth root, stronger switch, upper exponent 7/15", Q(1, 5), Q(11, 20), Q(11, 20), Q(7, 15), Q(18, 1000)),
        ("near fourth root, BV, full band", Q(19, 80), Q(8, 15), Q(1, 2), Q(1, 2), Q(3, 100)),
    )
    for label, a, lower_level, switch_level, upper, claimed in cases:
        lo, hi = localized_bound(a, lower_level, switch_level, upper)
        assert lo > claimed
        print_interval(label, lo, hi)
