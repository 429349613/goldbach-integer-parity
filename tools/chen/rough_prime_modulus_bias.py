"""Rational enclosures for the fifth-root roughness bias on prime moduli.

For a <= t <= b <= 1/2, writing H(u)=u*omega(u) gives the requested
integral as integral H(5*(1-t))/(t*(1-t)) dt / H(5) - log(b/a).
Only the positive numerator integral is subjected to rectangle bounds.
"""

from fractions import Fraction

from central_sixth_certificate import buchstab_grid, ceil_div, log_bounds, print_interval


def bias_interval(low, high, mesh, left, right):
    """Use t=j/(5*mesh); H(5*(1-t)) then has u-grid index 5*mesh-j."""
    den = 5 * mesh
    first, last = left * den, right * den
    if first.denominator != 1 or last.denominator != 1:
        raise ValueError("endpoints must lie on the t grid")
    if not 0 < left < right <= Fraction(1, 2):
        raise ValueError("this rectangle bound is for 0 < left < right <= 1/2")
    numerator_lo = numerator_hi = 0
    for j in range(int(first), int(last)):
        i = den - j
        # H increases in u and t*(1-t) increases in t on this band.
        # Each integral cell therefore lies between its endpoint heights
        # times 1/den. Round down/up in the fixed scale of buchstab_grid.
        numerator_lo += low[i - 1] * den // ((j + 1) * (i - 1))
        numerator_hi += ceil_div(high[i] * den, j * i)
    log_lo, log_hi = log_bounds(right / left)
    lower = Fraction(numerator_lo, high[den]) - log_hi
    upper = Fraction(numerator_hi, low[den]) - log_lo
    assert lower <= upper
    return lower, upper


def mean_bias_interval(low, high, mesh, left, right):
    """Divide the signed integral by the positive mass log(right/left)."""
    lower, upper = bias_interval(low, high, mesh, left, right)
    log_lo, log_hi = log_bounds(right / left)
    assert log_lo > 0
    quotients = [value / mass for value in (lower, upper) for mass in (log_lo, log_hi)]
    return min(quotients), max(quotients)


if __name__ == "__main__":
    mesh = 400_000
    lower_grid, upper_grid = buchstab_grid(mesh, 5 * mesh)
    bands = (
        ("D [1/5,1/2]", Fraction(1, 5), Fraction(1, 2), Fraction(15, 10_000)),
        ("D [9/20,23/50]", Fraction(9, 20), Fraction(23, 50), Fraction(0)),
    )
    for label, left, right, target in bands:
        lo, hi = bias_interval(lower_grid, upper_grid, mesh, left, right)
        assert lo > target
        assert hi - lo < Fraction(1, 100_000)
        print_interval(label, lo, hi)

    lo, hi = mean_bias_interval(lower_grid, upper_grid, mesh, Fraction(11, 40), Fraction(3, 10))
    assert hi < -Fraction(1, 1000)
    assert hi - lo < Fraction(1, 100_000)
    print_interval("mean D [11/40,3/10]", lo, hi)

    lo, hi = mean_bias_interval(lower_grid, upper_grid, mesh, Fraction(2, 5), Fraction(9, 20))
    assert lo > Fraction(8, 1000)
    assert hi - lo < Fraction(1, 100_000)
    print_interval("mean D [2/5,9/20]", lo, hi)
