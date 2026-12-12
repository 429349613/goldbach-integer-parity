"""A rational enclosure for the central Chen weight with a=1/6 and b=4/17.

F(u)=u*w(u) for the Buchstab function w.  Write T for the integral of
(F((1-t)/b)-1)/(t*(1-t)) over [a,b].  Combining the three logarithms,
the required constant is K=4*log(39/8)-4*(F(17/4)-1)-2*T.
"""

from array import array
from fractions import Fraction


SCALE = 10**16


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def log_bounds(value):
    """Enclose 2*atanh(y), bounding its positive tail by a geometric series."""
    y = (value - 1) / (value + 1)
    assert 0 <= y < 1
    terms = 60
    lower = 2 * sum(y**k / k for k in range(1, 2 * terms, 2))
    k = 2 * terms + 1
    return lower, lower + 2 * y**k / (k * (1 - y * y))


def buchstab_grid(den_u, end):
    # F=1 on [1,2]; indices below 1 are unused.  F increases thereafter.
    # On [(i/D),(i+1)/D], bound F(u-1)/(u-1) by taking opposite
    # endpoints for numerator and denominator.  The width 1/D cancels.
    low = array("Q", [SCALE]) * (2 * den_u + 1)
    high = array("Q", low)
    for i in range(2 * den_u, end):
        j = i - den_u
        low.append(low[i] + low[j] // (j + 1))
        high.append(high[i] + ceil_div(high[j + 1], j))
    return low, high


def certificate(mesh):
    # t has denominator 102*mesh.  Its image (1-t)/b has denominator
    # 24*mesh and grid index 102*mesh-j, exactly, when t=j/(102*mesh).
    den_t, den_u = 102 * mesh, 24 * mesh
    first, last = 17 * mesh, 24 * mesh
    assert Fraction(first, den_t) == Fraction(1, 6)
    assert Fraction(last, den_t) == Fraction(4, 17)
    assert Fraction(den_t, den_u) == Fraction(17, 4)
    low, high = buchstab_grid(den_u, den_t)

    # The integrand is nonnegative and decreasing throughout [a,b]:
    # the numerator decreases while t*(1-t) increases.  For each cell
    # use the right endpoint below and the left endpoint above.
    int_low = int_high = 0
    for j in range(first, last):
        i = den_t - j
        int_low += (low[i - 1] - SCALE) * den_t // ((j + 1) * (i - 1))
        int_high += ceil_div((high[i] - SCALE) * den_t, j * i)

    log_lo, log_hi = log_bounds(Fraction(39, 8))
    const_lo = 4 * log_lo - Fraction(4 * (high[-1] - SCALE) + 2 * int_high, SCALE)
    const_hi = 4 * log_hi - Fraction(4 * (low[-1] - SCALE) + 2 * int_low, SCALE)
    assert const_lo <= const_hi
    return const_lo, const_hi


def triple_integral(mesh):
    """Enclose the integral of log(2-3t)/(t*(1-t)) for 1/6 <= t <= 1/3."""
    # Traverse t=j/(6*mesh) from right to left.  The log at that endpoint
    # is log(k/(2*mesh)) with k=4*mesh-j.  Its increment to the next point
    # is integral_k^{k+1} dx/x, bounded by 1/(k+1) and 1/k.
    den = 6 * mesh
    log_low = log_high = total_low = total_high = 0
    for j in range(2 * mesh, mesh, -1):
        k = 4 * mesh - j
        # The log is nonnegative and decreasing in t, and t*(1-t) increases.
        total_low += log_low * den // (j * (den - j))
        log_low += SCALE // (k + 1)
        log_high += ceil_div(SCALE, k)
        total_high += ceil_div(log_high * den, (j - 1) * (den - j + 1))
    return Fraction(total_low, SCALE), Fraction(total_high, SCALE)


def fifth_root_levels(mesh, levels):
    """Evaluate the budget for each assumed lower-sieve level d at a=1/5."""
    low, high = buchstab_grid(mesh, 5 * mesh)
    log4_lo, log4_hi = log_bounds(Fraction(4))
    bad_lo = Fraction(low[-1], SCALE) - 1 - log4_hi
    bad_hi = Fraction(high[-1], SCALE) - 1 - log4_lo
    for d in levels:
        log_lo, log_hi = log_bounds(5 * d - 1)
        yield d, (2 / d * log_lo - 4 * bad_hi, 2 / d * log_hi - 4 * bad_lo)


def print_interval(label, lo, hi):
    assert lo <= hi
    precision = 10**9
    print("%s in [%d, %d] / %d" % (label, lo * precision // 1, ceil_div(hi * precision, 1), precision))


if __name__ == "__main__":
    lo, hi = certificate(mesh=16_384)
    assert lo > Fraction(1, 125)
    print_interval("K", lo, hi)

    triple_lo, triple_hi = triple_integral(65_536)
    print_interval("triple integral", triple_lo, triple_hi)
    # The conjectured or externally proved analytic cap is a separate input.
    cap = Fraction(721_707_498, 10**9)
    adjusted_lo = lo + (4 * triple_lo - cap) / 2
    adjusted_hi = hi + (4 * triple_hi - cap) / 2
    assert adjusted_lo > Fraction(72, 1000)
    print_interval("K with assumed triple cap", adjusted_lo, adjusted_hi)

    # Each row requires the corresponding level for the lower sieve.
    checks = {Fraction(54, 100): Fraction(28, 100), Fraction(55, 100): Fraction(35, 100)}
    for level, (level_lo, level_hi) in fifth_root_levels(131_072, checks):
        assert level_lo > checks[level]
        print_interval("K at assumed level %s" % level, level_lo, level_hi)
