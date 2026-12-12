"""Enclose the one-step Buchstab constant with rational endpoint sums."""

from fractions import Fraction as Q

from central_sixth_certificate import SCALE as BUCHSTAB_SCALE, buchstab_grid, log_bounds


THETA = Q(7, 32)
LEVEL = Q(249, 448)
START = Q(25, 224)
END = Q(19, 96)
SCALE = 10**12


def marked_level(t):
    return min((1 + t) / 2,
               (1 - (Q(3, 2) - 2 * THETA) * t) / (1 + THETA),
               1 - (THETA + 3 * t) / 2)


def kernel_bounds(t, level):
    """Integer lower and upper bounds in units of 1/SCALE."""
    y = level / t - 2
    if y <= 1:
        return 0, 0
    z = (y - 1) / (y + 1)
    assert 0 < z < Q(1, 2)
    z2 = z * z
    power = z
    log_lo = Q(0)
    for k in range(1, 26, 2):
        log_lo += 2 * power / k
        power *= z2
    log_hi = log_lo + 2 * power / (27 * (1 - z2))
    scale = 2 * SCALE / (t * (level - t))
    low = scale * log_lo
    high = scale * log_hi
    return low.numerator // low.denominator, -(-high.numerator // high.denominator)


def constant_bounds(cells):
    step = (END - START) / cells
    differences_low = differences_high = 0
    last_marked = last_baseline = None
    for i in range(cells + 1):
        t = START + i * step
        marked = kernel_bounds(t, marked_level(t))
        baseline = kernel_bounds(t, LEVEL)
        if i:
            # Both kernels decrease. Use right endpoints below, left above.
            differences_low += marked[0] - last_baseline[1]
            differences_high += last_marked[1] - baseline[0]
        last_marked, last_baseline = marked, baseline
    return (2 / LEVEL - step * differences_high / SCALE,
            2 / LEVEL - step * differences_low / SCALE)


def primitive_bounds(a, b, intercept, slope):
    """Integral of 2/(t*(intercept-slope*t))."""
    lo, hi = log_bounds(b * (intercept - slope*a) / (a * (intercept - slope*b)))
    return 2*lo/intercept, 2*hi/intercept


def restricted_chen_lower_bounds():
    """Check the lower sieve credit and the two smaller-factor windows."""
    a, mu, b = Q(1, 7), Q(25, 128), Q(1, 5)
    baseline = primitive_bounds(a, b, LEVEL, 1)[0]
    marked_left = primitive_bounds(a, mu, Q(1, 2), Q(1, 2))[1]
    marked_right = primitive_bounds(mu, b, 1 - THETA/2, Q(5, 2))[1]
    gain = baseline - marked_left - marked_right
    lower = 2 / LEVEL * log_bounds(5*LEVEL - 1)[0] + gain
    assert gain > Q(1234398, 10**7) and lower > Q(21963356, 10**7)

    mesh = 131_072
    _, upper = buchstab_grid(mesh, 5 * mesh)
    bad = Q(upper[-1], BUCHSTAB_SCALE) - 1 - log_bounds(Q(4))[0]
    assert bad < Q(421, 1000)
    for cutoff, target in ((Q(9, 20), Q(5831, 100000)),
                           (Q(223, 500), Q(268, 100000))):
        tail = log_bounds((1-cutoff)/cutoff)[1]
        result = lower - Q(343915, 100000) * (Q(421, 1000) + tail)
        assert result > target
        print(cutoff, float(result))


if __name__ == "__main__":
    low, high = constant_bounds(32768)
    assert Q(34389, 10000) < low <= high < Q(34392, 10000)
    print(low, high)
    print(float(low), float(high), 4 * float(high))
    restricted_chen_lower_bounds()
