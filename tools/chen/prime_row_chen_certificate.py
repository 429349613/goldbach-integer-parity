"""Rational certificates for single-small-prime rows of a Chen weight.

For a row exponent t, d=(1/2-t)/(1-t) and k=4/(1-t). The input budget
is g(d/a)/d - integral_a^b G((d-v)/a)/(2v(d-v)) dv - k*(V0+V1/2).
Here g(s)=s*exp(-gamma)*f_lin(s), G(s)=s*exp(-gamma)*F_lin(s).
V0=H(1/b)-1-log(1/b-1), V1=integral_a^b (H((1-v)/b)-1)/(v(1-v)) dv,
with H(s)=s*omega(s). The arithmetic sieve hypotheses are separate.
"""

from array import array
from fractions import Fraction as Q

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds, print_interval


def linear_sieve_grids(mesh, end):
    # g=0 through s=2; G=2 through s=3. At larger s the derivatives
    # are G(s-1)/(s-1) and g(s-1)/(s-1), respectively. Both numerators
    # increase, so opposite endpoints bound each integral step of width 1/M.
    g_lo = array("Q", [0]) * (2 * mesh + 1)
    g_hi = array("Q", g_lo)
    G_lo = array("Q", [2 * SCALE]) * (2 * mesh + 1)
    G_hi = array("Q", G_lo)
    for i in range(2 * mesh, end):
        j = i - mesh
        g_lo.append(g_lo[i] + G_lo[j] // (j + 1))
        g_hi.append(g_hi[i] + ceil_div(G_hi[j + 1], j))
        if i < 3 * mesh:
            G_lo.append(2 * SCALE)
            G_hi.append(2 * SCALE)
        else:
            G_lo.append(G_lo[i] + g_lo[j] // (j + 1))
            G_hi.append(G_hi[i] + ceil_div(g_hi[j + 1], j))
    return g_lo, g_hi, G_lo, G_hi


def row_interval(mesh, grid, t, a, b, *, d=None, k=None):
    """Use row levels by default, or override the sieve level and switching cap."""
    h_lo, h_hi, g_lo, g_hi, G_lo, G_hi = grid
    if d is None:
        d = (Q(1, 2) - t) / (1 - t)
    if k is None:
        k = 4 / (1 - t)
    assert 0 < a < b < d <= Q(1, 2) and (a * mesh).denominator == (b * mesh).denominator == 1

    small_index = mesh * d / a
    first_lo = Q(g_lo[int(small_index)], SCALE) / d
    first_hi = Q(g_hi[ceil_div(small_index, 1)], SCALE) / d
    log_lo, log_hi = log_bounds(1 / b - 1)
    v0_lo = Q(h_lo[int(mesh / b)], SCALE) - 1 - log_hi
    v0_hi = Q(h_hi[ceil_div(mesh / b, 1)], SCALE) - 1 - log_lo

    # v in [j/M,(j+1)/M]. G((d-v)/a) decreases. Bound v and d-v
    # separately, so the cell containing v=d/2 requires no special case.
    cost_lo = cost_hi = v1_lo = v1_hi = 0
    dn, dd = d.numerator, d.denominator
    for j in range(int(mesh * a), int(mesh * b)):
        d_left, d_right = dn * mesh - dd * j, dn * mesh - dd * (j + 1)
        i_lo = d_right * a.denominator // (dd * a.numerator)
        i_hi = ceil_div(d_left * a.denominator, dd * a.numerator)
        cost_lo += G_lo[i_lo] * dd * mesh // ((j + 1) * d_left)
        cost_hi += ceil_div(G_hi[i_hi] * dd * mesh, j * d_right)

        # On this band H((1-v)/b)-1 decreases and v*(1-v) increases.
        i_lo = (mesh - j - 1) * b.denominator // b.numerator
        i_hi = ceil_div((mesh - j) * b.denominator, b.numerator)
        v1_lo += (h_lo[i_lo] - SCALE) * mesh // ((j + 1) * (mesh - j - 1))
        v1_hi += ceil_div((h_hi[i_hi] - SCALE) * mesh, j * (mesh - j))
    return (
        first_lo - Q(cost_hi, 2 * SCALE) - k * (v0_hi + Q(v1_hi, 2 * SCALE)),
        first_hi - Q(cost_lo, 2 * SCALE) - k * (v0_lo + Q(v1_lo, 2 * SCALE)),
    )


if __name__ == "__main__":
    mesh = 480_000
    grid = (*buchstab_grid(mesh, 4 * mesh), *linear_sieve_grids(mesh, 6 * mesh))
    cases = [
        # The first row lies in the elementary d/a<4 range.
        (Q(1, 32), Q(121, 1000), Q(273, 1000), Q(22, 1000)),
        (Q(1, 32), Q(93, 1000), Q(303, 1000), Q(168, 1000)),
        (Q(1, 20), Q(92, 1000), Q(298, 1000), Q(19, 1000)),
        (Q(13, 250), Q(92, 1000), Q(297, 1000), Q(3, 1000)),
        (Q(1, 10), Q(88, 1000), Q(285, 1000), None),
    ]
    for t, a, b, target in cases:
        lower, upper = row_interval(mesh, grid, t, a, b)
        if target is None:
            assert upper < 0  # Only this parameter choice.
        else:
            assert lower > target
        print_interval(f"row t={t}, a={a}, b={b}", lower, upper)

    # Restrict both sides to eligible reduced classes modulo an additional
    # modulus of size X^tau.  Both levels are measured on the original X scale.
    for tau, a, b, target in [
        (Q(1, 50), Q(93, 1000), Q(301, 1000), Q(11, 100)),
        (Q(1, 40), Q(92, 1000), Q(299, 1000), Q(35, 1000)),
        (Q(271, 10000), Q(92, 1000), Q(298, 1000), Q(26, 10000)),
        (Q(1, 32), Q(91, 1000), Q(296, 1000), None),
    ]:
        level = Q(1, 2) - tau
        bounds = row_interval(mesh, grid, tau, a, b, d=level, k=2 / level)
        if target is None:
            assert bounds[1] < 0  # Only this parameter choice.
        else:
            assert bounds[0] > target
        print_interval(f"reduced class tau={tau}, a={a}, b={b}", *bounds)
