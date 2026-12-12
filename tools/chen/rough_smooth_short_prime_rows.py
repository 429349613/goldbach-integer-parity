"""Rational upper bound on the density of z-rough, y-smooth cofactors.

Here z=N^.005, y=N^.261, T=log(k)/log(z) is in [107.9,108].
The sole differential-equation input to the computation is Buchstab's
equation F'=omega(u-1) for F=u*omega. The accompanying proof derives
the inclusion-exclusion integral and the sieve interpretation.
"""

from fractions import Fraction as Q
from math import ceil, floor

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div


def omega_bounds(mesh):
    """Cell bounds up to 6, followed by a closed invariant interval."""
    f_lo, f_hi = buchstab_grid(mesh, 6 * mesh)
    low, high = [0] * (6 * mesh), [0] * (6 * mesh)
    for i in range(mesh, 6 * mesh):
        low[i] = int(f_lo[i]) * mesh // (i + 1)
        high[i] = ceil_div(int(f_hi[i + 1]) * mesh, i)
    # For u in [v,v+1], u*omega(u) = v*omega(v) + int_v^u omega(s-1) ds.
    # Thus an interval containing omega on [5,6] contains its whole tail
    # and its limit exp(-gamma).
    return low, high, min(low[5 * mesh :]), max(high[5 * mesh :])


def smooth_ratio(mesh=2000):
    t_lo, t_hi = Q("107.9"), Q(108)
    b = Q("0.261") / Q("0.005")
    low, high, tail_lo, tail_hi = omega_bounds(mesh)
    # Lower bound for int_1^(T-B) omega(u)/(T-u) du. Drop extra cells.
    subtract = 0
    for i in range(mesh, floor((t_lo - b) * mesh)):
        omega_lo = low[i] if i < len(low) else tail_lo
        subtract += floor(omega_lo / (t_hi * mesh - i))

    # Upper bound for int_1^(T-2B) omega(u)*log((T-u-B)/B)/(T-u) du.
    # log(1+t) <= t, evaluated at each cell's left endpoint at Tmax.
    add = 0
    for i in range(mesh, ceil((t_hi - 2 * b) * mesh)):
        omega_hi = high[i] if i < len(high) else tail_hi
        log_hi = (t_hi - 2 * b - Q(i, mesh)) / b
        add += ceil(omega_hi * log_hi / (t_lo * mesh - i - 1))
    atom_hi = -1 / t_hi + (t_hi - 2 * b) / (b * t_lo)
    numerator_hi = tail_hi + SCALE * atom_hi - subtract + add
    assert numerator_hi > 0
    return numerator_hi / tail_lo


def main():
    ratio = smooth_ratio()
    assert ratio < Q("0.267981")
    # Standard linear-sieve bound f(7) >= 1 - 4/7!.
    lower = 1 - Q(4, 5040)
    upper = Q(2) / Q("0.539") * ratio
    assert lower - upper > Q("0.0047")
    scale = 10**12
    print("rough-smooth density ratio <=", ceil(ratio * scale), "/", scale)
    print("upper sieve cost <=", ceil(upper * scale), "/", scale)
    print("remaining rough-row mass >=", floor((lower - upper) * scale), "/", scale)


if __name__ == "__main__":
    main()
