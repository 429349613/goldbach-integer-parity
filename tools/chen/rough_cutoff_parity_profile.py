"""Directed intervals for the rough truncated divisor sum in the zero-prime model."""
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds, print_interval

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "windows"))
from least_factor_sieve_gap import dickman_upper


def dickman_lower(mesh, end):
    values = [SCALE] * (mesh + 1)
    # Right-hand Riemann sum for u*rho(u); transfer its last term to the left.
    total = (mesh - 1) * SCALE
    for i in range(mesh + 1, end + 1):
        low = total // (i - 1)
        values.append(low)
        total += low - values[i - mesh + 1]
    return values


def main():
    mesh = 200_000
    half = 5 * mesh // 2
    end = 5 * mesh
    h_low, h_high = buchstab_grid(mesh, end)
    rho_low = dickman_lower(mesh, 4 * mesh)
    rho_high = dickman_upper(mesh, SCALE, 4)

    def cell(i):
        omega = h_low[i] * mesh // (i + 1), ceil_div(h_high[i+1] * mesh, i)
        c = rho_low[i+1-mesh] * mesh // (i + 1), ceil_div(rho_high[i-mesh] * mesh, i)
        return omega, c

    cuts = {int(5 * g * mesh): g for g in
            [Fraction(26, 100), Fraction(27, 100), Fraction(45, 100), Fraction(495, 1000)]}
    snapshots = {}
    cross_lo = cross_hi = total_lo = total_hi = 0
    for i in range(mesh, half):
        if i in cuts:
            snapshots[i] = total_lo, total_hi, cross_lo, cross_hi
        w, c = cell(i)
        wr, cr = cell(end-i-1)
        cross_lo += w[0] * cr[0] // (mesh * SCALE)
        cross_hi += ceil_div(w[1] * cr[1], mesh * SCALE)
        total_lo += (w[0] * cr[0] + c[0] * wr[0]) // (mesh * SCALE)
        total_hi += ceil_div(w[1] * cr[1] + c[1] * wr[1], mesh * SCALE)

    reference_lower = None
    for i, gamma in cuts.items():
        old_lo, old_hi, cross_l, cross_h = snapshots[i]
        # Integrate only the tail; subtract bounds on the prefix in the same
        # directed sum, so the already-rounded prefix cancels exactly.
        model = Fraction(5 * (total_lo-old_lo), SCALE), Fraction(5 * (total_hi-old_hi), SCALE)
        gap = Fraction(rho_low[4*mesh] + 5*cross_l, SCALE), Fraction(rho_high[4*mesh] + 5*cross_h, SCALE)
        print_interval(f"even model gamma={gamma}", *model)
        print_interval(f"ordinary reference minus even gamma={gamma}", *gap)
        assert 0 < model[0] <= model[1] and 0 < gap[0] <= gap[1]
        if gamma == Fraction(99, 200):
            reference_lower = model[0] + gap[0]

    lo, hi = log_bounds(Fraction(3, 2))
    print_interval("endpoint slope magnitude", 8*(1-hi**2), 8*(1-lo**2))

    assert reference_lower > Fraction(379216170, 10**9)
    verify_roughness_cutoffs(reference_lower)


def verify_roughness_cutoffs(reference_lower):
    mesh, scale = 10_000, 10**32
    rho = dickman_upper(mesh, scale, 12)
    gamma = Fraction(99, 200)
    semiprime_cap = Fraction(343915, 100000) * log_bounds((1-gamma)/gamma)[1]
    for epsilon, permitted in [
        (Fraction(9, 20000), Fraction(3104, 10000)),
        (Fraction(1, 1250), Fraction(3038, 10000)),
        (Fraction(1, 1200), Fraction(2969, 10000)),
        (Fraction(1, 1000), Fraction(1081, 10000)),
    ]:
        s = (Fraction(1, 2) - gamma) / epsilon
        v = gamma / epsilon
        rho_s = Fraction(rho[int(s*mesh)], scale)
        cost = (Fraction(57,100)*rho_s + Fraction(43,100)/factorial(int(v))) / epsilon
        remaining = reference_lower - semiprime_cap - cost
        assert remaining > permitted and s > 2
        print(f"epsilon={epsilon} low upper={cost:.12f}, budget lower={remaining:.12f}")


if __name__ == "__main__":
    main()
