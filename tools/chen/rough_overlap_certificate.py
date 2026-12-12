"""Directed enclosures for the fifth-root overlap and the single Möbius test."""

from fractions import Fraction
from math import factorial
from pathlib import Path
import sys

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds, print_interval

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "windows"))
from least_factor_sieve_gap import dickman_upper


def triple_volumes(a, mesh):
    """All triples and triples with largest coordinate > 1/2, respectively."""
    start = a * mesh
    assert start.denominator == 1 and mesh % 6 == 0
    start = int(start)
    # Integrate log((1-2t)/t)/(t*(1-t)) down from t=1/3.
    lo = hi = log_lo = log_hi = 0
    for j in range(mesh // 3, start, -1):
        v = mesh - 2 * j
        lo += log_lo * mesh // (j * (mesh - j))
        log_lo += 2 * SCALE // (v + 2) + SCALE // j
        log_hi += ceil_div(2 * SCALE, v) + ceil_div(SCALE, j - 1)
        hi += ceil_div(log_hi * mesh, (j - 1) * (mesh - j + 1))
    triples = Fraction(lo, SCALE), Fraction(hi, SCALE)

    # Integrate log((1-h-a)/a)/(h*(1-h)) down from h=1-2a.
    lo = hi = log_lo = log_hi = 0
    for j in range(mesh - 2 * start, mesh // 2, -1):
        v = mesh - j - start
        lo += log_lo * mesh // ((j - 1) * (mesh - j + 1))
        log_lo += SCALE // (v + 1)
        log_hi += ceil_div(SCALE, v)
        hi += ceil_div(log_hi * mesh, j * (mesh - j))
    return triples, (Fraction(lo, SCALE), Fraction(hi, SCALE))


def linear(*terms):
    """An interval enclosing a linear combination."""
    lo = hi = 0
    for coefficient, (left, right) in terms:
        lo += min(coefficient * left, coefficient * right)
        hi += max(coefficient * left, coefficient * right)
    return lo, hi


def log_reduced(value):
    """Use a short atanh series even when the ratio spans hundreds."""
    k = 0
    while value >= 2:
        value /= 2
        k += 1
    return linear((1, log_bounds(value)), (k, log_bounds(Fraction(2))))


def five_upper(a):
    # Ordered-coordinate volume divided by 5!. The smallest product of
    # five coordinates on this simplex is a**4*(1-4*a).
    slack = 1 - 5 * a
    return slack**4 / (2880 * a**4 * (1 - 4 * a))


def dickman_lower(mesh, scale, end):
    """Lower Riemann sums; the unknown rightmost endpoint moves to the left."""
    bounds = [scale] * (mesh + 1)
    total = (mesh - 1) * scale
    for i in range(mesh + 1, end * mesh + 1):
        lower = total // (i - 1)
        bounds.append(lower)
        total += lower - bounds[i - mesh + 1]
    return Fraction(bounds[-1], scale)


def joint_row_volume(mesh=200000):
    """Integrate B3(t)/t on [.02,.18] with the switch at .105."""
    assert mesh % 1000 == 0
    a, u, mid, v, b = [mesh * k // 1000 for k in (20, 400, 105, 495, 180)]
    lo = hi = 0
    # On [.02,.105], log(.495/(.505-t)) increases.
    left, right = log_bounds(Fraction(v, mesh - v - a))
    log_lo = int(left * SCALE)
    log_hi = ceil_div(right * SCALE, 1)
    for k in range(a, mid):
        lo += log_lo * mesh // ((k + 1) * (mesh - k - 1))
        d = mesh - v - k
        log_lo += SCALE // d
        log_hi += ceil_div(SCALE, d - 1)
        hi += ceil_div(log_hi * mesh, k * (mesh - k))
    # On [.105,.18], log((.6-t)/.4) decreases; traverse to the left.
    left, right = log_bounds(Fraction(mesh - u - b, u))
    log_lo = int(left * SCALE)
    log_hi = ceil_div(right * SCALE, 1)
    for k in range(b, mid, -1):
        lo += log_lo * mesh // (k * (mesh - k))
        d = mesh - u - k
        log_lo += SCALE // (d + 1)
        log_hi += ceil_div(SCALE, d)
        hi += ceil_div(log_hi * mesh, (k - 1) * (mesh - k + 1))
    return Fraction(lo, SCALE), Fraction(hi, SCALE)


def run():
    mesh = 480000
    one = Fraction(1), Fraction(1)
    t, high = triple_volumes(Fraction(1, 5), mesh)
    bal = linear((1, t), (-1, high))
    low_grid, high_grid = buchstab_grid(mesh, 5 * mesh)
    rough = Fraction(low_grid[-1], SCALE), Fraction(high_grid[-1], SCALE)
    four = linear((1, rough), (-1, one), (-1, log_bounds(Fraction(4))), (-1, t))
    moments = [
        linear((1, high), (3, bal), (6, four)),
        linear((1, bal), (4, four)),
        four,
    ]
    for j, value in zip((2, 3, 4), moments):
        print_interval(f"binomial moment {j} / U", *value)
    overlap = linear((1, high), (2, bal), (3, four))
    print_interval("overlap / U", *overlap)
    print_interval("overlap / S", overlap[0] / rough[1], overlap[1] / rough[0])
    print_interval("low-product pairs / U", *linear((1, high), (3, four)))
    gap = linear((1, one), (-2, bal))
    assert gap[0] > Fraction(3621, 10000)
    print_interval("minus K_1/5 / U, almost all", *gap)
    gamma, epsilon = Fraction(99, 200), Fraction(9, 20000)
    s = 10
    assert gamma + s * epsilon < Fraction(1, 2)
    l15, h15 = log_bounds(Fraction(3, 2))
    increase = (Fraction(1, 2) - gamma) * 10 * (1 + l15) * (1 - h15) / (5 * (1 - gamma))
    base = gap[0] + increase
    rho_hi = Fraction(dickman_upper(10_000, 10**32, 9)[-1], 10**32)
    low_cost = 2 * gamma * rho_hi / (s * epsilon**2)
    raw_low_cost = low_cost + 1 / (epsilon * factorial(1100))
    edge_cost = 4 * log_bounds((1 - gamma) / gamma)[1]
    assert raw_low_cost < Fraction(5, 10000)
    assert base - edge_cost - low_cost > Fraction(298, 1000)
    assert raw_low_cost + edge_cost < Fraction(81, 1000)
    print_interval("B(.495) rigorous lower endpoint", base, base)
    print_interval("uniform raw mid-strip cost ceiling", edge_cost + raw_low_cost, edge_cost + raw_low_cost)
    print_interval("centered mid-strip tolerance floor", base - edge_cost - low_cost, base - edge_cost - low_cost)
    # Euler's constant is below H_100 - log(100).
    harmonic = sum(Fraction(1, j) for j in range(1, 101))
    assert harmonic < 2 * log_bounds(Fraction(10))[0] + log_bounds(Fraction(20, 11))[0]
    rho5_lo = dickman_lower(10_000, 10**32, 5)
    rho6_hi = Fraction(dickman_upper(10_000, 10**32, 6)[-1], 10**32)
    sign_020 = Fraction(11, 20) * 25 * rho5_lo - Fraction(2, 5) * 625 * rho6_hi / 7
    assert sign_020 > Fraction(4, 1000)
    print_interval("unconditional signed lower endpoint, gamma=.2", sign_020, sign_020)
    fifth_lower = Fraction(40, 11) * log_bounds(Fraction(7, 4))[0]
    marked_upper = 4 * log_bounds(Fraction(13, 8))[1]
    low_026 = Fraction(2 * 26 * 2500, 100 * 11 * factorial(10)) + Fraction(50, factorial(13))
    sign_026 = fifth_lower - marked_upper - low_026
    assert sign_026 > Fraction(929, 10000)
    print_interval("unconditional mid-strip lower endpoint, gamma=.26", sign_026, sign_026)
    split, start = Fraction(127, 500), Fraction(1, 5)
    spectral = Fraction(7, 32)
    intercept = 1 - Fraction(1001, 2000) * spectral
    # On [.2,.254], the last member of Lichtman's (6.2) is the minimum.
    for t in (start, split):
        level = intercept - Fraction(3, 2) * t
        assert 2 * t < level <= (1 + t) / 2
        assert (1 + spectral) * level <= 1 - (Fraction(3, 2) - 2 * spectral) * t
    mid_ratio = (split / start) * (intercept - Fraction(5, 2) * start) / (intercept - Fraction(5, 2) * split)
    end = Fraction(27, 100)
    tail_ratio = end / split * (Fraction(1, 2) - split) / (Fraction(1, 2) - end)
    marked_027_upper = 2 / intercept * log_bounds(mid_ratio)[1] + 4 * log_bounds(tail_ratio)[1]
    cost_027 = Fraction(2*27*2500, 100*11*factorial(10)) + Fraction(50, factorial(13))
    sign_027 = fifth_lower - marked_027_upper - cost_027
    assert sign_027 > Fraction(3, 100)
    print_interval("unconditional mid-strip lower endpoint, gamma=.27", sign_027, sign_027)
    end_026 = Fraction(13, 50)
    tail_026 = end_026 / split * (Fraction(1, 2) - split) / (Fraction(1, 2) - end_026)
    sign_026_strong = fifth_lower - 2 / intercept * log_bounds(mid_ratio)[1] - 4 * log_bounds(tail_026)[1] - low_026
    assert sign_026_strong > Fraction(3532, 10000)
    print_interval("unconditional marked mid-strip lower endpoint, gamma=.26", sign_026_strong, sign_026_strong)
    t0, t1 = Fraction(49385, 100000), Fraction(49405, 100000)
    q0, q1 = Fraction(12, 10000), Fraction(246, 1000)
    z1, z0 = Fraction(116, 100000), Fraction(45, 100000)
    harmonic_h_lo = (t1 - t0) / t1 * log_reduced(q1 * (t1 - q0) / (q0 * (t1 - q1)))[0]
    harmonic_h_hi = (t1 - t0) / t0 * log_reduced(q1 * (t0 - q0) / (q0 * (t0 - q1)))[1]
    assert q0 > max(z1, gamma - t0) and t0 - q1 > q1 and z1 > gamma - t0
    assert t1 + 5 * z1 < Fraction(1, 2)
    bounds = dickman_upper(10_000, 10**32, 9)
    rho4_hi = Fraction(bounds[40000], 10**32)
    rho211_hi = Fraction(bounds[21100], 10**32)
    assert (gamma - t1) / z0 > Fraction(211, 100)
    short_cost = 2 * (gamma - t0) * rho_hi / (10 * z0**2)
    long_cost = 2 * rho4_hi / (5 * z1)
    centered = harmonic_h_hi * (short_cost + long_cost)
    raw = harmonic_h_lo * (Fraction(11, 20) * (1 / z1 - rho211_hi / z0) - short_cost - long_cost)
    assert centered < Fraction(414, 100000) and raw > Fraction(387, 1000)
    assert base - edge_cost - low_cost - centered > Fraction(294, 1000)
    print_interval("marked .495 kernel centered cost ceiling", centered, centered)
    print_interval("marked .495 kernel minus raw true lower endpoint", raw, raw)
    for a in (Fraction(1, 6), Fraction(5, 32)):
        t, high = triple_volumes(a, mesh)
        bal = linear((1, t), (-1, high))
        five = five_upper(a)
        cost = 4 * five / a
        typical = 1 - 2 * bal[1] - 2 * five
        print_interval(f"a={a} upper charge", cost, cost)
        print_interval(f"a={a} lower bound for typical minus K / U", typical, typical)
        assert cost < typical
        if a == Fraction(5, 32):
            assert cost < Fraction(911, 10000) < Fraction(915, 10000) < typical
    amount = Fraction(125, 21)
    for v in (Fraction(11, 10), Fraction(41, 40), Fraction(42, 41)):
        amount *= log_bounds(v)[0]
    assert amount > Fraction(33757, 10**8)
    volume_lo, volume_hi = joint_row_volume()
    assert volume_lo > Fraction(2444, 10000) and volume_hi < Fraction(24445, 100000)
    assert (volume_lo - Fraction(106, 1000))**2 > 2 * volume_lo * Fraction(39, 1000)
    print_interval("joint odd/even prime-row volume", volume_lo, volume_hi)
    many_factors = rough[1] - 1 - log_bounds(Fraction(4))[0]
    row_margin = 4 * log_bounds(Fraction(31, 19))[0] - 4 * many_factors / Fraction(19, 20)**2
    assert row_margin > Fraction(91, 1000)
    print_interval("uniform prime-or-semiprime row lower endpoint", row_margin, row_margin)
    eighth_low, eighth_high = buchstab_grid(mesh, 8 * mesh)
    gap8 = (
        1 + 4 * log_bounds(Fraction(3))[0] - Fraction(eighth_high[-1], SCALE),
        1 + 4 * log_bounds(Fraction(3))[1] - Fraction(eighth_low[-1], SCALE),
    )
    upper_log4 = log_bounds(Fraction(4))[1]
    assert gap8[0]**2 / upper_log4 > Fraction(587, 1000)
    assert (gap8[0] - Fraction(5, 1000))**2 > upper_log4 * Fraction(58, 100)
    print_interval("eighth-root missing-prime mass per W", *gap8)


if __name__ == "__main__":
    run()
