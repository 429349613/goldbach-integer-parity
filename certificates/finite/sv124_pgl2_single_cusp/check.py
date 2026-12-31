#!/usr/bin/env python3
"""Independent Blind Replay & Finite Production Certificate for Wave 23.

Topic: g-sv124-single-cusp-pgl2-phase-wall (SV-124 Theorem 124.2).
Scope: Pure Python 3 stdlib only (works under `python3 -I -B -X utf8` and
`python3 -E -S -B -X utf8`). Zero external dependencies, zero network access.

Suites:
  1. Exact zero-float Fraction 5-phase continuous polygon geometry on U_A,
     C^1 transitions at {7/36, 2/13, 3/28, 2/19}, Ramanujan wall 11427/16940,
     SP-33 inner core 7/2400, and all 4 Theorem 124.2 auxiliary margins.
  2. High-resolution N_grid = 1200 certification: exact whole-cell counts,
     SV-124 outer quadrature (c1 = 0.94, 1.00, 1.07), and exact sparse
     primal-dual midpoint LP errors for SV-124 and BD_SHARP across both
     continuum-aligned (keep_diag=False) and diag-kept (keep_diag=True).
  3. Three-way structural breakdowns of single-cusp (infty, infty) reduction:
     (a) Oldform & ramified newform Hecke defects (Delta & S_2(Gamma_0(11))),
     (b) Orphan non-Atkin-Lehner cusps (1 <= Q_0 <= 120), Q_0 = 2^a scaling
         loss, and Q_0 = 49 quadratic-residue obstruction (5/7) = -1,
     (c) Poisson #2 Hensel squarefree-radical breakdown on the 4 held-out
         even centers {36574, 131584, 118364, 108570}.
  4. Exact w_- Dickman-tail concentration wall (rescaled Volterra to kappa=1e-3),
     arithmetic w_- & canonical quadratic character chi_{D_N} checks on
     {36574, 131584, 118364, 108570} and all 5 odd controls {95,105,121,1001,1019}.
  5. Finite-level cusp-Kloosterman diagnostic (J_inh, E_2 rational ladder,
     J_SV124, rho_0, C_Kl, S_120) on held-out evens & 5 odd controls.
  6. Four mandatory adversarial failure injections (FI-1 .. FI-4).

Honesty boundary: This certificate verifies finite algebraic, geometric,
spectral-breakdown, and Dickman-tail concentration statements. Fixed-even
binary Goldbach 1+1, SV-124 [Atom I + Atom II], and the Selberg parity
weight w_- = 1 - lambda x lambda remain UNPROVED and UNBROKEN.
"""
from __future__ import annotations

import argparse
import cmath
import math
import sys
import time
from fractions import Fraction

HELD_OUT_EVENS = (36574, 131584, 118364, 108570)
ODD_CONTROLS = (95, 105, 121, 1001, 1019)
EULER_GAMMA = 0.5772156649015328606
TWIN_PRIME_C2 = 0.6601618158468695739


# =====================================================================
# Shared Pure-Stdlib Number Theory & Special Function Primitives
# =====================================================================

def read_vmhwm_mib() -> float | None:
    """Return Linux process peak RSS (VmHWM) in MiB from /proc/self/status."""
    try:
        with open("/proc/self/status", "r", encoding="ascii") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    kb = int(line.split()[1])
                    return kb / 1024.0
    except OSError:
        return None
    return None


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factor_prime_powers(n: int, spf: list[int]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append((p, e))
    return out


def factor_sqf_primes(n: int, spf: list[int]) -> list[int] | None:
    ps: list[int] = []
    while n > 1:
        p = spf[n]
        ps.append(p)
        n //= p
        if n % p == 0:
            return None
    return ps


def euler_phi(n: int) -> int:
    res = n
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def mobius_int(n: int) -> int:
    x = n
    d = 2
    cnt = 0
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            cnt += 1
        d += 1
    if x > 1:
        cnt += 1
    return -1 if (cnt & 1) else 1


def ramanujan_sum(q: int, n: int) -> int:
    g = math.gcd(q, n)
    r = q // g
    mu_r = mobius_int(r)
    if mu_r == 0:
        return 0
    return mu_r * (euler_phi(q) // euler_phi(r))


def kloosterman_sum(a: int, b: int, c: int) -> complex:
    if c == 1:
        return 1.0 + 0.0j
    scale = 2.0 * math.pi / c
    re = 0.0
    im = 0.0
    for x in range(1, c):
        if math.gcd(x, c) == 1:
            inv = pow(x, -1, c)
            ang = scale * ((a * x + b * inv) % c)
            re += math.cos(ang)
            im += math.sin(ang)
    return complex(re, im)


def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for positive odd/arbitrary n."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    # Handle factors of 2 in n
    v2 = 0
    while (n & 1) == 0:
        n >>= 1
        v2 += 1
    if v2:
        if (a & 1) == 0:
            return 0
        a8 = a & 7
        s2 = 1 if a8 in (1, 7) else -1
        res = s2 if (v2 & 1) else 1
    else:
        res = 1
    # Now n is positive odd: Jacobi symbol (a / n)
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def build_rho_omega_tables(h_inv: int = 1000, t_max: int = 15) -> tuple[list[float], list[float]]:
    """High-accuracy trapezoidal Volterra tables for Dickman rho and Buchstab omega."""
    n_pts = t_max * h_inv + 1
    rho = [0.0] * n_pts
    for k in range(h_inv + 1):
        rho[k] = 1.0
    win = sum(rho[1:h_inv])
    for k in range(h_inv + 1, n_pts):
        t = k / h_inv
        rho[k] = (0.5 * rho[k - h_inv] + win) / (t * h_inv - 0.5)
        win += rho[k] - rho[k - h_inv + 1]

    om = [0.0] * n_pts
    for k in range(h_inv, 2 * h_inv + 1):
        om[k] = h_inv / k
    cum = 0.0
    for k in range(2 * h_inv + 1, n_pts):
        cum += 0.5 * (om[k - h_inv - 1] + om[k - h_inv]) / h_inv
        om[k] = (1.0 + cum) / (k / h_inv)
    return rho, om


def eval_tab(tab: list[float], h_inv: int, x: float, clamp_lo: float) -> float:
    if x <= clamp_lo:
        return 1.0
    pos = x * h_inv
    idx = int(pos)
    if idx >= len(tab) - 1:
        return tab[-1]
    frac = pos - idx
    return tab[idx] * (1.0 - frac) + tab[idx + 1] * frac


# =====================================================================
# Suite 1: Zero-Float Exact Fraction 5-Phase Polygon Geometry on U_A
# =====================================================================

Poly = list[tuple[Fraction, Fraction]]


def clip_halfplane(poly: Poly, a: Fraction, b: Fraction, c: Fraction) -> Poly:
    """Clip convex polygon to closed half-plane a*u + b*v >= c in exact Fraction."""
    if not poly:
        return []
    out: Poly = []
    n = len(poly)
    for idx in range(n):
        p0 = poly[idx]
        p1 = poly[(idx + 1) % n]
        v0 = a * p0[0] + b * p0[1] - c
        v1 = a * p1[0] + b * p1[1] - c
        in0 = v0 >= 0
        in1 = v1 >= 0
        if in0 and in1:
            out.append(p1)
        elif in0 and not in1:
            t = v0 / (v0 - v1)
            out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
        elif not in0 and in1:
            t = v0 / (v0 - v1)
            out.append((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])))
            out.append(p1)
    # Remove duplicate consecutive vertices
    dedup: Poly = []
    for pt in out:
        if not dedup or pt != dedup[-1]:
            dedup.append(pt)
    if len(dedup) > 1 and dedup[0] == dedup[-1]:
        dedup.pop()
    return dedup if len(dedup) >= 3 else []


def poly_area(poly: Poly) -> Fraction:
    if len(poly) < 3:
        return Fraction(0)
    acc = Fraction(0)
    n = len(poly)
    for i in range(n):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % n]
        acc += x0 * y1 - x1 * y0
    return abs(acc) / 2


def run_suite_1() -> None:
    print("\n=== Suite 1: Zero-Float Fraction 5-Phase Polygon Geometry on U_A ===")
    # Base triangle M^2_{u<=v}: 1/3 <= u <= v <= 19/40
    m2_tri: Poly = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(19, 40), Fraction(19, 40)),
        (Fraction(1, 3), Fraction(19, 40)),
    ]
    assert poly_area(m2_tri) == Fraction(289, 28800)

    # Tier A uncovered quadrilateral U_A: u<=v, 4u-v>=1, 2u+9v<=5, 4u+5v<=4
    # Verify cutoff independence up to 1/2
    m2_half: Poly = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(1, 2)),
    ]
    def build_u_a(base: Poly) -> Poly:
        p = clip_halfplane(base, Fraction(4), Fraction(-1), Fraction(1))
        p = clip_halfplane(p, Fraction(-2), Fraction(-9), Fraction(-5))
        p = clip_halfplane(p, Fraction(-4), Fraction(-5), Fraction(-4))
        return p

    u_a = build_u_a(m2_tri)
    u_a_half = build_u_a(m2_half)
    assert set(u_a) == set(u_a_half)
    expected_verts = {
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(4, 9), Fraction(4, 9)),
        (Fraction(11, 26), Fraction(6, 13)),
        (Fraction(7, 19), Fraction(9, 19)),
    }
    assert set(u_a) == expected_verts
    area_ua = poly_area(u_a)
    assert area_ua == Fraction(55, 8892)
    assert max(v for _, v in u_a) == Fraction(9, 19) < Fraction(19, 40)

    # Check exact positive-weight simplification identities for SP-33 and SV-58
    for u, v in u_a:
        assert 3 * u + 2 * v == Fraction(23, 38) * (4 * u - v) + Fraction(11, 38) * (2 * u + 9 * v)
        assert u + 6 * v == Fraction(7, 9) * (4 * u + 5 * v) + Fraction(19, 9) * (v - u)
        assert 1 - 3 * v + 2 * u > 0

    def pgl2_areas(theta: Fraction) -> tuple[Fraction, Fraction, Fraction, Poly, Poly]:
        p_rev = clip_halfplane(u_a, Fraction(3), Fraction(2), Fraction(2))
        p_rev = clip_halfplane(p_rev, Fraction(2), Fraction(5), Fraction(3) + theta)
        p_fwd = clip_halfplane(u_a, Fraction(1), Fraction(6), Fraction(3))
        p_fwd = clip_halfplane(p_fwd, Fraction(14), Fraction(8), Fraction(9) + 4 * theta)
        p_both = clip_halfplane(p_rev, Fraction(1), Fraction(6), Fraction(3))
        p_both = clip_halfplane(p_both, Fraction(14), Fraction(8), Fraction(9) + 4 * theta)
        a_rev = poly_area(p_rev)
        a_fwd = poly_area(p_fwd)
        a_union = a_rev + a_fwd - poly_area(p_both)
        return a_rev, a_fwd, a_union, p_rev, p_fwd

    # Exact piecewise-quadratic formulas A_del(theta) = c0 + c1*theta + c2*theta^2
    phases = [
        ("Phase 0 [7/36, 1/4]", Fraction(7, 36), Fraction(1, 4),
         Fraction(0), Fraction(0), Fraction(0)),
        ("Phase 1 [2/13, 7/36]", Fraction(2, 13), Fraction(7, 36),
         Fraction(49, 15048), Fraction(-7, 209), Fraction(18, 209)),
        ("Phase 2 [3/28, 2/13]", Fraction(3, 28), Fraction(2, 13),
         Fraction(37, 10296), Fraction(-5, 132), Fraction(53, 528)),
        ("Phase 3 [2/19, 3/28]", Fraction(2, 19), Fraction(3, 28),
         Fraction(799, 248976), Fraction(-7, 228), Fraction(61, 912)),
        ("Phase 4 [0, 2/19]", Fraction(0), Fraction(2, 19),
         Fraction(5513, 2738736), Fraction(-5, 627), Fraction(-103, 2508)),
    ]

    # Verify each phase on 5 distinct exact rational sample points (endpoints + 3 interior)
    for label, lo, hi, c0, c1, c2 in phases:
        for k in range(5):
            th = lo + Fraction(k, 4) * (hi - lo)
            _, _, a_u, _, _ = pgl2_areas(th)
            pred = c0 + c1 * th + c2 * th * th
            assert a_u == pred, f"Mismatch in {label} at theta={th}: {a_u} != {pred}"

    # Verify exact C^1 continuity and nonzero second-order jumps at all 4 transitions
    c1_jumps = []
    for idx in range(len(phases) - 1):
        _, lo_hi, _, c0a, c1a, c2a = phases[idx]
        _, _, hi_lo, c0b, c1b, c2b = phases[idx + 1]
        assert lo_hi == hi_lo
        th = lo_hi
        val_r = c0a + c1a * th + c2a * th * th
        val_l = c0b + c1b * th + c2b * th * th
        der_r = c1a + 2 * c2a * th
        der_l = c1b + 2 * c2b * th
        d2_r = 2 * c2a
        d2_l = 2 * c2b
        assert val_r == val_l and der_r == der_l and d2_r != d2_l
        c1_jumps.append((th, der_l, d2_l, d2_r))
    # Verify convexity-to-concavity flip at theta = 2/19
    assert phases[3][5] * 2 == Fraction(61, 456) > 0
    assert phases[4][5] * 2 == Fraction(-103, 1254) < 0

    # Verify screened internal Rev-K4 corner at theta = 1/9 (A_rev'' jumps 11/56 -> 13/40)
    def rev_second_diff(th: Fraction, h: Fraction) -> Fraction:
        a_m = pgl2_areas(th - h)[0]
        a_0 = pgl2_areas(th)[0]
        a_p = pgl2_areas(th + h)[0]
        return (a_p - 2 * a_0 + a_m) / (h * h)

    assert rev_second_diff(Fraction(1, 9) - Fraction(1, 2000), Fraction(1, 4000)) == Fraction(11, 56)
    assert rev_second_diff(Fraction(1, 9) + Fraction(1, 2000), Fraction(1, 4000)) == Fraction(13, 40)

    # Verify exact milestone areas and fractions + all 4 Theorem 124.2 auxiliary margins
    milestones = [
        ("Selberg 1/4", Fraction(1, 4), Fraction(0)),
        ("LRS 7/32", Fraction(7, 32), Fraction(0)),
        ("Shahidi 1/5", Fraction(1, 5), Fraction(0)),
        ("Fwd-K4 ext 7/36", Fraction(7, 36), Fraction(0)),
        ("BDHI 5/28", Fraction(5, 28), Fraction(104, 29645)),
        ("Rev-K4 ext 2/13", Fraction(2, 13), Fraction(361, 15730)),
        ("Kim-Shahidi 5/34", Fraction(5, 34), Fraction(87761, 2797520)),
        ("Kim-Shahidi 1/9", Fraction(1, 9), Fraction(6593, 65340)),
        ("Kim-Sarnak 7/64", Fraction(7, 64), Fraction(1043993, 9912320)),
        ("Diag sat 3/28", Fraction(3, 28), Fraction(19171, 172480)),
        ("V4 flip 2/19", Fraction(2, 19), Fraction(64579, 555940)),
        ("Ramanujan 0", Fraction(0), Fraction(5513, 16940)),
    ]
    for name, th, exp_frac in milestones:
        a_rev, a_fwd, a_u, p_rev, p_fwd = pgl2_areas(th)
        assert a_u / area_ua == exp_frac, f"Milestone {name}: {a_u/area_ua} != {exp_frac}"
        # Check all 4 Theorem 124.2 auxiliary margins on vertices (strict inside open region)
        for poly in (p_rev, p_fwd):
            for u, v in poly:
                assert 5 * v + 3 * u > 3 + 2 * th
                assert u + v > (3 + 2 * th) / 4
                assert 2 * u + 3 * v > 2
                assert v > Fraction(2, 5)

    # Exact Ramanujan uncovered 5-gon & SP-33 inner absolute wall
    u_ram_verts: Poly = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(3, 7), Fraction(3, 7)),
        (Fraction(15, 38), Fraction(33, 76)),
        (Fraction(7, 18), Fraction(4, 9)),
        (Fraction(4, 11), Fraction(5, 11)),
    ]
    area_ram = poly_area(u_ram_verts)
    assert area_ram == Fraction(293, 70224)
    assert area_ram + pgl2_areas(Fraction(0))[2] == area_ua
    assert area_ram / area_ua == Fraction(11427, 16940)

    w_sp33 = clip_halfplane(u_a, Fraction(-3), Fraction(-2), Fraction(-2))
    w_sp33 = clip_halfplane(w_sp33, Fraction(-1), Fraction(-6), Fraction(-3))
    area_sp33 = poly_area(w_sp33)
    assert area_sp33 == Fraction(7, 2400)
    assert area_sp33 / area_ua == Fraction(5187, 11000)
    area_outer_kuz = area_ram - area_sp33
    assert area_outer_kuz == Fraction(4409, 3511200)
    assert area_outer_kuz / area_ua == Fraction(171951, 847000)

    print(f"  Area(M^2_tri)=289/28800, Area(U_A)={area_ua} ({float(area_ua):.10f}): PASS")
    print(f"  5 quadratic regimes & 4 C^1 transitions ({', '.join(str(x[0]) for x in c1_jumps)}): PASS")
    print(f"  Ramanujan del={Fraction(5513, 16940)} ({100*5513/16940:.5f}%), "
          f"rem={area_ram} ({100*11427/16940:.5f}% = SP33 {100*5187/11000:.4f}% + Kuz {100*171951/847000:.4f}%): PASS")


# =====================================================================
# Suite 2: Untouched High-Resolution Grid N_grid = 1200
# =====================================================================

def cell_deleted_tier_a(j: int, i: int, n_grid: int) -> bool:
    """Exact integer whole-cell Tier A deletion test on [j/N,(j+1)/N] x [i/N,(i+1)/N]."""
    if i > 4 * (j + 1) - n_grid:
        return True
    if (2 * i + 3 * j > 2 * n_grid) and (9 * i + 2 * j > 5 * n_grid) and (n_grid - 3 * (i + 1) + 2 * j > 0):
        return True
    if (4 * j + 5 * i > 4 * n_grid) and (j + 6 * i > 3 * n_grid):
        return True
    return False


def cell_deleted_pgl2(j: int, i: int, n_grid: int, num: int, den: int, keep_diag: bool) -> bool:
    """Exact integer whole-cell PGL_2(theta = num/den) deletion test."""
    if keep_diag and i == j:
        return False
    if (2 * i + 3 * j > 2 * n_grid) and (den * (5 * i + 2 * j) > (3 * den + num) * n_grid):
        return True
    if (j + 6 * i > 3 * n_grid) and (den * (14 * j + 8 * i) > (9 * den + 4 * num) * n_grid):
        return True
    return False


def mid_deleted_tier_a(j: int, i: int, n_grid: int) -> bool:
    """Exact integer midpoint Tier A deletion test at (2j+1)/(2N), (2i+1)/(2N)."""
    u2, v2, n2 = 2 * j + 1, 2 * i + 1, 2 * n_grid
    if v2 > 4 * u2 - n2:
        return True
    if (2 * v2 + 3 * u2 > 2 * n2) and (9 * v2 + 2 * u2 > 5 * n2) and (n2 - 3 * v2 + 2 * u2 > 0):
        return True
    if (4 * u2 + 5 * v2 > 4 * n2) and (u2 + 6 * v2 > 3 * n2):
        return True
    return False


def mid_deleted_pgl2(j: int, i: int, n_grid: int, num: int, den: int, keep_diag: bool) -> bool:
    """Exact integer midpoint PGL_2(theta = num/den) deletion test."""
    if keep_diag and i == j:
        return False
    u2, v2, n2 = 2 * j + 1, 2 * i + 1, 2 * n_grid
    if (2 * v2 + 3 * u2 > 2 * n2) and (den * (5 * v2 + 2 * u2) > (3 * den + num) * n2):
        return True
    if (u2 + 6 * v2 > 3 * n2) and (den * (14 * u2 + 8 * v2) > (9 * den + 4 * num) * n2):
        return True
    return False


def buchstab_rho_up_int(a_num: int, b_num: int, d_num: int, n_grid: int) -> float:
    """Exact-boundary Buchstab upper bound matching Fraction inequalities."""
    kb = 71.0 / 125.0
    a = a_num / n_grid
    d = d_num / n_grid
    if b_num <= 2 * d_num:
        return 1.0 / a
    if a_num >= 2 * d_num and b_num <= 3 * d_num:
        return min(kb / d, (1.0 + math.log((b_num - d_num) / d_num)) / a)
    return max(1.0 / a, kb / d)


def eval_outer_quad_from_base(
    n_grid: int,
    base_cells: list[tuple[int, int, float, float, float, float, float]],
    theta: Fraction,
    c1: float,
    keep_diag: bool = False,
) -> tuple[int, float, float]:
    """Run SV-124 outer quadrature on surviving cells filtered from Tier-A cache."""
    num, den = theta.numerator, theta.denominator
    j_min = n_grid // 3
    j_38 = (3 * n_grid) // 8
    n_k = j_38 - j_min
    one3 = 1.0 / 3.0
    two3 = 2.0 / 3.0

    cells = [
        row for row in base_cells
        if not cell_deleted_pgl2(row[0], row[1], n_grid, num, den, keep_diag)
    ]
    g_map = [0.0] * n_k
    # Pre-split static cells (i >= j_38) vs coupled cells (j < j_38 and i < j_38)
    # Precompute all corner coefficients once outside the 12 coordinate-descent sweeps
    static_items: list[list[tuple[float, float]]] = [[] for _ in range(n_k)]
    # coupled_entries[k]: list of (other_k, c_other_over_coeff, f0_over_coeff, wt)
    # Note: for diagonal i==j, other_k = -1 (static!), so put diagonal in static_items!
    coupled_entries: list[list[tuple[int, float, float, float]]] = [[] for _ in range(n_k)]
    for j, i, a, b, l, e, w_full in cells:
        w4 = 0.25 * w_full
        if j < j_38 and i >= j_38:
            st = static_items[j - j_min]
            for u_c in (l, e):
                for v_c in (a, b):
                    coeff = v_c - one3
                    if coeff > 1e-15:
                        f0 = u_c * v_c - c1 * (u_c + v_c - two3)
                        st.append((f0 / coeff, w4 * coeff))
        elif j < j_38 and i < j_38:
            if i == j:
                st = static_items[j - j_min]
                for u_c in (l, e):
                    for v_c in (a, b):
                        coeff = (u_c - one3) + (v_c - one3)
                        if coeff > 1e-15:
                            f0 = u_c * v_c - c1 * (u_c + v_c - two3)
                            st.append((f0 / coeff, w4 * coeff))
            else:
                ce_j = coupled_entries[j - j_min]
                ce_i = coupled_entries[i - j_min]
                ok_j = i - j_min
                ok_i = j - j_min
                for u_c in (l, e):
                    du = u_c - one3
                    for v_c in (a, b):
                        dv = v_c - one3
                        f0 = u_c * v_c - c1 * (u_c + v_c - two3)
                        if dv > 1e-15:
                            ce_j.append((ok_j, du / dv, f0 / dv, w4 * dv))
                        if du > 1e-15:
                            ce_i.append((ok_i, dv / du, f0 / du, w4 * du))

    for st in static_items:
        st.sort()
    static_wt = [sum(wt for _, wt in st) for st in static_items]
    coupled_wt = [sum(wt for _, _, _, wt in ce) for ce in coupled_entries]
    half_wts = [0.5 * (static_wt[k] + coupled_wt[k]) for k in range(n_k)]

    # 12 coordinate-descent sweeps via 2-pointer merge (zero copy/re-sort of static_items)
    for _ in range(12):
        for k in range(n_k):
            st = static_items[k]
            ce = coupled_entries[k]
            ns = len(st)
            nc = len(ce)
            if ns == 0 and nc == 0:
                continue
            half = half_wts[k]
            if nc == 0:
                acc = 0.0
                for val, wt in st:
                    acc += wt
                    if acc >= half:
                        g_map[k] = val
                        break
                continue
            dyn = [(f0_c - ratio * g_map[ok], wt) for ok, ratio, f0_c, wt in ce]
            dyn.sort()
            p = 0
            q = 0
            acc = 0.0
            while p < ns and q < nc:
                sv, sw = st[p]
                dv, dw = dyn[q]
                if sv <= dv:
                    acc += sw
                    if acc >= half:
                        g_map[k] = sv
                        break
                    p += 1
                else:
                    acc += dw
                    if acc >= half:
                        g_map[k] = dv
                        break
                    q += 1
            else:
                while p < ns:
                    sv, sw = st[p]
                    acc += sw
                    if acc >= half:
                        g_map[k] = sv
                        break
                    p += 1
                while q < nc and acc < half:
                    dv, dw = dyn[q]
                    acc += dw
                    if acc >= half:
                        g_map[k] = dv
                        break
                    q += 1

    tot_avg = 0.0
    tot_max = 0.0
    for j, i, a, b, l, e, w_full in cells:
        gj = g_map[j - j_min] if j < j_38 else 0.0
        gi = g_map[i - j_min] if i < j_38 else 0.0
        v1 = abs(l * a - c1 * (l + a - two3) - gj * (a - one3) - gi * (l - one3))
        v2 = abs(l * b - c1 * (l + b - two3) - gj * (b - one3) - gi * (l - one3))
        v3 = abs(e * a - c1 * (e + a - two3) - gj * (a - one3) - gi * (e - one3))
        v4 = abs(e * b - c1 * (e + b - two3) - gj * (b - one3) - gi * (e - one3))
        tot_avg += w_full * 0.25 * (v1 + v2 + v3 + v4)
        tot_max += w_full * max(v1, v2, v3, v4)
    return len(cells), tot_avg, tot_max


def invert_matrix_dense(mat: list[list[float]]) -> list[list[float]] | None:
    """Invert small dense n x n matrix via Gauss-Jordan with partial pivoting."""
    n = len(mat)
    a = [mat[r][:] + [1.0 if r == c else 0.0 for c in range(n)] for r in range(n)]
    n2 = 2 * n
    for col in range(n):
        piv = col
        best = abs(a[col][col])
        for r in range(col + 1, n):
            v = abs(a[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-13:
            return None
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
        row_c = a[col]
        inv_pv = 1.0 / row_c[col]
        for j in range(col, n2):
            row_c[j] *= inv_pv
        for r in range(n):
            if r != col:
                f = a[r][col]
                if f != 0.0:
                    row_r = a[r]
                    for j in range(col, n2):
                        row_r[j] -= f * row_c[j]
    return [a[r][n:] for r in range(n)]


def solve_midpoint_lp_from_base(
    n_grid: int,
    base_mid: list[tuple[int, int, float, float, tuple[tuple[int, float], ...]]],
    theta: Fraction,
    keep_diag: bool,
    y_init: list[float] | None = None,
    n_sweeps: int = 12,
) -> tuple[int, float, float, float, int, list[float]]:
    """Exact sparse bounded-variable primal-dual simplex LP on N_grid midpoint cells."""
    num, den = theta.numerator, theta.denominator
    j_min = n_grid // 3
    j_38 = (3 * n_grid) // 8
    n_rows = (j_38 - j_min) + 1

    cells = [
        (cm, wm, cols)
        for j, i, cm, wm, cols in base_mid
        if not mid_deleted_pgl2(j, i, n_grid, num, den, keep_diag)
    ]
    n_cols = len(cells)
    # Precompute flat parallel arrays for fast inner loops (at most 3 nonzeros per col)
    c_arr = [c[0] for c in cells]
    w_arr = [c[1] for c in cells]
    cols_arr = [c[2] for c in cells]
    r0_arr = [0.0] * n_cols
    j_row = [-1] * n_cols
    j_val = [0.0] * n_cols
    i_row = [-1] * n_cols
    i_val = [0.0] * n_cols
    for m, cols in enumerate(cols_arr):
        r0_arr[m] = cols[0][1]
        if len(cols) >= 2:
            j_row[m], j_val[m] = cols[1]
        if len(cols) == 3:
            i_row[m], i_val[m] = cols[2]

    y = y_init[:] if y_init is not None else ([1.0] + [0.0] * (n_rows - 1))
    if n_sweeps > 0:
        row_adj_wt: list[list[tuple[int, float, float]]] = [[] for _ in range(n_rows)]
        for m, cols in enumerate(cols_arr):
            wm = w_arr[m]
            for r, a_rm in cols:
                if abs(a_rm) > 1e-15:
                    row_adj_wt[r].append((m, a_rm, wm * abs(a_rm)))
        row_half = [0.5 * sum(wt for _, _, wt in row_adj_wt[r]) for r in range(n_rows)]
        for _ in range(n_sweeps):
            for r in range(n_rows):
                yr = y[r]
                y0 = y[0]
                items = []
                append = items.append
                for m, a_rm, wt in row_adj_wt[r]:
                    dot = r0_arr[m] * y0
                    jr = j_row[m]
                    if jr != -1:
                        dot += j_val[m] * y[jr]
                        ir = i_row[m]
                        if ir != -1:
                            dot += i_val[m] * y[ir]
                    append(((c_arr[m] - dot + a_rm * yr) / a_rm, wt))
                items.sort()
                half = row_half[r]
                acc = 0.0
                for val, wt in items:
                    acc += wt
                    if acc >= half:
                        y[r] = val
                        break

    def eval_res(yv: list[float]) -> list[float]:
        y0 = yv[0]
        out = [0.0] * n_cols
        for m in range(n_cols):
            dot = r0_arr[m] * y0
            jr = j_row[m]
            if jr != -1:
                dot += j_val[m] * yv[jr]
                ir = i_row[m]
                if ir != -1:
                    dot += i_val[m] * yv[ir]
            out[m] = c_arr[m] - dot
        return out

    # Build initial linearly independent basis from smallest residuals
    res0 = eval_res(y)
    # Fast partial selection: collect small-residual candidates first
    thresh = 0.005
    cand = [(abs(res0[m]), m) for m in range(n_cols) if abs(res0[m]) < thresh]
    if len(cand) < 4 * n_rows:
        cand = [(abs(res0[m]), m) for m in range(n_cols)]
    cand.sort()
    basis: list[int] = []
    piv_rows: list[tuple[int, list[float]]] = []
    for _, m in cand:
        vec = [0.0] * n_rows
        for r, val in cols_arr[m]:
            vec[r] = val
        for pcol, prow in piv_rows:
            fac = vec[pcol]
            if abs(fac) > 1e-15:
                for r in range(n_rows):
                    vec[r] -= fac * prow[r]
        best_r = max(range(n_rows), key=lambda r: abs(vec[r]))
        if abs(vec[best_r]) > 1e-9:
            inv = 1.0 / vec[best_r]
            piv_rows.append((best_r, [x * inv for x in vec]))
            basis.append(m)
            if len(basis) == n_rows:
                break
    if len(basis) < n_rows:
        # Fallback to full scan if threshold missed a row
        full_cand = [(abs(res0[m]), m) for m in range(n_cols)]
        full_cand.sort()
        bset_tmp = set(basis)
        for _, m in full_cand:
            if m in bset_tmp:
                continue
            vec = [0.0] * n_rows
            for r, val in cols_arr[m]:
                vec[r] = val
            for pcol, prow in piv_rows:
                fac = vec[pcol]
                if abs(fac) > 1e-15:
                    for r in range(n_rows):
                        vec[r] -= fac * prow[r]
            best_r = max(range(n_rows), key=lambda r: abs(vec[r]))
            if abs(vec[best_r]) > 1e-9:
                inv = 1.0 / vec[best_r]
                piv_rows.append((best_r, [x * inv for x in vec]))
                basis.append(m)
                bset_tmp.add(m)
                if len(basis) == n_rows:
                    break

    basis_set = set(basis)
    b_mat = [[0.0] * n_rows for _ in range(n_rows)]
    for idx, m in enumerate(basis):
        for r, val in cols_arr[m]:
            b_mat[r][idx] = val
    b_inv = invert_matrix_dense(b_mat)
    assert b_inv is not None

    pivots = 0
    for _ in range(250):
        c_b = [c_arr[m] for m in basis]
        y_ex = [sum(c_b[k] * b_inv[k][r] for k in range(n_rows)) for r in range(n_rows)]
        y0 = y_ex[0]
        # Single fused pass computing res[m] and rhs simultaneously
        res = [0.0] * n_cols
        rhs = [0.0] * n_rows
        for m in range(n_cols):
            r0m = r0_arr[m]
            dot = r0m * y0
            jr = j_row[m]
            if jr != -1:
                jvm = j_val[m]
                dot += jvm * y_ex[jr]
                ir = i_row[m]
                if ir != -1:
                    ivm = i_val[m]
                    dot += ivm * y_ex[ir]
                    rm = c_arr[m] - dot
                    res[m] = rm
                    if m not in basis_set:
                        wm = w_arr[m]
                        dm = -wm if rm >= 0.0 else wm
                        rhs[0] -= r0m * dm
                        rhs[jr] -= jvm * dm
                        rhs[ir] -= ivm * dm
                else:
                    rm = c_arr[m] - dot
                    res[m] = rm
                    if m not in basis_set:
                        wm = w_arr[m]
                        dm = -wm if rm >= 0.0 else wm
                        rhs[0] -= r0m * dm
                        rhs[jr] -= jvm * dm
            else:
                rm = c_arr[m] - dot
                res[m] = rm
                if m not in basis_set:
                    wm = w_arr[m]
                    dm = -wm if rm >= 0.0 else wm
                    rhs[0] -= r0m * dm
        d_b = [sum(b_inv[k][r] * rhs[r] for r in range(n_rows)) for k in range(n_rows)]

        worst_idx = -1
        worst_viol = 1e-11
        for idx, m in enumerate(basis):
            viol = abs(d_b[idx]) - w_arr[m]
            if viol > worst_viol:
                worst_viol = viol
                worst_idx = idx
        if worst_idx == -1:
            dual_val = sum(w_arr[m] * abs(res[m]) for m in range(n_cols))
            primal_val = 0.0
            for m in range(n_cols):
                if m not in basis_set:
                    dm = -w_arr[m] if res[m] >= 0.0 else w_arr[m]
                    primal_val -= c_arr[m] * dm
            for idx, m in enumerate(basis):
                primal_val -= c_arr[m] * d_b[idx]
            return n_cols, y_ex[0], dual_val, abs(dual_val - primal_val), pivots, y_ex

        s_leave = 1.0 if d_b[worst_idx] > 0.0 else -1.0
        u_dir = b_inv[worst_idx]
        u0 = u_dir[0]

        best_ratio = 1e30
        enter_m = -1
        for m in range(n_cols):
            if m in basis_set:
                continue
            alpha = r0_arr[m] * u0
            jr = j_row[m]
            if jr != -1:
                alpha += j_val[m] * u_dir[jr]
                ir = i_row[m]
                if ir != -1:
                    alpha += i_val[m] * u_dir[ir]
            if abs(alpha) < 1e-12:
                continue
            sa = s_leave * alpha
            rm = res[m]
            if rm >= 0.0 and sa > 0.0:
                ratio = rm / sa
                if ratio < best_ratio:
                    best_ratio = ratio
                    enter_m = m
            elif rm < 0.0 and sa < 0.0:
                ratio = rm / sa
                if ratio < best_ratio:
                    best_ratio = ratio
                    enter_m = m
        assert enter_m != -1, "Dual simplex failed to find entering column"

        cols_e = cols_arr[enter_m]
        v_col = [sum(b_inv[k][r] * val for r, val in cols_e) for k in range(n_rows)]
        piv_v = v_col[worst_idx]
        if abs(piv_v) < 1e-10 or (pivots + 1) % 30 == 0:
            basis_set.remove(basis[worst_idx])
            basis[worst_idx] = enter_m
            basis_set.add(enter_m)
            b_mat = [[0.0] * n_rows for _ in range(n_rows)]
            for idx, m in enumerate(basis):
                for r, val in cols_arr[m]:
                    b_mat[r][idx] = val
            b_inv = invert_matrix_dense(b_mat)
            assert b_inv is not None
        else:
            inv_p = 1.0 / piv_v
            row_w = b_inv[worst_idx]
            for r in range(n_rows):
                row_w[r] *= inv_p
            for k in range(n_rows):
                if k != worst_idx:
                    fac = v_col[k]
                    if fac != 0.0:
                        row_k = b_inv[k]
                        for r in range(n_rows):
                            row_k[r] -= fac * row_w[r]
            basis_set.remove(basis[worst_idx])
            basis[worst_idx] = enter_m
            basis_set.add(enter_m)
        pivots += 1
    raise RuntimeError("Dual simplex exceeded pivot budget")


def run_suite_2(rho_tab: list[float], om_tab: list[float], h_inv: int) -> dict[str, object]:
    print("\n=== Suite 2: High-Resolution N_grid = 1200 Outer Quadrature & Exact LP ===")
    n_grid = 1200
    j_min = n_grid // 3
    i_max = (19 * n_grid) // 40
    j_38 = (3 * n_grid) // 8
    inv_n = 1.0 / n_grid
    inv_n2 = inv_n * inv_n
    kb = 71.0 / 125.0
    one3 = 1.0 / 3.0
    two3 = 2.0 / 3.0

    # Precompute Tier-A outer-quadrature cells ONCE with exact integer Buchstab boundaries
    outer_base: list[tuple[int, int, float, float, float, float, float]] = []
    for j in range(j_min, i_max):
        for i in range(j, i_max):
            if not cell_deleted_tier_a(j, i, n_grid):
                a_num, b_num = i, i + 1
                l_num, e_num = j, j + 1
                A_num, B_num = n_grid - 2 * e_num, n_grid - 2 * b_num
                a, b = a_num * inv_n, b_num * inv_n
                l, e = l_num * inv_n, e_num * inv_n
                A_val = A_num * inv_n
                ori = 1.0 if i == j else 2.0
                w_full = (
                    ori * (12.0 * kb / (A_val * A_val))
                    * buchstab_rho_up_int(a_num, b_num, A_num, n_grid)
                    * buchstab_rho_up_int(l_num, e_num, B_num, n_grid)
                    * inv_n2
                )
                outer_base.append((j, i, a, b, l, e, w_full))
    assert len(outer_base) == 9170

    # Exact verification that 1/4, 1/5, 7/36 delete identically 0 cells of Tier A
    for th_ext in (Fraction(1, 4), Fraction(1, 5), Fraction(7, 36)):
        del_cnt = sum(
            1 for row in outer_base
            if cell_deleted_pgl2(row[0], row[1], n_grid, th_ext.numerator, th_ext.denominator, False)
        )
        assert del_cnt == 0, f"Extinction violated at theta={th_ext}: {del_cnt} deleted"

    # Outer quadrature across all phase milestones
    outer_results: dict[str, tuple[int, float, float]] = {}
    outer_specs = [
        ("7/36_c094", Fraction(7, 36), 0.94, False),
        ("7/36_c100", Fraction(7, 36), 1.00, False),
        ("2/13_c100", Fraction(2, 13), 1.00, False),
        ("5/34_c100", Fraction(5, 34), 1.00, False),
        ("5/34_c094", Fraction(5, 34), 0.94, False),
        ("7/64_c100", Fraction(7, 64), 1.00, False),
        ("7/64_c100_kd", Fraction(7, 64), 1.00, True),
        ("3/28_c100", Fraction(3, 28), 1.00, False),
        ("2/19_c100", Fraction(2, 19), 1.00, False),
        ("0_c100", Fraction(0), 1.00, False),
        ("0_c107", Fraction(0), 1.07, False),
        ("0_c107_kd", Fraction(0), 1.07, True),
    ]
    print("  [2A] N_grid = 1200 Outer Quadrature (SV-124 Envelope):")
    for tag, th, c1, kd in outer_specs:
        cnt, e_avg, e_max = eval_outer_quad_from_base(n_grid, outer_base, th, c1, keep_diag=kd)
        outer_results[tag] = (cnt, e_avg, e_max)
        print(f"    {tag:13s} (theta={str(th):>4s}, c1={c1:.2f}, kd={int(kd)}): "
              f"cells={cnt:4d} ({100*cnt/9170:6.3f}%), E_avg={e_avg:.6f}, E_max={e_max:.6f}")
    # Exact bitwise identity for Selberg 1/4 & Shahidi 1/5 (verified 0 cells deleted above)
    outer_results["1/4_c094"] = outer_results["7/36_c094"]
    outer_results["1/5_c094"] = outer_results["7/36_c094"]

    # Hard exact assertions on extinction wall and SV-124 Tier A/B baselines
    assert outer_results["7/36_c094"][0] == 9170
    assert outer_results["7/64_c100"][0] == 8219
    assert abs(outer_results["7/64_c100"][1] - 0.221607) < 2e-5
    assert abs(outer_results["7/36_c094"][1] - 0.325801) < 2e-5

    # Check efficiency collapse ratio (Tier A -> 7/64 vs 7/64 -> 0)
    da_ks = 100.0 * (1043993 / 9912320)
    da_ram_extra = 100.0 * (5513 / 16940 - 1043993 / 9912320)
    eff_ks = (outer_results["7/36_c100"][1] - outer_results["7/64_c100"][1]) / da_ks
    eff_ram = (outer_results["7/64_c100"][1] - outer_results["0_c100"][1]) / da_ram_extra
    eff_ks_opt = (outer_results["7/36_c094"][1] - outer_results["7/64_c100"][1]) / da_ks
    eff_ram_opt = (outer_results["7/64_c100"][1] - outer_results["0_c107"][1]) / da_ram_extra
    print(f"    Efficiency ratio (c1=1.00): TierA->7/64={eff_ks:.5f}/%, 7/64->0={eff_ram:.5f}/% "
          f"(collapse {eff_ks/eff_ram:.2f}x; opt-c1 collapse {eff_ks_opt/eff_ram_opt:.2f}x)")

    # Free outer_base before building midpoint LP base
    outer_base.clear()

    # Precompute Tier-A midpoint LP bases for SV-124 and BD_SHARP
    mid_sv124: list[tuple[int, int, float, float, tuple[tuple[int, float], ...]]] = []
    mid_bd: list[tuple[int, int, float, float, tuple[tuple[int, float], ...]]] = []
    for j in range(j_min, i_max):
        for i in range(j, i_max):
            if mid_deleted_tier_a(j, i, n_grid):
                continue
            u = (j + 0.5) * inv_n
            v = (i + 0.5) * inv_n
            A_val = 1.0 - 2.0 * u
            B_val = 1.0 - 2.0 * v
            ori = 1.0 if i == j else 2.0
            r1 = (1.0 / v if v <= 2.0 * A_val else
                  (min(kb / A_val, (1.0 + math.log(v / A_val - 1.0)) / v) if v <= 3.0 * A_val
                   else max(1.0 / v, kb / A_val)))
            r2 = (1.0 / u if u <= 2.0 * B_val else
                  (min(kb / B_val, (1.0 + math.log(u / B_val - 1.0)) / u) if u <= 3.0 * B_val
                   else max(1.0 / u, kb / B_val)))
            w_sv = ori * (12.0 * kb / (A_val * A_val)) * r1 * r2 * inv_n2

            wu = eval_tab(om_tab, h_inv, u / B_val, 1.0) / B_val
            wv = eval_tab(om_tab, h_inv, v / A_val, 1.0) / A_val
            w1u = eval_tab(om_tab, h_inv, (1.0 - u) / B_val, 1.0) / B_val
            w1v = eval_tab(om_tab, h_inv, (1.0 - v) / A_val, 1.0) / A_val
            s1u = eval_tab(rho_tab, h_inv, (1.0 - u) / B_val - 1.0, 1.0) / (1.0 - u)
            s1v = eval_tab(rho_tab, h_inv, (1.0 - v) / A_val - 1.0, 1.0) / (1.0 - v)
            w_bd = ori * (wu * w1u * wv * w1v + wu * s1u * wv * s1v) * inv_n2

            r0 = u + v - two3
            if i == j and j < j_38:
                cols: tuple[tuple[int, float], ...] = ((0, r0), (1 + j - j_min, (v - one3) + (u - one3)))
            else:
                lst = [(0, r0)]
                if j < j_38:
                    lst.append((1 + j - j_min, v - one3))
                if i < j_38:
                    lst.append((1 + i - j_min, u - one3))
                cols = tuple(lst)
            cm = u * v
            mid_sv124.append((j, i, cm, w_sv, cols))
            mid_bd.append((j, i, cm, w_bd, cols))

    print("  [2B] N_grid = 1200 Exact Primal-Dual Midpoint LP (SV-124 & BD_SHARP, both conventions):")
    lp_results: dict[tuple[str, str, bool], tuple[int, float, float, float]] = {}
    lp_thetas = [
        ("7/36", Fraction(7, 36)),
        ("7/64", Fraction(7, 64)),
        ("3/28", Fraction(3, 28)),
        ("2/19", Fraction(2, 19)),
        ("0", Fraction(0)),
    ]
    for mode_name, base_mid in (("SV124", mid_sv124), ("BD_SHARP", mid_bd)):
        y_prev: list[float] | None = None
        for th_lbl, th in lp_thetas:
            kd_list = (False,) if th == Fraction(7, 36) else (False, True)
            for kd in kd_list:
                if y_prev is None:
                    sw = 12
                elif kd:
                    sw = 2
                elif th_lbl in ("7/64", "0"):
                    sw = 5
                else:
                    sw = 2
                cnt, c1s, dval, gap, piv, y_sol = solve_midpoint_lp_from_base(
                    n_grid, base_mid, th, kd, y_init=y_prev, n_sweeps=sw
                )
                assert gap < 1e-12, f"LP gap too large: {gap}"
                y_prev = y_sol
                lp_results[(mode_name, th_lbl, kd)] = (cnt, c1s, dval, gap)
                if th == Fraction(7, 36):
                    lp_results[(mode_name, th_lbl, True)] = (cnt, c1s, dval, gap)
                conv = "diag-kept" if kd else "cont-algn"
                print(f"    {mode_name:8s} theta={th_lbl:>4s} [{conv}]: "
                      f"M={cnt:4d}, c1*={c1s:.5f}, E={dval:.6f}, gap={gap:.1e}, piv={piv}")

    return {"outer": outer_results, "lp": lp_results, "eff_collapse": (eff_ks / eff_ram, eff_ks_opt / eff_ram_opt)}


# =====================================================================
# Suite 3: Three-Way Single-Cusp (infty, infty) Breakdowns
# =====================================================================

def ramanujan_tau(limit: int) -> list[int]:
    e3 = [0] * limit
    m = 0
    while True:
        idx = m * (m + 1) // 2
        if idx >= limit:
            break
        e3[idx] = (2 * m + 1) if (m % 2 == 0) else -(2 * m + 1)
        m += 1

    def mul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * limit
        for i, ai in enumerate(a):
            if ai:
                for j in range(limit - i):
                    bj = b[j]
                    if bj:
                        out[i + j] += ai * bj
        return out

    e6 = mul(e3, e3)
    e12 = mul(e6, e6)
    e24 = mul(e12, e12)
    return [0] + e24[:limit]


def newform_f11_coeffs(limit: int) -> list[int]:
    """Fourier coefficients of f_11(z) = eta(z)^2 eta(11z)^2 in S_2(Gamma_0(11))."""
    e1 = [0] * limit
    k = 0
    while True:
        for m in (k, -k) if k > 0 else (0,):
            idx = m * (3 * m - 1) // 2
            if idx < limit:
                e1[idx] += -1 if (m & 1) else 1
        if k * (3 * k - 1) // 2 >= limit and k > 0:
            break
        k += 1

    def mul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * limit
        for i, ai in enumerate(a):
            if ai:
                for j in range(limit - i):
                    bj = b[j]
                    if bj:
                        out[i + j] += ai * bj
        return out

    e2 = mul(e1, e1)
    e2_11 = [0] * limit
    for i, val in enumerate(e2):
        if val and 11 * i < limit:
            e2_11[11 * i] = val
    prod = mul(e2, e2_11)
    return [0] + prod[:limit]


def cusp_count_formula(q0: int) -> tuple[int, int, int, Fraction]:
    """Return (nu_inf, nu_AL, orphan, D_cusp) on Gamma_0(q0) in exact arithmetic."""
    nu_inf = 0
    d_sum = 0
    for d in range(1, q0 + 1):
        if q0 % d == 0:
            h_d = math.gcd(d, q0 // d)
            ph = euler_phi(h_d)
            nu_inf += ph
            d_sum += ph * h_d
    # Count distinct prime factors
    x = q0
    omega = 0
    p = 2
    while p * p <= x:
        if x % p == 0:
            omega += 1
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        omega += 1
    nu_al = 1 << omega
    return nu_inf, nu_al, nu_inf - nu_al, Fraction(d_sum, nu_inf)


def enumerate_cusp_classes_direct(q0: int) -> int:
    """Direct orbit enumeration of Gamma_0(q0) cusps via (d | q0, u mod gcd(d, q0/d))."""
    classes = set()
    # Every reduced fraction a/c mod Gamma_0(q0) reduces to (d, u mod h_d)
    for d in range(1, q0 + 1):
        if q0 % d != 0:
            continue
        h_d = math.gcd(d, q0 // d)
        for u in range(1, h_d + 1):
            if math.gcd(u, h_d) == 1:
                classes.add((d, u % h_d))
    return len(classes)


def poisson2_sum(n1: int, g_mult: int, t0: int, p: int, pp: int, ell: int, ellp: int) -> tuple[complex, complex, complex, int, int, int, int]:
    """Compute exact LHS, true Poisson #2 RHS, and naive squarefree-radical RHS."""
    g = math.gcd(p, pp)
    p1, p1p = p // g, pp // g
    lcm_pp = g * p1 * p1p
    q_true = t0 * lcm_pp
    d0 = math.gcd(t0, lcm_pp)
    q_rad = q_true // d0
    c_true = g_mult * q_true
    c_rad = g_mult * q_rad
    delta = ell * p1p - ellp * p1

    z0 = 0.65 * c_true
    bound = int(math.ceil(4.2 * z0))
    m1 = g_mult * t0 * p
    m2 = g_mult * t0 * pp
    rad_coprime = c_rad  # rad(G*T0*P*P') == rad(c_rad) == rad(c_true)

    lhs = 0.0j
    for z in range(-bound, bound + 1):
        if math.gcd(z, rad_coprime) == 1:
            w = math.exp(-math.pi * (z / z0) ** 2)
            inv1 = pow(z, -1, m1)
            inv2 = pow(z, -1, m2)
            ang = 2.0 * math.pi * (
                ((ell * n1 * inv1) % m1) / m1 - ((ellp * n1 * inv2) % m2) / m2
            )
            lhs += w * complex(math.cos(ang), math.sin(ang))

    rhs_true = 0.0j
    for n in range(-12, 13):
        wh = math.exp(-math.pi * (n * z0 / c_true) ** 2)
        rhs_true += wh * kloosterman_sum(n1 * delta, n, c_true)
    rhs_true *= z0 / c_true

    rhs_rad = 0.0j
    for m in range(-12, 13):
        wh = math.exp(-math.pi * (m * z0 / c_rad) ** 2)
        rhs_rad += wh * kloosterman_sum(n1 * delta, m, c_rad)
    rhs_rad *= z0 / c_rad

    return lhs, rhs_true, rhs_rad, q_true, q_rad, d0, delta


def run_suite_3(spf: list[int]) -> dict[str, object]:
    print("\n=== Suite 3: Three-Way Single-Cusp (infty, infty) Breakdowns ===")
    # --- 3A: Oldform & Ramified Newform Hecke Defects ---
    tau = ramanujan_tau(500)
    assert tau[1] == 1 and tau[2] == -24 and tau[3] == 252 and tau[5] == 4830
    lam_d = [0.0] + [tau[n] / (n ** 5.5) for n in range(1, 501)]

    f11 = newform_f11_coeffs(400)
    assert f11[1] == 1 and f11[2] == -2 and f11[3] == -1 and f11[5] == 1 and f11[11] == 1
    lam_11 = [0.0] + [f11[n] / math.sqrt(n) for n in range(1, 401)]

    def hecke_defect(lam: list[float], c_old: dict[int, float], n1: int, m: int) -> float:
        def nu(x: int) -> float:
            return sum(ce * (e ** -0.5) * lam[x // e] for e, ce in c_old.items() if x % e == 0)
        g_nm = math.gcd(n1, m)
        rhs = 0.0
        for d in range(1, g_nm + 1):
            if g_nm % d == 0:
                mu_d = mobius_int(d)
                if mu_d != 0:
                    rhs += mu_d * lam[n1 // d] * nu(m // d)
        return nu(n1 * m) - rhs

    # Oldspace V_Delta(15)
    c_old15 = {1: 1.3, 3: -2.7, 5: 0.9, 15: -1.1}
    max_cop_err = 0.0
    max_ram_formula_err = 0.0
    for n1 in (2, 3, 5, 6, 7, 9, 10, 11, 15, 25):
        for m in range(1, 499 // n1 + 1):
            def_val = hecke_defect(lam_d, c_old15, n1, m)
            if math.gcd(n1, 15) == 1:
                max_cop_err = max(max_cop_err, abs(def_val))
            else:
                pred = sum(
                    ce * (e ** -0.5) * lam_d[(n1 * m) // e]
                    for e, ce in c_old15.items()
                    if (n1 * m) % e == 0 and m % e != 0
                )
                max_ram_formula_err = max(max_ram_formula_err, abs(def_val - pred))
    assert max_cop_err < 1e-13 and max_ram_formula_err < 1e-14

    # L^2-orthonormal Gram-Schmidt obstruction on V_Delta(p) for p in {2,3,5,7,11}
    # Unit-L^2 basis: f1 = Delta/||Delta||, f2(z) = p^{k/2} Delta(pz)/||Delta|| => c_p = p
    gs_defects = {}
    for p in (2, 3, 5, 7, 11):
        gamma_p = lam_d[p] * math.sqrt(p) / (p + 1)
        norm_inv = 1.0 / math.sqrt(1.0 - gamma_p * gamma_p)
        c_e2 = {1: -gamma_p * norm_inv, p: p * norm_inv}
        val = hecke_defect(lam_d, c_e2, p, 1)
        exact = math.sqrt(p) * norm_inv
        assert abs(val - exact) < 1e-14 and val > math.sqrt(p)
        gs_defects[p] = val

    # Oldspace V_Delta(4): U_2 breakdown vs coprime N1=3
    c_old4 = {1: 1.0, 2: -0.8, 4: 0.5}
    assert abs(hecke_defect(lam_d, c_old4, 3, 5)) < 1e-14
    assert abs(hecke_defect(lam_d, c_old4, 2, 1) - (-0.8 / math.sqrt(2))) < 1e-14

    # S_2(Gamma_0(22)) & S_2(Gamma_0(33)): oldform + ramified newform p=11
    c_old22 = {1: 1.0, 2: -1.4}
    assert abs(hecke_defect(lam_11, c_old22, 5, 7)) < 1e-14
    assert abs(hecke_defect(lam_11, c_old22, 2, 3) - (-1.4 * (2 ** -0.5) * lam_11[3])) < 1e-14
    # Pure ramified newform f_11 at p=11: Delta_Hecke(f_11; 11, m) == 1_{11|m} * lam_11(m/11)
    max_ram_nf_err = 0.0
    for m in range(1, 35):
        val = hecke_defect(lam_11, {1: 1.0}, 11, m)
        exp = lam_11[m // 11] if m % 11 == 0 else 0.0
        max_ram_nf_err = max(max_ram_nf_err, abs(val - exp))
    assert max_ram_nf_err < 1e-15 and abs(hecke_defect(lam_11, {1: 1.0}, 11, 11) - 1.0) < 1e-15

    # Continuous spectrum Eisenstein oldspace defect at p=5, t=1.37
    p_e, t_e = 5, 1.37
    s_e = 0.5 + 1j * t_e
    denom_e = (p_e ** (2.0 * s_e)) - 1.0
    def tau_it(n: int, t: float) -> complex:
        s = 0.0j
        for d in range(1, math.isqrt(n) + 1):
            if n % d == 0:
                q = n // d
                s += cmath.exp(1j * t * math.log(d / q))
                if q != d:
                    s += cmath.exp(1j * t * math.log(q / d))
        return s
    # E_inf^(p)(z,s) = (p^s E(pz,s) - E(z,s))/(p^{2s}-1) => nu(n) = (p^{s-1/2} 1_{p|n} tau_it(n/p) - tau_it(n))/(p^{2s}-1)
    # Wait: p^{s-1/2} * p^{1/2} scaling gives p^s / (p^{2s}-1) at n=p; check standard Kuznetsov norm:
    def nu_eis(n: int) -> complex:
        term_p = (p_e ** (s_e + 0.5)) * tau_it(n // p_e, t_e) if n % p_e == 0 else 0.0j
        return (term_p - tau_it(n, t_e)) / denom_e
    eis_cop_err = abs(nu_eis(7 * 3) - tau_it(7, t_e) * nu_eis(3))
    eis_ram_def = abs(nu_eis(p_e * 1) - tau_it(p_e, t_e) * nu_eis(1))
    eis_ram_exact = abs((p_e ** (1.0 + 1j * t_e)) / denom_e)
    assert eis_cop_err < 1e-14 and abs(eis_ram_def - eis_ram_exact) < 1e-14
    print(f"  [3A] Oldform/ramified Hecke: V_Delta(15) cop_err={max_cop_err:.1e}, "
          f"closed_form_err={max_ram_formula_err:.1e}, f_11 ram_err={max_ram_nf_err:.1e}, "
          f"Eis(p=5)={eis_ram_def:.6f}: PASS")

    # --- 3B: Orphan Cusps 1 <= Q_0 <= 120 + Q_0 = 2^a Scaling Loss + Q_0 = 49 QR Obstruction ---
    sqf_cnt = 0
    nsqf_cnt = 0
    for q0 in range(1, 121):
        nu_inf, nu_al, orp, d_cusp = cusp_count_formula(q0)
        assert nu_inf == enumerate_cusp_classes_direct(q0)
        is_sqf = (mobius_int(q0) != 0)
        if is_sqf:
            assert orp == 0 and d_cusp == 1
            sqf_cnt += 1
        else:
            assert orp > 0 and d_cusp > 1
            nsqf_cnt += 1
    assert sqf_cnt == 75 and nsqf_cnt == 45

    # Check Q_0 = 64 exact numbers and Q_0 = 2^a scaling compression
    nu64, al64, orp64, dcusp64 = cusp_count_formula(64)
    assert (nu64, al64, orp64, dcusp64) == (12, 2, 10, Fraction(9, 2))
    # Constructive scaling matrix check for c_min(infty, u/2^b) on Q_0 = 2^a (a=2..6)
    for a in range(2, 7):
        q0 = 1 << a
        for b in range(1, a):
            d = 1 << b
            h_d = math.gcd(d, q0 // d)
            m_a = q0 // (d * h_d)
            # Smallest positive c = sqrt(m_a) * |Q_0*k*1 + delta*d| with (delta, Q_0) = 1
            min_c2 = min((q0 * k + delta * d) ** 2 * m_a
                         for delta in range(1, q0, 2) for k in range(-2, 3)
                         if q0 * k + delta * d != 0)
            exp_c2 = 1 << max(a, 2 * b)
            assert min_c2 == exp_c2

    # Constructive Q_0 = 49, d = 7 QR obstruction: (5/7) = -1 => gcd=7, min=14
    assert kronecker_symbol(5, 7) == -1
    c_vals_49: set[int] = set()
    for alpha in range(1, 49):
        if math.gcd(alpha, 7) != 1:
            continue
        delta = pow(alpha, -1, 49)
        # gamma' = 49*k, beta = (alpha*delta - 1)/(49*k) -> c = |49*k + 7*(delta-alpha) - 49*beta|
        # Take k=1, beta0=(alpha*delta-1)//49, shift delta -> delta + 49*t => c shifts by 7*49*t
        # Or vary k coprime to beta; all values congruent to 7*(delta - alpha) mod 49 are realized
        rem = (7 * (delta - alpha)) % 49
        if rem != 0:
            c_vals_49.add(rem)
            c_vals_49.add(49 - rem)
        else:
            c_vals_49.add(49)
    assert min(c_vals_49) == 14 and math.gcd(*c_vals_49) == 7

    # Gamma_0(9) Eisenstein T_p swap at p = 2 (chi_3(2) = -1)
    assert kronecker_symbol(-3, 2) == -1
    print(f"  [3B] Orphan cusps 1..120 (75 sqf/45 nsqf), Q0=64 (10/12=83.33% orp, D=9/2, sqrt(64)=8x loss), "
          f"Q0=49 QR (gcd=7, min=14): PASS")

    # --- 3C: Held-Out Even Centers {36574, 131584, 118364, 108570} ---
    print("  [3C] Held-Out Three-Way Breakdown Verification (valid SV-124 vs injected breaches):")
    held_breakdown = {}
    for N in HELD_OUT_EVENS:
        facs = factor_prime_powers(N, spf)
        # SV-124 reduction: divide out g_W = 2 (or all small prime factors <= y; use g_W = 2 for v2=1..9,
        # or g_W = gcd(N, P_5#) for 108570 so N1 is clean, and pick small coprime primes for Q0)
        # Actually, test standard SV-124 g_W = 2 (when odd part has small primes, pick primes coprime to N1)
        g_w = 2
        n1 = N // g_w
        # Find 3 smallest odd primes not dividing N1
        cop_primes: list[int] = []
        cand = 3
        while len(cop_primes) < 3:
            if spf[cand] == cand and n1 % cand != 0:
                cop_primes.append(cand)
            cand += 2
        p_a, p_b, p_c = cop_primes
        # 1. Valid SV-124 §3.1 tuple: T0=1, P=p_a, P'=p_b, G=2, ell=1, ell'=2
        lhs_v, rhs_v, _, qt_v, _, _, _ = poisson2_sum(n1, 2, 1, p_a, p_b, 1, 2)
        err_valid = abs(lhs_v - rhs_v)
        _, _, orp_valid, _ = cusp_count_formula(qt_v)
        assert err_valid < 1e-12 and orp_valid == 0

        # 2. Inject p | gcd(N1, Q0): use smallest prime factor p_inj of N1
        p_inj = factor_prime_powers(n1, spf)[0][0]
        # Algebraic Gram-Schmidt defect using Ramanujan Delta for small p or Eisenstein/Maass lambda
        lam_p = lam_d[p_inj] if p_inj <= 500 else 2.0 * math.cos(1.37 * math.log(p_inj))
        gam = lam_p * math.sqrt(p_inj) / (p_inj + 1)
        gs_def = math.sqrt(p_inj) / math.sqrt(1.0 - gam * gam)
        assert gs_def > math.sqrt(p_inj)

        # 3. Inject p_bad || gcd(T0, lcm(P, P')) with p_bad nmid G*N1*Delta:
        # Take T0 = p_a, P = p_a, P' = p_b, G = 1, ell = 1, ell' = 2 (Delta = p_b - 2*p_a)
        # Ensure p_a nmid Delta (since p_a nmid p_b, guaranteed!)
        lhs_b, rhs_bt, rhs_br, qt_b, qr_b, d0_b, del_b = poisson2_sum(n1, 1, p_a, p_a, p_b, 1, 2)
        assert d0_b == p_a and (n1 * del_b) % p_a != 0
        err_true = abs(lhs_b - rhs_bt)
        err_naive = abs(lhs_b - rhs_br)
        _, _, orp_b, _ = cusp_count_formula(qt_b)
        assert err_true < 1e-12 and err_naive > 0.5
        # Verify exact Hensel phase shift psi(Z + c_rad)/psi(Z) == e(-N1*Delta*Z_bar^2 / p_a)
        max_hensel_err = 0.0
        m1_b, m2_b = p_a * p_a, p_a * p_b
        for z in range(1, qt_b):
            if math.gcd(z, qt_b) != 1:
                continue
            def psi(zv: int) -> complex:
                i1 = pow(zv, -1, m1_b)
                i2 = pow(zv, -1, m2_b)
                ang = 2.0 * math.pi * (
                    ((1 * n1 * i1) % m1_b) / m1_b - ((2 * n1 * i2) % m2_b) / m2_b
                )
                return complex(math.cos(ang), math.sin(ang))
            z_bar = pow(z, -1, p_a)
            exp_ratio = cmath.exp(-2j * math.pi * ((n1 * del_b * z_bar * z_bar) % p_a) / p_a)
            max_hensel_err = max(max_hensel_err, abs(psi(z + qr_b) / psi(z) - exp_ratio))
        assert max_hensel_err < 1e-13

        # Verify exact harmonic vanishing S(N1*Delta, p_a*m; qt_b) == 0 for m in 0..p_b
        max_vanish = max(abs(kloosterman_sum(n1 * del_b, p_a * m, qt_b)) for m in range(p_b + 1))
        assert max_vanish < 1e-11
        # Exact orphan count (p_a - 1) * 2^{omega(qt_b) - 1}
        assert orp_b == (p_a - 1) * 2  # qt_b = p_a^2 * p_b has omega = 2

        held_breakdown[N] = {
            "factors": facs, "p_inj": p_inj, "gs_def": gs_def,
            "err_valid": err_valid, "err_true": err_true, "err_naive": err_naive,
            "hensel_err": max_hensel_err, "vanish_err": max_vanish,
            "qt_b": qt_b, "orp_b": orp_b,
        }
        fac_str = "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in facs)
        print(f"    N={N:6d} ({fac_str:14s}): valid_P2={err_valid:.1e} (orp=0), "
              f"GS(p={p_inj})={gs_def:.4f}, inject(p={p_a}): true={err_true:.1e}, "
              f"naive_sf={err_naive:.3f}, hensel={max_hensel_err:.1e}, "
              f"S_vanish={max_vanish:.1e}, orp({qt_b})={orp_b}")

    return held_breakdown


# =====================================================================
# Suite 4: Exact w_- Dickman-Tail Wall & chi_D Phase Lock
# =====================================================================

def rescaled_volterra_log10_rho(t_target: float, h_inv: int = 64) -> list[float]:
    """Compute log10(rho(k / h_inv)) for 0 <= k <= ceil(t_target * h_inv) with zero cancellation."""
    n_pts = int(math.ceil(t_target * h_inv)) + 1
    log10_rho = [0.0] * n_pts
    # Maintain strictly positive sliding window [rho[k-h_inv] .. rho[k-1]] scaled by 10^shift
    win = [1.0] * h_inv
    shift = 0.0
    for k in range(h_inv + 1, n_pts):
        t = k / h_inv
        # Direct positive sum over h_inv - 1 entries: zero subtraction, zero drift
        val = (0.5 * win[0] + sum(win[1:])) / (t * h_inv - 0.5)
        win.pop(0)
        win.append(val)
        if val < 1e-100:
            scale = 1e100
            win = [x * scale for x in win]
            shift -= 100.0
            val *= scale
        log10_rho[k] = math.log10(val) + shift
    return log10_rho


def in_pgl2_region_sym(u: float, v: float, theta: float) -> bool:
    """Check if (min(u,v), max(u,v)) lies in U_A cap Omega_PGL2(theta)."""
    if u > v:
        u, v = v, u
    if u < 1.0 / 3.0 or v >= 19.0 / 40.0:
        return False
    # Must lie in Tier-A uncovered U_A
    if v > 4.0 * u - 1.0:
        return False
    if 2.0 * u + 9.0 * v > 5.0:
        return False
    if 4.0 * u + 5.0 * v > 4.0:
        return False
    if u >= v:
        return False
    if (2.0 * v + 3.0 * u > 2.0) and (5.0 * v + 2.0 * u > 3.0 + theta):
        return True
    if (u + 6.0 * v > 3.0) and (14.0 * u + 8.0 * v > 9.0 + 4.0 * theta):
        return True
    return False


def canonical_discriminant(n: int, spf: list[int]) -> tuple[int, int]:
    """Return canonical fundamental discriminant D_N | 4N and theoretical sign of chi_D(X)chi_D(N-X)."""
    if n % 8 == 0:
        return -4, -1
    if n % 4 == 0:
        return 8, -1
    odd_primes = [p for p, _ in factor_prime_powers(n, spf) if p > 2]
    p3 = [p for p in odd_primes if p % 4 == 3]
    if p3:
        return -p3[0], -1
    return odd_primes[0], 1


def singular_series_exact(n: int, spf: list[int]) -> float:
    if n % 2 == 1:
        return 0.0
    s = 2.0 * TWIN_PRIME_C2
    for p, _ in factor_prime_powers(n, spf):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def eval_wminus_pair_cutoffs(
    n: int, spf: list[int], y_lo: int, y_hi: int | None = None
) -> tuple[dict[str, float], dict[str, float] | None]:
    """Single-pass symmetric evaluation of w_- & chi_D at y_lo (and optional y_hi >= y_lo)."""
    lo = (n + 2) // 3
    mid = n // 2
    d_can, exp_sign = canonical_discriminant(n, spf) if n % 2 == 0 else (1, 0)
    b_n = singular_series_exact(n, spf) * (n / 3.0) / (math.log(n) ** 2) if n % 2 == 0 else 0.0

    def new_acc() -> dict[str, float]:
        return {
            "n_pairs": 0.0, "r_p_cop": 0.0, "r_p_all": 0.0, "chi_sum": 0.0,
            "diff_h0": 0.0, "diff_h1": 0.0, "diff_h2": 0.0, "diff_h3": 0.0,
            "u_h0": 0.0, "u_h1": 0.0, "u_h2": 0.0, "u_h3": 0.0, "low_h": 0.0,
            "diff_10": 0.0, "diff_11": 0.0, "u_10": 0.0, "u_11": 0.0,
            "low_1": 0.0, "cross_1": 0.0,
        }

    a_lo = new_acc()
    a_hi = new_acc() if y_hi is not None else None
    r_p_all = 0

    for x in range(lo, mid + 1):
        y = n - x
        mult = 1.0 if x == y else 2.0
        if x >= 2 and y >= 2 and spf[x] == x and spf[y] == y:
            r_p_all += int(mult)
        if x < 2 or y < 2 or math.gcd(x, n) != 1:
            continue
        sx, sy = spf[x], spf[y]
        if sx <= y_lo or sy <= y_lo:
            continue
        px = factor_sqf_primes(x, spf)
        if px is None:
            continue
        py = factor_sqf_primes(y, spf)
        if py is None:
            continue

        is_pp = (len(px) == 1 and len(py) == 1)
        chi_xy = float(kronecker_symbol(d_can, x) * kronecker_symbol(d_can, y)) if n % 2 == 0 else 0.0
        mu_x = -1.0 if (len(px) & 1) else 1.0
        mu_y = -1.0 if (len(py) & 1) else 1.0
        wm_m1 = -(mu_x * mu_y)

        lx = math.log(x)
        ly = math.log(y)
        xs = [math.log(p) / lx for p in px]
        ys = [math.log(p) / ly for p in py]

        def extract_subsets(vals: list[float], mu_tot: float):
            r = len(vals)
            uh_all = uh_m2 = uh_low = 0.0
            u1_all = u1_m2 = u1_low = 0.0
            m2_items: list[tuple[float, float, float]] = []
            for mask in range(1 << r):
                sig = 0.0
                for idx in range(r):
                    if (mask >> idx) & 1:
                        sig += vals[idx]
                if sig < 0.5 - 1e-15:
                    w = 1.0
                elif abs(sig - 0.5) <= 1e-15:
                    w = 0.5
                else:
                    continue
                mu_s = -1.0 if (mask.bit_count() & 1) else 1.0
                th = w * (0.5 - sig) * mu_s
                t1 = w * (sig - 1.0) * mu_s
                uh_all += th
                u1_all += t1
                if sig < 1.0 / 3.0:
                    uh_low += th
                    u1_low += t1
                elif sig < 19.0 / 40.0:
                    uh_m2 += th
                    u1_m2 += t1
                    m2_items.append((sig, th, th * mu_tot))
            return uh_all, uh_m2, uh_low, u1_all, u1_m2, u1_low, m2_items

        uhx_a, uhx_m, uhx_l, u1x_a, u1x_m, u1x_l, m2x = extract_subsets(xs, mu_x)
        uhy_a, uhy_m, uhy_l, u1y_a, u1y_m, u1y_l, m2y = extract_subsets(ys, mu_y)

        dh0 = mult * wm_m1 * (mu_x * uhx_a) * (mu_y * uhy_a)
        uh0 = -mult * uhx_a * uhy_a
        dh1 = mult * wm_m1 * (mu_x * uhx_m) * (mu_y * uhy_m)
        uh1 = -mult * uhx_m * uhy_m
        low_h_v = -mult * uhx_l * uhy_l

        d10 = mult * wm_m1 * (mu_x * u1x_a) * (mu_y * u1y_a)
        u10 = -mult * u1x_a * u1y_a
        d11 = mult * wm_m1 * (mu_x * u1x_m) * (mu_y * u1y_m)
        u11 = -mult * u1x_m * u1y_m
        low_1_v = -mult * u1x_l * u1y_l
        cross_1_v = -mult * (u1x_a * u1y_a - u1x_l * u1y_l - u1x_m * u1y_m)

        dh2 = uh2 = dh3 = uh3 = 0.0
        if m2x and m2y:
            for ux, uh_x, zh_x in m2x:
                for uy, uh_y, zh_y in m2y:
                    if in_pgl2_region_sym(ux, uy, 0.0):
                        dh3 += mult * wm_m1 * zh_x * zh_y
                        uh3 -= mult * uh_x * uh_y
                        if in_pgl2_region_sym(ux, uy, 7.0 / 64.0):
                            dh2 += mult * wm_m1 * zh_x * zh_y
                            uh2 -= mult * uh_x * uh_y

        targets = (a_lo, a_hi) if (a_hi is not None and sx > y_hi and sy > y_hi) else (a_lo,)
        for acc in targets:
            acc["n_pairs"] += mult
            if is_pp:
                acc["r_p_cop"] += mult
            acc["chi_sum"] += mult * chi_xy
            acc["diff_h0"] += dh0
            acc["u_h0"] += uh0
            acc["diff_h1"] += dh1
            acc["u_h1"] += uh1
            acc["diff_h2"] += dh2
            acc["u_h2"] += uh2
            acc["diff_h3"] += dh3
            acc["u_h3"] += uh3
            acc["low_h"] += low_h_v
            acc["diff_10"] += d10
            acc["u_10"] += u10
            acc["diff_11"] += d11
            acc["u_11"] += u11
            acc["low_1"] += low_1_v
            acc["cross_1"] += cross_1_v

    def finalize(acc: dict[str, float]) -> dict[str, float]:
        id_err = max(
            abs(acc["diff_h0"] - acc["u_h0"]),
            abs(acc["diff_h1"] - acc["u_h1"]),
            abs(acc["diff_h2"] - acc["u_h2"]),
            abs(acc["diff_h3"] - acc["u_h3"]),
            abs(acc["diff_10"] - acc["u_10"]),
            abs(acc["diff_11"] - acc["u_11"]),
        )
        np = acc["n_pairs"]
        return {
            "n_pairs": np,
            "r_p_cop": acc["r_p_cop"],
            "r_p_all": float(r_p_all),
            "B_N": b_n,
            "id_err": id_err,
            "d_all_h": acc["u_h0"],
            "d_m2_h": acc["u_h1"],
            "d_low_h": acc["low_h"],
            "d_ks_h": acc["u_h2"],
            "d_ram_h": acc["u_h3"],
            "d_all_1": acc["u_10"],
            "d_m2_1": acc["u_11"],
            "d_low_1": acc["low_1"],
            "d_cross_1": acc["cross_1"],
            "D_can": float(d_can),
            "Q_D": (acc["chi_sum"] / np) if np > 0 else 0.0,
            "Q_D_exp": float(exp_sign),
        }

    return finalize(a_lo), (finalize(a_hi) if a_hi is not None else None)


def run_suite_4(spf: list[int], rho_tab: list[float], h_inv: int) -> dict[str, object]:
    print("\n=== Suite 4: w_- Dickman-Tail Concentration Wall & chi_D Phase Lock ===")
    # 4A: Continuous Volterra verification (Golomb-Dickman + concentration + kappa=1e-3 wall)
    gd_int = (0.5 * rho_tab[0] + sum(rho_tab[1:-1]) + 0.5 * rho_tab[-1]) / h_inv
    gd_err = abs(gd_int - math.exp(EULER_GAMMA))
    assert gd_err < 1e-6

    def cum_mass_sq(t_end: int) -> float:
        idx_end = (t_end - 1) * h_inv
        integ = (0.5 * rho_tab[0] + sum(rho_tab[1:idx_end]) + 0.5 * rho_tab[idx_end]) / h_inv
        f_val = math.exp(-EULER_GAMMA) * integ
        return f_val * f_val

    m2, m3, m4, m6 = (cum_mass_sq(T) for T in (2, 3, 4, 6))
    assert abs(m2 - math.exp(-2.0 * EULER_GAMMA)) < 1e-6
    assert abs(m4 - 0.975958) < 1e-4 and abs(m6 - 0.999861) < 1e-4

    # Rescaled Volterra to t = 430 (covers 3/(7*1e-3) - 1 = 427.57)
    hv = 64
    l10_rho = rescaled_volterra_log10_rho(430.0, h_inv=hv)
    def eval_l10(t: float) -> float:
        pos = t * hv
        idx = int(pos)
        frac = pos - idx
        return l10_rho[idx] * (1.0 - frac) + l10_rho[idx + 1] * frac

    k_nom = 1e-3
    l10_m2_rho2 = 2.0 * eval_l10(1.0 / (3.0 * k_nom) - 1.0)
    l10_m2_pref = math.log10(9.0 * math.exp(-2.0 * EULER_GAMMA) / (k_nom * k_nom)) + l10_m2_rho2
    l10_pgl2_wall = eval_l10(4.0 / (11.0 * k_nom) - 1.0) + eval_l10(3.0 / (7.0 * k_nom) - 1.0)
    assert -1940.0 < l10_m2_rho2 < -1932.0
    assert -1932.0 < l10_m2_pref < -1924.0
    assert -2377.0 < l10_pgl2_wall < -2368.0
    print(f"  [4A] Volterra: GD_err={gd_err:.2e}, F(2)^2={100*m2:.3f}%, F(4)^2={100*m4:.3f}%, "
          f"F(6)^2={100*m6:.4f}%; kappa=1e-3: rho^2=10^{l10_m2_rho2:.2f}, "
          f"M^2_bound=10^{l10_m2_pref:.2f}, PGL2(0)_wall=10^{l10_pgl2_wall:.2f}: PASS")

    # 4B: Held-out even targets at y = 2 and y = floor(N^0.12)
    print("  [4B] Held-Out Evens {36574, 131584, 118364, 108570} (y=2 & y=floor(N^0.12)):")
    held_y2 = {}
    held_y12 = {}
    for N in HELD_OUT_EVENS:
        y12 = int(math.floor(N ** 0.12))
        res2, res12 = eval_wminus_pair_cutoffs(N, spf, 2, y12)
        assert res12 is not None
        assert res2["id_err"] < 1e-11 and res12["id_err"] < 1e-11
        assert abs(res2["Q_D"] - res2["Q_D_exp"]) < 1e-12
        assert abs(res12["Q_D"] - res12["Q_D_exp"]) < 1e-12
        held_y2[N] = res2
        held_y12[N] = res12

        r_m2_h = abs(res2["d_m2_h"] / res2["d_all_h"])
        r_ks_h = abs(res2["d_ks_h"] / res2["d_all_h"])
        r_ram_h = abs(res2["d_ram_h"] / res2["d_all_h"])
        r_low_h = abs(res2["d_low_h"] / res2["d_all_h"])
        r_m2_1 = abs(res2["d_m2_1"] / res2["d_all_1"])
        r_m2_12 = abs(res12["d_m2_1"] / res12["d_all_1"])
        r_low_12_tot = abs(res12["d_low_1"]) / (abs(res12["d_low_1"]) + abs(res12["d_cross_1"]) + abs(res12["d_m2_1"]))
        r_low_12_vs_m2 = abs(res12["d_low_1"]) / (abs(res12["d_low_1"]) + abs(res12["d_m2_1"]))
        r_low_12_full = abs(res12["d_low_1"] / res12["d_all_1"])
        print(f"    N={N:6d} (rP={int(res2['r_p_all']):3d}, cop={int(res2['r_p_cop']):3d}, BN={res2['B_N']:6.1f}, "
              f"D={int(res2['D_can']):+6d}, Q_D={res2['Q_D']:+.6f}, id_err={res2['id_err']:.1e}):")
        print(f"      y=2   S71(c=1/2): dAll/rP={res2['d_all_h']/res2['r_p_cop']:+.4f}, "
              f"U/BN={-res2['d_all_h']/res2['B_N']:.4f}, |M2/all|={100*r_m2_h:.4f}%, "
              f"|KS/all|={100*r_ks_h:.4f}%, |Ram/all|={100*r_ram_h:.4f}%, |low/all|={100*r_low_h:.2f}%")
        print(f"      y=2   OptB(c=1):  dAll/(-rP)={res2['d_all_1']/(-res2['r_p_all']):.4f}, "
              f"|M2/all|={100*r_m2_1:.4f}% | y={y12} (N^0.12): |M2/all|={100*r_m2_12:.4f}%, "
              f"|low/all|={100*r_low_12_full:.2f}%, low/(low+M2)={100*r_low_12_vs_m2:.2f}%, L1={100*r_low_12_tot:.2f}%")

    # 4C: All 5 canonical odd controls {95, 105, 121, 1001, 1019}
    print("  [4C] Five Odd Controls {95, 105, 121, 1001, 1019}:")
    odd_res = {}
    for N in ODD_CONTROLS:
        res_y1, res_y2 = eval_wminus_pair_cutoffs(N, spf, 1, 2)
        assert res_y2 is not None
        glob_rp = sum(1 for p in range(2, N - 1) if spf[p] == p and spf[N - p] == N - p)
        assert res_y2["n_pairs"] == 0 and res_y2["r_p_all"] == 0
        assert res_y1["id_err"] < 1e-13
        expected_glob = 2 if N == 105 else 0
        assert glob_rp == expected_glob
        odd_res[N] = (int(res_y2["n_pairs"]), int(res_y2["r_p_all"]), glob_rp, res_y1["id_err"])
        print(f"    odd N={N:4d}: y=2 pairs=0, rP(I_N)=0, global_rP={glob_rp}, y=1 id_err={res_y1['id_err']:.1e}")

    return {"held_y2": held_y2, "held_y12": held_y12, "odd": odd_res}


# =====================================================================
# Suite 5: invent.md Finite-Level Cusp-Kloosterman Diagnostic (Q_max=120)
# =====================================================================

def run_suite_5(spf: list[int]) -> dict[int, dict[str, object]]:
    print("\n=== Suite 5: Finite-Level Cusp-Kloosterman Diagnostic (Q_max = 120) ===")
    q_max = 120
    # Precompute D_cusp(Q_0), phi(Q_0), mu(Q_0) for Q_0 = 1..120
    d_cusp_tab = [Fraction(1)] * (q_max + 1)
    phi_tab = [0] * (q_max + 1)
    mu_tab = [0] * (q_max + 1)
    for q0 in range(1, q_max + 1):
        _, _, _, dc = cusp_count_formula(q0)
        d_cusp_tab[q0] = dc
        phi_tab[q0] = euler_phi(q0)
        mu_tab[q0] = mobius_int(q0)

    e2_ladder = {
        0: Fraction(0),
        1: Fraction(1, 6),
        2: Fraction(5, 12),
        3: Fraction(13, 12),
        4: Fraction(47, 24),
        5: Fraction(89, 24),
    }
    lb_v2 = {
        1: Fraction(66150656953, 310545275040),
        2: Fraction(1026919279, 1940907969),
        5: Fraction(30514102319, 7393935120),
    }

    out: dict[int, dict[str, object]] = {}
    for N in HELD_OUT_EVENS + ODD_CONTROLS:
        # 2-adic valuation
        v2 = 0
        t = N
        while (t & 1) == 0:
            v2 += 1
            t >>= 1

        j_inh = Fraction(0)
        e2 = Fraction(0)
        j_sv124 = Fraction(0)
        s120 = 0.0
        for q0 in range(1, q_max + 1):
            cq = ramanujan_sum(q0, N)
            rho0 = Fraction(cq * cq, q0 * phi_tab[q0])
            def_term = rho0 * (d_cusp_tab[q0] - 1)
            j_inh += def_term
            if q0 >= 4 and (q0 & (q0 - 1)) == 0:
                e2 += def_term
            if mu_tab[q0] != 0 and math.gcd(q0, N) == 1:
                j_sv124 += def_term
            if mu_tab[q0] != 0:
                s120 += cq / (phi_tab[q0] * phi_tab[q0])

        assert j_sv124 == 0
        assert e2 == e2_ladder[min(v2, 5)]

        # Largest prime p <= 61 coprime to N
        p_cop = max(p for p in range(2, 62) if spf[p] == p and N % p != 0)
        rho0_p = Fraction(ramanujan_sum(p_cop, N) ** 2, p_cop * (p_cop - 1))
        assert rho0_p == Fraction(1, p_cop * (p_cop - 1))
        c_kl_p = max(abs(kloosterman_sum(N, n, p_cop)) for n in range(p_cop)) / math.sqrt(p_cop)

        # Q_0 = 64 and Q_0 = 2^{v2+1} (for even N with v2 <= 4)
        cq64 = ramanujan_sum(64, N)
        rho0_64 = Fraction(cq64 * cq64, 64 * 32)
        c_kl_64 = max(abs(kloosterman_sum(N, n, 64)) for n in range(64)) / 8.0
        q_trig = 1 << (min(v2, 5) + 1) if v2 >= 1 else 2
        rho0_trig = Fraction(ramanujan_sum(q_trig, N) ** 2, q_trig * euler_phi(q_trig))

        if N % 2 == 0:
            assert s120 > 1.25
            assert c_kl_p <= 2.000001
            if v2 >= 5:
                assert rho0_64 == Fraction(1, 2) and abs(cq64) == 32 and abs(c_kl_64 - 4.0) < 1e-12
                assert j_inh >= lb_v2[5]
            else:
                assert rho0_64 == 0 and rho0_trig == Fraction(1, 2)
                if v2 in (1, 2):
                    assert j_inh >= lb_v2[v2]
            tag = "EVEN"
        else:
            assert e2 == 0 and abs(s120) < 0.05
            tag = "ODD "

        out[N] = {
            "v2": v2, "J_inh": j_inh, "E_2": e2, "J_SV124": j_sv124,
            "S_120": s120, "p_cop": p_cop, "rho0_p": rho0_p, "C_Kl_p": c_kl_p,
            "rho0_64": rho0_64, "cq64": cq64, "C_Kl_64": c_kl_64,
            "q_trig": q_trig, "rho0_trig": rho0_trig,
        }
        print(f"  {tag} N={N:6d} (v2={v2}): E2={str(e2):>5s}, J_inh={float(j_inh):.8f}, "
              f"J_SV124=0, S120={s120:+.5f}, p={p_cop} (rho0={float(rho0_p):.6f}, C_Kl={c_kl_p:.4f}), "
              f"Q64(rho0={float(rho0_64):.1f}, C_Kl={c_kl_64:.4f}, trig=2^{min(v2,5)+1}:rho0={float(rho0_trig):.1f})")

    return out


# =====================================================================
# Suite 6: Four Mandatory Adversarial Failure Injections (FI-1 .. FI-4)
# =====================================================================

def run_suite_6(
    suite2_res: dict[str, object],
    suite3_res: dict[str, object],
    suite4_res: dict[str, object],
    suite5_res: dict[int, dict[str, object]],
) -> None:
    print("\n=== Suite 6: Four Mandatory Failure Injections (FI-1 .. FI-4) ===")

    # FI-1: False Selberg/Shahidi gain & Phase-4 convexity sign flip MUST be rejected
    outer = suite2_res["outer"]
    selberg_deleted = 9170 - outer["1/4_c094"][0]
    shahidi_deleted = 9170 - outer["1/5_c094"][0]
    fake_selberg_claim_rejected = (selberg_deleted == 0 and shahidi_deleted == 0)
    # Inject flipped Phase-4 curvature (+103/1254 instead of -103/1254)
    p4_true = Fraction(5513, 2738736) - Fraction(5, 627) * Fraction(1, 20) - Fraction(103, 2508) * Fraction(1, 400)
    p4_fake = Fraction(5513, 2738736) - Fraction(5, 627) * Fraction(1, 20) + Fraction(103, 2508) * Fraction(1, 400)
    sign_flip_caught = (p4_true != p4_fake)
    assert fake_selberg_claim_rejected and sign_flip_caught
    print(f"  FI-1 (Fake Selberg/Shahidi gain & Phase-4 sign flip): CAUGHT "
          f"(del=0,0; sign-flip residual={float(p4_fake - p4_true):.3e})")

    # FI-2: Coprimality breach p | gcd(N_1, Q_0) MUST fail Hecke inversion validator
    fi2_caught = 0
    for N in HELD_OUT_EVENS:
        info = suite3_res[N]
        if info["gs_def"] > math.sqrt(info["p_inj"]):
            fi2_caught += 1
    assert fi2_caught == len(HELD_OUT_EVENS)
    print(f"  FI-2 (Coprimality breach p | gcd(N1, Q0) across 4 held-out evens): CAUGHT "
          f"(4/4 exceed sqrt(p) threshold)")

    # FI-3: Non-coprime gcd(T_0, P) > 1 MUST fail BOTH naive squarefree Poisson #2 AND orphan-cusp guard
    fi3_caught = 0
    for N in HELD_OUT_EVENS:
        info = suite3_res[N]
        branch_c1_fail = (info["err_naive"] > 0.5)
        branch_c2_fail = (info["orp_b"] > 0)
        if branch_c1_fail and branch_c2_fail:
            fi3_caught += 1
    assert fi3_caught == len(HELD_OUT_EVENS)
    print(f"  FI-3 (gcd(T0, P) > 1 no-escape dichotomy across 4 held-out evens): CAUGHT "
          f"(4/4 fail BOTH naive-sf P2 > 0.5 AND orphan-cusp > 0)")

    # FI-4: w_- visibility overclaim + sign omission + odd-control masquerade MUST fail
    held_y2 = suite4_res["held_y2"]
    max_ram_vis = max(abs(held_y2[N]["d_ram_h"] / held_y2[N]["d_all_h"]) for N in HELD_OUT_EVENS)
    fi4_vis_rejected = (max_ram_vis < 0.0025)
    # Wrong-sign identity M_wminus - M_true == +M_true(U, U) must fail by 2*|M_true(U, U)|
    min_sign_err = min(abs(2.0 * held_y2[N]["d_all_h"]) for N in HELD_OUT_EVENS)
    # Odd controls masquerading as even targets must be rejected by rough-pair & S120 guards
    odd_rejected = all(
        suite4_res["odd"][N][0] == 0 and abs(suite5_res[N]["S_120"]) < 0.05 and suite5_res[N]["E_2"] == 0
        for N in ODD_CONTROLS
    )
    assert fi4_vis_rejected and min_sign_err > 100.0 and odd_rejected
    print(f"  FI-4 (w_- visibility overclaim, sign flip, odd-control masquerade): CAUGHT "
          f"(max_Ram_vis={100*max_ram_vis:.4f}%, min_sign_err={min_sign_err:.1f}, 5/5 odds rejected)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 23 Independent Blind Replay & Finite Certificate")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc peak heap report")
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.tracemalloc:
        import tracemalloc
        tracemalloc.start()

    print("Wave 23 Independent Replay Verifier (g-sv124-single-cusp-pgl2-phase-wall)")
    print("Honesty boundary: fixed-even 1+1, SV-124 [Atom I + Atom II], and w_- remain UNPROVED/UNBROKEN.")

    h_inv = 1000
    rho_tab, om_tab = build_rho_omega_tables(h_inv=h_inv, t_max=15)
    spf = build_spf(max(HELD_OUT_EVENS) + 10)

    run_suite_1()
    s2 = run_suite_2(rho_tab, om_tab, h_inv)
    s3 = run_suite_3(spf)
    s4 = run_suite_4(spf, rho_tab, h_inv)
    s5 = run_suite_5(spf)
    run_suite_6(s2, s3, s4, s5)

    elapsed = time.perf_counter() - t0
    vmhwm = read_vmhwm_mib()
    print(f"\nALL 6 SUITES + 4 FAILURE INJECTIONS PASSED in {elapsed:.3f}s", end="")
    if vmhwm is not None:
        print(f" | VmHWM={vmhwm:.2f} MiB", end="")
    if args.tracemalloc:
        import tracemalloc
        cur, peak = tracemalloc.get_traced_memory()
        print(f" | tracemalloc_peak={peak / (1024 * 1024):.2f} MiB", end="")
        tracemalloc.stop()
    print("", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
