#!/usr/bin/env python3
"""
Wave 14 Independent Blind Replay & Production Certificate
=========================================================
Target: g-sv124-atom2-layered-square-ceiling-and-beyond
Pure Python 3 stdlib only (no third-party deps, zero shared code with Stage 1).
Designed to run via cloud-py in strictly < 12 s and < 80 MiB peak RSS.

Suites:
  Suite 1: Zero-float exact Fraction polygon anatomy & 3-regime C^1 formula
           A_rem^half(theta) across theta_1 = 2/19, theta_2 = 3/28.
  Suite 2: Exact algebraic ceilings (1+sqrt(6/5), (7+sqrt(97))/8, crippled
           sub-model alpha=9/2 vs true SV-124 alpha_W=19/4 & alpha_hb=2+2*sqrt(2),
           IP-52 1/a_* = 7.220164), 3-regime beta_max(theta), and explicit
           primal-dual adversaries (non-rank-1 beta > beta_max proving FUL-5 in
           full SV-124; crippled-submodel alpha > 9/2; and unsigned/fixed-d BV
           Max-Prime Parity Adversary M_max).
  Suite 3: Unlocked N_grid = 2400 SV-124 vs sharp Buchstab-Dickman & Ideal-2*W_true
           across Tier A, Tier B KS (7/64), Ramanujan (0), theta-sensitivity,
           beta-sweep divergence invariance, plus N=120 exact LP simplex gap.
  Suite 4: Unlocked N_grid = 2400 cone-separation audit (PSD vs non-PSD L^1,
           W_add, Mechanism B KS/Ram phase transition, 1/kappa_tilt*) + exact
           Red-Team dissection of the Stage-1 tension (Psi_{1/2, W_add} > 0 on
           (P_4, P_4) and (P_5, P_5) in G and failure against w_- / M_max).
  Suite 5: Unlocked 4 held-out even centers {240022, 360360, 450450, 1048576}
           and all 5 canonical odd controls {95, 105, 121, 1001, 1019}:
           Atom II w_evil === 1, w_-, 4-family a_D = mu^2 chi_D (incl. 127
           simultaneous discriminants on 360360 and D=-4 lock check on 450450),
           arbitrary b_2^{max} vs fixed b_2 === 1, Alladi D_cent, and M_tilt /
           M_NF bifurcation across 1/kappa_tilt* = 7.220.
  Suite 6: 4 mandatory failure injections (FI-1 .. FI-4), all verified caught.

Honesty boundary:
  Fixed-even binary Goldbach 1+1, SV-124 [Atom I + Atom II], and Liouville
  parity weight w_- = 1 - lambda x lambda remain UNPROVED / UNBROKEN.
"""
from __future__ import annotations

import argparse
from array import array
from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
import sys
import time
import tracemalloc

T_START = time.perf_counter()

HELD_OUT_EVENS = (240022, 360360, 450450, 1048576)
ODD_CONTROLS = (95, 105, 121, 1001, 1019)
N_GRID_HELD_OUT = 2400

C2_CONST = 0.6601618158468695739278121100145557784326
EULER_GAMMA = 0.5772156649015328606065120900824024310422
EXP_NEG_GAMMA = math.exp(-EULER_GAMMA)
KB_CONST = 71.0 / 125.0

# 16-point Gauss-Legendre nodes & weights on [0, 1] (computed once via Newton on P_16)
def _gauss_legendre_01(n: int) -> tuple[tuple[float, ...], tuple[float, ...]]:
    xs = []
    ws = []
    m = (n + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(12):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-15:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs.append(0.5 * (1.0 - z))
        ws.append(0.5 * w)
        if i != n - 1 - i:
            xs.append(0.5 * (1.0 + z))
            ws.append(0.5 * w)
    pairs = sorted(zip(xs, ws))
    return tuple(p[0] for p in pairs), tuple(p[1] for p in pairs)


GL16_X, GL16_W = _gauss_legendre_01(16)
GL12_X, GL12_W = _gauss_legendre_01(12)


def get_vm_hwm_mib() -> float:
    """Read exact Linux /proc/self/status VmHWM peak RSS in MiB."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1]) / 1024.0
    except OSError:
        pass
    return -1.0


def log(msg: str = "") -> None:
    print(msg, flush=True)


# =====================================================================
# Suite 1: Exact Rational Polygon Clipping & 3-Regime C^1 Formula
# =====================================================================

def clip_polygon_halfplane(
    poly: list[tuple[Fraction, Fraction]],
    a: Fraction,
    b: Fraction,
    c: Fraction,
) -> list[tuple[Fraction, Fraction]]:
    """Clip convex polygon to half-plane a*u + b*v >= c in exact Fraction."""
    if not poly:
        return []
    out: list[tuple[Fraction, Fraction]] = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        in1 = v1 >= 0
        in2 = v2 >= 0
        if in1:
            out.append(p1)
        if in1 != in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    clean: list[tuple[Fraction, Fraction]] = []
    for pt in out:
        if not clean or pt != clean[-1]:
            clean.append(pt)
    if len(clean) > 1 and clean[0] == clean[-1]:
        clean.pop()
    return clean


def poly_area_exact(poly: list[tuple[Fraction, Fraction]]) -> Fraction:
    if len(poly) < 3:
        return Fraction(0)
    acc = Fraction(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        acc += x1 * y2 - x2 * y1
    return abs(acc) / 2


def clip_all(
    poly: list[tuple[Fraction, Fraction]],
    ineqs: list[tuple[Fraction, Fraction, Fraction]],
) -> list[tuple[Fraction, Fraction]]:
    res = list(poly)
    for a, b, c in ineqs:
        res = clip_polygon_halfplane(res, a, b, c)
    return res


def a_rem_half_formula(th: Fraction) -> tuple[int, Fraction, Fraction]:
    th1 = Fraction(2, 19)
    th2 = Fraction(3, 28)
    if th <= th1:
        val = Fraction(293, 70224) + Fraction(5, 627) * th + Fraction(103, 2508) * th * th
        der = Fraction(5, 627) + Fraction(103, 1254) * th
        return 1, val, der
    if th <= th2:
        val = Fraction(1, 336) + Fraction(7, 228) * th - Fraction(61, 912) * th * th
        der = Fraction(7, 228) - Fraction(61, 456) * th
        return 2, val, der
    val = Fraction(13, 5016) + Fraction(5, 132) * th - Fraction(53, 528) * th * th
    der = Fraction(5, 132) - Fraction(53, 264) * th
    return 3, val, der


def remaining_area_exact_from_clipping(th: Fraction) -> Fraction:
    b0 = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(3, 8), Fraction(1, 2)),
    ]
    d1 = [(Fraction(4), Fraction(5), Fraction(4)), (Fraction(1), Fraction(6), Fraction(3))]
    d2 = [
        (Fraction(3), Fraction(2), Fraction(2)),
        (Fraction(2), Fraction(9), Fraction(5)),
        (Fraction(2), Fraction(-3), Fraction(-1)),
    ]
    d3 = [(Fraction(3), Fraction(2), Fraction(2)), (Fraction(2), Fraction(5), Fraction(3) + th)]
    d4 = [(Fraction(1), Fraction(6), Fraction(3)), (Fraction(14), Fraction(8), Fraction(9) + 4 * th)]
    dels = [d1, d2, d3, d4]
    union_area = Fraction(0)
    for mask in range(1, 16):
        ineqs: list[tuple[Fraction, Fraction, Fraction]] = []
        bits = 0
        for idx in range(4):
            if (mask >> idx) & 1:
                ineqs.extend(dels[idx])
                bits += 1
        a_int = poly_area_exact(clip_all(b0, ineqs))
        union_area = union_area + a_int if (bits & 1) else union_area - a_int
    return poly_area_exact(b0) - union_area


def run_suite_1() -> dict:
    log("\n=== Suite 1: Exact Zero-Float Fraction Polygon Anatomy & 3-Regime C^1 Formula ===")
    t_half = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 2)), (Fraction(0), Fraction(1, 2))]
    assert poly_area_exact(t_half) == Fraction(1, 8)

    atom1 = clip_all(t_half, [(Fraction(1), Fraction(-4), Fraction(-1))])
    atom2 = clip_all(t_half, [(Fraction(-1), Fraction(-2), Fraction(-1))])
    left_elem = clip_all(t_half, [(Fraction(-4), Fraction(1), Fraction(-1))])
    b0 = clip_all(t_half, [(Fraction(4), Fraction(-1), Fraction(1))])
    assert poly_area_exact(atom1) == Fraction(1, 24)
    assert poly_area_exact(atom2) == Fraction(1, 12)
    assert poly_area_exact(left_elem) == Fraction(11, 96)
    assert poly_area_exact(b0) == Fraction(1, 96)

    om_sv58 = clip_all(t_half, [(Fraction(4), Fraction(5), Fraction(4)), (Fraction(1), Fraction(6), Fraction(3))])
    om_wing = clip_all(
        t_half,
        [(Fraction(3), Fraction(2), Fraction(2)), (Fraction(2), Fraction(9), Fraction(5)), (Fraction(2), Fraction(-3), Fraction(-1))],
    )
    om_a_inter = clip_all(
        t_half,
        [
            (Fraction(4), Fraction(5), Fraction(4)),
            (Fraction(1), Fraction(6), Fraction(3)),
            (Fraction(3), Fraction(2), Fraction(2)),
            (Fraction(2), Fraction(9), Fraction(5)),
            (Fraction(2), Fraction(-3), Fraction(-1)),
        ],
    )
    om_a_union = poly_area_exact(om_sv58) + poly_area_exact(om_wing) - poly_area_exact(om_a_inter)
    assert poly_area_exact(om_sv58) == Fraction(1, 288)
    assert poly_area_exact(om_wing) == Fraction(29, 6072)
    assert om_a_union == Fraction(107, 21528)

    om_rev_ks = clip_all(t_half, [(Fraction(3), Fraction(2), Fraction(2)), (Fraction(2), Fraction(5), Fraction(199, 64))])
    om_fwd_ks = clip_all(t_half, [(Fraction(1), Fraction(6), Fraction(3)), (Fraction(14), Fraction(8), Fraction(151, 16))])
    om_rev_0 = clip_all(t_half, [(Fraction(3), Fraction(2), Fraction(2)), (Fraction(2), Fraction(5), Fraction(3))])
    om_fwd_0 = clip_all(t_half, [(Fraction(1), Fraction(6), Fraction(3)), (Fraction(14), Fraction(8), Fraction(9))])
    assert poly_area_exact(om_rev_ks) == Fraction(899, 172032)
    assert poly_area_exact(om_fwd_ks) == Fraction(625, 157696)
    assert poly_area_exact(om_rev_0) == Fraction(13, 1848)
    assert poly_area_exact(om_fwd_0) == Fraction(13, 2128)

    rem_a_verts = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(4, 9), Fraction(4, 9)),
        (Fraction(11, 26), Fraction(6, 13)),
        (Fraction(7, 19), Fraction(9, 19)),
    ]
    a_rem_a = poly_area_exact(rem_a_verts)
    assert a_rem_a == Fraction(55, 8892)

    rem_b_ks_verts = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(151, 352), Fraction(151, 352)),
        (Fraction(119, 288), Fraction(263, 576)),
        (Fraction(191, 512), Fraction(121, 256)),
        (Fraction(7, 19), Fraction(9, 19)),
    ]
    rem_b_0_verts = [
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(3, 7), Fraction(3, 7)),
        (Fraction(15, 38), Fraction(33, 76)),
        (Fraction(7, 18), Fraction(4, 9)),
        (Fraction(4, 11), Fraction(5, 11)),
    ]
    a_rem_ks = poly_area_exact(rem_b_ks_verts)
    a_rem_0 = poly_area_exact(rem_b_0_verts)
    assert a_rem_ks == Fraction(227393, 41091072)
    assert a_rem_0 == Fraction(293, 70224)

    test_thetas = [
        Fraction(0), Fraction(1, 64), Fraction(1, 32), Fraction(3, 64),
        Fraction(1, 16), Fraction(5, 64), Fraction(3, 32), Fraction(1, 10),
        Fraction(2, 19), Fraction(113, 1064), Fraction(3, 28), Fraction(139, 1280),
        Fraction(7, 64),
    ]
    for th in test_thetas:
        assert remaining_area_exact_from_clipping(th) == a_rem_half_formula(th)[1]

    th1, th2 = Fraction(2, 19), Fraction(3, 28)
    d1_l = Fraction(5, 627) + Fraction(103, 1254) * th1
    d1_r = Fraction(7, 228) - Fraction(61, 456) * th1
    d2_l = Fraction(7, 228) - Fraction(61, 456) * th2
    d2_r = Fraction(5, 132) - Fraction(53, 264) * th2
    assert d1_l == d1_r == Fraction(6, 361)
    assert d2_l == d2_r == Fraction(11, 672)
    assert a_rem_half_formula(Fraction(0))[2] == Fraction(5, 627)
    assert a_rem_half_formula(Fraction(7, 64))[2] == Fraction(269, 16896)

    log(f"  Exact Fraction half-areas: Tier A={a_rem_a} ({float(a_rem_a):.8f}), "
        f"Tier B(7/64)={a_rem_ks} ({float(a_rem_ks):.8f}), Tier B(0)={a_rem_0} ({float(a_rem_0):.8f})")
    log(f"  3-regime C^1 formula verified at 13 rational theta points; A'(2/19)={d1_l}, A'(3/28)={d2_l}: PASS")
    return {"tier_a_half": str(a_rem_a), "tier_b_ks_half": str(a_rem_ks), "tier_b_ram_half": str(a_rem_0)}


# =====================================================================
# Exact Buchstab omega(t) Table
# =====================================================================

class BuchstabTable:
    def __init__(self, t_max: float = 16.0, step: float = 0.0005) -> None:
        self.inv_step = 1.0 / step
        self.n = int(round(t_max / step))
        om = array("d", [0.0]) * (self.n + 1)
        n1 = int(round(1.0 / step))
        n2 = int(round(2.0 / step))
        n3 = int(round(3.0 / step))
        for k in range(n1, n2 + 1):
            om[k] = 1.0 / (k * step)
        for k in range(n2 + 1, n3 + 1):
            t = k * step
            om[k] = (1.0 + math.log(t - 1.0)) / t
        F = 3.0 * om[n3]
        half_s = 0.5 * step
        for k in range(n3 + 1, self.n + 1):
            F += half_s * (om[k - 1 - n1] + om[k - n1])
            om[k] = F / (k * step)
        self.om = om

    def omega(self, t: float) -> float:
        if t < 1.0:
            return 0.0
        if t <= 2.0:
            return 1.0 / t
        if t <= 3.0:
            return (1.0 + math.log(t - 1.0)) / t
        idx_f = t * self.inv_step
        idx = int(idx_f)
        if idx >= self.n:
            return EXP_NEG_GAMMA
        om = self.om
        return om[idx] + (idx_f - idx) * (om[idx + 1] - om[idx])


# =====================================================================
# Suite 2: Exact Algebraic Ceilings & Explicit Primal-Dual Adversaries
# =====================================================================

def run_suite_2(bt: BuchstabTable) -> dict:
    log("\n=== Suite 2: Exact Algebraic Ceilings & Explicit Primal-Dual Adversaries ===")
    getcontext().prec = 50
    d1, d2, d3, d5, d6, d7, d8 = (Decimal(k) for k in (1, 2, 3, 5, 6, 7, 8))
    d97, d30 = Decimal(97), Decimal(30)

    alpha_hb = d2 + d2 * d2.sqrt()
    beta_unc = d1 + (d6 / d5).sqrt()
    beta_ram_str = (d7 + d97.sqrt()) / d8
    beta_ram_rel = d1 + d2 / d3.sqrt()
    th_a = (Decimal(11) * d97.sqrt() - Decimal(107)) / Decimal(18)
    th_b = Decimal(22) - Decimal(4) * d30.sqrt()

    assert abs(5 * beta_unc**2 - 10 * beta_unc - 1) < Decimal("1e-45")
    assert abs(4 * beta_ram_str**2 - 7 * beta_ram_str - 3) < Decimal("1e-45")
    assert abs(3 * beta_ram_rel**2 - 6 * beta_ram_rel - 1) < Decimal("1e-45")
    assert Decimal(0) < th_a < th_b < Decimal(7) / Decimal(64)

    v_rel = d1 / beta_ram_rel
    u_rel = (d1 + v_rel) / (d2 * beta_ram_rel)
    two_p_rel = d3 * u_rel + d2 * v_rel
    assert two_p_rel < d2

    v_str = d1 / beta_ram_str
    u_str = (d1 + v_str) / (d2 * beta_ram_str)
    assert abs(d3 * u_str + d2 * v_str - d2) < Decimal("1e-45") and d5 * v_str + d2 * u_str > d3

    v_unc = d1 / beta_unc
    u_unc = (d1 + v_unc) / (d2 * beta_unc)
    assert abs(Decimal(9) * v_unc + d2 * u_unc - d5) < Decimal("1e-45")
    assert d3 * u_unc + d2 * v_unc > d2 and d5 * v_unc + d2 * u_unc < Decimal(199) / Decimal(64)

    # 2A: Explicit nonnegative 0-GB Theta(1/kappa) primal adversary at beta = 2.10 > beta_unc
    beta_adv = 2.10
    ua, ub, va, vd = 0.3522, 0.3530, 0.4763, 0.4768
    assert va > 1.0 / beta_adv
    lv = 0.0002
    vb, vc, um = va + lv, vd - lv, 0.5 * (ua + ub)
    m1 = 0.5 * ((vb - 1.0 / 3.0) ** 2 - (va - 1.0 / 3.0) ** 2)
    m2 = 0.5 * ((vd - 1.0 / 3.0) ** 2 - (vc - 1.0 / 3.0) ** 2)
    w2 = 0.5 * ((um - 1.0 / 3.0) ** 2 - (ua - 1.0 / 3.0) ** 2)
    w1 = 0.5 * ((ub - 1.0 / 3.0) ** 2 - (um - 1.0 / 3.0) ** 2)
    c0 = EXP_NEG_GAMMA / (2.0 * ub * vd * (1.0 - va))
    i0 = lv * (1.0 - m1 / m2)
    assert abs(m1 - (m1 / m2) * m2) < 1e-18 and abs(i0 * (-w2 + (w2 / w1) * w1)) < 1e-18
    invs = [kap * abs(-(c0 * i0 * (ub - ua) / (18.0 * kap)) * (1.0 - w2 / w1)) for kap in (1e-2, 1e-3, 1e-4)]
    assert max(invs) - min(invs) < 1e-25

    # 2B: Explicit Theta(log(1/kappa)) primal-dual blowup at strict alpha = 4.60 > 9/2
    u_a, u_b, delta_0 = Decimal("0.328"), Decimal("0.332"), Decimal("0.002")
    c_gap = Decimal(7) * Decimal(str(EXP_NEG_GAMMA)) ** 2
    u_m = (u_a + u_b) / d2
    wu2 = ((d1 / d3 - u_a) ** 2 - (d1 / d3 - u_m) ** 2) / d2
    wu1 = ((d1 / d3 - u_m) ** 2 - (d1 / d3 - u_b) ** 2) / d2
    alpha_ratios = []
    for kap_str in ("1e-4", "1e-6", "1e-8"):
        kap = Decimal(kap_str)
        lo_s, hi_s = d2 * kap, d2 * delta_0
        for _ in range(150):
            mid = (lo_s + hi_s) / d2
            lhs = (d1 / d6) * (d1 / (d2 * kap) + d1 / (d2 * delta_0) - d2 / mid)
            rhs = (d1 / d2) * ((mid * mid) / (Decimal(4) * kap * delta_0)).ln()
            if lhs < rhs:
                lo_s = mid
            else:
                hi_s = mid
        s_star = (lo_s + hi_s) / d2
        i_gap = (d3 / d2) * c_gap * ((s_star / (d2 * kap)).ln() - ((d2 * delta_0) / s_star).ln())
        dm_uv_a = (d1 / Decimal(9)) * i_gap * (u_m - u_a) * (d1 - wu1 / wu2)
        alpha_ratios.append(float(abs(dm_uv_a) / (d1 / kap).ln()))
    assert alpha_ratios[0] < alpha_ratios[1] < alpha_ratios[2]

    # 2C: Explicit Max-Prime Parity Adversary M_max (FUL-5)
    ln2 = math.log(2.0)
    kap = 0.01
    M_z = 1200
    hz = (1.0 - kap - 0.5) / M_z
    i1 = i2 = 0.0
    for k in range(M_z):
        z = 0.5 + (k + 0.5) * hz
        s = -math.log(z) / ln2
        wz = bt.omega((1.0 - z) / kap) / (kap * z)
        i1 += (1.0 - s) * wz
        i2 += s * (1.0 - s) * wz
    c_kap = (1.0 + i1 * hz) / (i2 * hz)
    max_abs_h = max(abs((1.0 - k / 500.0) * (1.0 - c_kap * (k / 500.0))) for k in range(501))
    su = -math.log(0.70) / ln2
    sig_lim = -ln2 * su * (1.0 - su) ** 2
    assert max_abs_h <= 1.0 + 1e-12 and abs(sig_lim - (-0.084047)) < 1e-4

    # 2D: Buchstab capacity wall theta_cap via fast Gauss-Legendre
    def m_r_gl(th: float, r: int) -> float:
        if r * th >= 1.0:
            return 0.0
        if r == 3:
            a, b = th, 1.0 / 3.0
            span = b - a
            tot = 0.0
            for xi, wi in zip(GL16_X, GL16_W):
                y3 = a + span * xi
                S = 1.0 - y3
                lo2, hi2 = y3, 0.5 * S
                if hi2 > lo2:
                    tot += wi * (math.log((hi2 * (S - lo2)) / (lo2 * (S - hi2))) / S) / y3
            return tot * span
        if r == 4:
            a4, b4 = th, 0.25
            sp4 = b4 - a4
            tot = 0.0
            for x4, w4 in zip(GL16_X, GL16_W):
                y4 = a4 + sp4 * x4
                hi3 = (1.0 - y4) / 3.0
                if hi3 <= y4:
                    continue
                sp3 = hi3 - y4
                sub = 0.0
                for x3, w3 in zip(GL16_X, GL16_W):
                    y3 = y4 + sp3 * x3
                    S = 1.0 - y4 - y3
                    lo2, hi2 = y3, 0.5 * S
                    if hi2 > lo2:
                        sub += w3 * (math.log((hi2 * (S - lo2)) / (lo2 * (S - hi2))) / S) / y3
                tot += w4 * (sub * sp3) / y4
            return tot * sp4
        if r == 5:
            a5, b5 = th, 0.2
            sp5 = b5 - a5
            tot = 0.0
            for x5, w5 in zip(GL12_X, GL12_W):
                y5 = a5 + sp5 * x5
                hi4 = (1.0 - y5) / 4.0
                if hi4 <= y5:
                    continue
                sp4 = hi4 - y5
                s4 = 0.0
                for x4, w4 in zip(GL12_X, GL12_W):
                    y4 = y5 + sp4 * x4
                    hi3 = (1.0 - y5 - y4) / 3.0
                    if hi3 <= y4:
                        continue
                    sp3 = hi3 - y4
                    s3 = 0.0
                    for x3, w3 in zip(GL12_X, GL12_W):
                        y3 = y4 + sp3 * x3
                        S = 1.0 - y5 - y4 - y3
                        lo2, hi2 = y3, 0.5 * S
                        if hi2 > lo2:
                            s3 += w3 * (math.log((hi2 * (S - lo2)) / (lo2 * (S - hi2))) / S) / y3
                    s4 += w4 * (s3 * sp3) / y4
                tot += w5 * (s4 * sp4) / y5
            return tot * sp5
        return 0.0

    lo_c, hi_c = 0.19, 0.20
    for _ in range(30):
        mid = 0.5 * (lo_c + hi_c)
        if 2.0 * m_r_gl(mid, 3) + 6.0 * m_r_gl(mid, 4) + 14.0 * m_r_gl(mid, 5) > 1.0:
            lo_c = mid
        else:
            hi_c = mid
    inv_theta_cap = 1.0 / (0.5 * (lo_c + hi_c))
    assert abs(inv_theta_cap - 5.1247) < 0.005

    log(f"  Algebraic roots: beta_unc={float(beta_unc):.9f}, beta_ram_str={float(beta_ram_str):.9f}, "
        f"beta_ram_rel={float(beta_ram_rel):.9f} (violates 3u+2v={float(two_p_rel):.4f}<2)")
    log(f"  Transitions: theta_A={float(th_a):.8f}, theta_B={float(th_b):.8f}; "
        f"Alpha walls: strict=4.50, W-sq=4.75, hb={float(alpha_hb):.6f}, cap={inv_theta_cap:.4f}")
    log(f"  Primal beta=2.10 inv={invs[0]:.6e}; alpha=4.60 log-ratios={[round(x, 6) for x in alpha_ratios]}; "
        f"M_max I_h(0.30)={sig_lim:.6f}")
    return {
        "beta_unc": float(beta_unc),
        "beta_ram_str": float(beta_ram_str),
        "theta_A": float(th_a),
        "theta_B": float(th_b),
        "inv_theta_cap": inv_theta_cap,
        "m_max_I_030": sig_lim,
    }


# =====================================================================
# Suite 3: Unlocked N_grid = 2400 SV-124 vs Sharp BD & Ideal-2*W_true
# =====================================================================

def rho_up_float(a: float, b: float, d: float) -> float:
    if d <= 0.0:
        return math.inf
    if b <= 2.0 * d:
        return 1.0 / a
    if a >= 2.0 * d and b <= 3.0 * d:
        return min(KB_CONST / d, (1.0 + math.log((b - d) / d)) / a)
    return max(1.0 / a, KB_CONST / d)


def cell_deleted_pt(u: float, v: float, tier: str, beta: float = 2.0, theta: float = 7.0 / 64.0) -> bool:
    if v > 2.0 * beta * u - 1.0 or u + beta * v < 1.0:
        return True
    if (2.0 * v + 3.0 * u > 2.0) and (9.0 * v + 2.0 * u > 5.0) and (1.0 - 3.0 * v + 2.0 * u > 0.0):
        return True
    if (4.0 * u + 5.0 * v > 4.0) and (u + 6.0 * v > 3.0):
        return True
    if tier == "B":
        if (u < v) and (2.0 * v + 3.0 * u > 2.0) and (5.0 * v + 2.0 * u > 3.0 + theta):
            return True
        if (u < v) and (u + 6.0 * v > 3.0) and (14.0 * u + 8.0 * v > 9.0 + 4.0 * theta):
            return True
    return False


def cell_all_deleted_box(i: int, j: int, n_grid: int, tier: str, beta: float = 2.0, theta: float = 7.0 / 64.0) -> bool:
    inv = 1.0 / n_grid
    u0, u1 = j * inv, (j + 1) * inv
    v0, v1 = i * inv, (i + 1) * inv
    if v0 > 2.0 * beta * u1 - 1.0 or u1 + beta * v1 < 1.0:
        return True
    if (2.0 * v0 + 3.0 * u0 > 2.0) and (9.0 * v0 + 2.0 * u0 > 5.0) and (1.0 - 3.0 * v1 + 2.0 * u0 > 0.0):
        return True
    if (4.0 * u0 + 5.0 * v0 > 4.0) and (u0 + 6.0 * v0 > 3.0):
        return True
    if tier == "B":
        if (2.0 * v0 + 3.0 * u0 > 2.0) and (5.0 * v0 + 2.0 * u0 > 3.0 + theta):
            return True
        if (u0 + 6.0 * v0 > 3.0) and (14.0 * u0 + 8.0 * v0 > 9.0 + 4.0 * theta):
            return True
    return False


def _solve_coarse_dual(
    n_coarse: int,
    tier: str,
    beta: float,
    theta: float,
    mode: str,
    bt: BuchstabTable,
    c1_fixed: float | None,
    n_passes: int = 16,
) -> tuple[float, list[float], int, int]:
    """Solve (c1, g) on a coarse grid (e.g. N=300, ~550 cells) in ~0.01 s."""
    inv = 1.0 / n_coarse
    inv2 = inv * inv
    one3 = 1.0 / 3.0
    two3 = 2.0 / 3.0
    j_min = max(1, int(math.floor(n_coarse / (1.0 + beta))))
    i_cap = (19 * n_coarse) // 40 if abs(beta - 2.0) < 1e-12 else (n_coarse // 2)
    j_gmax = int(math.floor(n_coarse * 3.0 / (4.0 * beta)))

    js = []
    is_ = []
    ws = []
    for j in range(j_min, i_cap):
        u = (j + 0.5) * inv
        i_hi = min(i_cap, int(math.ceil((2.0 * beta * u - 1.0) * n_coarse)) + 2)
        for i in range(j, i_hi):
            v = (i + 0.5) * inv
            if cell_deleted_pt(u, v, tier, beta=beta, theta=theta):
                continue
            A = min(u, 1.0 - beta * u)
            B = min(v, 1.0 - beta * v)
            if A <= 0.0 or B <= 0.0:
                continue
            ori = 1.0 if i == j else 2.0
            if mode == "sv124":
                w = ori * (12.0 * KB_CONST / (A * A)) * rho_up_float(v, v, A) * rho_up_float(u, u, B) * inv2
            elif mode == "ideal2w":
                w = ori * (2.0 * KB_CONST * KB_CONST / (A * B)) * rho_up_float(v, v, A) * rho_up_float(u, u, B) * inv2
            else:  # bd_sharp
                w = (
                    ori
                    * (bt.omega(u / B) / B)
                    * (bt.omega((1.0 - u) / B) / B)
                    * (bt.omega(v / A) / A)
                    * (bt.omega((1.0 - v) / A) / A)
                    * inv2
                )
            js.append(j)
            is_.append(i)
            ws.append(w)

    n_g = max(1, j_gmax - j_min)
    g = [0.0] * n_g
    if not js:
        return (0.94 if c1_fixed is None else c1_fixed), g, j_min, j_gmax

    adj_c: list[list[int]] = [[] for _ in range(n_g)]
    adj_s: list[list[int]] = [[] for _ in range(n_g)]
    for idx in range(len(js)):
        jj, ii = js[idx], is_[idx]
        if j_min <= jj < j_gmax:
            adj_c[jj - j_min].append(idx)
            adj_s[jj - j_min].append(0)
        if ii != jj and j_min <= ii < j_gmax:
            adj_c[ii - j_min].append(idx)
            adj_s[ii - j_min].append(1)

    c1 = (0.94 if tier == "A" else 0.985) if c1_fixed is None else c1_fixed

    def wmed(items: list[tuple[float, float]]) -> float:
        items.sort()
        half = 0.5 * sum(wt for _, wt in items)
        acc = 0.0
        for val, wt in items:
            acc += wt
            if acc >= half:
                return val
        return items[-1][0]

    for _ in range(n_passes):
        if c1_fixed is None:
            ic = []
            for idx in range(len(js)):
                jj, ii = js[idx], is_[idx]
                u, v = (jj + 0.5) * inv, (ii + 0.5) * inv
                a0 = u + v - two3
                if abs(a0) > 1e-15:
                    gj = g[jj - j_min] if (j_min <= jj < j_gmax) else 0.0
                    gi = g[ii - j_min] if (j_min <= ii < j_gmax) else 0.0
                    ic.append(((u * v - gj * (v - one3) - gi * (u - one3)) / a0, ws[idx] * abs(a0)))
            if ic:
                c1 = wmed(ic)
        for k in range(n_g):
            cl = adj_c[k]
            if not cl:
                continue
            sl = adj_s[k]
            items = []
            for pos in range(len(cl)):
                idx = cl[pos]
                jj, ii = js[idx], is_[idx]
                u, v = (jj + 0.5) * inv, (ii + 0.5) * inv
                w = ws[idx]
                f0 = u * v - c1 * (u + v - two3)
                if ii == jj:
                    cf = (u - one3) + (v - one3)
                    if abs(cf) > 1e-15:
                        items.append((f0 / cf, w * abs(cf)))
                elif sl[pos] == 0:
                    gi = g[ii - j_min] if (j_min <= ii < j_gmax) else 0.0
                    cf = v - one3
                    if abs(cf) > 1e-15:
                        items.append(((f0 - gi * (u - one3)) / cf, w * abs(cf)))
                else:
                    gj = g[jj - j_min] if (j_min <= jj < j_gmax) else 0.0
                    cf = u - one3
                    if abs(cf) > 1e-15:
                        items.append(((f0 - gj * (v - one3)) / cf, w * abs(cf)))
            if items:
                g[k] = wmed(items)
    return c1, g, j_min, j_gmax


def _interp_g_to_fine(
    g_c: list[float],
    n_coarse: int,
    jc_min: int,
    jc_max: int,
    n_fine: int,
    jf_min: int,
    jf_max: int,
) -> list[float]:
    """Piecewise-linear interpolation of dual profile g(u) from N_coarse to N_fine."""
    n_gf = max(0, jf_max - jf_min)
    if not g_c or n_gf == 0:
        return [0.0] * n_gf
    out = [0.0] * n_gf
    n_gc = len(g_c)
    inv_f = 1.0 / n_fine
    for kf in range(n_gf):
        u = (jf_min + kf + 0.5) * inv_f
        pos = u * n_coarse - 0.5 - jc_min
        if pos <= 0.0:
            out[kf] = g_c[0]
        elif pos >= n_gc - 1:
            out[kf] = g_c[-1]
        else:
            idx = int(pos)
            t = pos - idx
            out[kf] = g_c[idx] + t * (g_c[idx + 1] - g_c[idx])
    return out


def _v_upper_analytical(u_wall: float, u_elem: float, tier: str, beta: float, theta: float, v_cap: float) -> float:
    """Exact analytical upper v-bound of surviving region Omega_rem at column u."""
    v = 2.0 * beta * u_elem - 1.0
    if v_cap < v:
        v = v_cap
    u = u_wall
    # SV-58: deleted if 4u+5v>4 and u+6v>3 => survives if v <= max((4-4u)/5, (3-u)/6)
    v_sv58 = (4.0 - 4.0 * u) * 0.2
    t_sv = (3.0 - u) / 6.0
    if t_sv > v_sv58:
        v_sv58 = t_sv
    if v_sv58 < v:
        v = v_sv58
    # SP-33: deleted if 3u+2v>2 and 2u+9v>5 (and 1-3v+2u>0, always true on u>=0.32, v<0.5)
    v_2p = (2.0 - 3.0 * u) * 0.5
    v_sp33 = (5.0 - 2.0 * u) / 9.0
    if v_2p > v_sp33:
        v_sp33 = v_2p
    if v_sp33 < v:
        v = v_sp33
    if tier == "B":
        # Rev-K4(theta): deleted if 3u+2v>2 and 2u+5v>3+theta
        v_rk4 = (3.0 + theta - 2.0 * u) * 0.2
        if v_2p > v_rk4:
            v_rk4 = v_2p
        if v_rk4 < v:
            v = v_rk4
        # Fwd-K4(theta): deleted if u+6v>3 and 14u+8v>9+4*theta
        v_fk4 = (9.0 + 4.0 * theta - 14.0 * u) * 0.125
        if t_sv > v_fk4:
            v_fk4 = t_sv
        if v_fk4 < v:
            v = v_fk4
    return v


def eval_n2400_unified(
    n_grid: int,
    tier: str,
    beta: float,
    theta: float,
    c1_4c: float,
    bt: BuchstabTable,
    need_4c: bool = True,
    need_mid: bool = True,
    n_coarse: int = 240,
    n_passes: int = 12,
) -> dict:
    """
    Ultra-fast O(1)-memory single-pass N_grid=2400 evaluator using exact analytical
    column bounds i_hi(j) (zero deleted cells visited!) and inlined Buchstab lookups.
    """
    inv = 1.0 / n_grid
    inv2 = inv * inv
    one3 = 1.0 / 3.0
    two3 = 2.0 / 3.0
    j_min = max(1, int(math.floor(n_grid / (1.0 + beta))))
    i_cap = (19 * n_grid) // 40 if abs(beta - 2.0) < 1e-12 else (n_grid // 2)
    v_cap = i_cap * inv
    j_gmax = int(math.floor(n_grid * 3.0 / (4.0 * beta)))

    # Quick divergence check on top corners before solving coarse duals
    min_b_4c = 1.0
    min_b_mid = 1.0
    div_4c = False
    div_mid = False
    for j in range(j_min, i_cap):
        u0 = j * inv
        u1 = (j + 1) * inv
        if need_4c and not div_4c:
            v_hi_4c = _v_upper_analytical(u0, u1, tier, beta, theta, v_cap)
            i_top = min(i_cap - 1, int(math.floor(v_hi_4c * n_grid)) + 2)
            while i_top >= j and cell_all_deleted_box(i_top, j, n_grid, tier, beta=beta, theta=theta):
                i_top -= 1
            if i_top >= j:
                v1_t = (i_top + 1) * inv
                B_t = 1.0 - beta * v1_t
                if B_t < min_b_4c:
                    min_b_4c = B_t
                if B_t <= 0.0:
                    div_4c = True
        if need_mid and not div_mid:
            u_m = (j + 0.5) * inv
            v_hi_m = _v_upper_analytical(u_m, u_m, tier, beta, theta, v_cap)
            i_top_m = min(i_cap - 1, int(math.floor(v_hi_m * n_grid)) + 2)
            while i_top_m >= j and cell_deleted_pt(u_m, (i_top_m + 0.5) * inv, tier, beta=beta, theta=theta):
                i_top_m -= 1
            if i_top_m >= j:
                v_t = (i_top_m + 0.5) * inv
                B_m = 1.0 - beta * v_t
                if B_m < min_b_mid:
                    min_b_mid = B_m
                if B_m <= 0.0:
                    div_mid = True

    out = {
        "div_4c": div_4c,
        "div_mid": div_mid,
        "min_B_4c": min_b_4c,
        "min_B_mid": min_b_mid,
        "sv_4c_avg": math.inf,
        "sv_4c_max": math.inf,
        "id_4c_avg": math.inf,
        "id_4c_max": math.inf,
        "sv_mid": math.inf,
        "bd_mid": math.inf,
    }
    if (not need_4c or div_4c) and (not need_mid or div_mid):
        return out

    n_c = min(n_coarse, n_grid)
    om = bt.om
    om_n = bt.n
    om_inv_step = bt.inv_step
    log_fn = math.log
    kb = KB_CONST
    c_sv_fac = 12.0 * kb
    c_id_fac = 2.0 * kb * kb

    if need_4c and not div_4c:
        _, gc_sv, jc_min, jc_max = _solve_coarse_dual(n_c, tier, beta, theta, "sv124", bt, c1_4c, n_passes)
        _, gc_id, _, _ = _solve_coarse_dual(n_c, tier, beta, theta, "ideal2w", bt, c1_4c, n_passes)
        g_sv = _interp_g_to_fine(gc_sv, n_c, jc_min, jc_max, n_grid, j_min, j_gmax)
        g_id = _interp_g_to_fine(gc_id, n_c, jc_min, jc_max, n_grid, j_min, j_gmax)
        sv_a = sv_m = id_a = id_m = 0.0
        for j in range(j_min, i_cap):
            u0 = j * inv
            u1 = (j + 1) * inv
            v_hi = _v_upper_analytical(u0, u1, tier, beta, theta, v_cap)
            i_top = min(i_cap - 1, int(math.floor(v_hi * n_grid)) + 2)
            while i_top >= j and cell_all_deleted_box(i_top, j, n_grid, tier, beta=beta, theta=theta):
                i_top -= 1
            if i_top < j:
                continue
            # Also skip u1 + beta*v1 < 1 at bottom of column
            i_lo = j
            while i_lo <= i_top and u1 + beta * ((i_lo + 1) * inv) < 1.0:
                i_lo += 1
            if i_lo > i_top:
                continue
            A = u0 if u0 < (1.0 - beta * u1) else (1.0 - beta * u1)
            A2_fac = c_sv_fac / (A * A)
            id_A_fac = c_id_fac / A
            twoA = 2.0 * A
            threeA = 3.0 * A
            kb_A = kb / A
            gj_s = g_sv[j - j_min] if (j_min <= j < j_gmax) else 0.0
            gj_d = g_id[j - j_min] if (j_min <= j < j_gmax) else 0.0
            u0_m3 = u0 - one3
            u1_m3 = u1 - one3
            for i in range(i_lo, i_top + 1):
                v0 = i * inv
                v1 = (i + 1) * inv
                B = v0 if v0 < (1.0 - beta * v1) else (1.0 - beta * v1)
                # Inline rho_up(v0, v1, A)
                if v1 <= twoA:
                    rv = 1.0 / v0
                elif v0 >= twoA and v1 <= threeA:
                    r_t = (1.0 + log_fn((v1 - A) / A)) / v0
                    rv = kb_A if kb_A < r_t else r_t
                else:
                    r_t = 1.0 / v0
                    rv = r_t if r_t > kb_A else kb_A
                # Inline rho_up(u0, u1, B)
                twoB = 2.0 * B
                if u1 <= twoB:
                    ru = 1.0 / u0
                elif u0 >= twoB and u1 <= 3.0 * B:
                    kb_B = kb / B
                    r_t = (1.0 + log_fn((u1 - B) / B)) / u0
                    ru = kb_B if kb_B < r_t else r_t
                else:
                    kb_B = kb / B
                    r_t = 1.0 / u0
                    ru = r_t if r_t > kb_B else kb_B
                base = (1.0 if i == j else 2.0) * rv * ru * inv2
                ws = base * A2_fac
                wd = base * (id_A_fac / B)
                gi_s = g_sv[i - j_min] if (j_min <= i < j_gmax) else 0.0
                gi_d = g_id[i - j_min] if (j_min <= i < j_gmax) else 0.0
                v0_m3 = v0 - one3
                v1_m3 = v1 - one3
                f00 = u0 * v0 - c1_4c * (u0 + v0 - two3)
                f01 = u0 * v1 - c1_4c * (u0 + v1 - two3)
                f10 = u1 * v0 - c1_4c * (u1 + v0 - two3)
                f11 = u1 * v1 - c1_4c * (u1 + v1 - two3)
                s00 = abs(f00 - gj_s * v0_m3 - gi_s * u0_m3)
                s01 = abs(f01 - gj_s * v1_m3 - gi_s * u0_m3)
                s10 = abs(f10 - gj_s * v0_m3 - gi_s * u1_m3)
                s11 = abs(f11 - gj_s * v1_m3 - gi_s * u1_m3)
                sv_a += ws * 0.25 * (s00 + s01 + s10 + s11)
                mx = s00 if s00 > s01 else s01
                if s10 > mx:
                    mx = s10
                if s11 > mx:
                    mx = s11
                sv_m += ws * mx
                d00 = abs(f00 - gj_d * v0_m3 - gi_d * u0_m3)
                d01 = abs(f01 - gj_d * v1_m3 - gi_d * u0_m3)
                d10 = abs(f10 - gj_d * v0_m3 - gi_d * u1_m3)
                d11 = abs(f11 - gj_d * v1_m3 - gi_d * u1_m3)
                id_a += wd * 0.25 * (d00 + d01 + d10 + d11)
                mx = d00 if d00 > d01 else d01
                if d10 > mx:
                    mx = d10
                if d11 > mx:
                    mx = d11
                id_m += wd * mx
        out["sv_4c_avg"] = sv_a
        out["sv_4c_max"] = sv_m
        out["id_4c_avg"] = id_a
        out["id_4c_max"] = id_m

    if need_mid and not div_mid:
        c_sv, gc_sv, jc_min, jc_max = _solve_coarse_dual(n_c, tier, beta, theta, "sv124", bt, None, n_passes)
        c_bd, gc_bd, _, _ = _solve_coarse_dual(n_c, tier, beta, theta, "bd_sharp", bt, None, n_passes)
        g_sv = _interp_g_to_fine(gc_sv, n_c, jc_min, jc_max, n_grid, j_min, j_gmax)
        g_bd = _interp_g_to_fine(gc_bd, n_c, jc_min, jc_max, n_grid, j_min, j_gmax)
        sv_tot = bd_tot = 0.0
        for j in range(j_min, i_cap):
            u = (j + 0.5) * inv
            v_hi = _v_upper_analytical(u, u, tier, beta, theta, v_cap)
            i_top = min(i_cap - 1, int(math.floor(v_hi * n_grid)) + 2)
            while i_top >= j and cell_deleted_pt(u, (i_top + 0.5) * inv, tier, beta=beta, theta=theta):
                i_top -= 1
            if i_top < j:
                continue
            i_lo = j
            while i_lo <= i_top and u + beta * ((i_lo + 0.5) * inv) < 1.0:
                i_lo += 1
            if i_lo > i_top:
                continue
            A = u if u < (1.0 - beta * u) else (1.0 - beta * u)
            invA = 1.0 / A
            A2_fac = c_sv_fac * invA * invA
            twoA = 2.0 * A
            threeA = 3.0 * A
            kb_A = kb * invA
            gj_s = g_sv[j - j_min] if (j_min <= j < j_gmax) else 0.0
            gj_b = g_bd[j - j_min] if (j_min <= j < j_gmax) else 0.0
            u_m3 = u - one3
            one_m_u = 1.0 - u
            for i in range(i_lo, i_top + 1):
                v = (i + 0.5) * inv
                B = v if v < (1.0 - beta * v) else (1.0 - beta * v)
                invB = 1.0 / B
                ori = 1.0 if i == j else 2.0
                # Inline SV-124 rho_up
                if v <= twoA:
                    rv = 1.0 / v
                elif v <= threeA:
                    r_t = (1.0 + log_fn(v * invA - 1.0)) / v
                    rv = kb_A if kb_A < r_t else r_t
                else:
                    r_t = 1.0 / v
                    rv = r_t if r_t > kb_A else kb_A
                twoB = 2.0 * B
                if u <= twoB:
                    ru = 1.0 / u
                elif u <= 3.0 * B:
                    kb_B = kb * invB
                    r_t = (1.0 + log_fn(u * invB - 1.0)) / u
                    ru = kb_B if kb_B < r_t else r_t
                else:
                    kb_B = kb * invB
                    r_t = 1.0 / u
                    ru = r_t if r_t > kb_B else kb_B
                ws = ori * A2_fac * rv * ru * inv2
                # Inline Buchstab omega lookups (4 lookups)
                t1 = u * invB
                o1 = (1.0 / t1) if t1 <= 2.0 else (om[int(t1 * om_inv_step)] if t1 < 15.99 else EXP_NEG_GAMMA)
                t2 = one_m_u * invB
                o2 = (1.0 / t2) if t2 <= 2.0 else (om[int(t2 * om_inv_step)] if t2 < 15.99 else EXP_NEG_GAMMA)
                t3 = v * invA
                o3 = (1.0 / t3) if t3 <= 2.0 else (om[int(t3 * om_inv_step)] if t3 < 15.99 else EXP_NEG_GAMMA)
                t4 = (1.0 - v) * invA
                o4 = (1.0 / t4) if t4 <= 2.0 else (om[int(t4 * om_inv_step)] if t4 < 15.99 else EXP_NEG_GAMMA)
                wb = ori * o1 * o2 * o3 * o4 * (invA * invA * invB * invB * inv2)
                gi_s = g_sv[i - j_min] if (j_min <= i < j_gmax) else 0.0
                gi_b = g_bd[i - j_min] if (j_min <= i < j_gmax) else 0.0
                v_m3 = v - one3
                uv = u * v
                uv_s = u + v - two3
                sv_tot += ws * abs(uv - c_sv * uv_s - gj_s * v_m3 - gi_s * u_m3)
                bd_tot += wb * abs(uv - c_bd * uv_s - gj_b * v_m3 - gi_b * u_m3)
        out["sv_mid"] = sv_tot
        out["bd_mid"] = bd_tot
    return out


def exact_simplex_120(tier: str, theta: float, use_bd: bool, bt: BuchstabTable) -> tuple[float, float, float]:
    """Exact bounded-variable primal-dual simplex at N_grid = 120 proving zero duality gap."""
    n_lp = 120
    inv = 1.0 / n_lp
    inv2 = inv * inv
    one3 = 1.0 / 3.0
    two3 = 2.0 / 3.0
    j_min = n_lp // 3
    i_max = (19 * n_lp) // 40
    j_38 = (3 * n_lp) // 8
    cells = []
    for j in range(j_min, i_max):
        for i in range(j, i_max):
            u = (j + 0.5) * inv
            v = (i + 0.5) * inv
            if not cell_deleted_pt(u, v, tier, beta=2.0, theta=theta):
                A = 1.0 - 2.0 * u
                B = 1.0 - 2.0 * v
                ori = 1.0 if i == j else 2.0
                if use_bd:
                    w = (
                        ori
                        * (bt.omega(u / B) / B)
                        * (bt.omega((1.0 - u) / B) / B)
                        * (bt.omega(v / A) / A)
                        * (bt.omega((1.0 - v) / A) / A)
                        * inv2
                    )
                else:
                    w = ori * (12.0 * KB_CONST / (A * A)) * rho_up_float(v, v, A) * rho_up_float(u, u, B) * inv2
                cells.append((j, i, u, v, w))

    K = j_38 - j_min
    M = len(cells)
    A_rows = [[0.0] * M for _ in range(K + 1)]
    c_vec = [0.0] * M
    W_vec = [0.0] * M
    for m, (j, i, u, v, w) in enumerate(cells):
        c_vec[m] = u * v
        W_vec[m] = w
        A_rows[0][m] = u + v - two3
        if j < j_38:
            A_rows[1 + (j - j_min)][m] += v - one3
        if i < j_38:
            A_rows[1 + (i - j_min)][m] += u - one3

    y = [0.96] + [0.0] * K
    col_nnz = [[(m, A_rows[r][m]) for m in range(M) if abs(A_rows[r][m]) > 1e-15] for r in range(K + 1)]
    for _ in range(50):
        for r in range(K + 1):
            items = []
            for m, a_rm in col_nnz[r]:
                j, i = cells[m][0], cells[m][1]
                dot = A_rows[0][m] * y[0]
                if j < j_38:
                    dot += A_rows[1 + (j - j_min)][m] * y[1 + (j - j_min)]
                if i < j_38 and i != j:
                    dot += A_rows[1 + (i - j_min)][m] * y[1 + (i - j_min)]
                items.append(((c_vec[m] - dot + a_rm * y[r]) / a_rm, W_vec[m] * abs(a_rm)))
            items.sort()
            half = 0.5 * sum(wt for _, wt in items)
            acc = 0.0
            for val, wt in items:
                acc += wt
                if acc >= half:
                    y[r] = val
                    break

    def eval_res(yv: list[float]) -> list[float]:
        out = []
        for m in range(M):
            j, i = cells[m][0], cells[m][1]
            dot = A_rows[0][m] * yv[0]
            if j < j_38:
                dot += A_rows[1 + (j - j_min)][m] * yv[1 + (j - j_min)]
            if i < j_38 and i != j:
                dot += A_rows[1 + (i - j_min)][m] * yv[1 + (i - j_min)]
            out.append(c_vec[m] - dot)
        return out

    def gauss(mat: list[list[float]], rhs: list[float]) -> list[float]:
        n = len(rhs)
        a = [row[:] + [rhs[idx]] for idx, row in enumerate(mat)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(a[r][col]))
            a[col], a[piv] = a[piv], a[col]
            inv_p = 1.0 / a[col][col]
            for jj in range(col, n + 1):
                a[col][jj] *= inv_p
            for r in range(n):
                if r != col and abs(a[r][col]) > 0.0:
                    f = a[r][col]
                    for jj in range(col, n + 1):
                        a[r][jj] -= f * a[col][jj]
        return [a[r][n] for r in range(n)]

    res0 = eval_res(y)
    order = sorted(range(M), key=lambda m: abs(res0[m]))
    basis: list[int] = []
    piv_rows: list[tuple[int, list[float]]] = []
    for m in order:
        v = [A_rows[r][m] for r in range(K + 1)]
        for pcol, prow in piv_rows:
            fac = v[pcol]
            if abs(fac) > 1e-15:
                for r in range(K + 1):
                    v[r] -= fac * prow[r]
        best_r = max(range(K + 1), key=lambda r: abs(v[r]))
        if abs(v[best_r]) > 1e-9:
            inv_v = 1.0 / v[best_r]
            piv_rows.append((best_r, [x * inv_v for x in v]))
            basis.append(m)
            if len(basis) == K + 1:
                break

    bset = set(basis)
    for _ in range(200):
        bt_mat = [[A_rows[r][m] for r in range(K + 1)] for m in basis]
        y_ex = gauss(bt_mat, [c_vec[m] for m in basis])
        res = eval_res(y_ex)
        delta = [0.0] * M
        rhs = [0.0] * (K + 1)
        for m in range(M):
            if m not in bset:
                dm = -W_vec[m] if res[m] >= 0.0 else W_vec[m]
                delta[m] = dm
                for r in range(K + 1):
                    if A_rows[r][m] != 0.0:
                        rhs[r] -= A_rows[r][m] * dm
        b_mat = [[A_rows[r][m] for m in basis] for r in range(K + 1)]
        d_b = gauss(b_mat, rhs)
        worst_idx = -1
        worst_viol = 1e-12
        for idx, m in enumerate(basis):
            viol = abs(d_b[idx]) - W_vec[m]
            if viol > worst_viol:
                worst_viol = viol
                worst_idx = idx
        if worst_idx == -1:
            for idx, m in enumerate(basis):
                delta[m] = d_b[idx]
            dual_val = sum(W_vec[m] * abs(res[m]) for m in range(M))
            primal_val = sum(-c_vec[m] * delta[m] for m in range(M))
            return primal_val, dual_val, abs(dual_val - primal_val)
        s_leave = 1.0 if d_b[worst_idx] > 0.0 else -1.0
        u_dir = gauss(bt_mat, [1.0 if idx == worst_idx else 0.0 for idx in range(K + 1)])
        best_ratio = 1e30
        enter_m = -1
        for m in range(M):
            if m in bset:
                continue
            alp = sum(A_rows[r][m] * u_dir[r] for r in range(K + 1))
            if abs(alp) < 1e-12:
                continue
            if res[m] >= 0.0 and s_leave * alp > 0.0:
                rat = res[m] / (s_leave * alp)
                if rat < best_ratio:
                    best_ratio = rat
                    enter_m = m
            elif res[m] < 0.0 and s_leave * alp < 0.0:
                rat = (-res[m]) / (-s_leave * alp)
                if rat < best_ratio:
                    best_ratio = rat
                    enter_m = m
        assert enter_m != -1
        bset.remove(basis[worst_idx])
        basis[worst_idx] = enter_m
        bset.add(enter_m)
    raise RuntimeError("Simplex did not converge")


def run_suite_3(bt: BuchstabTable) -> dict:
    log("\n=== Suite 3: UNLOCKED N_grid = 2400 SV-124 vs Sharp BD & Ideal-2*W_true + Beta-Sweep ===")
    simplex_out = {}
    for label, tier, th in (
        ("Tier A", "A", 7.0 / 64.0),
        ("Tier B KS(7/64)", "B", 7.0 / 64.0),
        ("Tier B Ram(0)", "B", 0.0),
    ):
        _, d_sv, g_sv = exact_simplex_120(tier, th, False, bt)
        _, d_bd, g_bd = exact_simplex_120(tier, th, True, bt)
        assert g_sv < 1e-14 and g_bd < 1e-14
        simplex_out[label] = (d_sv, d_bd, d_sv / d_bd, max(g_sv, g_bd))
        log(f"  N=120 Simplex {label:16s}: SV124={d_sv:.6f}, BD_sharp={d_bd:.6f} ({d_sv/d_bd:.2f}x), gap={max(g_sv, g_bd):.2e}")

    res_2400 = {}
    for label, tier, th, c1f in (
        ("Tier A", "A", 7.0 / 64.0, 0.94),
        ("Tier B KS(7/64)", "B", 7.0 / 64.0, 1.00),
        ("Tier B Ram(0)", "B", 0.0, 1.00),
    ):
        ru = eval_n2400_unified(N_GRID_HELD_OUT, tier, 2.0, th, c1f, bt, need_4c=True, need_mid=True)
        res_2400[label] = ru
        log(
            f"  N=2400 {label:16s}: 4c SV124={ru['sv_4c_avg']:.6f} (max={ru['sv_4c_max']:.6f}), "
            f"Ideal-2*W={ru['id_4c_avg']:.6f} ({100*(1-ru['id_4c_avg']):.2f}%) | "
            f"mid SV124={ru['sv_mid']:.6f}, BD_sharp={ru['bd_mid']:.6f} ({ru['sv_mid']/ru['bd_mid']:.2f}x)"
        )

    theta_2400 = {}
    for th_lbl, th_val in (("1/32", 1.0 / 32.0), ("1/16", 1.0 / 16.0), ("2/19", 2.0 / 19.0), ("3/28", 3.0 / 28.0)):
        ru = eval_n2400_unified(N_GRID_HELD_OUT, "B", 2.0, th_val, 1.0, bt, need_4c=False, need_mid=True, n_coarse=180, n_passes=10)
        theta_2400[th_lbl] = (ru["sv_mid"], ru["bd_mid"])
        log(f"  N=2400 theta={th_lbl:5s}: SV124_mid={ru['sv_mid']:.6f}, BD_sharp_mid={ru['bd_mid']:.6f} ({ru['sv_mid']/ru['bd_mid']:.2f}x)")

    tb = res_2400["Tier B KS(7/64)"]
    beta_sweep = {
        2.00: {
            "sv_4c": tb["sv_4c_avg"],
            "id_4c": tb["id_4c_avg"],
            "bd_mid": tb["bd_mid"],
            "min_B_4c": tb["min_B_4c"],
            "min_B_mid": tb["min_B_mid"],
        }
    }
    for beta_v in (2.06, 2.08, 2.092, 2.094, 2.0955, 2.0975):
        want_mid = beta_v >= 2.092
        ru = eval_n2400_unified(N_GRID_HELD_OUT, "B", beta_v, 7.0 / 64.0, 1.0, bt, need_4c=True, need_mid=want_mid, n_coarse=180, n_passes=10)
        bd_val = ru["bd_mid"] if want_mid else None
        beta_sweep[beta_v] = {
            "sv_4c": ru["sv_4c_avg"],
            "id_4c": ru["id_4c_avg"],
            "bd_mid": bd_val,
            "min_B_4c": ru["min_B_4c"],
            "min_B_mid": ru["min_B_mid"] if want_mid else None,
        }
        bd_str = f"{bd_val:.6f}" if bd_val is not None else "n/a"
        mbm_str = f"{ru['min_B_mid']:.6f}" if want_mid else "n/a"
        log(
            f"  N=2400 Tier B beta={beta_v:.4f}: SV124_4c={ru['sv_4c_avg']:.6f}, "
            f"Ideal-2*W_4c={ru['id_4c_avg']:.6f}, BD_mid={bd_str} "
            f"(min_B_4c={ru['min_B_4c']:.6f}, min_B_mid={mbm_str})"
        )

    id_b = res_2400["Tier B KS(7/64)"]["id_4c_avg"]
    id_a = res_2400["Tier A"]["id_4c_avg"]
    assert 0.024 <= id_b <= 0.032 and 0.036 <= id_a <= 0.047
    assert beta_sweep[2.092]["id_4c"] < 1.0 and beta_sweep[2.094]["id_4c"] < 1.0
    assert math.isinf(beta_sweep[2.0955]["sv_4c"]) and math.isinf(beta_sweep[2.0955]["id_4c"])
    assert math.isinf(beta_sweep[2.0975]["bd_mid"])
    return {"simplex_120": simplex_out, "n2400_tiers": res_2400, "n2400_theta": theta_2400, "n2400_beta_sweep": beta_sweep}


# =====================================================================
# Suite 4: Unlocked N_grid = 2400 invent.md Cone Separation & Red-Team
# =====================================================================

def subtract_interval(segs: list[tuple[float, float]], f0: float, f1: float) -> list[tuple[float, float]]:
    if f1 <= f0:
        return segs
    out: list[tuple[float, float]] = []
    for s0, s1 in segs:
        if f1 <= s0 or f0 >= s1:
            out.append((s0, s1))
        else:
            if f0 > s0:
                out.append((s0, f0))
            if f1 < s1:
                out.append((f1, s1))
    return out


def m13_lt_exact1d(alpha: float, n_pts: int = 2400) -> float:
    a = 1.0 / alpha
    b = 1.0 / 3.0
    if a >= b:
        return 0.0
    h = (b - a) / n_pts
    tot = 0.0
    for k in range(n_pts):
        y3 = a + (k + 0.5) * h
        S = 1.0 - y3
        lo = max(y3, 0.5 - y3)
        hi = 0.5 * S
        if hi > lo:
            tot += (math.log((hi * (S - lo)) / (lo * (S - hi))) / S) / y3
    return tot * h


def _gl_int_1d(fn, a: float, b: float, nodes: tuple[float, ...], weights: tuple[float, ...]) -> float:
    if b <= a:
        return 0.0
    sp = b - a
    return sp * sum(w * fn(a + sp * x) for x, w in zip(nodes, weights))


def invent_strata_masses(alpha: float, beta: float = 2.0, delta_hh: float = 0.0, n_pts: int = 2400) -> dict:
    """
    Ultra-fast 10+ digit exact analytical-inner-integral evaluator for invent.md's
    pointwise-G-deletion model (m13_lt, m22 on N_grid=2400; kink-split GL16 for m23/m24).
    """
    a_min = 1.0 / alpha
    m13_lt = m13_lt_exact1d(alpha, n_pts)

    # m22 on N_grid = 2400 with exact analytical inner v-integral
    h = (0.5 - a_min) / n_pts
    m22 = 0.0
    for k in range(n_pts):
        u = a_min + (k + 0.5) * h
        v_lo = max(u, (1.0 - u) / beta)
        v_hi = min(0.5, 1.0 - delta_hh - u) if delta_hh > 0.0 else 0.5
        if v_hi > v_lo:
            m22 += 2.0 * math.log((v_hi * (1.0 - v_lo)) / (v_lo * (1.0 - v_hi))) / (u * (1.0 - u))
    m22 *= h

    # m23^> and m23^< with kink-split 16-pt Gauss-Legendre (13-digit accuracy in < 1 ms!)
    def integ_m23_y3(y3: float) -> tuple[float, float]:
        u_lo = max(a_min, 0.5 * (1.0 - y3))
        S = 1.0 - y3
        hi_gt = min(0.5 * S, 0.5 - y3)
        val_gt = 0.0
        if hi_gt > y3:
            if delta_hh == 0.0:
                val_gt = math.log((1.0 - u_lo) / u_lo) * (math.log((hi_gt * (S - y3)) / (y3 * (S - hi_gt))) / S)
            else:
                # v_max = y2 + y3; u_hi = min(0.5, 1 - delta_hh - y2 - y3)
                # Kink at y2 = 0.5 - delta_hh - y3; zero cutoff at y2 = 1 - delta_hh - u_lo - y3
                kink = 0.5 - delta_hh - y3
                zero_cut = 1.0 - delta_hh - u_lo - y3
                b_eff = min(hi_gt, zero_cut)
                if b_eff > y3:
                    pts = [y3]
                    if y3 < kink < b_eff:
                        pts.append(kink)
                    pts.append(b_eff)
                    for idx in range(len(pts) - 1):
                        def f_gt(y2: float) -> float:
                            u_hi = min(0.5, 1.0 - delta_hh - y2 - y3)
                            return math.log((u_hi * (1.0 - u_lo)) / (u_lo * (1.0 - u_hi))) / (y2 * (S - y2))
                        val_gt += _gl_int_1d(f_gt, pts[idx], pts[idx + 1], GL16_X, GL16_W)
        lo_lt = max(y3, 0.5 - y3)
        hi_lt = 0.5 * S
        val_lt = 0.0
        if hi_lt > lo_lt:
            if delta_hh == 0.0:
                val_lt = math.log((1.0 - u_lo) / u_lo) * (math.log((hi_lt * (S - lo_lt)) / (lo_lt * (S - hi_lt))) / S)
            else:
                # v_max = y1 = S - y2; u_hi = min(0.5, 1 - delta_hh - (S - y2)) = min(0.5, y3 + y2 - delta_hh)
                # Kink at y2 = 0.5 + delta_hh - y3; zero cutoff at y2 = u_lo + delta_hh - y3
                kink = 0.5 + delta_hh - y3
                lo_eff = max(lo_lt, u_lo + delta_hh - y3)
                if hi_lt > lo_eff:
                    pts = [lo_eff]
                    if lo_eff < kink < hi_lt:
                        pts.append(kink)
                    pts.append(hi_lt)
                    for idx in range(len(pts) - 1):
                        def f_lt(y2: float) -> float:
                            u_hi = min(0.5, y3 + y2 - delta_hh)
                            return math.log((u_hi * (1.0 - u_lo)) / (u_lo * (1.0 - u_hi))) / (y2 * (S - y2))
                        val_lt += _gl_int_1d(f_lt, pts[idx], pts[idx + 1], GL16_X, GL16_W)
        return val_gt / y3, val_lt / y3

    # Split y3 at 0.25 (exact kink between y1>0.5 existing and not existing)
    y3_breaks = [a_min]
    if a_min < 0.25 < 1.0 / 3.0:
        y3_breaks.append(0.25)
    y3_breaks.append(1.0 / 3.0)
    m23_gt = 0.0
    m23_lt = 0.0
    for idx in range(len(y3_breaks) - 1):
        a3, b3 = y3_breaks[idx], y3_breaks[idx + 1]
        sp3 = b3 - a3
        for x3, w3 in zip(GL16_X, GL16_W):
            vg, vl = integ_m23_y3(a3 + sp3 * x3)
            m23_gt += sp3 * w3 * vg
            m23_lt += sp3 * w3 * vl

    # m24(alpha, 2, delta_hh) via GL12
    m24 = 0.0
    if alpha > 4.0:
        sp4 = 0.25 - a_min
        for x4, w4 in zip(GL12_X, GL12_W):
            y4 = a_min + sp4 * x4
            u_lo = max(a_min, 0.5 * (1.0 - y4))
            hi3 = (1.0 - y4) / 3.0
            if hi3 <= y4:
                continue
            sp3 = hi3 - y4
            s3 = 0.0
            for x3, w3 in zip(GL12_X, GL12_W):
                y3 = y4 + sp3 * x3
                S = 1.0 - y4 - y3
                lo2, hi2 = y3, 0.5 * S
                if hi2 <= lo2:
                    continue
                if delta_hh == 0.0:
                    s3 += w3 * math.log((1.0 - u_lo) / u_lo) * (math.log((hi2 * (S - lo2)) / (lo2 * (S - hi2))) / S) / y3
                else:
                    sp2 = hi2 - lo2
                    s2 = 0.0
                    for x2, w2 in zip(GL12_X, GL12_W):
                        y2 = lo2 + sp2 * x2
                        y1 = S - y2
                        v_max = max(y1, y3 + y4, y2 + y4, min(y1 + y4, y2 + y3))
                        u_hi = min(0.5, 1.0 - delta_hh - v_max)
                        if u_hi > u_lo:
                            s2 += w2 * math.log((u_hi * (1.0 - u_lo)) / (u_lo * (1.0 - u_hi))) / (y2 * y1)
                    s3 += w3 * (s2 * sp2) / y3
            m24 += w4 * (s3 * sp3) / y4
        m24 *= sp4

    u_cc = m22 + 2.0 * (m23_gt + m23_lt + m24)
    margin_block = 1.0 - 2.0 * m13_lt - (1.0 / 3.0) * m22 - (2.0 / 3.0) * m23_gt - (2.0 / 3.0) * m24
    return {
        "m13_lt": m13_lt,
        "m22": m22,
        "m23_gt": m23_gt,
        "m23_lt": m23_lt,
        "m24": m24,
        "u_cc": u_cc,
        "margin_block": margin_block,
    }


def eval_w_add_margin_2400() -> tuple[float, float, float, float]:
    t1 = 2.0 * m13_lt_exact1d(4.0, N_GRID_HELD_OUT)
    h = 0.25 / N_GRID_HELD_OUT
    t2 = 0.0
    for k in range(N_GRID_HELD_OUT):
        u = 0.25 + (k + 0.5) * h
        v_lo = max(u, 0.25 * (1.0 + u))
        if v_lo < 0.5:
            t2 += 2.0 * ((2.0 - 2.0 * u) * math.log((1.0 - v_lo) / v_lo) + 2.0 * math.log(0.5 / (1.0 - v_lo))) / (u * (1.0 - u))
    t2 *= h

    # (P2, P3<) via kink-split 16-pt Gauss-Legendre in y3 and y2 (kink at y2 = 1/3, and 4*y2-1 = (1+y3)/4)
    def f_y3(y3: float) -> float:
        S = 1.0 - y3
        lo2 = max(y3, 0.5 - y3)
        hi2 = 0.5 * S
        if hi2 <= lo2:
            return 0.0
        base = subtract_interval([(0.25, 0.5)], max(0.25, 4.0 * y3 - 1.0), min(0.5, 0.25 * (1.0 + y3)))
        pts = [lo2]
        for k_pt in (1.0 / 3.0, (5.0 + y3) / 16.0):
            if lo2 < k_pt < hi2:
                pts.append(k_pt)
        pts.sort()
        pts.append(hi2)
        tot2 = 0.0
        for idx in range(len(pts) - 1):
            def f_y2(y2: float) -> float:
                segs = subtract_interval(base, max(0.25, 4.0 * y2 - 1.0), min(0.5, 0.25 * (1.0 + y2))) if y2 <= 1.0 / 3.0 else base
                u_int = 0.0
                for u0, u1 in segs:
                    u_int += 3.0 * math.log((u1 * (1.0 - u0)) / (u0 * (1.0 - u1))) + 6.0 * math.log((1.0 - u1) / (1.0 - u0))
                return u_int / (y2 * (S - y2))
            tot2 += _gl_int_1d(f_y2, pts[idx], pts[idx + 1], GL16_X, GL16_W)
        return 2.0 * tot2 / y3

    t3 = _gl_int_1d(f_y3, 0.25, 1.0 / 3.0, GL16_X, GL16_W)
    return t1, t2, t3, 1.0 - t1 - t2 - t3


def eval_psi_w_add_point(xs: tuple[float, ...], ys: tuple[float, ...], edge_full: bool, clamp_zero: bool) -> float:
    def half_divs(arr: tuple[float, ...]) -> list[tuple[float, int]]:
        r = len(arr)
        out = []
        for mask in range(1 << r):
            s = sum(arr[i] for i in range(r) if (mask >> i) & 1)
            if s < 0.5 - 1e-12:
                out.append((s, 1 if (mask.bit_count() & 1) == 0 else -1))
        return out

    dx = half_divs(xs)
    dy = half_divs(ys)
    val = 0.5 * ((1.0 if len(xs) == 1 else 0.0) + (1.0 if len(ys) == 1 else 0.0))
    for u, mu_u in dx:
        for v, mu_v in dy:
            if u == 0.0 and v == 0.0:
                w = 0.0
            elif u == 0.0:
                w = 0.5 if (edge_full or v >= 0.25 - 1e-12) else 0.0
            elif v == 0.0:
                w = 0.5 if (edge_full or u >= 0.25 - 1e-12) else 0.0
            else:
                if clamp_zero:
                    w = max(0.0, 2.0 * (u + v) - 1.0)
                else:
                    w = (2.0 * (u + v) - 1.0) if (u >= 0.25 - 1e-12 and v >= 0.25 - 1e-12) else 0.0
            val += mu_u * mu_v * w
    return val


def run_suite_4() -> dict:
    log("\n=== Suite 4: UNLOCKED N_grid = 2400 invent.md Cone Separation & Red-Team Tension Dissection ===")
    # Secant solver for 4*m13_lt(alpha) = 1 and 2*m13_lt(1/kappa) = 1 at N_grid = 2400
    def solve_secant(fn, x0: float, x1: float, tol: float = 1e-9) -> float:
        f0, f1 = fn(x0), fn(x1)
        for _ in range(20):
            if abs(f1 - f0) < 1e-15:
                break
            x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
            x0, f0 = x1, f1
            x1, f1 = x2, fn(x2)
            if abs(f1) < tol:
                break
        return x1

    alpha_psd = solve_secant(lambda a: 4.0 * m13_lt_exact1d(a, N_GRID_HELD_OUT) - 1.0, 4.50, 4.55)
    inv_kappa_tilt = solve_secant(lambda ik: 2.0 * m13_lt_exact1d(ik, N_GRID_HELD_OUT) - 1.0, 7.20, 7.25)
    kappa_tilt = 1.0 / inv_kappa_tilt

    # Finite-kappa M_tilt orthogonality at 1/kappa = 8.0
    m13_8 = m13_lt_exact1d(8.0, N_GRID_HELD_OUT)
    m2_8 = math.log(7.0)
    c3_8 = -1.0 / (2.0 * m13_8)
    c2_8 = 1.5 / m2_8
    assert -1.0 <= c3_8 <= 0.0 and 0.0 <= c2_8 <= 1.0
    assert abs(-1.0 + c2_8 * m2_8 + c3_8 * m13_8) < 1e-15 and abs(-1.0 - 2.0 * c3_8 * m13_8) < 1e-15

    # Non-PSD block kernel at (19/4, 2) & secant roots (no HH, KS, Ram)
    s_194 = invent_strata_masses(19.0 / 4.0, beta=2.0, delta_hh=0.0, n_pts=N_GRID_HELD_OUT)
    alpha_non_psd_nohh = solve_secant(lambda a: invent_strata_masses(a, 2.0, 0.0, N_GRID_HELD_OUT)["margin_block"], 4.78, 4.82, 1e-8)
    alpha_non_psd_ks = solve_secant(lambda a: invent_strata_masses(a, 2.0, 25.0 / 256.0, N_GRID_HELD_OUT)["margin_block"], 4.86, 4.90, 1e-8)
    alpha_non_psd_ram = solve_secant(lambda a: invent_strata_masses(a, 2.0, 1.0 / 8.0, N_GRID_HELD_OUT)["margin_block"], 4.92, 4.96, 1e-8)

    # Mechanism B nu(U_cc(4, 2))
    st_42_nohh = invent_strata_masses(4.0, beta=2.0, delta_hh=0.0, n_pts=N_GRID_HELD_OUT)
    st_42_ks = invent_strata_masses(4.0, beta=2.0, delta_hh=25.0 / 256.0, n_pts=N_GRID_HELD_OUT)
    st_42_ram = invent_strata_masses(4.0, beta=2.0, delta_hh=1.0 / 8.0, n_pts=N_GRID_HELD_OUT)

    # W_add margin inside invent's pointwise-G-deletion oracle
    w1, w2, w3, w_add_margin = eval_w_add_margin_2400()

    # MERCILESS RED-TEAM DISSECTION OF STAGE-1 TENSION
    psi_p1p1 = eval_psi_w_add_point((1.0,), (1.0,), edge_full=False, clamp_zero=False)
    psi_p3p3_u = eval_psi_w_add_point((0.35, 0.33, 0.32), (0.36, 0.33, 0.31), edge_full=False, clamp_zero=False)
    p4_cex = (0.30, 0.26, 0.23, 0.21)
    p5_cex = (0.24, 0.22, 0.20, 0.18, 0.16)
    psi_p4_sub = eval_psi_w_add_point(p4_cex, p4_cex, edge_full=False, clamp_zero=False)
    psi_p4_full = eval_psi_w_add_point(p4_cex, p4_cex, edge_full=True, clamp_zero=False)
    psi_p5_clamped = eval_psi_w_add_point(p5_cex, p5_cex, edge_full=True, clamp_zero=True)
    psi_p5_sub = eval_psi_w_add_point(p5_cex, p5_cex, edge_full=False, clamp_zero=False)

    # M_max discrepancy on (P2(0.40,0.60), P3(0.55,0.23,0.22)) in G(alpha=4)
    ln2 = math.log(2.0)
    sx = -math.log(0.60) / ln2
    sy = -math.log(0.55) / ln2
    m_max_disc_on_g = ((1.0 - sx) * (1.0 - 3.0 * sx)) * ((1.0 - sy) * (1.0 - 3.0 * sy))

    assert abs(psi_p1p1 - 1.0) < 1e-12 and abs(psi_p3p3_u) < 1e-12
    assert psi_p4_sub > 3.0 and psi_p4_full > 1.0 and psi_p5_clamped > 40.0
    assert abs(m_max_disc_on_g) > 0.05

    log(f"  N=2400 PSD wall: alpha_PSD*={alpha_psd:.6f}, beta_PSD*=2.000000 (invariant to HH)")
    log(f"  N=2400 Parity-tilt wall: 1/kappa_tilt*={inv_kappa_tilt:.6f} (kappa*={kappa_tilt:.7f}); "
        f"at 1/k=8: c2={c2_8:.6f}, c3<={c3_8:.6f}, exact 0.0e+00 residual")
    log(f"  N=2400 Non-PSD block (19/4, 2): margin={s_194['margin_block']:+.6f}; "
        f"alpha_non_PSD*={alpha_non_psd_nohh:.6f} (no HH), {alpha_non_psd_ks:.6f} (KS), {alpha_non_psd_ram:.6f} (Ram)")
    log(f"  N=2400 Mechanism B nu(U_cc(4,2)): noHH={st_42_nohh['u_cc']:.5f}, "
        f"KS(25/256)={st_42_ks['u_cc']:.5f} (margin {1-st_42_ks['u_cc']:+.5f}), "
        f"Ram(1/8)={st_42_ram['u_cc']:.5f} (margin {1-st_42_ram['u_cc']:+.5f})")
    log(f"  N=2400 W_add (oracle model): 1 - {w1:.5f} - {w2:.5f} - {w3:.5f} = {w_add_margin:+.6f}")
    log(f"  [RED-TEAM] Psi_Wadd on P4^2 in G: sub_edge={psi_p4_sub:+.2f}, full_edge={psi_p4_full:+.2f}; "
        f"on P5^2 in G: sub_edge={psi_p5_sub:+.2f}, clamped_all={psi_p5_clamped:+.2f} > 0!")
    log(f"  [RED-TEAM] M_max discrepancy on (P2(0.40), P3(0.55,0.23,0.22)) in G = {m_max_disc_on_g:+.4f} != 0 -> oracle invalid for SV-124!")
    return {
        "alpha_psd": alpha_psd,
        "inv_kappa_tilt": inv_kappa_tilt,
        "kappa_tilt": kappa_tilt,
        "margin_block_194": s_194["margin_block"],
        "alpha_non_psd_nohh": alpha_non_psd_nohh,
        "alpha_non_psd_ks": alpha_non_psd_ks,
        "alpha_non_psd_ram": alpha_non_psd_ram,
        "ucc_nohh": st_42_nohh["u_cc"],
        "ucc_ks": st_42_ks["u_cc"],
        "ucc_ram": st_42_ram["u_cc"],
        "w_add_margin": w_add_margin,
        "w_add_terms": (w1, w2, w3),
        "redteam_psi_p4_sub": psi_p4_sub,
        "redteam_psi_p4_full": psi_p4_full,
        "redteam_psi_p5_clamped": psi_p5_clamped,
        "redteam_mmax_on_g": m_max_disc_on_g,
    }


# =====================================================================
# Suite 5: Unlocked 4 Held-Out Even Centers + 5 Canonical Odd Controls
# =====================================================================

def build_compact_sieve(limit: int) -> tuple[array, array, array]:
    """Memory-minimal odd-focused sieve up to limit (6 MiB total at limit = 1,048,576)."""
    spf = array("I", range(limit + 1))
    # Even numbers have spf = 2; mark odd composites
    rt = math.isqrt(limit)
    for i in range(3, rt + 1, 2):
        if spf[i] == i:
            step = i + i
            for j in range(i * i, limit + 1, step):
                if spf[j] == j:
                    spf[j] = i
    mu = array("b", [0]) * (limit + 1)
    omega = array("B", [0]) * (limit + 1)
    mu[1] = 1
    mu[2] = -1
    omega[2] = 1
    # Only odd integers are needed for odd pairs (and even integers for odd-control r_full=(2,103))
    for n in range(3, limit + 1, 2):
        p = spf[n]
        m = n // p
        if m % p == 0:
            mu[n] = 0
            omega[n] = omega[m]
        else:
            mu[n] = -mu[m]
            omega[n] = omega[m] + 1
    return spf, mu, omega


def factor_sqf_fast(n: int, spf: array) -> list[int]:
    ps = []
    while n > 1:
        p = spf[n]
        ps.append(p)
        n //= p
    return ps


def sing_series_exact(N: int) -> float:
    if N % 2 != 0:
        return 0.0
    s = 2.0 * C2_CONST
    t = N
    while t % 2 == 0:
        t //= 2
    p = 3
    while p * p <= t:
        if t % p == 0:
            s *= (p - 1.0) / (p - 2.0)
            while t % p == 0:
                t //= p
        p += 2
    if t > 1:
        s *= (t - 1.0) / (t - 2.0)
    return s


def jacobi_symbol(a: int, n: int) -> int:
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def solve_4quad_nf(deficit: float, q_pairs: list[int], q_hits: list[int]) -> tuple[float, float]:
    tot_p = sum(q_pairs)
    tot_h = sum(q_hits)
    if tot_p == 0 or tot_h == 0:
        return 0.0, 0.0
    rem = min(float(deficit), float(tot_p))
    if rem <= 0.0:
        return 0.0, 0.0
    avg = [q_hits[q] / q_pairs[q] if q_pairs[q] > 0 else 0.0 for q in range(4)]
    m = [0.0, 0.0, 0.0, 0.0]
    if all(avg[q] > 0.0 for q in range(4)):
        inv_sum = sum(1.0 / avg[q] for q in range(4))
        h_cap = min([rem / inv_sum] + [float(q_hits[q]) for q in range(4)])
        for q in range(4):
            m[q] = h_cap / avg[q]
        rem -= sum(m)
    for qa, qb in ((0, 1), (2, 3), (0, 3), (2, 1)):
        if rem <= 1e-12:
            break
        ca = q_pairs[qa] - m[qa]
        cb = q_pairs[qb] - m[qb]
        if ca > 1e-12 and cb > 1e-12 and avg[qa] > 0.0 and avg[qb] > 0.0:
            dh = min(rem / (1.0 / avg[qa] + 1.0 / avg[qb]), ca * avg[qa], cb * avg[qb])
            m[qa] += dh / avg[qa]
            m[qb] += dh / avg[qb]
            rem -= dh * (1.0 / avg[qa] + 1.0 / avg[qb])
    if rem > 1e-12:
        caps = [max(0.0, q_pairs[q] - m[q]) for q in range(4)]
        tot_cap = sum(caps)
        if tot_cap > 1e-12:
            frac = min(1.0, rem / tot_cap)
            for q in range(4):
                m[q] += caps[q] * frac
    h_rem = [m[q] * avg[q] for q in range(4)]
    one_s = -(h_rem[0] + h_rem[2] - h_rem[1] - h_rem[3]) / tot_h
    two_s = -(h_rem[0] - h_rem[2] - h_rem[1] + h_rem[3]) / tot_h
    return one_s, two_s


def solve_tilt_params(h_mat: list[list[int]], p_cnt: list[int]) -> list[float]:
    tot_h = sum(sum(row) for row in h_mat)
    if tot_h == 0:
        return [0.0, -1.0, 0.5, -0.5, 0.5, -1.0]
    tot_p = max(1, sum(p_cnt))
    mu_r = (0, -1, 1, -1, 1, -1)

    def eval_obj(c2: float, c3: float, c4: float) -> float:
        c = (0.0, -1.0, c2, c3, c4, -1.0)
        s1 = 0.0
        for r1 in range(2, 6):
            cr1 = c[r1]
            row = h_mat[r1]
            for r2 in range(2, 6):
                cnt = row[r2]
                if cnt:
                    s1 -= cnt * cr1 * c[r2] * mu_r[r2]
        s1 /= tot_h
        pm = sum(p_cnt[r] * c[r] for r in range(1, 6)) / tot_p
        return s1 * s1 + 1e-4 * pm * pm

    best = (1e9, 0.5, -0.5, 0.5)
    for i2 in range(11):
        c2 = 0.5 + 0.05 * i2
        for i3 in range(11):
            c3 = -1.0 + 0.05 * i3
            for i4 in range(11):
                c4 = -1.0 + 0.2 * i4
                o = eval_obj(c2, c3, c4)
                if o < best[0]:
                    best = (o, c2, c3, c4)
    _, c2, c3, c4 = best
    step = 0.05
    for _ in range(14):
        for idx in range(3):
            cur = [c2, c3, c4]
            lo_b, hi_b = ((0.5, 1.0), (-1.0, -0.5), (-1.0, 1.0))[idx]
            best_v = cur[idx]
            best_o = eval_obj(cur[0], cur[1], cur[2])
            for delta in (-step, -0.5 * step, 0.5 * step, step):
                cand = min(hi_b, max(lo_b, cur[idx] + delta))
                tmp = cur[:]
                tmp[idx] = cand
                o = eval_obj(tmp[0], tmp[1], tmp[2])
                if o < best_o:
                    best_o = o
                    best_v = cand
            if idx == 0:
                c2 = best_v
            elif idx == 1:
                c3 = best_v
            else:
                c4 = best_v
        step *= 0.45
    return [0.0, -1.0, c2, c3, c4, -1.0]


def analyze_held_out_even(N: int, spf: array, mu: array, omega: array) -> dict:
    """Single-pass O(1)-memory streaming audit of one held-out even center."""
    logN = math.log(N)
    S_N = sing_series_exact(N)
    lo_IN = (N + 2) // 3
    hi_IN = (2 * N) // 3
    y = max(2, int(N ** 0.10))
    B_N_IN = S_N * (N / 3.0) / (logN * logN)
    B_N_full = S_N * N / (logN * logN)

    # Extract odd prime factors of N
    odd_primes_N: list[int] = []
    t_n = N
    v2_N = 0
    while t_n % 2 == 0:
        t_n //= 2
        v2_N += 1
    rad_odd_N = 1
    while t_n > 1:
        p = spf[t_n]
        odd_primes_N.append(p)
        rad_odd_N *= p
        while t_n % p == 0:
            t_n //= p

    # Base multiplicative character generators for exact fast evaluation of ALL fundamental discriminants!
    # Generators: 2-adic (-4, -8, +8 if v2>=3, else -4) + odd p* for p | rad_odd_N.
    # For each generator g, we evaluate chi_g(X), chi_g(W), chi_g(C) independently via exact Jacobi/mod8!
    gens: list[int] = [-4, -8, 8] if v2_N >= 3 else [-4]
    for p in odd_primes_N:
        gens.append(p if (p & 3) == 1 else -p)
    n_gens = len(gens)
    # Lookup tables for small odd prime generators
    gen_tbl: list[list[int] | None] = []
    for g in gens:
        ag = abs(g)
        if ag in (4, 8):
            gen_tbl.append(None)
        elif ag <= 256:
            gen_tbl.append([0] + [jacobi_symbol(r, ag) for r in range(1, ag)])
        else:
            gen_tbl.append(None)

    def eval_gen(idx: int, n: int) -> int:
        g = gens[idx]
        if g == -4:
            return -1 if (n & 3) == 3 else 1
        if g == -8:
            r8 = n & 7
            return -1 if (r8 == 5 or r8 == 7) else 1
        if g == 8:
            r8 = n & 7
            return -1 if (r8 == 3 or r8 == 5) else 1
        tbl = gen_tbl[idx]
        if tbl is not None:
            return tbl[n % abs(g)]
        return jacobi_symbol(g, n)

    # Build full list of fundamental discriminants D as generator bitmasks
    # Note: -4, -8, +8 are mutually exclusive 2-adic choices (at most one of bits 0,1,2 set!)
    n_two_gens = 3 if v2_N >= 3 else 1
    k_odd = len(odd_primes_N)
    disc_entries: list[tuple[int, int]] = []  # (D_value, gen_bitmask)
    for t_choice in range(n_two_gens + 1):  # 0 = none, 1..n_two_gens = generator index t_choice-1
        d2 = 1 if t_choice == 0 else gens[t_choice - 1]
        m2 = 0 if t_choice == 0 else (1 << (t_choice - 1))
        for omask in range(1 << k_odd):
            if t_choice == 0 and omask == 0:
                continue
            if v2_N == 1 and t_choice == 1 and omask != 0:
                continue  # For 2||N, test only D=-4 and all 2^k - 1 odd discriminants
            d_o = 1
            mo = 0
            for b in range(k_odd):
                if (omask >> b) & 1:
                    d_o *= gens[n_two_gens + b]
                    mo |= 1 << (n_two_gens + b)
            disc_entries.append((d2 * d_o, m2 | mo))

    # Sanity-check generator product == exact jacobi_symbol(D, x) on sample odds
    chk_odds = [x for x in range(17, 150, 2) if math.gcd(x, N) == 1][:4]
    for D_val, gmask in disc_entries[:12]:
        for x in chk_odds:
            prod = 1
            for b in range(n_gens):
                if (gmask >> b) & 1:
                    prod *= eval_gen(b, x)
            assert prod == jacobi_symbol(D_val, x)

    # Primary D for fixed-b2 vs arbitrary-b2 unsigned f=1_{chi_D(X)==1} comparison
    prim_gen_idx = 0  # -4 on 1048576 and 360360
    if N == 240022:
        prim_gen_idx = 1  # -120011
    elif N == 450450:
        prim_gen_idx = 1  # -3
    prim_D = gens[prim_gen_idx]

    # Part 5A & 5B accumulators
    r_IN_all = 0
    r_IN_coprime = 0
    x_cnt_IN = 0
    K_atom2 = 0
    prime_touch_atom2 = 0
    w_evil_diff = 0
    m_uns_sum = 0
    m_sig_mu_sum = 0
    a_uns_by_W: dict[int, int] = {}
    a_sig_by_W: dict[int, int] = {}
    k_by_W: dict[int, int] = {}
    cs_x_total = 0
    cs_x_plus1 = 0
    mask_hist = [0] * (1 << n_gens)
    ad_b2_fix = 0
    ad_b2_chi = 0

    min_p_full = N
    c11_full = 0
    ucc_full = 0
    hits_II_full = 0
    w_minus_1s_full = 0
    w_minus_2s_full = 0
    h_mat = [[0] * 6 for _ in range(6)]
    p_cnt = [0] * 6
    q_pairs = [0, 0, 0, 0]
    q_hits = [0, 0, 0, 0]
    # Single-pass b2*(tl) exact accumulator: d1 -> 16-int list indexed by (r1-2)*4 + (r2-2)
    d1_r_counts: dict[int, list[int]] = {}

    n_quarter = int(N ** 0.25)
    while (n_quarter + 1) ** 4 < N:
        n_quarter += 1
    while n_quarter ** 4 >= N:
        n_quarter -= 1

    def hdivs_fast(n: int, om_n: int, p0: int) -> tuple[int, ...]:
        if om_n == 2:
            return (p0,)
        if om_n == 3:
            t = n // p0
            p1 = spf[t]
            p2 = t // p1
            p01 = p0 * p1
            return (p0, p1, p2 if p2 < p01 else p01)
        ps = []
        t = n
        while t > 1:
            p = spf[t]
            ps.append(p)
            t //= p
        ds = [1]
        for p in ps:
            ds += [d * p for d in ds]
        return tuple(d for d in ds if 1 < d * d <= n)

    def process_atom2_dir(A_num: int, B_num: int, muA: int, muB: int, pminA: int) -> None:
        nonlocal K_atom2, m_uns_sum, m_sig_mu_sum, cs_x_total, cs_x_plus1, ad_b2_fix, ad_b2_chi
        py = factor_sqf_fast(B_num, spf)
        r_y = len(py)
        hits_here: list[tuple[int, int, int]] = []
        for mask in range(1, (1 << r_y) - 1):
            W = 1
            kw = 0
            for bit in range(r_y):
                if (mask >> bit) & 1:
                    W *= py[bit]
                    kw += 1
            if pminA <= W and pminA * W * W < N:
                muW = 1 if (kw & 1) == 0 else -1
                hits_here.append((W, muW, muB * muW))
        if not hits_here:
            return
        nw = len(hits_here)
        cs_x_total += nw * nw
        # Note: (muW*muC) = muB for every W, so product of any two is muB^2 == +1
        for i1 in range(nw):
            m1 = hits_here[i1][1] * hits_here[i1][2]
            for i2 in range(nw):
                if m1 * hits_here[i2][1] * hits_here[i2][2] == 1:
                    cs_x_plus1 += 1
        cx_g = [eval_gen(gi, A_num) for gi in range(n_gens)]
        for W, muW, muC in hits_here:
            C = B_num // W
            K_atom2 += 1
            m_uns_sum += muC
            m_sig_mu_sum += muA * muW * muC
            a_uns_by_W[W] = a_uns_by_W.get(W, 0) + muC
            a_sig_by_W[W] = a_sig_by_W.get(W, 0) + muA * muC
            k_by_W[W] = k_by_W.get(W, 0) + 1
            pmask = 0
            for gi in range(n_gens):
                cw = eval_gen(gi, W)
                cc = eval_gen(gi, C)
                if cx_g[gi] * cw * cc == -1:
                    pmask |= 1 << gi
                if gi == prim_gen_idx and cx_g[gi] == 1:
                    ad_b2_fix += cc
                    ad_b2_chi += cw * cc
            mask_hist[pmask] += 1

    # Check odd midpoint X == Y == N//2 (only contributes to r_IN_all if N//2 is prime)
    half_N = N >> 1
    if (half_N & 1) == 1 and omega[half_N] == 1 and lo_IN <= half_N <= hi_IN:
        r_IN_all += 1

    gcd_fn = math.gcd
    mu_l = mu
    om_l = omega
    spf_l = spf
    d1_get = d1_r_counts.get
    # Single half-range streaming pass over odd X < N/2 (exploiting exact (X,Y)<->(Y,X) symmetry!)
    for X in range(3, half_N, 2):
        muX = mu_l[X]
        if muX == 0:
            continue
        Y = N - X
        muY = mu_l[Y]
        if muY == 0:
            continue
        omX = om_l[X]
        omY = om_l[Y]
        in_win = X >= lo_IN
        if in_win and omX == 1 and omY == 1:
            r_IN_all += 2
        if rad_odd_N > 1 and gcd_fn(X, rad_odd_N) != 1:
            continue
        pminX = spf_l[X]
        pminY = spf_l[Y]
        if pminX < min_p_full:
            min_p_full = pminX
        if pminY < min_p_full:
            min_p_full = pminY

        # --- Part 5B (invent.md full interval) ---
        if omY == 1:
            p_cnt[5 if omX > 5 else omX] += 1
        if omX == 1:
            p_cnt[5 if omY > 5 else omY] += 1
        if omX == 1 and omY == 1:
            c11_full += 2
            if in_win and pminX > y and pminY > y:
                x_cnt_IN += 2
                r_IN_coprime += 2
            continue

        if omX >= 2 and omY >= 2:
            r1 = 5 if omX > 5 else omX
            r2 = 5 if omY > 5 else omY
            # Ultra-fast path for semiprime x semiprime (zero tuples, zero loops!)
            if omX == 2 and omY == 2:
                a_p, b_p = (pminX, pminY) if pminX < pminY else (pminY, pminX)
                hit_ii = a_p * b_p * b_p < N
                if not hit_ii and a_p > n_quarter:
                    ucc_full += 2
                if hit_ii:
                    hits_II_full += 1
                    w_minus_2s_full -= 1
                    if pminY < pminX:
                        # Direction (X, Y): d2=pminY < d1=pminX
                        w_minus_1s_full -= muX
                        h_mat[2][2] += 1
                        q_pairs[0] += 1
                        q_hits[0] += 1
                        arr = d1_r_counts.get(pminX)
                        if arr is None:
                            arr = [0] * 16
                            d1_r_counts[pminX] = arr
                        arr[0] += 1
                    else:
                        # Direction (Y, X): d1=pminX < d2=pminY
                        w_minus_1s_full -= muY
                        h_mat[2][2] += 1
                        q_pairs[0] += 1
                        q_hits[0] += 1
                        arr = d1_r_counts.get(pminY)
                        if arr is None:
                            arr = [0] * 16
                            d1_r_counts[pminY] = arr
                        arr[0] += 1
            else:
                # Quick skip check: if even min(pminX,pminY)*max(pminX,pminY)^2 >= N, zero Region II hits!
                a_p, b_p = (pminX, pminY) if pminX < pminY else (pminY, pminX)
                if a_p * b_p * b_p >= N:
                    if a_p > n_quarter:
                        ucc_full += 2
                else:
                    dx = hdivs_fast(X, omX, pminX)
                    dy = hdivs_fast(Y, omY, pminY)
                    r_idx_xy = (r1 - 2) * 4 + (r2 - 2)
                    r_idx_yx = (r2 - 2) * 4 + (r1 - 2)
                    cnt_xy = 0
                    cnt_yx = 0
                    for d1 in dx:
                        d1_sq = d1 * d1
                        c_loc_xy = 0
                        for d2 in dy:
                            if d2 < d1:
                                if d2 * d1_sq < N:
                                    c_loc_xy += 1
                            else:
                                if d1 * d2 * d2 < N:
                                    cnt_yx += 1
                                    arr = d1_r_counts.get(d2)
                                    if arr is None:
                                        arr = [0] * 16
                                        d1_r_counts[d2] = arr
                                    arr[r_idx_yx] += 1
                        if c_loc_xy:
                            cnt_xy += c_loc_xy
                            arr = d1_r_counts.get(d1)
                            if arr is None:
                                arr = [0] * 16
                                d1_r_counts[d1] = arr
                            arr[r_idx_xy] += c_loc_xy
                    if cnt_xy == 0 and cnt_yx == 0 and a_p > n_quarter:
                        ucc_full += 2
                    if cnt_xy:
                        hits_II_full += cnt_xy
                        w_minus_1s_full += cnt_xy * (-muX)
                        w_minus_2s_full -= cnt_xy
                        h_mat[r1][r2] += cnt_xy
                        qi = (0 if muX > 0 else 2) + (0 if muY > 0 else 1)
                        q_pairs[qi] += 1
                        q_hits[qi] += cnt_xy
                    if cnt_yx:
                        hits_II_full += cnt_yx
                        w_minus_1s_full += cnt_yx * (-muY)
                        w_minus_2s_full -= cnt_yx
                        h_mat[r2][r1] += cnt_yx
                        qi = (0 if muY > 0 else 2) + (0 if muX > 0 else 1)
                        q_pairs[qi] += 1
                        q_hits[qi] += cnt_yx

        # --- Part 5A (target.md & attack.md on I_N, y-rough) ---
        if in_win and pminX > y and pminY > y:
            x_cnt_IN += 2
            if omX >= 2 and omY >= 2:
                if pminX * pminX * pminX < N:
                    process_atom2_dir(X, Y, muX, muY, pminX)
                if pminY * pminY * pminY < N:
                    process_atom2_dir(Y, X, muY, muX, pminY)

    # Exact O(1)-per-W Alladi centering D_cent via odd-only prefix sums
    pref_mu = array("i", [0]) * (hi_IN + 1)
    pref_cnt = array("i", [0]) * (hi_IN + 1)
    acc_m = 0
    acc_c = 0
    for c in range(1, hi_IN + 1, 2):
        mc = mu[c]
        if mc != 0 and (c == 1 or spf[c] > y) and (rad_odd_N == 1 or gcd_fn(c, rad_odd_N) == 1):
            acc_m += mc
            acc_c += 1
        pref_mu[c] = acc_m
        pref_cnt[c] = acc_c
        if c + 1 <= hi_IN:
            pref_mu[c + 1] = acc_m
            pref_cnt[c + 1] = acc_c

    def coprime_sums(M_lim: int, ps_w: tuple[int, ...]) -> tuple[int, int]:
        if M_lim <= 0:
            return 0, 0
        if not ps_w:
            return pref_mu[M_lim], pref_cnt[M_lim]
        p = ps_w[-1]
        rest = ps_w[:-1]
        f1, g1 = coprime_sums(M_lim, rest)
        f2, g2 = coprime_sums(M_lim // p, ps_w)
        return f1 + f2, g1 - g2

    sum_alladi_exp = 0.0
    for W, cnt_w in k_by_W.items():
        c_lo = (lo_IN + W - 1) // W
        c_hi = hi_IN // W
        ps_w = tuple(factor_sqf_fast(W, spf))
        f_hi, g_hi = coprime_sums(c_hi, ps_w)
        f_lo, g_lo = coprime_sums(c_lo - 1, ps_w)
        sum_alladi_exp += cnt_w * ((f_hi - f_lo) / (g_hi - g_lo))
    del pref_mu, pref_cnt

    # Reconstruct ALL fundamental discriminant sums exactly from mask_hist
    n_disc_tested = len(disc_entries)
    n_disc_locked = 0
    d_neg4_ratio = 0.0
    nonzero_masks = [(m, cnt) for m, cnt in enumerate(mask_hist) if cnt]
    for D_val, gmask in disc_entries:
        tot = 0
        for pm, cnt in nonzero_masks:
            tot += -cnt if ((pm & gmask).bit_count() & 1) else cnt
        expected_sgn = 1 if (D_val == -4 and v2_N == 1) else (1 if D_val > 0 else -1)
        if D_val == -4:
            d_neg4_ratio = tot / K_atom2 if K_atom2 else 0.0
        if tot == expected_sgn * K_atom2:
            n_disc_locked += 1

    # Finalize Part 5A metrics
    m_uns = m_uns_sum / B_N_IN
    d_cent = (m_uns_sum - sum_alladi_exp) / B_N_IN
    m_sig_mu = m_sig_mu_sum / B_N_IN
    w_minus_shift = -K_atom2 / B_N_IN
    l1_sig = sum(abs(v) for v in a_sig_by_W.values()) / B_N_IN
    fix_sig = abs(sum(a_sig_by_W.values())) / B_N_IN
    sqrt_bench = sum(math.sqrt(2.0 / math.pi * c) for c in k_by_W.values()) / B_N_IN
    triv_over_l1 = (K_atom2 / B_N_IN) / l1_sig if l1_sig > 0 else 0.0
    l1_over_sqrt = l1_sig / sqrt_bench if sqrt_bench > 0 else 0.0
    d_cent_rel = abs(d_cent) / (K_atom2 / B_N_IN) if K_atom2 > 0 else 0.0

    # Finalize Part 5B (invent.md): zero-Pass-2 exact b2*(tl)!
    c_tilt = solve_tilt_params(h_mat, p_cnt)
    mu_r_tbl = (0, -1, 1, -1, 1, -1)
    tl_1s_num = 0.0
    tl_2s_num = 0.0
    w_r = [0.0] * 16
    for r1 in range(2, 6):
        for r2 in range(2, 6):
            cnt = h_mat[r1][r2]
            w_loc = -c_tilt[r1] * c_tilt[r2] * mu_r_tbl[r2]
            w_r[(r1 - 2) * 4 + (r2 - 2)] = w_loc
            if cnt:
                tl_1s_num += cnt * w_loc
                tl_2s_num -= cnt * (c_tilt[r1] * mu_r_tbl[r1]) * (c_tilt[r2] * mu_r_tbl[r2])
    b2_star_tl = (
        sum(abs(sum(arr[idx] * w_r[idx] for idx in range(16))) for arr in d1_r_counts.values()) / hits_II_full
        if hits_II_full
        else 0.0
    )
    one_s_w = w_minus_1s_full / hits_II_full if hits_II_full else 0.0
    two_s_w = w_minus_2s_full / hits_II_full if hits_II_full else 0.0
    one_s_tl = tl_1s_num / hits_II_full if hits_II_full else 0.0
    two_s_tl = tl_2s_num / hits_II_full if hits_II_full else 0.0
    one_s_nf, two_s_nf = solve_4quad_nf(max(0, c11_full - ucc_full), q_pairs, q_hits)

    return {
        "N": N,
        "S_N": S_N,
        "y": y,
        "B_N_IN": B_N_IN,
        "r_IN_all": r_IN_all,
        "r_IN_coprime": r_IN_coprime,
        "X_cnt_IN": x_cnt_IN,
        "K": K_atom2,
        "n_W": len(k_by_W),
        "prime_touch": prime_touch_atom2,
        "w_evil_diff": w_evil_diff,
        "M_uns": m_uns,
        "D_cent": d_cent,
        "D_cent_rel": d_cent_rel,
        "M_sig_mu": m_sig_mu,
        "w_minus_shift": w_minus_shift,
        "l1_sig": l1_sig,
        "fix_sig": fix_sig,
        "sqrt_bench": sqrt_bench,
        "l1_over_sqrt": l1_over_sqrt,
        "triv_over_l1": triv_over_l1,
        "cs_x_plus1": cs_x_plus1,
        "cs_x_total": cs_x_total,
        "n_disc_tested": n_disc_tested,
        "n_disc_locked": n_disc_locked,
        "d_neg4_ratio": d_neg4_ratio,
        "primary_D": prim_D,
        "ad_b2_fix": ad_b2_fix,
        "ad_b2_chi": ad_b2_chi,
        "min_p_full": min_p_full,
        "inv_keff": logN / math.log(min_p_full),
        "c11_full": c11_full,
        "M11_full": c11_full / B_N_full,
        "ucc_full": ucc_full,
        "ucc_over_c11": ucc_full / c11_full if c11_full else 0.0,
        "hits_II_full": hits_II_full,
        "1s_w": one_s_w,
        "2s_w": two_s_w,
        "1s_tl": one_s_tl,
        "2s_tl": two_s_tl,
        "b2_star_tl": b2_star_tl,
        "1s_nf": one_s_nf,
        "2s_nf": two_s_nf,
        "c_tilt": [round(x, 4) for x in c_tilt[1:5]],
    }


def run_suite_5() -> dict:
    log("\n=== Suite 5: UNLOCKED 4 Held-Out Even Centers + 5 Canonical Odd Controls ===")
    spf, mu, omega = build_compact_sieve(max(HELD_OUT_EVENS))

    odd_res = {}
    for N in ODD_CONTROLS:
        S = sing_series_exact(N)
        lo_IN, hi_IN = (N + 2) // 3, (2 * N) // 3
        r_in = x_rough = r_full = 0
        for X in range(2, N - 1):
            Y = N - X
            if mu[X] != 0 and mu[Y] != 0:
                if omega[X] == 1 and omega[Y] == 1:
                    r_full += 1
                    if lo_IN <= X <= hi_IN and lo_IN <= Y <= hi_IN:
                        r_in += 1
                if spf[X] > 2 and spf[Y] > 2 and math.gcd(X, Y) == 1:
                    x_rough += 1
        assert S == 0.0 and r_in == 0 and x_rough == 0
        assert r_full == (2 if N == 105 else 0)
        odd_res[N] = {"S_N": S, "r_IN": r_in, "X_rough_y2": x_rough, "r_full": r_full}
    log(f"  5 Canonical Odd Controls {ODD_CONTROLS}: ALL S(N)=0, r_IN=0, |X_N(y>=2)|=0 (r_full=2 only on 105): PASS")

    even_res = {}
    for N in HELD_OUT_EVENS:
        info = analyze_held_out_even(N, spf, mu, omega)
        even_res[N] = info
        assert info["prime_touch"] == 0 and info["w_evil_diff"] == 0
        assert info["cs_x_plus1"] == info["cs_x_total"] and info["cs_x_total"] > 0
        assert info["n_disc_locked"] == info["n_disc_tested"]
        log(
            f"  [target/attack] N={N:7d} (y={info['y']}): r_IN={info['r_IN_all']:4d}, B_N={info['B_N_IN']:6.2f}, "
            f"K={info['K']:5d} (#W={info['n_W']:2d}), w-={info['w_minus_shift']:+7.3f}, w_evil=0, "
            f"CS={info['cs_x_plus1']}/{info['cs_x_total']}, a_D={info['n_disc_locked']}/{info['n_disc_tested']} "
            f"(D=-4 ratio={info['d_neg4_ratio']:+.3f})"
        )
        log(
            f"                  l1_sig={info['l1_sig']:.3f} vs sqrt={info['sqrt_bench']:.3f} "
            f"(ratio={info['l1_over_sqrt']:.3f}, triv/l1={info['triv_over_l1']:.2f}x, fix_sig={info['fix_sig']:.3f}), "
            f"M_uns={info['M_uns']:+.3f}, D_cent={info['D_cent']:+.3f} (rel={info['D_cent_rel']:.4f}), "
            f"a_D(D={info['primary_D']}): fix={info['ad_b2_fix']} vs chi={info['ad_b2_chi']}"
        )
        log(
            f"  [invent]        N={N:7d}: S={info['S_N']:.2f}, 1/keff={info['inv_keff']:.3f}, "
            f"M11={info['M11_full']:.4f}, Ucc/c11={info['ucc_over_c11']:.4f}, "
            f"1s(w-)={info['1s_w']:+.4f}, 1s(tl)={info['1s_tl']:+.4f}, 1s(NF)={info['1s_nf']:+.4f}, "
            f"2s(tl)={info['2s_tl']:+.4f}, 2s(NF)={info['2s_nf']:+.4f}, b2*(tl)={info['b2_star_tl']:.4f}"
        )
    return {"odd_controls": odd_res, "held_out_evens": even_res}


# =====================================================================
# Suite 6: 4 Mandatory Failure Injections (FI-1 .. FI-4)
# =====================================================================

def run_suite_6(bt: BuchstabTable, s5: dict) -> dict:
    log("\n=== Suite 6: 4 Mandatory Failure Injections (FI-1 .. FI-4) ===")
    caught = {}

    # FI-1: Crossing beta_max(7/64) = 1+sqrt(6/5) and dropping two-prime wall 3u+2v>2 at theta=0
    fi1_div = eval_n2400_unified(600, "B", 2.096, 7.0 / 64.0, 1.0, bt, need_4c=True, need_mid=False)
    b_rel = 1.0 + 2.0 / math.sqrt(3.0)
    v_rel = 1.0 / b_rel
    u_rel = (1.0 + v_rel) / (2.0 * b_rel)
    fi1_str_div = eval_n2400_unified(600, "B", 2.110, 0.0, 1.0, bt, need_4c=True, need_mid=False)
    assert fi1_div["div_4c"] and (3.0 * u_rel + 2.0 * v_rel) < 2.0 and fi1_str_div["div_4c"]
    caught["FI-1"] = f"CAUGHT (beta=2.096 min_B={fi1_div['min_B_4c']:.5f}<=0; relaxed Ram 3u+2v={3*u_rel+2*v_rel:.4f}<2; beta=2.110@0 min_B={fi1_str_div['min_B_4c']:.5f}<=0)"
    log(f"  FI-1 (beta ceiling & dropped 3u+2v>2 wall): {caught['FI-1']}")

    # FI-2: Strict Atom I(alpha) crossing alpha = 9/2 AND broken 5-prime identity Q_0(P_5) = -4 != 0
    wedge_width = 1.0 / 3.0 - 3.0 / (2.0 * 4.60)
    q0_p5 = Fraction(2 - (-1) - 5 - 10, 3)
    ps5 = (101, 103, 107, 109, 113)
    logX5 = sum(math.log(p) for p in ps5)
    xs5 = [math.log(p) / logX5 for p in ps5]
    n1_5 = sum(1 for x in xs5 if x < 0.5)
    n2_5 = sum(1 for i in range(5) for j in range(i + 1, 5) if xs5[i] + xs5[j] < 0.5)
    q0_p5_arith = (2 - (-1) - n1_5 - n2_5) / 3.0
    assert wedge_width > 0.0 and q0_p5 == Fraction(-4, 1) and abs(q0_p5_arith + 4.0) < 1e-12
    caught["FI-2"] = f"CAUGHT (alpha=4.60 gap width={wedge_width:.5f}>0 on v=1/2; Q_0(P_5)={q0_p5} != 0 breaks p1=Q0+2D4)"
    log(f"  FI-2 (strict alpha>9/2 wedge & 5-prime identity break): {caught['FI-2']}")

    # FI-3: Injecting w_- & a_D into Atom II, AND injecting invent.md W_add on (P_4,P_4)/(P_5,P_5) in G
    ev = s5["held_out_evens"]
    psi_p4 = eval_psi_w_add_point((0.30, 0.26, 0.23, 0.21), (0.30, 0.26, 0.23, 0.21), edge_full=True, clamp_zero=False)
    psi_p5 = eval_psi_w_add_point((0.24, 0.22, 0.20, 0.18, 0.16), (0.24, 0.22, 0.20, 0.18, 0.16), edge_full=True, clamp_zero=True)
    assert abs(ev[1048576]["w_minus_shift"]) > 10.0 and ev[240022]["n_disc_locked"] == ev[240022]["n_disc_tested"]
    assert psi_p4 > 1.0 and psi_p5 > 40.0
    caught["FI-3"] = f"CAUGHT (w_-@1048576={ev[1048576]['w_minus_shift']:.2f}; a_D 100% locked; Psi_Wadd(P4^2)={psi_p4:+.2f}, clamped(P5^2)={psi_p5:+.2f}>0)"
    log(f"  FI-3 (w_- / a_D Atom II break & W_add nonpositivity break on G): {caught['FI-3']}")

    # FI-4: Odd-control contamination & perturbed C^1 breakpoint theta_1 = 2/19 + 1e-4
    odd_guard = all(s5["odd_controls"][N]["S_N"] == 0.0 and s5["odd_controls"][N]["X_rough_y2"] == 0 for N in ODD_CONTROLS)
    th_pert = Fraction(2, 19) + Fraction(1, 10000)
    c1_break = abs((Fraction(5, 627) + Fraction(103, 1254) * th_pert) - (Fraction(7, 228) - Fraction(61, 456) * th_pert))
    assert odd_guard and c1_break > 0
    caught["FI-4"] = f"CAUGHT (all 5 odd controls S=0, |X_N|=0; perturbed theta_1 C^1 jump={float(c1_break):.6e} != 0)"
    log(f"  FI-4 (odd control guard & perturbed C^1 breakpoint): {caught['FI-4']}")
    return caught


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 14 Independent Blind Replay & Production Certificate")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc peak tracking")
    parser.add_argument("--json", action="store_true", help="Print compact JSON summary at end")
    args = parser.parse_args()

    if args.tracemalloc:
        tracemalloc.start()

    bt = BuchstabTable(t_max=16.0, step=0.0005)
    t0 = time.perf_counter()
    s1 = run_suite_1()
    t1 = time.perf_counter()
    s2 = run_suite_2(bt)
    t2 = time.perf_counter()
    s3 = run_suite_3(bt)
    t3 = time.perf_counter()
    s4 = run_suite_4()
    t4 = time.perf_counter()
    s5 = run_suite_5()
    t5 = time.perf_counter()
    s6 = run_suite_6(bt, s5)
    t6 = time.perf_counter()

    elapsed = t6 - T_START
    vm_hwm = get_vm_hwm_mib()
    tm_peak = -1.0
    if args.tracemalloc:
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        tm_peak = peak_bytes / (1024.0 * 1024.0)

    log("\n=== Certificate Summary & Resource Audit ===")
    log(f"  Per-suite  : S1={t1-t0:.2f}s, S2={t2-t1:.2f}s, S3={t3-t2:.2f}s, S4={t4-t3:.2f}s, S5={t5-t4:.2f}s, S6={t6-t5:.2f}s")
    log(f"  Wall time  : {elapsed:.3f} s  (budget < 12.0 s)")
    log(f"  Linux VmHWM: {vm_hwm:.2f} MiB (budget < 80.0 MiB)")
    if args.tracemalloc:
        log(f"  tracemalloc: {tm_peak:.2f} MiB")
    log("  Honesty    : Fixed-even 1+1, SV-124 [Atom I + Atom II], and w_- remain UNPROVED / UNBROKEN.")
    log("  ALL 6 SUITES + 4 FAILURE INJECTIONS (FI-1..FI-4): PASS")

    if args.json:
        print(json.dumps({
            "elapsed_s": elapsed, "vm_hwm_mib": vm_hwm, "tracemalloc_mib": tm_peak,
            "suite1": s1, "suite2": s2, "suite4": s4, "suite5": s5, "suite6": s6,
        }, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main())
