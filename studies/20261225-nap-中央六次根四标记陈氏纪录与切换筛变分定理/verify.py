#!/usr/bin/env python3
"""SV-81. Original author: nap. Standard-library finite checks.

Four-mark Chen costs are conditional on the cited preprints and the
fixed half-length central window. The signed-weight comparisons and
the finite Maynard-Tao calculations do not bound all continuous weights.
"""
from pathlib import Path
import runpy
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
import itertools
import math
import os
import random
import time


GEOMETRY = Path(__file__).resolve().parents[2] / 'certificates' / 'finite' / 'geometry'
TABLE = runpy.run_path(str(GEOMETRY / 'sieve.py'))
CHECKS = runpy.run_path(str(GEOMETRY / 'limits.py'))
A6 = TABLE['A6']
BETA_CHEN = TABLE['BETA_CHEN']
DEN = TABLE['DEN']
H_WZS = TABLE['H_WZS']
L = TABLE['L']
LICHTMAN_K = TABLE['LICHTMAN_K']
MAX_S = TABLE['MAX_S']
MU_LO = TABLE['MU_LO']
PEAK_HI = TABLE['PEAK_HI']
PEAK_LO = TABLE['PEAK_LO']
SCALE = TABLE['SCALE']
SLACK_L = TABLE['SLACK_L']
SV70_K_CERT = TABLE['SV70_K_CERT']
T0_WZS = TABLE['T0_WZS']
VSC = TABLE['VSC']
V_CONST_L = TABLE['V_CONST_L']
build_sieve_grids = TABLE['build_sieve_grids']
ceil_L = TABLE['ceil_L']
ceil_div = TABLE['ceil_div']
floor_L = TABLE['floor_L']
log_bounds_int_V = TABLE['log_bounds_int_V']
log_bounds_q = TABLE['log_bounds_q']
log_hi_V = TABLE['log_hi_V']
log_lo_V = TABLE['log_lo_V']
make_sieve_ops = TABLE['make_sieve_ops']


def build_buchstab_tables(step=1000, u_max=14):
    ng = u_max * step
    h = 1.0 / step
    B_arr = [0.0] * (ng + 1)
    Bs_arr = [0.0] * (ng + 1)
    for k in range(step, 2 * step + 1):
        B_arr[k] = 1.0
        Bs_arr[k] = -1.0
    for k in range(2 * step + 1, ng + 1):
        u0, u1 = (k - 1) / step, k / step
        B_arr[k] = B_arr[k - 1] + 0.5 * h * (B_arr[k - 1 - step] / (u0 - 1.0) + B_arr[k - step] / (u1 - 1.0))
        Bs_arr[k] = Bs_arr[k - 1] - 0.5 * h * (Bs_arr[k - 1 - step] / (u0 - 1.0) + Bs_arr[k - step] / (u1 - 1.0))

    def B_val(u):
        if u <= 1.0:
            return 0.0
        if u <= 2.0:
            return 1.0
        x = u * step
        i = int(x)
        if i >= ng:
            return B_arr[ng]
        r = x - i
        return B_arr[i] * (1.0 - r) + B_arr[i + 1] * r

    def Bs_val(u):
        if u <= 1.0:
            return 0.0
        if u <= 2.0:
            return -1.0
        x = u * step
        i = int(x)
        if i >= ng:
            return Bs_arr[ng]
        r = x - i
        return Bs_arr[i] * (1.0 - r) + Bs_arr[i + 1] * r

    return B_val, Bs_val


def run_suite1(grids, ops, B_val, Bs_val):
    print("=== SUITE 1: O(h^2) Directed-Integer Sieve, Buchstab & Exact Integer Log Bounds ===")
    _, _, _, _, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, _, _, DH = grids
    f_lo_r = ops[2]
    assert grids[3][4*DH+1] == TABLE['check_seed'](DH)
    assert ops[7](2*L, L, 2*L) == 0 < ops[7](3*L, L, 2*L)
    assert ops[7](4*L, L, 2*L) > 0
    d10 = (F_hi[10 * DH] - f_lo[10 * DH]) / SCALE
    if3_lo, if3_hi = IF_lo[3 * DH] / SCALE, IF_hi[3 * DH] / SCALE
    assert if3_lo <= math.log(3.0) <= if3_hi and d10 < 1e-7
    assert abs(B_val(5.0) - 2.807272) < 2e-6 and abs(B_val(6.0) - 3.368758) < 2e-6
    assert abs(Bs_val(6.0) - (-0.000355)) < 2e-6 and abs(f_lo_r(3, 1) / SCALE - math.log(2.0) / 3.0) < 1e-12
    # Cross-check directed-integer log_bounds_int_V against exact rational log_bounds_q
    for a, b in [(10**8, 10**8 + 123456), (10**8, 2 * 10**8), (166666666, 666666667), (1, 5)]:
        il, ih = log_bounds_int_V(a, b)
        ql, qh = log_bounds_q(Q(b, a))
        assert Q(il, VSC) <= ql and qh <= Q(ih, VSC) and ih - il <= 2
    l53_lo, l53_hi = log_bounds_q(Q(53, 47))
    k1_lo = Q(697, 1000) / (2 * l53_hi)
    assert abs(float(k1_lo) - 2.90067831) < 1e-7
    print(f"  [PASS] D(10) < 1e-7 (observed gap ≈ {d10:.2e}), IF(3) encloses log 3, "
          f"K_1 ≈ {float(k1_lo):.8f}, directed-integer log cross-check OK")


# ---------------------------------------------------------------------------
# Suite 2: 3-Way Harman, w_+/w_evil kills, finite-level A_kill, SV-55
# ---------------------------------------------------------------------------
def run_suite2(ops):
    print("=== SUITE 2: 3-Way Harman Audit, Finite-Level A_kill & SV-55 Role Reversal ===")
    f_mid = ops[10]
    v47 = 2.0 * math.log(53.0 / 47.0)
    k1_target = 0.697 / v47

    def dT3(t):
        return math.log((1.0 - 2.0 * t) / t) / (t * (1.0 - t)) if 0.0 < t < 1.0 / 3.0 else 0.0

    def h_lin(t, theta):
        return 2.0 * f_mid((theta - t) / t) / (t * t)

    def j_L(t):
        return min(0.5 * (1.0 + t), (32.0 - 34.0 * t) / 39.0, 57.0 / 64.0 - 1.5 * t)

    def K_with_R2(theta, c_r2=1.0, nsteps=4000):
        a, b = 0.08, 1.0 / 3.0
        dx = (b - a) / nsteps
        g = sum(max(0.0, c_r2 * dT3(a + (i + 0.5) * dx) - h_lin(a + (i + 0.5) * dx, theta)) * dx for i in range(nsteps))
        return 2.0 / theta - g

    assert abs(K_with_R2(0.583231, 1.0) - k1_target) < 5e-4
    assert abs(K_with_R2(0.60, 1.0) * v47 - 0.68414) < 5e-4
    assert abs(K_with_R2(0.62, 0.8) * v47 - 0.69441) < 5e-4

    a, b, nsteps = 25.0 / 224.0, 1.0 / 3.0, 4000
    dx = (b - a) / nsteps
    t_cross = None
    gain_L = gain_wm = 0.0
    for i in range(nsteps):
        t = a + (i + 0.5) * dx
        hl, dt3 = h_lin(t, j_L(t)), dT3(t)
        if dt3 > hl:
            if t_cross is None:
                t_cross = t
            gain_L += (dt3 - hl) * dx
        if 2.0 * dt3 > hl:
            gain_wm += (2.0 * dt3 - hl) * dx
    p_L_r2 = (float(LICHTMAN_K) - gain_L) * v47
    p_L_wm = (float(LICHTMAN_K) - gain_wm) * v47
    assert abs(t_cross - 0.1727) < 5e-4 and abs(p_L_r2 - 0.70530) < 5e-4 and abs(p_L_wm - 0.50079) < 5e-4
    assert p_L_r2 > 0.697  # w_evil keeps P2xP3 at 1x -> 0.70530 > 0.697!

    th_55 = 0.845
    K_sw_55 = (2.0 / th_55) * (1.0 + (1.0 - th_55) * math.log((th_55 - 0.25) / (th_55 - 0.5)) / math.log(2.0))
    K_rev_pf = 2.0 / th_55
    K_rev_r2 = K_with_R2(th_55, 1.0)
    K_star_55 = (2.0 / math.log(2.0)) * (math.log(4 * th_55 - 2) + ((1 - th_55) / th_55) * math.log(4 * th_55 - 1))
    red_pf = (K_sw_55 - K_rev_pf) / (K_sw_55 - 2.0)
    assert abs(K_sw_55 - 2.6553265) < 1e-6 and abs(K_rev_pf - 2.3668639) < 1e-6
    assert abs(K_rev_r2 - 2.28532) < 2e-4 and K_star_55 < 2.0 < K_rev_pf

    # Exact products at N=2^20, failure of exact density and an escaped
    # survivor when t is too small. Also check short-window normalization.
    CHECKS['counter81']()
    for th in (0.5, 0.59765625, 0.625, 0.845, 0.99):
        for u in (0.25, 0.33, 0.47, 0.50):
            s_rev = (th - u) / (0.5 * (1.0 - u))
            assert abs(s_rev - (2.0 - 2.0 * (1.0 - th) / (1.0 - u))) < 1e-12 and s_rev < 2.0

    print(f"  [PASS] w_evil price={p_L_r2:.5f} (>0.697!), conditional SV-55: {K_sw_55:.5f} -> {K_rev_pf:.5f} (-{100*red_pf:.1f}%)")


# ---------------------------------------------------------------------------
# Suite 3: Dual-Cutoff Reduction, preprint-based switch cost and 12/5 comparison
# ---------------------------------------------------------------------------
def solve_2d_selberg_upper(U_val, M_steps=1600):
    u = 1.0 / U_val
    dt = 0.5 / M_steps
    p2 = [0.0] * (M_steps + 1)
    for n in range(1, M_steps + 1):
        t = n * dt
        if t <= u:
            p2[n] = t
        else:
            x_lo = (t - u) / dt
            i_lo = int(x_lo)
            r_lo = x_lo - i_lo
            val_lo = p2[i_lo] * (1.0 - r_lo) + p2[i_lo + 1] * r_lo
            integ = 0.5 * (1.0 - r_lo) * (val_lo + p2[i_lo + 1]) + sum(p2[i_lo + 1:n]) - 0.5 * p2[i_lo + 1]
            p2[n] = (2.0 * dt * integ) / (t - dt)
    return 1.0 / (dt * (0.5 * p2[0] + sum(p2[1:M_steps]) + 0.5 * p2[M_steps]))


def run_suite3(ops, B_val, Bs_val):
    print("=== SUITE 3: Dual-Cutoff Reduction, preprint-based switch cost and 12/5 comparison ===")
    F_mid, f_mid = ops[9], ops[10]

    U1, W1 = 7.5, 9.0
    fU1, FW1 = 2.0 * U1 * f_mid(U1 / 2.0), 2.0 * W1 * F_mid(W1 / 2.0)
    BU1, BW1 = B_val(U1), B_val(W1)
    CC1 = (BU1 - 1.0) * (BW1 - 1.0)
    L1 = fU1 - FW1 * (BU1 - 1.0) + CC1
    tol1 = L1 / CC1
    wm_def1 = (1.0 + Bs_val(U1)) * (1.0 + Bs_val(W1))
    assert abs(L1 - 0.7304) < 5e-4 and abs(tol1 - 0.05612) < 5e-4 and wm_def1 / CC1 > tol1

    for U2, exp_L, exp_tol in ((10.0, 0.7697, 0.03614), (14.0, 0.9937, None)):
        fU2, RR2, BU2 = 2.0 * U2 * f_mid(U2 / 2.0), solve_2d_selberg_upper(U2, 1600), B_val(U2)
        CC2 = (BU2 - 1.0) ** 2
        L2 = 2.0 * fU2 - RR2 + CC2
        if U2 == 10.0:
            assert abs(L2 - exp_L) < 2e-3 and abs(L2 / CC2 - exp_tol) < 2e-4

    # Decimal grid only. The infimum on the open domain is 2.
    min_ratio = 1e9
    for xi in range(1, 50):
        x = xi / 100.0
        for yi in range(xi, 50):
            y = yi / 100.0
            a, b = 1.0 - 2.0 * x, 1.0 - 2.0 * y
            diff_alg = 2.0 * (1.0 - y) * (1.0 - 2.0 * x) - (1.0 - x - y) ** 2
            assert abs(diff_alg - (a - 0.25 * (a - b) ** 2)) < 1e-12 and diff_alg > 0.0
            min_ratio = min(min_ratio, (8.0 * (1.0 - x) * (1.0 - y) / ((1.0 - x - y) ** 2)) / (4.0 * (1.0 - x) / (1.0 - 2.0 * x)))
    assert abs(min_ratio - 99/49) < 1e-12

    def K_asym_lichtman(x):
        if x < 57.0 / 224.0:
            vx = min(0.5 * (1.0 + x), (32 - 34*x)/39, 57.0 / 64.0 - 1.5 * x)
            return 2.0 * (1.0 - x) / (max(0.5, vx) - x)
        return 4.0 * (1.0 - x) / (1.0 - 2.0 * x)

    for x in (0.05, 0.10, 0.15, 0.18, 25.0 / 128.0):
        assert abs(K_asym_lichtman(x) - 4.0) < 1e-12
    for xi in range(1, 254):
        x = xi / 1000.0
        assert K_asym_lichtman(x) < 4.0 * (1.0 - x) / (1.0 - 2.0 * x)
    assert SV70_K_CERT == Q('3.37867021') < Q(200, 53)

    print(f"  [PASS] Dual-cutoff Id(I) tol={100*tol1:.3f}% < w_-/S_alpha {100*wm_def1/CC1:.3f}%; BV/2D comparison on .01 grid (minimum speedup {min_ratio:.4f}x)")
    print(f"  [PASS] preprint switch cost: plateau 4 on (0, 25/128] (5.95x vs SV-60/61 at (0.18,0.42)); input SV-70 K={float(SV70_K_CERT):.8f} < 200/53")


# ---------------------------------------------------------------------------
# Suite 4: SV-59 finite Volterra, weight and square-identity checks
# ---------------------------------------------------------------------------
def run_suite4(ops, B_val, Bs_val):
    print("=== SUITE 4: SV-59 finite Volterra and signed-weight checks ===")
    F_mid = ops[9]

    k_sv59 = 1.0 - math.exp(-0.5)
    c_star = ((1.0 - math.exp(-0.25)) ** 4) / (k_sv59 ** 2)

    def b0_star(x):
        return (((1.0 - math.exp(-0.5 * x)) * (1.0 - math.exp(-0.5 * (1.0 - x)))) / ((1.0 - math.exp(-0.25)) ** 2)) ** 2

    Mv = 1000
    dt = 0.5 / Mv
    p1, p2 = [0.0] * (Mv + 1), [0.0] * (Mv + 1)
    p1[0] = 1.0
    z_arr = [1.0 - b0_star(i * dt) for i in range(Mv + 1)]
    for n in range(1, Mv + 1):
        t = n * dt
        p1[n] = (dt * (sum(z_arr[k] * p1[n - k] for k in range(1, n)) + 0.5 * z_arr[n] * p1[0])) / (t - 0.5 * dt * z_arr[0])
        p2[n] = dt if n == 1 else (2.0 * dt * sum(z_arr[k] * p2[n - k] for k in range(1, n))) / (t - dt * z_arr[0])
    n1 = Mv // 2
    P1_v = dt * (0.5 * p1[0] + sum(p1[1:n1]) + 0.5 * p1[n1])
    P2_v = dt * (0.5 * p2[0] + sum(p2[1:Mv]) + 0.5 * p2[Mv])
    thresh_sv59 = 2.0 * c_star * (1.0 - c_star) / P1_v + (c_star ** 2) / P2_v
    assert 0.14240 < thresh_sv59 < 0.14255 < 19505.0 / 134912.0

    w1 = sum((2.0 ** k) / (math.factorial(k) * math.factorial(k - 2)) for k in range(2, 40))
    assert abs(w1 - 3.715036) < 1e-5

    def selberg_1d_upper(U_val, Ms=1200):
        u = 1.0 / U_val
        dts = 0.25 / Ms
        q1 = [0.0] * (Ms + 1)
        q1[0] = 1.0
        for n in range(1, Ms + 1):
            t = n * dts
            if t <= u:
                q1[n] = 1.0
            else:
                x_lo = (t - u) / dts
                i_lo = int(x_lo)
                r_lo = x_lo - i_lo
                v_lo = q1[i_lo] * (1.0 - r_lo) + q1[i_lo + 1] * r_lo
                integ = 0.5 * (1.0 - r_lo) * (v_lo + q1[i_lo + 1]) + sum(q1[i_lo + 1:n]) - 0.5 * q1[i_lo + 1]
                q1[n] = (dts * integ) / (t - 0.5 * dts)
        return 1.0 / (dts * (0.5 * q1[0] + sum(q1[1:Ms]) + 0.5 * q1[Ms]))

    r_iw, r_sel = [], []
    for U in (6.0, 6.5, 8.0, 10.0, 12.0):
        Beven = 0.5 * (B_val(U) + Bs_val(U))
        ri = (2.0 * Beven) / (2.0 * U * F_mid(U / 2.0))
        rs = (2.0 * Beven) / selberg_1d_upper(U)
        assert ri < 1.0 and rs < 1.0
        r_iw.append((U, ri))
        r_sel.append((U, rs))
    assert r_iw[1][1] > 0.85767 and r_iw[-1][1] > 0.9998 and r_sel[-1][1] > 0.987

    rng = random.Random(20261225)
    for _ in range(500):
        a, b = rng.uniform(-5.0, 5.0), rng.uniform(-5.0, 5.0)
        hl, wm, wp, we = (1.0 + a + b) ** 2, 4.0 * (1.0 + a) * b, 2.0 * ((1.0 + a) ** 2 + b ** 2), (a + b) ** 2 + 4.0 * b
        assert abs((we - wm) - (a - b) ** 2) < 1e-11 and abs((hl - wm) - (1.0 + a - b) ** 2) < 1e-11 and abs((wp - hl) - (1.0 + a - b) ** 2) < 1e-11

    print(f"  [PASS] approximate SV-59 Volterra={thresh_sv59:.6f} B, Wright={w1:.6f}, sampled ratios (Iw U=12:{r_iw[-1][1]:.5f}, Sel U=12:{r_sel[-1][1]:.5f})")
    print("  [PASS] square identities on 500 signed marginal examples; ratio comparison needs a positive denominator")


# ---------------------------------------------------------------------------
# Suite 5: Fixed central window, conditional four-mark costs
# ---------------------------------------------------------------------------
def _v_lo_L(tl, th):
    return min((L + tl) // 2, (32 * L - 34 * th) // 39, V_CONST_L - (3 * th + 1) // 2)


def _v_pt_lo(s):
    return _v_lo_L(s, s)


def _w_lo_L(xl, xh, yl, yh, zl, zh):
    val = min((66 * L - 34 * zh) // 107, PEAK_LO - (3 * zh + 7) // 8, L - 2 * yh)
    return val if val >= (L + xh + 1) // 2 else 0


def _v_hi_L(tl, th):
    return min((L + th + 1) // 2, (32 * L - 34 * tl + 38) // 39, V_CONST_L - (3 * tl) // 2)


def _w_hi_L(xl, xh, yl, yh, zl, zh):
    val = min((66 * L - 34 * zl + 106) // 107, PEAK_HI - (3 * zl) // 8, L - 2 * yl)
    return val if val >= (L + xl) // 2 else 0


def _T1_lo_L(xl, xh):
    return max(_v_lo_L(xl, xh), _w_lo_L(xl, xh, xl, xh, xl, xh)) - SLACK_L


def _T2_lo_L(xl, xh, yl, yh):
    return max(_v_lo_L(xl, xh), _w_lo_L(xl, xh, xl, xh, xl, xh),
               _v_lo_L(yl, yh), _v_lo_L(xl + yl, xh + yh),
               _w_lo_L(xl, xh, yl, yh, yl, yh)) - SLACK_L


def _T3_lo_L(xl, xh, yl, yh, zl, zh, t2_floor):
    best = t2_floor + SLACK_L
    if xh <= MU_LO:
        best = max(best, _v_lo_L(zl, zh), _v_lo_L(xl + yl + zl, xh + yh + zh),
                   _w_lo_L(xl, xh, yl, yh, zl, zh), _w_lo_L(xl, xh, zl, zh, yl, yh))
        vxz = _v_lo_L(xl + zl, xh + zh)
        if vxz >= xh + 2 * yh + zh and vxz > best:
            best = vxz
        vyz = _v_lo_L(yl + zl, yh + zh)
        if vyz >= 2 * xh + yh + zh and vyz > best:
            best = vyz
    return best - SLACK_L


def _build_corners(los, his, mask):
    pts = [(0, 0)]
    for ax in range(len(los)):
        lo, hi = los[ax], his[ax]
        if (mask >> ax) & 1:
            pts = [(s + lo, p + lo) for s, p in pts] + [(s + hi, p + hi) for s, p in pts]
        else:
            pts = [(s, p + lo) for s, p in pts] + [(s, p + hi) for s, p in pts]
    return pts


def _safe_b_clip(sIl, sIh, mc, Ph, sq, b, cb):
    return min(b, L // 3 - sIh - 1,
               (2 * (V_CONST_L - SLACK_L - mc) - 3 * sIh - 1) // 5,
               (2 * (V_CONST_L - 2 * SLACK_L - Ph) - 3 * sIh - 1) // (2 * cb + 3),
               (2 * (V_CONST_L - 2 * SLACK_L - sq) - 3 * sIh - 1) // 3,
               (L + sIl - 2 * (Ph + 2 * SLACK_L) - 1) // (2 * cb - 1),
               L + sIl - 2 * (mc + SLACK_L) - 1)


def _make_masks3(los, his):
    out = []
    for mask in range(8):
        sIl = sum(los[ax] for ax in range(3) if (mask >> ax) & 1)
        sIh = sum(his[ax] for ax in range(3) if (mask >> ax) & 1)
        if sIh >= L // 3:
            continue
        mc, rh = 0, sIh
        for ax in range(3):
            if not ((mask >> ax) & 1):
                if rh + 2 * his[ax] > mc:
                    mc = rh + 2 * his[ax]
                rh += his[ax]
        if mc < PEAK_LO:
            out.append((mask, sIl, sIh, mc))
    return out


_W_OPS = None


def _init_worker(grids):
    global _W_OPS
    _W_OPS = make_sieve_ops(grids)


def _cert_s6_g2_g3_g4_row(args):
    i, elo3, ehi3, log_bins, t4_min_L = args
    Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi, Psi_f_lo = _W_OPS[4:9]
    x0, x1 = elo3[i], ehi3[i + 1]
    ia, ib = ehi3[i], elo3[i + 1]
    if ib <= ia:
        return 0, 0, 0, 0, 0, 0
    lx = log_bins[i]
    t1h = max(_v_hi_L(x0, x1), _w_hi_L(x0, x1, x0, x1, x0, x1))
    g2_acc = g3_acc = g4_acc = n_g2 = n_g3 = n_g4 = 0

    for j in range(i):
        y0, y1 = elo3[j], ehi3[j + 1]
        ja, jb = ehi3[j], elo3[j + 1]
        if jb <= ja:
            continue
        t2c = _T2_lo_L(x0, x1, y0, y1)
        if t2c <= x1 + 3 * y1 + SLACK_L:
            continue
        d2 = Phi_F_lo(t2c - x1, ja, jb) - Phi_F_hi(t1h - x0, ja, jb)
        if d2 > 0:
            g2_acc += lx * d2
            n_g2 += 1
        ar2 = (lx * log_bins[j]) // VSC
        P2_lo, P2_hi = ia + ja, ib + jb
        for k in range(j):
            z0, z1 = elo3[k], ehi3[k + 1]
            ka, kb = ehi3[k], elo3[k + 1]
            if kb <= ka:
                continue
            t3c = _T3_lo_L(x0, x1, y0, y1, z0, z1, t2c)
            if t3c > t2c:
                assert t3c - P2_lo > 2 * kb
                d3 = Phi_f_lo(t2c - P2_lo, ka, kb) - Phi_f_hi(t3c - P2_lo, ka, kb)
                if d3 > 0:
                    g3_acc += ar2 * d3
                    n_g3 += 1
            P3_hi, P3_lo = P2_hi + kb, P2_lo + ka
            t4_max = min(ka, (PEAK_LO - P3_hi - SLACK_L) // 3)
            if t4_max <= t4_min_L + 1000:
                continue
            sq3 = max(2 * ib, ib + 2 * jb, ib + jb + 2 * kb)
            if sq3 + SLACK_L >= PEAK_LO:
                continue
            los3, his3 = (ia, ja, ka), (ib, jb, kb)
            mids3 = [(ia + ib) // 2, (ja + jb) // 2, (ka + kb) // 2]
            P3_tlo = sum((2 * a * b) // (a + b) for a, b in zip(los3, his3))
            sub3 = _make_masks3(los3, his3)
            if not sub3:
                continue
            ar3 = (ar2 * log_bins[k]) // VSC
            ns4 = 6
            for s4 in range(ns4):
                a4 = t4_min_L + (t4_max - t4_min_L) * s4 // ns4
                b4 = t4_min_L + (t4_max - t4_min_L) * (s4 + 1) // ns4
                if b4 <= a4 + 500 or P3_hi + 3 * a4 + SLACK_L >= PEAK_LO:
                    continue
                best_d4, cands4 = 0, []
                for (mask, sIl, sIh, mc) in sub3:
                    if sIh + a4 >= L // 3:
                        continue
                    bs = _safe_b_clip(sIl, sIh, mc, P3_hi, sq3, b4, 3)
                    if bs <= a4 + 500 or _v_pt_lo(sIl + a4) - SLACK_L <= sq3 + SLACK_L:
                        continue
                    s_mid = ((a4 + bs) // 2) + sum(mids3[ax] for ax in range(3) if (mask >> ax) & 1)
                    gain = _v_pt_lo(s_mid) - SLACK_L - t3c
                    if gain > 0:
                        cands4.append(((bs - a4) * gain, mask, bs))
                if not cands4:
                    continue
                cands4.sort(reverse=True)
                for _, mask, bs in cands4[:2]:
                    if t3c - P3_lo <= 3 * a4:
                        pbh = 0
                    elif t3c - P3_hi >= 3 * bs:
                        pbh = Phi_F_hi(t3c - P3_tlo, a4, bs)
                    else:
                        zm = (t3c - P3_hi) // 3
                        pbh = (Phi_F_hi(t3c - P3_tlo, a4, zm) + Phi_F_hi(t3c - P3_lo, zm, bs)) if zm > a4 else Phi_F_hi(t3c - P3_lo, a4, bs)
                    sp = sum(Psi_f_lo((L + sIw) // 2 - SLACK_L - P3w,
                                      V_CONST_L - (3 * sIw + 1) // 2 - SLACK_L - P3w, a4, bs)
                             for sIw, P3w in _build_corners(los3, his3, mask))
                    dd = (sp // 8) - pbh
                    if dd > best_d4:
                        best_d4 = dd
                if best_d4 > 0:
                    g4_acc += ar3 * best_d4
                    n_g4 += 1
    return g2_acc, g3_acc, g4_acc, n_g2, n_g3, n_g4


def make_exp_grid(qa, qb, n):
    pts = [qa]
    r = (float(qb) / float(qa)) ** (1.0 / n)
    for i in range(1, n):
        p = Q(int(round(float(qa) * (r ** i) * 10**9)), 10**9)
        if pts[-1] < p < qb:
            pts.append(p)
    pts.append(qb)
    return [floor_L(p) for p in pts], [ceil_L(p) for p in pts]


def make_lin_grid(qa, qb, n):
    step = (qb - qa) / n
    return [floor_L(qa + i * step) for i in range(n + 1)], [ceil_L(qa + i * step) for i in range(n + 1)]


def run_suite5(grids, ops):
    print("=== SUITE 5: Fixed-window four-mark costs, preprint inputs, and flat-level comparison ===")
    t0 = time.perf_counter()
    F_lo_r, F_hi_r, f_lo_r, f_hi_r, Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi, Psi_f_lo, F_mid, f_mid = ops

    T0_lo, a6_H = floor_L(T0_WZS), ceil_L(A6)
    base0 = (Q(2, 1) / A6) * Q(f_lo_r(T0_lo, a6_H), SCALE)

    elo1, ehi1 = make_exp_grid(H_WZS, A6, 400)
    g1_int = 0
    for i in range(len(elo1) - 1):
        ia, ib = ehi1[i], elo1[i + 1]
        if ib > ia:
            assert _T1_lo_L(elo1[i], ehi1[i+1]) > 2 * ib
            d = Phi_f_lo(T0_lo, ia, ib) - Phi_f_hi(_T1_lo_L(elo1[i], ehi1[i + 1]), ia, ib)
            if d > 0:
                g1_int += d
    g1_cert = Q(2 * g1_int, SCALE)

    elo3, ehi3 = make_exp_grid(Q(1, 100), A6, 108)
    log_bins = [log_lo_V(ehi3[i], elo3[i + 1]) if elo3[i + 1] > ehi3[i] else 0 for i in range(len(elo3) - 1)]
    t4_min_L = floor_L(Q(3, 250))
    tasks = [(i, elo3, ehi3, log_bins, t4_min_L) for i in range(len(elo3) - 1)]
    n_workers = min(os.cpu_count() or 2, 8)
    if n_workers >= 2:
        with ProcessPoolExecutor(max_workers=n_workers, initializer=_init_worker, initargs=(grids,)) as ex:
            outs = list(ex.map(_cert_s6_g2_g3_g4_row, tasks, chunksize=3))
    else:
        _init_worker(grids)
        outs = [_cert_s6_g2_g3_g4_row(t) for t in tasks]

    g2_cert = Q(2 * sum(r[0] for r in outs), SCALE * VSC)
    g3_cert = Q(2 * sum(r[1] for r in outs), SCALE * VSC)
    g4_cert = Q(2 * sum(r[2] for r in outs), SCALE * VSC)
    n_g2, n_g3, n_g4 = sum(r[3] for r in outs), sum(r[4] for r in outs), sum(r[5] for r in outs)
    S6_cert = base0 + g1_cert + g2_cert + g3_cert + g4_cert

    # Adversarial slice check on active 3D boxes
    rng = random.Random(20261225)
    def v_f(t): return min(0.5 * (1.0 + t), 57.0 / 64.0 - 1.5 * t) if t < 1.0 / 3.0 else 0.0
    def best_T4_f(ts, t3c_f):
        best, P = t3c_f, sum(ts)
        sq = max(2 * ts[0], ts[0] + 2 * ts[1], ts[0] + ts[1] + 2 * ts[2], ts[0] + ts[1] + ts[2] + 2 * ts[3])
        if sq >= 153.0 / 256.0 or P + 2 * ts[3] >= 153.0 / 256.0:
            return best
        for mask in range(8):
            sI = ts[3] + sum(ts[ax] for ax in range(3) if (mask >> ax) & 1)
            if sI >= 1.0 / 3.0:
                continue
            mc, rh = 0.0, sI
            for ax in range(3):
                if not ((mask >> ax) & 1):
                    mc = max(mc, rh + 2 * ts[ax]); rh += ts[ax]
            c = v_f(sI) - SLACK_L / L
            if c > best and c > mc and c > sq and c > P + 2 * ts[3]:
                best = c
        return best

    for (ii, jj, kk) in ((72, 56, 40), (76, 60, 44)):
        x0, x1, ia, ib = elo3[ii], ehi3[ii + 1], ehi3[ii], elo3[ii + 1]
        y0, y1, ja, jb = elo3[jj], ehi3[jj + 1], ehi3[jj], elo3[jj + 1]
        z0, z1, ka, kb = elo3[kk], ehi3[kk + 1], ehi3[kk], elo3[kk + 1]
        t2c = _T2_lo_L(x0, x1, y0, y1)
        if t2c <= x1 + 3 * y1 + SLACK_L:
            continue
        t3c = _T3_lo_L(x0, x1, y0, y1, z0, z1, t2c)
        d3_c = (Phi_f_lo(t2c - (ia + ja), ka, kb) - Phi_f_hi(t3c - (ia + ja), ka, kb)) / SCALE if t3c > t2c else 0.0
        acc3 = 0.0
        for _ in range(3000):
            xf = math.exp(math.log(ia) + rng.random() * math.log(ib / ia)) / L
            yf = math.exp(math.log(ja) + rng.random() * math.log(jb / ja)) / L
            zf = (ka + rng.random() * (kb - ka)) / L
            acc3 += (F_mid((t2c / L - xf - yf - zf) / zf) - F_mid((t3c / L - xf - yf - zf) / zf)) / (zf * zf)
        assert d3_c <= acc3 * (kb - ka) / (L * 3000) + 1e-4

    # Directed-integer sub_cert & E_cert_hi
    n_sub = 2000
    eu0, eu1 = make_lin_grid(A6, BETA_CHEN, n_sub)
    sub_acc = 0
    for i in range(n_sub):
        u0, u1 = eu0[i], eu1[i + 1]
        vl = _v_lo_L(u0, u1)
        cm = vl if vl >= L // 2 else L // 2
        Tu = cm if cm > 2 * u1 else L // 2
        sub_acc += log_hi_V(u0, u1) * F_hi_r(Tu - u1, a6_H)
    sub_cert = (Q(1, 1) / A6) * Q(sub_acc, SCALE * VSC)

    assert BETA_CHEN > Q(5, 24) and A6 + 4 * BETA_CHEN > 1
    e5_hi = Q(0)

    def e3_interval_hi_int(qa, qb, w_num, w_den, lo_mode, n=2400):
        step, beta_L, acc = (qb - qa) / n, floor_L(BETA_CHEN), 0
        for i in range(n):
            a_q = qa + i * step
            aL, bL = floor_L(a_q), ceil_L(a_q + step)
            if lo_mode == "beta":
                if 2 * beta_L >= L - aL:
                    continue
                r_num, r_den = L - aL - beta_L, beta_L
            else:
                if 3 * aL >= L:
                    continue
                r_num, r_den = L - 2 * aL, aL
            acc += ceil_div(w_num * log_hi_V(aL, bL) * log_hi_V(r_den, r_num) * L, w_den * (L - bL))
        return Q(acc, VSC * VSC)

    e3_hi = e3_interval_hi_int(A6, BETA_CHEN, 1, 2, "beta", 2400) + e3_interval_hi_int(BETA_CHEN, Q(1, 3), 1, 1, "t1", 2400)

    def e4_box_hi_int(t1_lo, t1_hi, w_num, w_den, n1, n2):
        acc, st1 = 0, (t1_hi - t1_lo) / n1
        for i in range(n1):
            a1_q = t1_lo + i * st1
            b1_q = a1_q + st1
            a1L, b1L = floor_L(a1_q), ceil_L(b1_q)
            t2_min_q = BETA_CHEN if (w_num == 1 and w_den == 2) else a1_q
            t2_max_q = (1 - a1_q) / 3
            if t2_max_q <= t2_min_q:
                continue
            dl1_hi, st2, inner_acc = log_hi_V(a1L, b1L), (t2_max_q - t2_min_q) / n2, 0
            for j in range(n2):
                a2_q = t2_min_q + j * st2
                a2L, b2L = floor_L(a2_q), ceil_L(a2_q + st2)
                if 3 * a2L >= L - a1L:
                    continue
                inner_acc += ceil_div(log_hi_V(a2L, b2L) * log_hi_V(a2L, L - a1L - 2 * a2L) * L, L - b1L - b2L)
            acc += ceil_div(w_num * dl1_hi * inner_acc, w_den * VSC)
        return Q(acc, VSC * VSC)

    e4_hi = e4_box_hi_int(A6, BETA_CHEN, 1, 2, 120, 120) + e4_box_hi_int(BETA_CHEN, Q(1, 4), 1, 1, 80, 80)
    E_cert_hi = e3_hi + e4_hi + e5_hi
    chen6_sv70 = S6_cert - sub_cert - SV70_K_CERT * E_cert_hi
    chen6_lich = S6_cert - sub_cert - LICHTMAN_K * E_cert_hi


    assert (n_g2, n_g3, n_g4) == (344, 9285, 28787)
    CHECKS['rounding81']()
    CHECKS['downstream70']()
    components = (base0, (g1_cert, g2_cert, g3_cert, g4_cert), sub_cert, e3_hi, e4_hi, e5_hi)
    assert components == CHECKS['fixed_window_costs']()
    assert CHECKS['budget81'](*components, SV70_K_CERT, LICHTMAN_K) == (S6_cert, chen6_sv70)
    assert chen6_lich >= Q('.846896')
    # The midpoint model is diagnostic. The directed calculation below
    # separately prices the fourth-factor boxes without a fitted constant.
    assert 12.0 * f_mid(6.0) - 2.0 * (0.683682 + 0.074763 + 0.000875) < 1.86 < 1.98
    oracle_req = 1.98 + 2.0 * (0.683682 + 0.000875)
    assert 12.0 * f_mid(6.0 * 0.755) < oracle_req < 12.0 * f_mid(6.0 * 0.757)

    def hw_flat(theta, beta=0.270):
        s6 = 12.0 * f_mid(6.0 * theta)
        dt = (beta - 1.0 / 6.0) / 400
        sub = 0.5 * sum(12.0 * F_mid(6.0 * (theta - (1.0 / 6.0 + (i + 0.5) * dt))) / (1.0 / 6.0 + (i + 0.5) * dt) * dt for i in range(400))
        dt1, e3 = (1.0 / 3.0 - 1.0 / 6.0) / 100, 0.0
        for i in range(100):
            t1 = 1.0 / 6.0 + (i + 0.5) * dt1
            rem, lo = 1.0 - t1, max(t1, beta)
            if 0.5 * rem > lo:
                e3 += (0.5 if t1 <= beta else 1.0) * (math.log((rem - lo) / lo) / rem) * dt1 / t1
        return s6 - sub - (2.0 / theta) * (e3 + 0.00004)

    assert hw_flat(0.980) < 1.98 < hw_flat(0.985) < hw_flat(1.000) < 2.00

    assert hw_flat(0.9849) > 1.98
    TABLE['check_flat'](ops)
    print(f"  [PASS] counts g2={n_g2}, g3={n_g3}, g4={n_g4} in {time.perf_counter()-t0:.2f}s")
    print("  [PASS] fixed half-window model: S >= 3.15207943, sub <= .89890002, E <= .40891863")
    print("  [PASS] conditional lower costs >= .871578 (SV-70), >= .846896 (Lichtman)")
    return S6_cert, chen6_sv70


# ---------------------------------------------------------------------------
# Suite 6: Unified Real Even-N finite weight trials Across Sieve Routes + 4-Mark Telescoping
# ---------------------------------------------------------------------------
def sieve_tables(limit):
    spf = list(range(limit + 1))
    is_p = bytearray(limit + 1)
    for i in range(2, limit + 1):
        if spf[i] == i:
            is_p[i] = 1
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == j:
                        spf[j] = i
    om = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    mu = [0] * (limit + 1)
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        om[n] = om[m] + 1
        lam[n] = -lam[m]
        mu[n] = 0 if spf[m] == p else -mu[m]
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return is_p, spf, om, lam, mu, primes


def singular_series_C0_DN(N, spf):
    C0, x, DN = 0.6601618158468696, N, 1.0
    while x > 1:
        p = spf[x]
        while x % p == 0:
            x //= p
        if p > 2:
            DN *= (p - 1.0) / (p - 2.0)
    return C0 * DN


def run_suite6(is_p, spf, om, lam):
    print("=== SUITE 6: Unified Real Even-N (40014, 60666, 200004) finite weight trials & 4-Mark Telescoping ===")
    for N in (40014, 60666, 200004):
        rng = random.Random(20261225 + N)
        Q_al = 7 if N < 100000 else 11
        f_flip = [1 if is_p[x] else 0 for x in range(N)]
        f_bmod = [1 if is_p[x] else 0 for x in range(N)]
        for x in range(2, N // 2 + 1):
            y = N - x
            if is_p[x] and is_p[y]:
                f_bmod[x] = 0
                if x == y:
                    f_flip[x] = 0
                else:
                    f_flip[x], f_flip[y] = (2, 0) if rng.random() < 0.5 else (0, 2)
        rough = [x for x in range(2, N) if spf[x] > Q_al]
        rough_set = set(rough)
        rho_base = sum(1 for x in range(2, N) if is_p[x]) / len(rough)
        assert rho_base < 0.5
        S_alpha = [0] * N
        for x in rough:
            y = N - x
            if y in rough_set:
                if x < y:
                    u = rng.random()
                    if u < rho_base:
                        S_alpha[x] = 1
                    elif u < 2.0 * rho_base:
                        S_alpha[y] = 1
            elif rng.random() < rho_base:
                S_alpha[x] = 1
        assert sum(f_flip[x] * f_flip[N - x] for x in range(2, N)) == 0
        assert sum(f_bmod[x] * f_bmod[N - x] for x in range(2, N)) == 0
        assert sum(S_alpha[x] * S_alpha[N - x] for x in range(2, N)) == 0

        CN, lnN = singular_series_C0_DN(N, spf), math.log(N)
        U_half = CN * N / (lnN * lnN)
        B_I = (2.0 * CN) * (N / 3.0) / (lnN * lnN)

        def w_pair(nm, m, n):
            if nm == "true": return 1.0
            if nm == "w_-": return 1.0 - lam[m] * lam[n]
            if nm == "w_+": return 1.0 + lam[m] * lam[n]
            if nm == "w_evil": return (1.0 + is_p[m] * lam[n]) * (1.0 + lam[m] * is_p[n])
            return 1.0

        # Check 1 (3-way Harman)
        r_lo, r_hi = int(N ** 0.45), int(N ** 0.50)
        bal = [m for m in range(4, N - 2) if om[m] == 2 and r_lo <= spf[m] <= r_hi and spf[m] < m // spf[m]]
        z0, zb, z3 = max(3, int(N ** (25.0 / 224.0))), max(4, int(N ** (19.0 / 96.0))), int(N ** (1.0 / 3.0))
        c1 = {}
        for nm in ("true", "w_-", "w_+", "w_evil"):
            Cp = Sb = W1 = W2 = W3 = Wrest = 0
            for m in bal:
                n = N - m
                w = int(round(w_pair(nm, m, n)))
                if not w:
                    continue
                p1 = spf[n]
                if is_p[n]:
                    Cp += w
                if p1 >= z0:
                    Sb += w
                    if not is_p[n]:
                        if p1 < zb: W1 += w
                        elif om[n] == 3 and p1 <= z3: W2 += w
                        elif om[n] == 2 and p1 > z3: W3 += w
                        else: Wrest += w
            assert Cp == Sb - W1 - W2 - W3 - Wrest
            c1[nm] = (Cp, W2, W3)
        assert c1["w_-"][1] == 2 * c1["true"][1] and c1["w_-"][2] == 0
        assert c1["w_+"][1] == 0 and c1["w_evil"][0] == 2 * c1["true"][0] and c1["w_evil"][1] == c1["true"][1]

        # Check 2 (Dual-cutoff Identities I & II)
        loI, hiI = N // 3 + 1, (2 * N) // 3 - 1
        if N - hiI > loI: loI = N - hiI
        if N - loI < hiI: hiI = N - loI
        zz, zw = max(3, int(N ** (1.0 / 6.5))), max(2, int(N ** (1.0 / 8.0)))
        c2 = {}
        for nm in ("true", "w_-", "w_+", "w_evil", "S_alpha"):
            PP = PRz = CzRw = CzCw = RzRz = CzCz = 0
            for m in range(loI, hiI + 1):
                n = N - m
                if nm == "S_alpha":
                    pm, pn = (S_alpha[m] == 1), (S_alpha[n] == 1)
                    rz_m, rz_n, rw_n, w = (spf[m] > zz) or pm, (spf[n] > zz) or pn, (spf[n] > zw) or pn, 1
                else:
                    pm, pn = bool(is_p[m]), bool(is_p[n])
                    rz_m, rz_n, rw_n, w = (spf[m] > zz), (spf[n] > zz), (spf[n] > zw), int(round(w_pair(nm, m, n)))
                if not w:
                    continue
                cz_m, cz_n, cw_n = rz_m and (not pm), rz_n and (not pn), rw_n and (not pn)
                if pm and pn: PP += w
                if pm and rz_n: PRz += w
                if cz_m and rw_n: CzRw += w
                if cz_m and cw_n: CzCw += w
                if rz_m and rz_n: RzRz += w
                if cz_m and cz_n: CzCz += w
            assert PP == PRz - CzRw + CzCw and PP == 2 * PRz - RzRz + CzCz
            c2[nm] = (PP, CzRw, CzCw)
        assert c2["w_evil"][0] == 0 and c2["w_evil"][2] == c2["true"][2] and c2["w_evil"][1] > c2["true"][1]
        assert c2["w_-"][0] == 0 and c2["w_-"][2] < c2["true"][2] and c2["S_alpha"][0] == 0 and c2["S_alpha"][2] < c2["true"][2]

        # Check 3 ([W_u, W_u] ordering)
        c3 = {nm: sum(w_pair(nm, m, N - m) * (1.0 if is_p[m] else (0.1 if spf[m] > zz else 0.0))
                      * (1.0 if is_p[N - m] else (0.1 if spf[N - m] > zz else 0.0))
                      for m in range(loI, hiI + 1)) / B_I for nm in ("w_-", "w_evil")}
        assert c3["w_evil"] >= c3["w_-"]

        # Check 4 (G + C_{1/6} & exact 0-error 4-mark Buchstab telescoping)
        lo4, hi4 = (N + 3) // 4, (3 * N) // 4
        assert 4*lo4 >= N > 4*(lo4-1) and 4*hi4 <= 3*N < 4*(hi4+1)
        for nm in ("w_-", "w_+", "w_evil"):
            gc6 = sum(w_pair(nm, p, N - p) for p in range(lo4, hi4 + 1)
                      if is_p[p] and N - p >= 2 and (is_p[N - p] or (om[N - p] == 2 and spf[N - p]**6 > N))) / U_half
            assert gc6 > 1.98
        gc6_Sa = sum(S_alpha[m] for m in range(lo4, hi4 + 1)
                     if S_alpha[m] and (S_alpha[N - m] or (om[N - m] == 2 and spf[N - m]**6 > N))) / U_half
        assert gc6_Sa < 1.98

        ps_test = [3, 5, 7, 11, 13]
        A_pts = [N - p for p in range(lo4, hi4 + 1) if is_p[p] and N - p > 1]
        for nm in ("true", "w_-", "w_+"):
            def S_cnt(div, zc):
                return sum(int(round(w_pair(nm, N - n, n))) for n in A_pts if n % div == 0 and (n // div == 1 or spf[n // div] >= zc))
            lhs = S_cnt(1, 14)
            rhs = S_cnt(1, 3)
            for i1, p1 in enumerate(ps_test):
                if i1 >= 1:
                    rhs -= S_cnt(p1, 3)
                    for i2 in range(i1):
                        p2 = ps_test[i2]
                        if i2 >= 1:
                            rhs += S_cnt(p1 * p2, 3)
                            for i3 in range(i2):
                                p3 = ps_test[i3]
                                if i3 >= 1:
                                    rhs -= S_cnt(p1 * p2 * p3, 3)
                                    for i4 in range(i3):
                                        rhs += S_cnt(p1 * p2 * p3 * ps_test[i4], ps_test[i4])
                                else:
                                    rhs -= S_cnt(p1 * p2 * p3, p3)
                        else:
                            rhs += S_cnt(p1 * p2, p2)
                else:
                    rhs -= S_cnt(p1, p1)
            assert lhs == rhs
        print(f"  [PASS] N={N:6d}: Harman/DualCutoff/W_u/Chen6 finite checks & 0-error 4-mark telescoping passed (S_a={gc6_Sa:.3f} U < 1.98 U)")


# ---------------------------------------------------------------------------
# Suite 7: Reflected Maynard-Tao finite-dimensional examples
# ---------------------------------------------------------------------------
_FACT = [math.factorial(i) for i in range(40)]


def simplex_integral(exps, c):
    m = len(exps)
    num, s = _FACT[c], c + m
    for a in exps:
        num *= _FACT[a]
        s += a
    return Q(num, _FACT[s])


def diff_poly(poly, var_idx):
    out = defaultdict(int)
    for (exps, c), coeff in poly.items():
        if coeff == 0:
            continue
        a = exps[var_idx]
        if a > 0:
            ne = list(exps)
            ne[var_idx] = a - 1
            out[(tuple(ne), c)] += coeff * a
        if c > 0:
            out[(exps, c - 1)] -= coeff * c
    return {k: v for k, v in out.items() if v != 0}


def restrict_zero(poly, var_idxs):
    vset = set(var_idxs)
    out = defaultdict(int)
    for (exps, c), coeff in poly.items():
        if coeff == 0 or any(exps[v] > 0 for v in vset):
            continue
        out[(tuple(exps[i] for i in range(len(exps)) if i not in vset), c)] += coeff
    return {k: v for k, v in out.items() if v != 0}


def poly_inner_float(p1, p2):
    tot = 0.0
    for (e1, c1), a1 in p1.items():
        m = len(e1)
        for (e2, c2), a2 in p2.items():
            c = c1 + c2
            num, s = _FACT[c], c + m
            for x, y in zip(e1, e2):
                xy = x + y
                num *= _FACT[xy]
                s += xy
            tot += (a1 * a2) * (num / _FACT[s])
    return tot


def poly_inner_exact(p1, p2):
    tot = Q(0)
    for (e1, c1), a1 in p1.items():
        for (e2, c2), a2 in p2.items():
            tot += Q(a1 * a2) * simplex_integral(tuple(x + y for x, y in zip(e1, e2)), c1 + c2)
    return tot


def max_generalized_eig(J_mat, I_mat):
    n = len(I_mat)
    Lm = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = I_mat[i][j] - sum(Lm[i][k] * Lm[j][k] for k in range(j))
            if i == j:
                assert s > 1e-18
                Lm[i][j] = math.sqrt(s)
            else:
                Lm[i][j] = s / Lm[j][j]

    def solve_lt(b):
        x = [0.0] * n
        for i in range(n):
            x[i] = (b[i] - sum(Lm[i][k] * x[k] for k in range(i))) / Lm[i][i]
        return x

    Y = [[0.0] * n for _ in range(n)]
    for col in range(n):
        y = solve_lt([J_mat[row][col] for row in range(n)])
        for row in range(n):
            Y[row][col] = y[row]
    Z = [solve_lt(Y[row]) for row in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            Z[i][j] = Z[j][i] = 0.5 * (Z[i][j] + Z[j][i])
    if n == 1:
        return Z[0][0]
    for _ in range(80):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = Z[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-13:
                    continue
                app, aqq = Z[p][p], Z[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                Z[p][p], Z[q][q], Z[p][q], Z[q][p] = app - t * apq, aqq + t * apq, 0.0, 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = Z[r][p], Z[r][q]
                        Z[r][p] = Z[p][r] = c * arp - s * arq
                        Z[r][q] = Z[q][r] = s * arp + c * arq
        if max_off < 1e-13:
            break
    return max(Z[i][i] for i in range(n))


def squarefree_divisors(n, spf, max_d):
    pfs, x = [], n
    while x > 1:
        p = spf[x]
        pfs.append(p)
        while x % p == 0:
            x //= p
    divs = [(1, 1)]
    for p in pfs:
        divs.extend([(d * p, -m) for d, m in divs if d * p <= max_d])
    return divs


def run_suite7(is_p, spf, lam, primes):
    print("=== SUITE 7: Reflected Maynard-Tao finite-dimensional examples ===")
    # 7.1 Delta_2 benchmark M_2^{Delta_2} = 1.38593328
    basis = []
    for s in range(9):
        for a in range(s // 2 + 1):
            b = s - a
            p = {((a, b), 0): 1}
            if a != b:
                p[((b, a), 0)] = 1
            basis.append(p)
    int_b = []
    for p in basis:
        ip = defaultdict(Q)
        for ((a, b), _), coeff in p.items():
            ip[((b,), a + 1)] += Q(coeff, a + 1)
        int_b.append(ip)
    d2 = len(basis)
    I2, J2 = [[0.0] * d2 for _ in range(d2)], [[0.0] * d2 for _ in range(d2)]
    for i in range(d2):
        for j in range(i, d2):
            I2[i][j] = I2[j][i] = poly_inner_float(basis[i], basis[j])
            J2[i][j] = J2[j][i] = 2.0 * float(poly_inner_exact(int_b[i], int_b[j]))
    M2_d2 = max_generalized_eig(J2, I2)
    assert abs(M2_d2 - 1.38593328) < 1e-6

    # 7.2 Exact rational P_{0,2}
    P02 = {((1, 1, 0, 0), 4): Q(1, 24), ((0, 0, 1, 1), 4): Q(1, 24)}
    F02 = P02
    for v in range(4):
        F02 = diff_poly(F02, v)
    I_F02 = poly_inner_exact(F02, F02)
    J1_p = restrict_zero(diff_poly(diff_poly(diff_poly(P02, 1), 2), 3), (0,))
    Km_p = restrict_zero(diff_poly(diff_poly(P02, 2), 3), (0, 1))
    Kc_p = restrict_zero(diff_poly(diff_poly(P02, 1), 3), (0, 2))
    assert I_F02 == Q(1, 4032) and 4 * poly_inner_exact(J1_p, J1_p) / I_F02 == Q(16, 45)
    assert poly_inner_exact(Kc_p, Kc_p) == 0 and poly_inner_exact(Km_p, Km_p) / I_F02 == Q(2, 75)

    # 7.3 B_k zero-cross ideal for k=2 (deg<=5) and k=3 (deg<=3) vs unconstrained S_6 M_6
    def solve_Bk_ideal(k, max_deg_Q):
        m, max_tot = 2 * k, max_deg_Q + 2 * (k - 1)
        pairs = sorted((a, s - a) for s in range(max_tot + 1) for a in range(s // 2 + 1))
        orbits = []
        def rec(idx, start_p, rem, cur):
            if idx == k:
                if cur[1][0] >= 1:
                    orbits.append(tuple(x for ab in cur for x in ab))
                return
            for pi in range(start_p, len(pairs)):
                a, b = pairs[pi]
                if a + b > rem or (idx == 1 and a == 0):
                    continue
                cur.append((a, b))
                rec(idx + 1, pi, rem - a - b, cur)
                cur.pop()
        rec(0, 0, max_tot, [])
        dim = len(orbits)
        F_sym, F_rep, J1_s = [], [], []
        for orb in orbits:
            ps = [(orb[2 * i], orb[2 * i + 1]) for i in range(k)]
            members = list({
                tuple(x for idx, p_i in enumerate(perm) for x in ((ps[p_i][1], ps[p_i][0]) if (mask >> idx) & 1 else ps[p_i]))
                for perm in itertools.permutations(range(k)) for mask in range(1 << k)
            })
            P_sym = {(e, m): 1 for e in members}
            assert len(restrict_zero(P_sym, (0, 2))) == 0 and len(restrict_zero(P_sym, (0, 3))) == 0
            Fs, Fr, J1 = P_sym, {(orb, m): len(members)}, P_sym
            for v in range(m):
                Fs = diff_poly(Fs, v)
                Fr = diff_poly(Fr, v)
            for v in range(1, m):
                J1 = diff_poly(J1, v)
            F_sym.append(Fs); F_rep.append(Fr); J1_s.append(restrict_zero(J1, (0,)))
        Im, Jm = [[0.0] * dim for _ in range(dim)], [[0.0] * dim for _ in range(dim)]
        for i in range(dim):
            for j in range(i, dim):
                Im[i][j] = Im[j][i] = poly_inner_float(F_rep[i], F_sym[j])
                Jm[i][j] = Jm[j][i] = m * poly_inner_float(J1_s[i], J1_s[j])
        return dim, max_generalized_eig(Jm, Im)

    k2_d5_dim, k2_d5_M = solve_Bk_ideal(2, 5)
    assert k2_d5_dim == 43 and 1.212 < k2_d5_M < 1.213 < 2.0

    # Unconstrained S_6 M_6 (deg<=3) vs constrained I_cross^(3) (deg<=3)
    parts = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)]
    Fs6, Fr6, J6 = [], [], []
    for lp in parts:
        e0 = list(lp) + [0] * (6 - len(lp))
        perms = list(set(itertools.permutations(e0)))
        Fs6.append({(e, 0): 1 for e in perms})
        Fr6.append({(tuple(e0), 0): len(perms)})
        j1 = defaultdict(Q)
        for e in perms:
            j1[(e[1:], e[0] + 1)] += Q(1, e[0] + 1)
        J6.append({kk: float(vv) for kk, vv in j1.items()})
    I6, J6m = [[0.0] * 7 for _ in range(7)], [[0.0] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i, 7):
            I6[i][j] = I6[j][i] = poly_inner_float(Fr6[i], Fs6[j])
            J6m[i][j] = J6m[j][i] = 6.0 * poly_inner_float(J6[i], J6[j])
    M6_unc = max_generalized_eig(J6m, I6)
    k3_d3_dim, k3_d3_M = solve_Bk_ideal(3, 3)
    assert M6_unc > 2.135 and k3_d3_dim == 19 and 0.834 < k3_d3_M < 0.836 < 2.0

    # 7.4 Signed Buchstab omega_-(u) numerical samples
    h_st, n_st = 0.002, 4500
    wm_arr = [0.0] * (n_st + 1)
    for idx in range(n_st + 1):
        u = 1.0 + idx * h_st
        if u <= 2.0 + 1e-12:
            wm_arr[idx] = -1.0 / u
        else:
            ilag = idx - 500
            wm_arr[idx] = ((u - h_st) * wm_arr[idx - 1] - 0.5 * h_st * (wm_arr[ilag] + wm_arr[ilag - 1])) / u
    assert abs(wm_arr[2500]) < 5e-4 and abs(wm_arr[4000]) < 1e-6

    # 7.5 k=3 mod-15 admissibility (15/15 even classes mod 30) & real-even finite weight trials
    for r30 in range(0, 30, 2):
        r15 = r30 % 15
        cand = ((0, 2, 6) if (r15 % 5 in (0, 1, 4)) else (0, 2, 12)) if (r15 % 3 == 0) else ((0, 6, 18) if (r15 % 5 not in (1, 4)) else (0, 6, 12))
        for p in (2, 3, 5):
            assert len({(-h) % p for h in cand} | {(r30 - h) % p for h in cand}) < p

    cross_rows = []
    for N in (40014, 60666, 60668, 200002, 200004):
        h = 2 if (N % 3 == 0) else 6
        R = int(N ** 0.35)
        logR, lo, hi = math.log(R), N // 3 + 1, (2 * N) // 3 - 1
        rng = random.Random(20261225 + N)
        f_flip = [1 if is_p[x] else 0 for x in range(N)]
        for p in primes:
            if 2 * p >= N:
                break
            if is_p[N - p]:
                f_flip[p], f_flip[N - p] = (2, 0) if rng.random() < 0.5 else (0, 2)
        if is_p[N // 2]:
            f_flip[N // 2] = 0
        Q_al = 7 if N <= 70000 else 11
        rough = [m != N // 2 and spf[m] > Q_al for m in range(N)]
        S_alpha, bs = [0] * N, max(1, N // 8)
        rho = [0.0] * N
        for b in range(8):
            bl, bh = max(2, b * bs), N if b == 7 else (b + 1) * bs
            dens = min(0.495, sum(is_p[bl:bh]) / max(1, sum(rough[bl:bh])))
            for x in range(bl, bh):
                rho[x] = dens
        for m in range(2, N // 2):
            n = N - m
            if rough[m] and rough[n]:
                rm, rn = rho[m], rho[n]
                if rm + rn > 0.99:
                    sc = 0.99 / (rm + rn); rm *= sc; rn *= sc
                u = rng.random()
                if u < rm: S_alpha[m] = 1
                elif u < rm + rn: S_alpha[n] = 1
            elif rough[m] and rng.random() < rho[m]: S_alpha[m] = 1
            elif rough[n] and rng.random() < rho[n]: S_alpha[n] = 1

        for coprime_mode in ((False, True) if N in (40014, 60666, 200004) else (False,)):
            cross_sym_t = cross_sym_sa = match_sym_sa = cross_p02_t = 0.0
            sum_true = sum_sa = diff_true = diff_sa = 0.0
            s1_t = s2_t = s1_sa = s2_sa = 0.0
            for mv in range(lo if lo % 2 == 1 else lo + 1, hi + 1, 2):
                f1, f2, f3, f4 = mv, N - mv, mv + h, N - mv - h
                if f4 <= R or f3 >= N:
                    continue
                dl = [[(d, md, math.log(d) / logR) for d, md in squarefree_divisors(fv, spf, R)] for fv in (f1, f2, f3, f4)]
                s_sym = s_p02 = 0.0
                for d1, m1, t1 in dl[0]:
                    r1 = R // d1
                    for d2, m2, t2 in dl[1]:
                        if d2 > r1 or (coprime_mode and math.gcd(d1, d2) > 1): continue
                        d12, t12, m12, p12 = d1 * d2, t1 + t2, m1 * m2, t1 * t2
                        r12 = R // d12
                        for d3, m3, t3 in dl[2]:
                            if d3 > r12 or (coprime_mode and math.gcd(d12, d3) > 1): continue
                            d123, t123, m123 = d12 * d3, t12 + t3, m12 * m3
                            r123 = R // d123
                            for d4, m4, t4 in dl[3]:
                                if d4 > r123 or (coprime_mode and math.gcd(d123, d4) > 1): continue
                                sig = t123 + t4
                                if sig < 1.0:
                                    u = 1.0 - sig
                                    u4 = (u * u * u * u) / 24.0
                                    sgn = m123 * m4
                                    s_sym += sgn * u4
                                    s_p02 += sgn * (p12 + t3 * t4) * u4
                ws, wp = s_sym * s_sym, s_p02 * s_p02
                p1, p2, p3, p4 = is_p[f1], is_p[f2], is_p[f3], is_p[f4]
                n_cr = p1 * p3 + p2 * p4 + p1 * p4 + p2 * p3
                if n_cr > 0:
                    assert wp == 0.0
                cross_sym_t += ws * n_cr
                cross_p02_t += wp * n_cr
                s1_t += wp
                s2_t += wp * (p1 + p2 + p3 + p4)
                a1, a2, a3, a4 = S_alpha[f1], S_alpha[f2], S_alpha[f3], S_alpha[f4]
                # (1,4),(2,3) have sums N-h,N+h. The other pairings
                # (1,3),(2,4) have fixed separation h.
                sum_true += ws * (p1*p4 + p2*p3)
                sum_sa += ws * (a1*a4 + a2*a3)
                diff_true += ws * (p1*p3 + p2*p4)
                diff_sa += ws * (a1*a3 + a2*a4)
                match_sym_sa += ws * (a1 * a2 + a3 * a4)
                cross_sym_sa += ws * (a1 * a3 + a2 * a4 + a1 * a4 + a2 * a3)
                s1_sa += wp
                s2_sa += wp * (a1 + a2 + a3 + a4)
            assert cross_p02_t == 0.0 and match_sym_sa == 0.0 and cross_sym_sa > 0.90 * cross_sym_t
            assert abs((s2_sa / s1_sa) - (s2_t / s1_t)) < 0.05
            assert sum_true > 0 and diff_true > 0
            assert math.isclose(sum_true + diff_true, cross_sym_t, rel_tol=1e-10)
            assert math.isclose(sum_sa + diff_sa, cross_sym_sa, rel_tol=1e-10)
            row = (N, coprime_mode, sum_sa/sum_true, diff_sa/diff_true,
                   cross_sym_sa/cross_sym_t, s2_sa/s1_sa - s2_t/s1_t)
            cross_rows.append(row)
            print(f"  N={N}, pairwise={coprime_mode}, sum={row[2]:.8f}, "
                  f"diff={row[3]:.8f}, total={row[4]:.8f}, single shift={row[5]:+.8f}")
    assert len(cross_rows) == 8
    assert [r[0] for r in cross_rows if r[4] < 1] == [200002]
    for i, lo, hi in ((2, .9601848634, 1.0323208526), (4, .9754515942, 1.0756303889)):
        assert abs(min(r[i] for r in cross_rows)-lo) < 1e-8
        assert abs(max(r[i] for r in cross_rows)-hi) < 1e-8

    print(f"  [PASS] sampled M_2^{{Delta_2}}={M2_d2:.8f}, P_{{0,2}} exact (1/4032, 16/45, 0, 2/75), k=2 deg<=5: {k2_d5_M:.6f} (<2)")
    print(f"  [PASS] approximate k=3 examples: unconstrained S_6={M6_unc:.6f} (>2) -> I_cross^(3)={k3_d3_M:.6f} (<<2); omega_-(9)={wm_arr[4000]:+.2e}")
    print("  [PASS] k=3 mod-15 admissibility (15/15) & eight S_alpha trials: match=0, P02 Cross=0, sums and differences separated")


def main():
    t0 = time.perf_counter()
    grids = build_sieve_grids(DEN, MAX_S)
    ops = make_sieve_ops(grids)
    B_val, Bs_val = build_buchstab_tables(1000, 14)

    run_suite1(grids, ops, B_val, Bs_val)
    run_suite2(ops)
    run_suite3(ops, B_val, Bs_val)
    run_suite4(ops, B_val, Bs_val)
    S6_cert, chen6_cert = run_suite5(grids, ops)
    is_p, spf, om, lam, _, primes = sieve_tables(200010)
    run_suite6(is_p, spf, om, lam)
    run_suite7(is_p, spf, lam, primes)

    elapsed = time.perf_counter() - t0
    assert S6_cert >= Q('3.15207943') and chen6_cert >= Q('.871578')
    print(f"SV-81: 7 finite suites passed. Conditional fixed-window cost >= .871578. Elapsed {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
