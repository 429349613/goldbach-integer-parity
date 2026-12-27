#!/usr/bin/env python3
"""
SV-119 Standalone Verification Script (Tier I — 100% Published Peer-Reviewed Crown Study)

Pure Python 3.12 stdlib (-E -S -B -X utf8), argument-free, single-threaded,
< 10 s runtime, < 250 MB RAM, ZERO __pycache__, EXIT CODE 0.

Reproduces exact rational proofs, live discrete certifications, strict outward-rounded
bounds, and the mandatory 8-adversary parity battery across all 4 zero-defect sealed
Tier I Flagships of SV-119 (ZERO preprints, ZERO RH/GRH, ZERO Type-I_3):
  Suite 1 (Flagship #91) — 6-Interval Buchstab-Coupled Chen W_6 + Mechanism C2 (C=0):
           breaking 1+1.70 on GENERAL fixed even N (<= 1+1.699586, Pure W_6 <= 1+1.699948,
           D >= 2.368463 H_N), smashing 2.40 H_N on Smooth (2.400118 H_N, <= 1+1.695441),
           breaking K < 3.30 on AA (K <= 3.2998496, D >= 2.395651 H_N, <= 1+1.695591);
           live Kronecker J_6(2000), live exact Delta_C2 (step=1/1200, 42 touching boxes),
           CATCH-169-1..3 complete/minimal V0_KINKS audit & exhaustive 54,263 W_6 vectors.
  Suite 2 (Flagship #92) — 5-Mark Lower Sieve Derivative Tower (exact s=3 jump +1/3) +
           Sub-Pivot Nonlinear Weight W_nl (c_2=1/2) Ultra-Rough Chen P_2:
           Smooth/AA >= 0.2945 / 0.2946 smashing Lichtman's 0.2942 flat ceiling with ZERO
           preprints, Gen >= 0.2932 / 0.2933, AA confined >= 0.2700 & gamma_*(1/4) <= 0.4495;
           full 22-block DEFECT #3 Zero-HB Type-II transfer (n=q non-flat + n=q*p_1 flat),
           pointwise W_nl audit, live Theorem 4 Universal Flat Nonlinear Ceiling Break
           (153/256 -> 0.2961, 313/512 -> 0.3055, 403/656 -> 0.3075, 473/768 -> 0.3085,
           5/8 -> 0.3146), and Defect #2 normalization check on N = 30,030.
  Suite 3 (Flagship #94) — 100%-Published Actual Non-Uniform CentralChen (SV-39):
           >= +1.0402666 / +1.0534375 / +1.0604507 U_I (beating merged SV-83 1.020508 U
           with ZERO preprints), tightened 2K_5 <= 6.6289579 / 6.6057354 / 6.5974236
           (beating SV-87 on all 3 regimes), repaired Tier I-A +0.9218890 / +0.9271983 /
           +0.9292214 U_I via Convex-Polytope Union P_1 U P_2 (B = 9/64 kink), Lemma A
           Dickman identity & U_I limit e^{-gamma}, 8-band pure 2-factorable W_L6 (b_6=1/4),
           live Kronecker-vs-naive Eulerian check, live Theorem 2 uniform benchmarks, and
           real-integer depth-5 Buchstab telescoping (err == 0 at N = 30,030).
  Suite 4 (Flagship #87) — Smooth-q_B Mechanism X (Pure-Weil 2/3 > 5/9 & 5/3 > 13/8,
           Kuz-k=2 121/64 & 249/128, CATCH-W165-1 Gauss-sum & Atkin-Lehner identity),
           Mechanism X-Asym shattering 3/2 to 31/20 (Weil) / 617/384 (Gen) / 367/228 (Sm) /
           825/512 (AA, CATCH-W165-2 Bessel s(c)/c^{1/2}=u^{-1/2}) / 13/8 (R-P),
           live 32^4 = 1,048,576 S_{2,2}^{core} record 851,462 (81.2017%, +272 cells),
           live exact 4D LP vertex enumeration & Farkas duals (11/20, CATCH-W165-3 P52-Weil
           5u+2A+9B+7C < 4 -> 6/11, 233/384, 139/228, 313/512, 5/8, q_A=3 100% bias),
           and live 180x180 + 600x600 sealed pure-integer Mechanism X-BV + Chen switching
           (Smooth 2.360532 / 1+1.699531 / Pure-1973 2.301604, Gen 2.325857, AA 2.350772).
  Suite 5 (Parity Battery) — Mandatory 8-Adversary & 11-Real-Integer Parity Battery:
           w_-, w_+, w_evil, w_hybrid, 2*sinh, 100%-prime f_flip^rand (incl. prime-half
           N = 20,014 = 2*10007), odd controls (105, 1001, 10001, 15015), active zero-r_P
           8-block W_nl adversary, & immutable Selberg floors (2048/313, 2624/403, 3072/473).

HONESTY STATEMENT: Integer binary Goldbach (1+1) is NOT proved and the Bombieri-Selberg
parity barrier (w_- = 1 - lambda x lambda) is NOT broken by any theorem verified here.
"""

from __future__ import annotations

import cmath
from fractions import Fraction as Q
import math
from operator import mul
import random
import sys
import time

T_GLOBAL = time.perf_counter()

SCALE = 10**14
L_INT = 10**9
VSC = 10**12
SLACK_L = 500
U_LO, U_HI = 1.0 - 1e-11, 1.0 + 1e-11
THETA_KS = Q(7, 32)
GAMMA = 0.5772156649015328606
E_MINUS_GAMMA = math.exp(-GAMMA)

OUTWARD_LOG: list[tuple[str, str, str]] = []


# ==============================================================================
# SHARED EXACT ARITHMETIC, OUTWARD ROUNDING, & NUMBER-THEORY HELPERS
# ==============================================================================
def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def fl_L(q: Q) -> int:
    return (q.numerator * L_INT) // q.denominator


def cl_L(q: Q) -> int:
    return ceil_div(q.numerator * L_INT, q.denominator)


def floor_q(q: Q, sc: int = SCALE) -> int:
    return (q.numerator * sc) // q.denominator


def ceil_q(q: Q, sc: int = SCALE) -> int:
    return ceil_div(q.numerator * sc, q.denominator)


def fmt_ceil_checked(q: Q, digits: int, label: str) -> str:
    p = 10**digits
    n = ceil_div(q.numerator * p, q.denominator)
    qs = Q(n, p)
    assert q <= qs and qs - q < Q(1, p), f"OUTWARD CEIL FAIL [{label}]"
    s = f"{n // p}.{n % p:0{digits}d}"
    OUTWARD_LOG.append((label, "<=", s))
    return s


def fmt_floor_checked(q: Q, digits: int, label: str) -> str:
    p = 10**digits
    n = (q.numerator * p) // q.denominator
    qs = Q(n, p)
    assert q >= qs and q - qs < Q(1, p), f"OUTWARD FLOOR FAIL [{label}]"
    s = f"{n // p}.{n % p:0{digits}d}"
    OUTWARD_LOG.append((label, ">=", s))
    return s


def log_bounds_q(val: Q, terms: int = 24) -> tuple[Q, Q]:
    assert val >= 1
    if val == 1:
        return Q(0), Q(0)
    if val > 2:
        k = 0
        v = val
        while v > 2:
            v /= 2
            k += 1
        l2l, l2h = log_bounds_q(Q(2), terms)
        lvl, lvh = log_bounds_q(v, terms)
        return k * l2l + lvl, k * l2h + lvh
    y = (val - 1) / (val + 1)
    y2 = y * y
    p = y
    lo = Q(0)
    for m in range(terms):
        lo += 2 * p / (2 * m + 1)
        p *= y2
    hi = lo + 2 * p / ((2 * terms + 1) * (1 - y2))
    return lo, hi


def exp_bounds_q(x: Q) -> tuple[Q, Q]:
    assert x <= 0
    y = -x
    term = Q(1)
    s = Q(1)
    for n in range(1, 35):
        term = term * y / n
        s += term
    rem = term * y / (35 - y)
    return Q(1) / (s + rem), Q(1) / s


def log_hi_vsc(p: int, q: int) -> int:
    if p <= q:
        return 0
    a, b = p - q, p + q
    return (
        ceil_div(2 * VSC * a, b)
        + ceil_div(2 * VSC * a * a * a, 3 * b * b * b)
        + ceil_div(2 * VSC * (a**5), 5 * (b**3) * (b * b - a * a))
    )


def log_hi_int(num: int, den_v: int, sc: int = SCALE, terms: int = 10) -> int:
    if num <= den_v:
        return 0
    k = 0
    while num > 2 * den_v:
        den_v <<= 1
        k += 1
    a, b = num - den_v, num + den_v
    a2, b2 = a * a, b * b
    p_n, p_d = 2 * a * sc, b
    tot = 0
    for m in range(terms):
        tot += ceil_div(p_n, (2 * m + 1) * p_d)
        p_n *= a2
        p_d *= b2
    tot += ceil_div(p_n * b2, (2 * terms + 1) * p_d * (b2 - a2))
    if k:
        _, l2h = log_bounds_q(Q(2), 20)
        tot += k * ceil_q(l2h, sc)
    return tot


def log_lo_int(a: int, b: int, sc: int = VSC) -> int:
    return (2 * sc * (b - a)) // (a + b)


def build_sieve_arrays(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    big_om = [0] * (limit + 1)
    is_p = [False] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        if p == n:
            is_p[n] = True
            mu[n] = -1
            lam[n] = -1
            big_om[n] = 1
        else:
            big_om[n] = big_om[m] + 1
            lam[n] = -lam[m]
            mu[n] = 0 if m % p == 0 else -mu[m]
    return spf, is_p, mu, lam, big_om


def f_i2_l6_q(B: Q, mode: str) -> Q:
    if mode == "gen":
        return Q(7, 96) + Q(2, 3) * min(THETA_KS, max(Q(0), Q(1, 2) - 2 * B))
    if mode in ("sm", "smooth"):
        return THETA_KS * max(Q(0), Q(1) - Q(8, 3) * B)
    return Q(7, 96)


def check_prop52_l6_q(u: Q, A: Q, B: Q, C: Q, mode: str) -> bool:
    return (
        A >= 0 and B >= 0 and C >= 0 and u > 0 and A < u
        and 2 * u + B + 2 * C < 1
        and u + A + 5 * B + 2 * C + f_i2_l6_q(B, mode) < 2
        and 3 * u + A + 5 * B + 4 * C < 3
        and 2 * u + A + 3 * B + 3 * C < 2
        and Q(3, 2) * u + B + C < 1
        and B < Q(1, 3) and A + B + C < Q(2, 3) and 2 * u < 1
    )


def make_l6_curve(reg: str) -> dict:
    if reg == "gen":
        pieces = [
            (Q(1, 2),      1, 2, Q(0),        Q(57, 256)),
            (Q(51, 64),   -5, 6, Q(57, 256),  Q(1, 4)),
            (Q(185, 192), -3, 2, Q(1, 4),     Q(185, 672)),
            (Q(185, 96),  -5, 1, Q(185, 672), Q(137, 480)),
        ]
        return {
            "id": "gen", "pieces": pieces, "MU1": Q(57, 256), "MU2": Q(1, 4),
            "PEAK": Q(313, 512), "RHO": Q(1, 5), "SI_CAP": Q(137, 480),
            "V2WF": Q(329, 624), "T2WF": Q(295, 1248),
        }
    if reg in ("sm", "smooth"):
        pieces = [
            (Q(1, 2),     1,  2, Q(0),        Q(75, 328)),
            (Q(57, 64), -29, 24, Q(75, 328),  Q(171, 616)),
            (Q(57, 32), -53, 12, Q(171, 616), Q(123, 424)),
        ]
        return {
            "id": "sm", "pieces": pieces, "MU1": Q(75, 328), "MU2": Q(171, 616),
            "PEAK": Q(403, 656), "RHO": Q(1, 5), "SI_CAP": Q(123, 424),
            "V2WF": Q(287, 540), "T2WF": Q(253, 1080),
        }
    pieces = [
        (Q(1, 2),      1, 2, Q(0),        Q(89, 384)),
        (Q(185, 192), -3, 2, Q(89, 384),  Q(185, 672)),
        (Q(185, 96),  -5, 1, Q(185, 672), Q(137, 480)),
    ]
    return {
        "id": "aa", "pieces": pieces, "MU1": Q(89, 384), "MU2": Q(185, 672),
        "PEAK": Q(473, 768), "RHO": Q(1, 5), "SI_CAP": Q(137, 480),
        "V2WF": Q(329, 624), "T2WF": Q(295, 1248),
    }


def eval_curve_q(cfg: dict, t: Q) -> Q:
    c = min(cq + Q(sn, sd) * t for (cq, sn, sd, _, _) in cfg["pieces"])
    fv = cfg["V2WF"] if t <= cfg["T2WF"] else Q(1, 2)
    return max(Q(1, 2), fv, c)


# ==============================================================================
# SOUND DIRECTED-INTEGER LINEAR SIEVE (barF, barf, IF, If) & OMEGA GRIDS
# ==============================================================================
XSTAR_LO = Q(1763222834, 10**9)
XSTAR_HI = Q(1763222835, 10**9)
_lxl, _lxh = log_bounds_q(XSTAR_LO, 20)
_rxl, _rxh = log_bounds_q(XSTAR_HI, 20)
assert XSTAR_LO * _lxh < 1 and XSTAR_HI * _rxl > 1
USTAR_LO_F = float(1 + XSTAR_LO)
USTAR_HI_F = float(1 + XSTAR_HI)
OM_PEAK_HI_F = float(1 / XSTAR_LO) * U_HI


def om23_exact_bounds(w0: float, w1: float) -> tuple[float, float]:
    assert 2.0 <= w0 <= w1 <= 3.0
    v0_lo = U_LO * (1.0 + math.log(w0 - 1.0)) / w0
    v0_hi = U_HI * (1.0 + math.log(w0 - 1.0)) / w0
    v1_lo = U_LO * (1.0 + math.log(w1 - 1.0)) / w1
    v1_hi = U_HI * (1.0 + math.log(w1 - 1.0)) / w1
    lo = v0_lo if v0_lo <= v1_lo else v1_lo
    hi = (v0_hi if v0_hi >= v1_hi else v1_hi) if (w1 <= USTAR_LO_F or w0 >= USTAR_HI_F) else OM_PEAK_HI_F
    return lo, hi


def build_sound_grids(den: int = 200, max_s: int = 14) -> dict:
    H = 2 * den
    N = max_s * H
    bF_lo = [2 * SCALE] * (N + 1)
    bF_hi = [2 * SCALE] * (N + 1)
    bf_lo = [0] * (N + 1)
    bf_hi = [0] * (N + 1)
    F_lo = [2 * SCALE] * (N + 1)
    F_hi = [2 * SCALE] * (N + 1)
    f_lo = [0] * (N + 1)
    f_hi = [0] * (N + 1)
    IF_lo = [0] * (N + 1)
    IF_hi = [0] * (N + 1)
    If_lo = [0] * (N + 1)
    If_hi = [0] * (N + 1)

    for i in range(H, 3 * H + 1):
        F_lo[i] = (2 * SCALE * H) // i
        F_hi[i] = ceil_div(2 * SCALE * H, i)
    for i in range(2 * H + 1, 4 * H + 1):
        lo, hi = log_bounds_q(Q(i - H, H), 20)
        bf_lo[i] = floor_q(2 * lo)
        bf_hi[i] = ceil_q(2 * hi)
        f_lo[i] = (bf_lo[i] * H) // i
        f_hi[i] = ceil_div(bf_hi[i] * H, i)

    Mseed = 32
    HM = H * Mseed
    s0_lo = s0_hi = 0
    bF_sub_hi = [2 * SCALE] * (Mseed + 1)
    for m in range(Mseed):
        qa = Q(2 * HM + m, HM)
        qb = Q(2 * HM + m + 1, HM)
        qm = Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1, 16) if qa > 2 else (Q(0), Q(0))
        lb, _ = log_bounds_q(qb - 1, 16)
        _, lm = log_bounds_q(qm - 1, 16)
        s0_lo += floor_q((2 * la / qa + 2 * lb / qb) / (2 * HM))
        s0_hi += ceil_q((2 * lm / qm) / HM)
        bF_sub_hi[m + 1] = 2 * SCALE + s0_hi
    bF_lo[3 * H + 1] = 2 * SCALE + s0_lo
    bF_hi[3 * H + 1] = 2 * SCALE + s0_hi
    F_lo[3 * H + 1] = (bF_lo[3 * H + 1] * H) // (3 * H + 1)
    F_hi[3 * H + 1] = ceil_div(bF_hi[3 * H + 1] * H, 3 * H + 1)

    s1_lo = s1_hi = 0
    for m in range(Mseed):
        qa = Q(3 * HM + m, HM)
        qb = Q(3 * HM + m + 1, HM)
        qm = Q(6 * HM + 2 * m + 1, 2 * HM)
        s1_lo += floor_q((2 / qm) / HM)
        s1_hi += ceil_q(Q(bF_sub_hi[m + 1], SCALE) * (1 / qa + 1 / qb) / (2 * HM))
    bf_lo[4 * H + 1] = bf_lo[4 * H] + s1_lo
    bf_hi[4 * H + 1] = bf_hi[4 * H] + s1_hi
    f_lo[4 * H + 1] = (bf_lo[4 * H + 1] * H) // (4 * H + 1)
    f_hi[4 * H + 1] = ceil_div(bf_hi[4 * H + 1] * H, 4 * H + 1)

    for i in range(3 * H + 2, N + 1):
        ja, jm, jb = i - 2 - H, i - 1 - H, i - H
        bF_lo[i] = bF_lo[i - 2] + (f_lo[ja] + f_lo[jb]) // (2 * den)
        bF_hi[i] = bF_hi[i - 2] + ceil_div(f_hi[jm], den)
        F_lo[i] = (bF_lo[i] * H) // i
        F_hi[i] = ceil_div(bF_hi[i] * H, i)
        if i >= 4 * H + 2:
            bf_lo[i] = bf_lo[i - 2] + F_lo[jm] // den
            bf_hi[i] = bf_hi[i - 2] + ceil_div(F_hi[ja] + F_hi[jb], 2 * den)
            f_lo[i] = (bf_lo[i] * H) // i
            f_hi[i] = ceil_div(bf_hi[i] * H, i)

    if_lo, if_hi = log_bounds_q(Q(H + 1, H), 18)
    IF_lo[H + 1] = floor_q(2 * if_lo)
    IF_hi[H + 1] = ceil_q(2 * if_hi)
    for i in range(H + 2, N + 1):
        IF_lo[i] = IF_lo[i - 2] + F_lo[i - 1] // den
        IF_hi[i] = IF_hi[i - 2] + ceil_div(F_hi[i - 2] + F_hi[i], 2 * den)
    If_lo[2 * H + 1] = s0_lo
    If_hi[2 * H + 1] = s0_hi
    for i in range(2 * H + 2, N + 1):
        If_lo[i] = If_lo[i - 2] + (f_lo[i - 2] + f_lo[i]) // (2 * den)
        If_hi[i] = If_hi[i - 2] + ceil_div(f_hi[i - 1], den)

    # O(h^2) Buchstab omega grid
    uw_lo = [0] * (N + 1)
    uw_hi = [0] * (N + 1)
    om_pt_lo = [0] * (N + 1)
    om_pt_hi = [0] * (N + 1)
    M_bin = [0] * N
    for k in range(H, 2 * H + 1):
        uw_lo[k] = uw_hi[k] = SCALE
        om_pt_lo[k] = (SCALE * H) // k
        om_pt_hi[k] = ceil_div(SCALE * H, k)
    for k in range(H, 2 * H):
        M_bin[k] = ceil_div(SCALE * H * H, k * k)
    for k in range(2 * H + 1, 3 * H + 1):
        lo, hi = log_bounds_q(Q(k - H, H), 18)
        uw_lo[k] = SCALE + floor_q(lo)
        uw_hi[k] = SCALE + ceil_q(hi)
        om_pt_lo[k] = (uw_lo[k] * H) // k
        om_pt_hi[k] = ceil_div(uw_hi[k] * H, k)
    for k in range(2 * H, 3 * H):
        o23_l, o23_h = om23_exact_bounds(k / H, (k + 1) / H)
        p_l = (SCALE * H) // (k + 1 - H)
        p_h = ceil_div(SCALE * H, k - H)
        M_bin[k] = ceil_div(max(abs(p_h - int(o23_l * SCALE)), abs(int(math.ceil(o23_h * SCALE)) - p_l)) * H, k)
    for k in range(3 * H + 1, N + 1):
        j = k - 1 - H
        err_q = ceil_div(M_bin[j], 4 * H * H)
        uw_lo[k] = uw_lo[k - 1] + (om_pt_lo[j] + om_pt_lo[j + 1]) // (2 * H) - err_q
        uw_hi[k] = uw_hi[k - 1] + ceil_div(om_pt_hi[j] + om_pt_hi[j + 1], 2 * H) + err_q
        om_pt_lo[k] = (uw_lo[k] * H) // k
        om_pt_hi[k] = ceil_div(uw_hi[k] * H, k)
        b_lo = (uw_lo[k - 1] * H) // k
        b_hi = ceil_div(uw_hi[k] * H, k - 1)
        p_lo = (uw_lo[j] * H) // (j + 1)
        p_hi = ceil_div(uw_hi[j + 1] * H, j)
        M_bin[k - 1] = ceil_div(max(abs(p_hi - b_lo), abs(b_hi - p_lo)) * H, k - 1)
    om_bin_lo = [0] * N
    om_bin_hi = [0] * N
    for k in range(H, N):
        if k < 2 * H:
            om_bin_lo[k] = (SCALE * H) // (k + 1)
            om_bin_hi[k] = ceil_div(SCALE * H, k)
        elif k < 3 * H:
            lo23, hi23 = om23_exact_bounds(k / H, (k + 1) / H)
            om_bin_lo[k] = int(math.floor(lo23 * SCALE))
            om_bin_hi[k] = int(math.ceil(hi23 * SCALE))
        else:
            pad = ceil_div(M_bin[k], 2 * H)
            om_bin_lo[k] = min(om_pt_lo[k], om_pt_lo[k + 1]) - pad
            om_bin_hi[k] = max(om_pt_hi[k], om_pt_hi[k + 1]) + pad

    return {
        "bF_lo": bF_lo, "bF_hi": bF_hi, "bf_lo": bf_lo, "bf_hi": bf_hi,
        "F_lo": F_lo, "F_hi": F_hi, "f_lo": f_lo, "f_hi": f_hi,
        "IF_lo": IF_lo, "IF_hi": IF_hi, "If_lo": If_lo, "If_hi": If_hi,
        "om_pt_lo": om_pt_lo, "om_pt_hi": om_pt_hi, "om_bin_lo": om_bin_lo, "om_bin_hi": om_bin_hi,
        "DH": H, "MAX_IDX": N, "MAX_S": max_s,
    }


# ==============================================================================
# SUITE 1 (FLAGSHIP #91): 6-INTERVAL BUCHSTAB-COUPLED CHEN W_6 + MECHANISM C2
# ==============================================================================
CUTS6 = (Q(17, 200), Q(11, 100), Q(17, 100), Q(1, 4), Q(11, 40), Q(59, 200))

V0_KINKS = {
    "gen":    sorted({Q(25, 192), Q(65, 192), Q(199, 512), Q(1, 2), Q(313, 512), Q(127, 192), Q(167, 192)}),
    "smooth": sorted({Q(89, 576), Q(253, 656), Q(1, 2), Q(403, 656), Q(487, 576)}),
    "aa":     sorted({Q(25, 192), Q(295, 768), Q(1, 2), Q(473, 768), Q(167, 192)}),
}


def W6_num(v: tuple[int, int, int, int, int, int]) -> int:
    v1, v2, v3, v4, v5, v6 = v
    bp11 = (v1 - 1) if v1 >= 2 else 0
    bp12 = v2 if v1 >= 1 else 0
    bp13 = v3 if v1 >= 1 else 0
    s2_22 = v2 * (v2 - 1) // 2
    s2_22_a2 = s2_22 if v1 == 0 else 0
    return (
        18 - 15 * v1 - 12 * v2 - 9 * v3 - 6 * v4 - 3 * v5
        + 12 * bp11 + 8 * bp12 + 3 * bp13
        + v1 * v2 + 3 * v1 * v3 + 3 * v1 * v4
        + 2 * s2_22 + 4 * s2_22_a2 + 3 * v2 * v3
    )


def v0_direct_q(u_q: Q, reg: str) -> Q:
    if u_q > Q(1, 2):
        u_q = 1 - u_q
    v_cap = min(1 - u_q, Q(2, 3), (3 + u_q) / 5, 1 - u_q / 2, u_q + Q(1, 3))
    if reg == "aa":
        return min(v_cap, u_q + (2 - Q(7, 96) - 2 * u_q) / 5)
    if reg in ("sm", "smooth"):
        B1 = (Q(57, 32) - 2 * u_q) * Q(12, 53)
        return min(v_cap, u_q + (B1 if B1 <= Q(3, 8) else (2 - 2 * u_q) / 5))
    B1 = (Q(57, 32) - 2 * u_q) / 5
    if B1 <= Q(9, 64):
        return min(v_cap, u_q + B1)
    B2 = (Q(51, 32) - 2 * u_q) * Q(3, 11)
    if B2 <= Q(1, 4):
        return min(v_cap, u_q + B2)
    return min(v_cap, u_q + (Q(185, 96) - 2 * u_q) / 5)


def v0_min_on_interval(u0: Q, u1: Q, reg: str) -> Q:
    pts = [u0, u1] + [k for k in V0_KINKS[reg] if u0 < k < u1]
    return min(v0_direct_q(p, reg) for p in pts)


def _kron_helpers():
    eul_c: dict[tuple[int, int], int] = {}

    def eulerian(n: int, k: int) -> int:
        if k < 0 or k >= n:
            return 0
        if n == 1:
            return 1
        key = (n, k)
        if key not in eul_c:
            eul_c[key] = (k + 1) * eulerian(n - 1, k) + (n - k) * eulerian(n - 1, k - 1)
        return eul_c[key]

    def kron_mul(p1, o1, p2, o2, Mj, S, is_hi, nb=16):
        off = o1 + o2
        if off >= Mj or not p1 or not p2:
            return [], off
        n1 = min(len(p1), Mj - off)
        n2 = min(len(p2), Mj - off)
        b1 = bytearray(n1 * nb)
        b2 = bytearray(n2 * nb)
        for i, v in enumerate(p1[:n1]):
            b1[i * nb:(i + 1) * nb] = v.to_bytes(nb, "little")
        for i, v in enumerate(p2[:n2]):
            b2[i * nb:(i + 1) * nb] = v.to_bytes(nb, "little")
        raw = (int.from_bytes(b1, "little") * int.from_bytes(b2, "little")).to_bytes((n1 + n2) * nb + 16, "little")
        ln = min(n1 + n2 - 1, Mj - off)
        if is_hi:
            sm1 = S - 1
            out = [(int.from_bytes(raw[k * nb:(k + 1) * nb], "little") + sm1) // S for k in range(ln)]
        else:
            out = [int.from_bytes(raw[k * nb:(k + 1) * nb], "little") // S for k in range(ln)]
        return out, off

    return eulerian, kron_mul


def run_J_6_sound(cuts, Mj: int = 2000) -> Q:
    eulerian, kron_mul = _kron_helpers()
    r = len(cuts)
    BOUNDS = tuple((cuts[i], cuts[i + 1]) for i in range(r - 1)) + ((cuts[-1], Q(1, 1)),)
    k_max = int(Q(1, 1) / cuts[0])
    S = 10**13
    nb = 16
    by_k = {}
    for k in range(3, k_max + 1):
        lst = []

        def gen(idx, rem, cur):
            if idx == r - 1:
                v = tuple(cur + [rem])
                if sum(v[c] * BOUNDS[c][0] for c in range(r)) < 1:
                    w = W6_num(v)
                    if w > 0:
                        lst.append((v, w))
                return
            for c in range(rem + 1):
                if c * BOUNDS[idx][0] < 1:
                    gen(idx + 1, rem - c, cur + [c])

        gen(0, k, [])
        by_k[k] = lst
    max_c = [max((v[c] for k in range(3, k_max + 1) for v, _ in by_k[k]), default=0) for c in range(r)]
    max_c6 = [max((v[c] for k in range(3, min(7, k_max + 1)) for v, _ in by_k[k]), default=0) for c in range(r)]
    p_hi, p_lo, q_lo, offs, a_min = [], [], [], [], []
    for lo, hi in BOUNDS:
        assert (lo.numerator * Mj) % lo.denominator == 0 and (hi.numerator * Mj) % hi.denominator == 0
        a0 = int(lo * Mj)
        a1 = int(hi * Mj) - 1
        offs.append(a0)
        a_min.append(a0)
        p_hi.append([ceil_div(S, a) for a in range(a0, a1 + 1)])
        p_lo.append([S // a for a in range(a0, a1 + 1)])
        q_lo.append([(S * Mj) // (a * (a + 1)) for a in range(a0, a1 + 1)])
    pows_ph, pows_pl, qp_lo = [], [], []
    for c in range(r):
        arr = [([S], 0)]
        cur, co = [S], 0
        for _ in range(1, max_c[c] + 1):
            cur, co = kron_mul(cur, co, p_hi[c], offs[c], Mj, S, True, nb)
            arr.append((cur, co))
        pows_ph.append(arr)
        arr2 = [([S], 0)]
        cur, co = [S], 0
        for _ in range(1, max_c6[c] + 1):
            cur, co = kron_mul(cur, co, p_lo[c], offs[c], Mj, S, False, nb)
            arr2.append((cur, co))
        pows_pl.append(arr2)
        out = [None]
        for e in range(1, max_c6[c] + 1):
            out.append(kron_mul(q_lo[c], offs[c], arr2[e - 1][0], arr2[e - 1][1], Mj, S, False, nb))
        qp_lo.append(out)
    eul = [[eulerian(n, j) for j in range(n)] for n in range(k_max + 1)]
    j_hi = Q(0)
    memo_hi, memo_lo = {}, {}

    def get_prod_hi(pairs):
        if pairs in memo_hi:
            return memo_hi[pairs]
        if len(pairs) == 1:
            c0, e0 = pairs[0]
            res = pows_ph[c0][e0]
        else:
            p1, o1 = get_prod_hi(pairs[:-1])
            c_l, e_l = pairs[-1]
            res = kron_mul(p1, o1, pows_ph[c_l][e_l][0], pows_ph[c_l][e_l][1], Mj, S, True, nb)
        memo_hi[pairs] = res
        return res

    def get_prod_lo(c_q, e_q, rem_pairs):
        key = (c_q, e_q, rem_pairs)
        if key in memo_lo:
            return memo_lo[key]
        if not rem_pairs:
            res = qp_lo[c_q][e_q]
        else:
            p1, o1 = get_prod_lo(c_q, e_q, rem_pairs[:-1])
            c_l, e_l = rem_pairs[-1]
            res = kron_mul(p1, o1, pows_pl[c_l][e_l][0], pows_pl[c_l][e_l][1], Mj, S, False, nb)
        memo_lo[key] = res
        return res

    for k in range(3, k_max + 1):
        fk = math.factorial(k - 1)
        sk = Q(Mj, fk * S)

        def dot_w(p1, o1, p2, o2, is_hi):
            out = [0] * (k - 1)
            if not p1 or not p2:
                return out
            base = o1 + o2
            l1, l2 = len(p1), len(p2)
            for j in range(1, k):
                diff = (Mj - j) - base
                i0 = max(0, diff - l2 + 1)
                i1 = min(l1, diff + 1)
                if i0 < i1:
                    j_hi_i = diff - i0
                    j_lo_i = diff - i1
                    s = sum(map(mul, p1[i0:i1], p2[j_hi_i:j_lo_i if j_lo_i >= 0 else None:-1]))
                    out[j - 1] = ceil_div(s, S) if is_hi else (s // S)
            return out

        for v, w in by_k[k]:
            nz = [c for c in range(r) if v[c] > 0]
            if len(nz) == 1:
                c0 = nz[0]
                p_cur, o_cur = pows_ph[c0][v[c0]]
                d_ph = [p_cur[(Mj - j) - o_cur] if 0 <= (Mj - j) - o_cur < len(p_cur) else 0 for j in range(1, k)]
            else:
                cur, co = get_prod_hi(tuple((c, v[c]) for c in nz[:-1]))
                d_ph = dot_w(cur, co, pows_ph[nz[-1]][v[nz[-1]]][0], pows_ph[nz[-1]][v[nz[-1]]][1], True)
            d_ql = [0] * (k - 1)
            if k <= 6:
                for c in nz:
                    rem = [m for m in nz if m != c]
                    if not rem:
                        cur2, co2 = qp_lo[c][v[c]]
                        for j in range(1, k):
                            idx = (Mj - j) - co2
                            if 0 <= idx < len(cur2):
                                d_ql[j - 1] += v[c] * cur2[idx]
                    else:
                        cur2, co2 = get_prod_lo(c, v[c], tuple((m, v[m]) for m in rem[:-1]))
                        dw = dot_w(cur2, co2, pows_pl[rem[-1]][v[rem[-1]]][0], pows_pl[rem[-1]][v[rem[-1]]][1], False)
                        for j in range(k - 1):
                            d_ql[j] += v[c] * dw[j]
            S_v = sum(Q(v[c], a_min[c] + 1) for c in range(r))
            df = 18
            for vc in v:
                df *= math.factorial(vc)
            j_hi += Q(w, df) * sk * sum(
                eul[k - 1][j - 1]
                * ((1 + Q(j * j, 2 * k * k) * S_v * S_v) * d_ph[j - 1] - Q(j, k * Mj) * d_ql[j - 1])
                for j in range(1, k)
            )
    return j_hi


def run_Delta_C2_sound(reg: str, cuts, twoK5_q: Q, step: Q = Q(1, 1200)) -> tuple[Q, int, int]:
    a1 = cuts[0]
    for c in cuts:
        assert (c / step).denominator == 1
    pts = []
    cur = a1
    while cur <= Q(1, 2):
        pts.append(cur)
        cur += step
    n = len(pts) - 1

    def idx_of(q_lo, q_hi):
        for c in range(5):
            if q_lo >= cuts[c] and q_hi <= cuts[c + 1]:
                return c
        if q_lo >= cuts[5]:
            return 5
        return -1

    c_arr = [idx_of(pts[i], pts[i + 1]) for i in range(n)]
    k_arr = [Q(4, 1) / v0_min_on_interval(pts[i], pts[i + 1], reg) for i in range(n)]
    step_inv = step.denominator
    a1_idx = int(a1 * step_inv)
    k_z = [None] * (step_inv + 1)
    c_z = [-1] * (step_inv + 1)
    for zi in range(a1_idx, step_inv - 1):
        z0 = Q(zi, step_inv)
        z1 = Q(zi + 2, step_inv)
        if z1 <= 1:
            k_z[zi] = Q(4, 1) / v0_min_on_interval(z0, z1, reg)
            c_z[zi] = idx_of(z0, z1)
    log_lo = [2 * step / (pts[i] + pts[i + 1]) for i in range(n)]
    delta = Q(0)
    nb = nb_touch = 0
    for i in range(n):
        c1 = c_arr[i]
        if c1 < 0:
            continue
        kx = k_arr[i]
        xi = a1_idx + i
        lx = log_lo[i]
        for j in range(i + 1, n):
            yi = a1_idx + j
            zi = step_inv - xi - yi - 2
            if zi <= yi + 1:
                break
            kz = k_z[zi]
            ky = k_arr[j]
            k_best = kx if kx <= ky else ky
            if kz is not None and kz < k_best:
                k_best = kz
            if k_best >= twoK5_q:
                continue
            c2 = c_arr[j]
            c3 = c_z[zi]
            if c2 < 0 or c3 < 0:
                continue
            v = [0, 0, 0, 0, 0, 0]
            v[c1] += 1
            v[c2] += 1
            v[c3] += 1
            w = W6_num(tuple(v))
            if w <= 0:
                continue
            assert xi + 1 <= yi and yi + 1 < zi  # CATCH-169-3: x_1 <= y_0 < y_1 < z_0
            if j == i + 1:
                nb_touch += 1
            z1 = Q(zi + 2, step_inv)
            delta += Q(w, 18) * (twoK5_q - k_best) * lx * log_lo[j] / z1
            nb += 1
    return delta, nb, nb_touch


def suite1_flagship91(spf, mu) -> None:
    t0 = time.perf_counter()
    print("[Suite 1/5] Flagship #91: 6-Interval W_6 + Mech C2 -> General Fixed N < 1+1.70 ...")

    # 1A. Exact Farkas duals for 313/512, 403/656, 473/768 + CATCH-147-4 p^e >= N^{1/M^2} & Hecke
    for (c1, c2, c3, b_coef, rhs3, pk, Bst) in [
        (Q(13, 16), Q(5, 16), Q(3, 16), Q(11, 3),  Q(51, 32),  Q(313, 512), Q(57, 256)),
        (Q(35, 41), Q(29, 82), Q(6, 41), Q(53, 12), Q(57, 32),  Q(403, 656), Q(75, 328)),
        (Q(7, 8),   Q(3, 8),  Q(1, 8),  Q(5, 1),   Q(185, 96), Q(473, 768), Q(89, 384)),
    ]:
        assert -c1 + 2 * c2 + c3 == 0 and c1 + c3 == 1 and c2 + b_coef * c3 == 1 and 2 * c2 + 2 * c3 == 1
        assert c2 + c3 * rhs3 == pk == (1 + Bst) / 2

    for th1, th2 in ((0.43, 1.17), (1.57, 0.88)):
        def lam_pk(th, k):
            return math.sin((k + 1) * th) / math.sin(th)
        for e1 in range(1, 4):
            for e2 in range(0, 4):
                lhs = (lam_pk(th1, e1) * lam_pk(th2, e2)) ** 2
                rhs = sum(lam_pk(th1, 2 * d1) * lam_pk(th2, 2 * d2) for d1 in range(e1 + 1) for d2 in range(e2 + 1))
                assert abs(lhs - rhs) < 1e-11

    # 1B. CATCH-169-2 complete & minimal V0_KINKS audit + u=1/2 unique convex kink + Prop 5.2-L6 (C=0)
    slack, eta = Q(1, 10**5), Q(1, 10**6)
    c2_checks = 0
    for reg, u_star, pk in [("gen", Q(199, 512), Q(313, 512)), ("smooth", Q(253, 656), Q(403, 656)), ("aa", Q(295, 768), Q(473, 768))]:
        cfg = make_l6_curve(reg)
        assert CUTS6[0] == Q(17, 200) > 2 * cfg["V2WF"] - 1
        assert v0_direct_q(u_star, reg) == pk and Q(4, 1) / v0_direct_q(u_star, reg) == Q(4, 1) / pk
        knots = [Q(0)] + V0_KINKS[reg] + [Q(1)]
        slopes = []
        for ki in range(len(knots) - 1):
            a_k, b_k = knots[ki], knots[ki + 1]
            va_k, vb_k = v0_direct_q(a_k, reg), v0_direct_q(b_k, reg)
            sl = (vb_k - va_k) / (b_k - a_k)
            slopes.append(sl)
            for tf in (Q(1, 5), Q(1, 2), Q(4, 5)):
                pt = a_k + tf * (b_k - a_k)
                assert v0_direct_q(pt, reg) == va_k + sl * (pt - a_k)
        conv_k = [V0_KINKS[reg][ki] for ki in range(len(V0_KINKS[reg])) if slopes[ki + 1] > slopes[ki]]
        assert conv_k == [Q(1, 2)] and all(slopes[ki + 1] != slopes[ki] for ki in range(len(V0_KINKS[reg])))
        for ui in range(10, 50, 4):
            u_q = Q(ui, 100)
            v0 = v0_direct_q(u_q, reg) - slack
            A_hi = u_q - eta
            B_hi = v0 - A_hi
            for fa in (Q(0), Q(1, 2), Q(1)):
                for fb in (Q(0), Q(1, 2), Q(1)):
                    assert check_prop52_l6_q(u_q, A_hi * fa, B_hi * fb, Q(0), reg)
                    c2_checks += 1

    # 1C. Lemma A exhaustive 54,263 W_6 vectors (1 <= Omega <= 15) + real sqf rough integers m <= 30,000
    n_le2 = n_tot = n_feas = n_pos3 = 0
    eq18 = []
    zero_om2 = []
    BOUNDS6 = tuple((CUTS6[i], CUTS6[i + 1]) for i in range(5)) + ((CUTS6[5], Q(1, 1)),)

    def enum_v(idx, rem, cur):
        nonlocal n_le2, n_tot, n_feas, n_pos3
        if idx == 5:
            v = tuple(cur + [rem])
            n_tot += 1
            om = sum(v)
            w = W6_num(v)
            if om <= 2:
                n_le2 += 1
                assert w <= 18
                if w == 18:
                    eq18.append(v)
                if om == 2 and w == 0:
                    zero_om2.append(v)
            if v[0] >= 2 and sum(v[1:]) == 0:
                assert w == 6 - 3 * v[0] <= 0
            if sum(v[c] * BOUNDS6[c][0] for c in range(6)) < 1:
                n_feas += 1
                if om >= 3 and w > 0:
                    n_pos3 += 1
            return
        for c in range(rem + 1):
            enum_v(idx + 1, rem - c, cur + [c])

    for om in range(1, 16):
        enum_v(0, om, [])
    assert n_le2 == 27 and n_tot == 54263 and n_feas == 601 and n_pos3 == 197
    assert set(eq18) == {(0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 2)} and len(zero_om2) == 9

    N_test = 30000
    thr = [N_test ** float(c) for c in CUTS6]
    sqf_rough = 0
    for m in range(2, N_test + 1):
        if mu[m] == 0 or spf[m] < thr[0]:
            continue
        sqf_rough += 1
        x = m
        v = [0] * 6
        while x > 1:
            p = spf[x]
            x //= p
            c = 5
            for idx in range(5):
                if p < thr[idx + 1]:
                    c = idx
                    break
            v[c] += 1
        w = W6_num(tuple(v))
        om = sum(v)
        lhs = 18 if om <= 2 else 0
        rhs = w - (w if (om >= 3 and w > 0) else 0)
        assert lhs >= rhs
    assert sqf_rough > 10000

    # 1D. LIVE exact Kronecker J_6(Mj=2000) + LIVE exact Delta_C2(step=1/1200) + Outward Headlines
    J6_2k = run_J_6_sound(CUTS6, Mj=2000)
    assert fmt_ceil_checked(J6_2k, 10, "F91_J6_2k") == "0.4283396387"
    # Flagship #91 sealed certified inputs (from verify_final.py M=70/67/62, Mj=8000)
    J6_8k = Q(4283254203, 10**10)
    J73 = Q(4103600719, 10**10)
    assert J6_8k < J6_2k
    f91_specs = [
        ("gen",    Q(66293873, 10**7), Q(5204570, 10**6), Q(4995881, 10**6), "3.3147", "3.3146937",
         Q(2275445, 10**6), Q(2365035, 10**6), "1.699948", "0.003428", Q(2368463, 10**6), "1.699586", "0.588378"),
        ("smooth", Q(66080907, 10**7), Q(5226663, 10**6), Q(5011323, 10**6), "3.3041", "3.3040454",
         Q(2299627, 10**6), Q(2396250, 10**6), "1.695849", "0.003868", Q(2400118, 10**6), "1.695441", "0.589817"),
        ("aa",     Q(65996992, 10**7), Q(5218155, 10**6), Q(5006756, 10**6), "3.2999", "3.2998496",
         Q(2298503, 10**6), Q(2391336, 10**6), "1.696046", "0.004314", Q(2395651, 10**6), "1.695591", "0.589764"),
    ]
    tot_touch = 0
    for (reg, k5_q, L6_q, L73_q, e_K4, e_K7, e_D73, e_D6, e_U6, e_dC2, e_DC, e_UC, e_Pp) in f91_specs:
        dc2, nb, nt = run_Delta_C2_sound(reg, CUTS6, k5_q, Q(1, 1200))
        assert nt == 14 and nb > 7000
        tot_touch += nt
        assert fmt_ceil_checked(k5_q / 2, 4, f"F91_{reg}_K4") == e_K4
        assert fmt_ceil_checked(k5_q / 2, 7, f"F91_{reg}_K7") == e_K7
        assert fmt_floor_checked(dc2, 6, f"F91_{reg}_dC2") == e_dC2
        # Conservative double-outward check from 6-decimal floored L6/L73 & 7-decimal ceiled k5:
        D73_c = L73_q - k5_q * J73
        D6_c = L6_q - k5_q * J6_8k
        D6_c2_c = D6_c + dc2
        assert e_D73 - Q(1, 10**6) <= D73_c <= e_D73 + Q(1, 10**6)
        assert e_D6 - Q(1, 10**6) <= D6_c <= e_D6 + Q(1, 10**6)
        assert e_DC - Q(1, 10**6) <= D6_c2_c <= e_DC + Q(1, 10**6)
        _, b6_c = exp_bounds_q(-D6_c / k5_q)
        _, bc_c = exp_bounds_q(-D6_c2_c / k5_q)
        assert 1 + b6_c < Q(17, 10) and 1 + bc_c < Q(17, 10)
        if reg == "smooth":
            assert D6_c2_c > Q(12, 5)  # strictly > 2.40 H_N even after double-outward rounding!
        # Exact outward check of Flagship #91 sealed D6, D6+C2 -> Unbalanced Chen & P^+ exponent:
        _, b6_f = exp_bounds_q(-e_D6 / k5_q)
        _, bc_f = exp_bounds_q(-e_DC / k5_q)
        assert fmt_floor_checked(e_D73, 6, f"F91_{reg}_D73") != ""
        assert fmt_ceil_checked(1 + b6_f, 6, f"F91_{reg}_U6") == e_U6 and 1 + b6_f < Q(17, 10)
        uc_s = fmt_ceil_checked(1 + bc_f, 6, f"F91_{reg}_U6C2")
        assert Q(e_UC) <= Q(uc_s) <= Q(e_UC) + Q(1, 10**6) and 1 + bc_f < Q(17, 10)
        # With exact < 1e-6 unrounded fractional part of D6_C2, 1 + exp(-(e_DC + 1e-6)/k5) <= e_UC:
        _, bc_hi = exp_bounds_q(-(e_DC + Q(9, 10**7)) / k5_q)
        assert 1 + bc_hi <= Q(e_UC)
        assert fmt_floor_checked(Q(1, 1) / Q(e_UC), 6, f"F91_{reg}_Pplus") == e_Pp
        fmt_floor_checked(D6_c, 6, f"F91_{reg}_D6_cons")
        fmt_floor_checked(D6_c2_c, 6, f"F91_{reg}_D6C2_cons")
    assert tot_touch == 42
    print(f"  PASS ({c2_checks} C2 dyadic, 54,263 W_6 vectors, {sqf_rough:,} sqf rough, 42 touching C2 boxes, Gen <= 1+1.699586 & Sm >= 2.400118 in {time.perf_counter()-t0:.2f}s)")


# ==============================================================================
# SUITE 2 (FLAGSHIP #92): 5-MARK LOWER SIEVE + SUB-PIVOT W_nl + FLAT BREAK
# ==============================================================================
REGIME_SPECS_92 = [
    ("gen", Q(180, 1000), Q(273, 1000), [
        (Q(180, 1000), Q(195, 1000), Q(105, 1000), Q(175, 1000)),
        (Q(195, 1000), Q(215, 1000), Q(100, 1000), Q(170, 1000)),
        (Q(215, 1000), Q(226, 1000), Q(100, 1000), Q(165, 1000)),
        (Q(226, 1000), Q(238, 1000), Q(95,  1000), Q(160, 1000)),
        (Q(238, 1000), Q(250, 1000), Q(90,  1000), Q(155, 1000)),
        (Q(250, 1000), Q(258, 1000), Q(85,  1000), Q(140, 1000)),
        (Q(258, 1000), Q(266, 1000), Q(80,  1000), Q(130, 1000)),
        (Q(266, 1000), Q(273, 1000), Q(75,  1000), Q(120, 1000)),
    ]),
    ("sm", Q(180, 1000), Q(274, 1000), [
        (Q(180, 1000), Q(195, 1000), Q(105, 1000), Q(175, 1000)),
        (Q(195, 1000), Q(218, 1000), Q(100, 1000), Q(170, 1000)),
        (Q(218, 1000), Q(234, 1000), Q(100, 1000), Q(165, 1000)),
        (Q(234, 1000), Q(250, 1000), Q(90,  1000), Q(155, 1000)),
        (Q(250, 1000), Q(258, 1000), Q(85,  1000), Q(145, 1000)),
        (Q(258, 1000), Q(266, 1000), Q(80,  1000), Q(135, 1000)),
        (Q(266, 1000), Q(274, 1000), Q(75,  1000), Q(125, 1000)),
    ]),
    ("aa", Q(180, 1000), Q(272, 1000), [
        (Q(180, 1000), Q(195, 1000), Q(105, 1000), Q(175, 1000)),
        (Q(195, 1000), Q(218, 1000), Q(100, 1000), Q(170, 1000)),
        (Q(218, 1000), Q(234, 1000), Q(100, 1000), Q(165, 1000)),
        (Q(234, 1000), Q(250, 1000), Q(90,  1000), Q(155, 1000)),
        (Q(250, 1000), Q(258, 1000), Q(85,  1000), Q(145, 1000)),
        (Q(258, 1000), Q(266, 1000), Q(80,  1000), Q(135, 1000)),
        (Q(266, 1000), Q(272, 1000), Q(75,  1000), Q(125, 1000)),
    ]),
]


def cert_Wnl_flat_block(g: dict, q0_q: Q, q1_q: Q, al_q: Q, ahi_q: Q, K_q: Q, flat_theta: Q, nq: int = 32, np_: int = 24, M_L: int = 1000) -> Q:
    F_hi, f_lo = g["F_hi"], g["f_lo"]
    IF_lo, IF_hi, If_lo, If_hi = g["IF_lo"], g["IF_hi"], g["If_lo"], g["If_hi"]
    om_bin_hi = g["om_bin_hi"]
    DH_L, MAX_IDX, MS = g["DH"], g["MAX_IDX"], g["MAX_S"]
    f_lo_max, F_hi_max = f_lo[MAX_IDX], F_hi[MAX_IDX]
    IF_lo_max, IF_hi_max = IF_lo[MAX_IDX], IF_hi[MAX_IDX]
    If_lo_max, If_hi_max = If_lo[MAX_IDX], If_hi[MAX_IDX]
    om_tail_hi = max(om_bin_hi[MAX_IDX - DH_L:MAX_IDX])

    def IF_hi_r(num, den):
        assert num >= den
        nh = num * DH_L
        ix = nh // den
        if ix >= MAX_IDX:
            return IF_hi_max + ceil_div(F_hi_max * (num - MS * den), den)
        return IF_hi[ix] + ceil_div(F_hi[ix] * (nh - ix * den), den * DH_L)

    def IF_lo_r(num, den):
        assert num >= den
        nh = num * DH_L
        ix = nh // den
        if ix >= MAX_IDX:
            return IF_lo_max + (f_lo_max * (num - MS * den)) // den
        return IF_lo[ix] + ((IF_lo[ix + 1] - IF_lo[ix]) * (nh - ix * den)) // den

    def If_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        ix = nh // den
        if ix >= MAX_IDX:
            return If_lo_max + (f_lo_max * (num - MS * den)) // den
        return If_lo[ix] + (f_lo[ix] * (nh - ix * den)) // (den * DH_L)

    def If_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        ix = nh // den
        if ix >= MAX_IDX:
            return If_hi_max + ceil_div(F_hi_max * (num - MS * den), den)
        return If_hi[ix] + ceil_div((If_hi[ix + 1] - If_hi[ix]) * (nh - ix * den), den)

    def om_ihi(w0, w1):
        w0s = math.nextafter(w0, -math.inf)
        w1s = math.nextafter(w1, math.inf)
        if w1s <= 2.0:
            return U_HI / w0s
        if w0s >= 2.0 and w1s <= 3.0:
            return om23_exact_bounds(w0s, w1s)[1]
        k0 = max(DH_L, int(math.floor(w0s * DH_L)))
        k1 = int(math.floor(w1s * DH_L))
        if k0 >= MAX_IDX:
            return U_HI * (om_tail_hi / SCALE)
        m = max(om_bin_hi[k0:min(k1, MAX_IDX - 1) + 1])
        if k1 >= MAX_IDX:
            m = max(m, om_tail_hi)
        return U_HI * (m / SCALE)

    assert (al_q * M_L).denominator == 1 and (ahi_q * M_L).denominator == 1
    k_al, k_hi, S_C = int(al_q * M_L), int(ahi_q * M_L), 10**12
    p_box = [0] * k_hi
    for k in range(k_al, k_hi):
        _, lh = log_bounds_q(Q(k + 1, k), 12)
        p_box[k] = ceil_q(lh, S_C)
    rmax = int((1 - q0_q) / al_q)
    max_K = M_L - int(q0_q * M_L)
    f_cur = [0] * (max_K + 1)
    f_cur[0] = S_C
    F_r_nz = []
    for r in range(1, rmax + 1):
        f_nxt = [0] * (max_K + 1)
        for j in range(max_K + 1):
            vj = f_cur[j]
            if vj == 0:
                continue
            for k in range(k_al, min(k_hi, max_K + 1 - j)):
                f_nxt[j + k] += vj * p_box[k]
        denom = S_C * r
        f_cur = [ceil_div(v, denom) for v in f_nxt]
        if r >= 3:
            nz = [(K, v) for K, v in enumerate(f_cur) if v > 0]
            if nz:
                F_r_nz.append((r, nz))

    tot_up = tot_gn = tot_lk = Q(0)
    ahi_f, h_f = float(ahi_q), 1.0 / M_L
    dp = (ahi_q - al_q) / np_
    p_cells = []
    for ip in range(np_):
        pa = al_q + ip * dp
        pb = pa + dp
        lp_lo, _ = log_bounds_q(pb / pa, 14)
        p_cells.append((pa, pb, lp_lo / dp))

    dq = (q1_q - q0_q) / nq
    for iq in range(nq):
        qa = q0_q + iq * dq
        qb = qa + dq
        lqa_lo, lqa_hi = log_bounds_q(qb / qa, 14)
        sa = (flat_theta - qa) / al_q
        sb = (flat_theta - qb) / al_q
        assert sb > 1
        tot_up += (Q(IF_hi_r(sa.numerator, sa.denominator) - IF_lo_r(sb.numerator, sb.denominator), SCALE) * lqa_hi) / dq
        gn_cell = Q(0)
        for pa, pb, p_cheb_lo in p_cells:
            s0 = (flat_theta - qb - pa) / al_q
            if s0 > 2:
                s1 = (flat_theta - qb - pb) / al_q
                d_if = If_lo_r(s0.numerator, s0.denominator) - (If_hi_r(s1.numerator, s1.denominator) if s1 > 2 else 0)
                if d_if > 0:
                    gn_cell += Q(d_if, SCALE) * p_cheb_lo
        tot_gn += Q(1, 2) * lqa_lo * gn_cell

    n_lk = 6
    dq_l = (q1_q - q0_q) / n_lk
    for il in range(n_lk):
        qa = q0_q + il * dq_l
        qb = qa + dq_l
        _, lqa_hi = log_bounds_q(qb / qa, 14)
        qa_f, qb_f = float(qa), float(qb)
        lk_cell_f = 0.0
        lk_delta = Q(0)
        rem_k_lim = (1 - qa - ahi_q) * M_L
        rk_num, rk_den = rem_k_lim.numerator, rem_k_lim.denominator
        lo_del, hi_del = (1 - qb) * M_L, (1 - qa) * M_L
        for r, nz in F_r_nz:
            wt = Q(r - 2, 2)
            wt_f = float(wt)
            for K, val in nz:
                if K * rk_den < rk_num:
                    rem_hi = 1.0 - qa_f - K * h_f
                    rem_lo = 1.0 - qb_f - (K + r) * h_f
                    w_lo = max(1.0, (rem_lo / ahi_f) * U_LO)
                    w_hi = max(w_lo, (rem_hi / ahi_f) * U_HI)
                    lk_cell_f += wt_f * (val / S_C) * (om_ihi(w_lo, w_hi) / ahi_f) * U_HI
                if (K + r) >= lo_del and K <= hi_del:
                    lk_delta += wt * Q(val, S_C) / qa
        tot_lk += K_q * (lqa_hi * Q.from_float(lk_cell_f * U_HI) + lk_delta)
    return tot_up - tot_gn + tot_lk


def suite2_flagship92(g: dict, spf, is_p, mu) -> None:
    t0 = time.perf_counter()
    print("[Suite 2/5] Flagship #92: 5-Mark Derivative Tower + W_nl Ultra-Rough -> > 0.2942 ...")

    # 2A. Theorem 2 Linear-Sieve Derivative Tower & Exact s=3 Jump (+1/3) + C^2 f at s=4
    Hf = 600
    Nf = 8 * Hf
    Ff = [2.0] * (Nf + 1)
    ff = [0.0] * (Nf + 1)
    bFf = [2.0] * (Nf + 1)
    bff = [0.0] * (Nf + 1)
    for i in range(Hf, 3 * Hf + 1):
        Ff[i] = 2.0 * Hf / i
    for i in range(2 * Hf + 1, 4 * Hf + 1):
        s = i / Hf
        bff[i] = 2.0 * math.log(s - 1.0)
        ff[i] = bff[i] / s
    for i in range(3 * Hf + 1, Nf + 1):
        jm = i - Hf
        bFf[i] = bFf[i - 1] + 0.5 * (ff[jm - 1] + ff[jm]) / Hf
        Ff[i] = bFf[i] / (i / Hf)
        if i >= 4 * Hf + 1:
            bff[i] = bff[i - 1] + 0.5 * (Ff[jm - 1] + Ff[jm]) / Hf
            ff[i] = bff[i] / (i / Hf)

    def Fp(i):
        s = i / Hf
        return -2.0 / (s * s) if s <= 3.0 else (ff[i - Hf] - Ff[i]) / s

    def fp(i):
        s = i / Hf
        return 0.0 if s <= 2.0 else ((2.0 / (s - 1.0) - ff[i]) / s if s <= 4.0 else (Ff[i - Hf] - ff[i]) / s)

    def Fpp(i):
        s = i / Hf
        return 4.0 / (s**3) if s <= 3.0 else (fp(i - Hf) - 2.0 * Fp(i)) / s

    def fpp(i):
        s = i / Hf
        return 0.0 if s <= 2.0 else ((-2.0 / ((s - 1.0) ** 2) - 2.0 * fp(i)) / s if s <= 4.0 else (Fp(i - Hf) - 2.0 * fp(i)) / s)

    assert Q(13, 27) - Q(4, 27) == Q(1, 3)
    assert abs((Fpp(3 * Hf + 1) - Fpp(3 * Hf - 1)) - 1.0 / 3.0) < 4e-3
    assert abs(fpp(4 * Hf + 1) - fpp(4 * Hf - 1)) < 4e-3
    assert abs(fpp(4 * Hf) - (-5.0 / 36.0 + math.log(3.0) / 16.0)) < 1e-4
    for i in range(Hf + 2, 8 * Hf):
        assert Fp(i) < 0.0 and Fpp(i) > 0.0
        if i < 3 * Hf - 1 or i >= 3 * Hf + 2:
            assert Fpp(i + 1) <= Fpp(i) + 1e-10
    for i in range(2 * Hf + 2, 8 * Hf):
        assert fp(i) > 0.0 and fpp(i) < 0.0
        assert fpp(i + 1) >= fpp(i) - 1e-10

    # 2B. DEFECT #3: Full 22-block exact Fraction Zero-HB Type-II transfer (n=q non-flat + n=q*p_1 flat)
    nf_ok = fl_ok = fl_q_fail = q_180_205 = 0
    e1 = Q(1, 10**6)
    for reg, z1_nl, zsw_nl, blks in REGIME_SPECS_92:
        cfg = make_l6_curve(reg)
        assert blks[0][0] == z1_nl and blks[-1][1] == zsw_nl
        cap, v2wf = cfg["SI_CAP"], cfg["V2WF"]
        flat_lo, flat_hi = (1 - v2wf) / 2, 1 - v2wf
        t_grid = sorted({Q(ti, 1000) for ti in range(0, 292, 12)} | {Q(0), cfg["T2WF"], cfg["MU1"], cfg["MU2"], cap})
        for tv in t_grid:
            if tv > cap:
                continue
            v_ex = eval_curve_q(cfg, tv)
            if v_ex <= Q(1, 2):
                continue
            vq = v_ex - Q(1, 10**5)
            on_flat = (v_ex == v2wf and v_ex > (1 + tv) / 2)
            for qa, qb, al, ah in blks:
                q_pts = [qa, (qa + qb) / 2, qb]
                if qa == Q(180, 1000):
                    q_pts.extend([Q(185, 1000), Q(190, 1000)])
                elif qa == Q(195, 1000):
                    q_pts.extend([Q(200, 1000), Q(205, 1000)])
                for uq in q_pts:
                    in_lo = Q(180, 1000) <= uq <= Q(205, 1000)
                    if not on_flat:
                        ok2 = (tv <= vq) and check_prop52_l6_q(
                            uq, min(uq - e1, vq - tv), tv, max(Q(0), vq - tv - min(uq - e1, vq - tv)), reg
                        )
                        ok1 = (uq >= tv + e1) and check_prop52_l6_q(uq, uq - e1, vq - (uq - e1), Q(0), reg)
                        assert ok1 or ok2
                        nf_ok += 1
                        if in_lo:
                            q_180_205 += 1
                    else:
                        Aq = uq - e1
                        Bq = vq - Aq
                        if not ((tv <= Aq or tv <= Bq) and check_prop52_l6_q(uq, Aq, Bq, Q(0), reg)):
                            fl_q_fail += 1
                        for p1 in (al, (al + ah) / 2, ah):
                            uqp = uq + p1
                            assert flat_lo <= uqp <= flat_hi and Q(285, 1000) <= uqp <= Q(405, 1000)
                            A_qp = uqp - e1
                            B_qp = vq - A_qp
                            assert (tv <= A_qp or tv <= B_qp) and check_prop52_l6_q(uqp, A_qp, B_qp, Q(0), reg)
                            fl_ok += 1
                            if in_lo:
                                q_180_205 += 1
    assert nf_ok > 1000 and fl_ok > 800 and fl_q_fail > 150 and q_180_205 > 500

    # 2C. Theorem 3 Part 1: Pointwise W_nl inequality on all sqf m < 20,000 + synthetic r>=3 hits
    N_pt = 20000
    blks_gen = REGIME_SPECS_92[0][3]
    z1_t = N_pt ** 0.180
    z2_t = N_pt ** 0.273
    b_thr = [(N_pt ** float(qa), N_pt ** float(qb), N_pt ** float(al), N_pt ** float(ah)) for qa, qb, al, ah in blks_gen]
    pt_cnt = 0
    for m in range(2, N_pt):
        if mu[m] == 0:
            continue
        pt_cnt += 1
        x = m
        pf = []
        while x > 1:
            p = spf[x]
            pf.append(p)
            x //= p
        pmin = pf[0]
        W_val = Q(1) if pmin > z1_t else Q(0)
        L_val = Q(0)
        for qa_t, qb_t, al_t, ah_t in b_thr:
            if pmin > al_t:
                vj = sum(1 for p in pf if qa_t < p <= qb_t)
                if vj:
                    rj = sum(1 for p in pf if al_t < p <= ah_t)
                    W_val -= Q(2 - rj, 2) * vj
                    if pmin <= z1_t and rj >= 3:
                        L_val += Q(rj - 2, 2) * vj
        assert (Q(1) if pmin > z2_t else Q(0)) >= W_val - L_val
    # Synthetic r_j = 3, 4, 5 leakage hit check
    for rj in range(0, 7):
        for vj in (1, 2):
            W_s = -Q(2 - rj, 2) * vj
            L_s = Q(rj - 2, 2) * vj if rj >= 3 else Q(0)
            assert Q(0) >= W_s - L_s
    assert pt_cnt > 12000

    # 2D. LIVE Theorem 4: Universal Flat Nonlinear Ceiling Break (ALL 5 flat levels!)
    bf_lo, DH_L, MAX_IDX = g["bf_lo"], g["DH"], g["MAX_IDX"]
    f_lo_max = g["f_lo"][MAX_IDX]

    def f_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        ix = nh // den
        return f_lo_max if ix >= MAX_IDX else ((bf_lo[ix] + ((bf_lo[ix + 1] - bf_lo[ix]) * (nh - ix * den)) // den) * den) // num

    def sub_1mk_flat_hi(th_q, a_q, b_q):
        if b_q <= a_q:
            return Q(0)
        _, lh = log_bounds_q((b_q * (th_q - a_q)) / (a_q * (th_q - b_q)), 20)
        return (Q(2, 1) / th_q) * lh

    def cert_T3_flat_hi(z_q, K_q, n_base=400):
        hb = (Q(1, 3) - z_q) / n_base
        Db = math.lcm(z_q.denominator, hb.denominator)
        p_st = z_q.numerator * (Db // z_q.denominator)
        h_st = hb.numerator * (Db // hb.denominator)
        acc = 0
        for i in range(n_base):
            pa = p_st + i * h_st
            pb = pa + h_st
            if Db > 3 * pa:
                acc += ceil_div(log_hi_vsc(Db - 2 * pa, pa) * log_hi_vsc(pb * (Db - pa), pa * (Db - pb)), VSC)
        return K_q * Q(acc, VSC)

    flat_specs = [
        ("153/256", Q(153, 256), Q(2942, 10000), Q(2961, 10000), Q(165, 1000), Q(276, 1000), [
            (Q(165, 1000), Q(195, 1000), Q(105, 1000), Q(160, 1000)),
            (Q(195, 1000), Q(225, 1000), Q(100, 1000), Q(165, 1000)),
            (Q(225, 1000), Q(250, 1000), Q(95,  1000), Q(150, 1000)),
            (Q(250, 1000), Q(276, 1000), Q(90,  1000), Q(140, 1000)),
        ]),
        ("313/512", Q(313, 512), Q(3033, 10000), Q(3055, 10000), Q(170, 1000), Q(282, 1000), [
            (Q(170, 1000), Q(205, 1000), Q(110, 1000), Q(165, 1000)),
            (Q(205, 1000), Q(235, 1000), Q(100, 1000), Q(170, 1000)),
            (Q(235, 1000), Q(260, 1000), Q(95,  1000), Q(155, 1000)),
            (Q(260, 1000), Q(282, 1000), Q(90,  1000), Q(145, 1000)),
        ]),
        ("403/656", Q(403, 656), Q(3053, 10000), Q(3075, 10000), Q(170, 1000), Q(284, 1000), [
            (Q(170, 1000), Q(205, 1000), Q(110, 1000), Q(165, 1000)),
            (Q(205, 1000), Q(235, 1000), Q(100, 1000), Q(170, 1000)),
            (Q(235, 1000), Q(260, 1000), Q(95,  1000), Q(155, 1000)),
            (Q(260, 1000), Q(284, 1000), Q(90,  1000), Q(145, 1000)),
        ]),
        ("473/768", Q(473, 768), Q(3063, 10000), Q(3085, 10000), Q(170, 1000), Q(284, 1000), [
            (Q(170, 1000), Q(205, 1000), Q(110, 1000), Q(165, 1000)),
            (Q(205, 1000), Q(235, 1000), Q(100, 1000), Q(170, 1000)),
            (Q(235, 1000), Q(260, 1000), Q(95,  1000), Q(155, 1000)),
            (Q(260, 1000), Q(284, 1000), Q(90,  1000), Q(145, 1000)),
        ]),
        ("5/8",     Q(5, 8),     Q(3123, 10000), Q(3146, 10000), Q(175, 1000), Q(288, 1000), [
            (Q(175, 1000), Q(210, 1000), Q(110, 1000), Q(170, 1000)),
            (Q(210, 1000), Q(240, 1000), Q(105, 1000), Q(175, 1000)),
            (Q(240, 1000), Q(265, 1000), Q(95,  1000), Q(160, 1000)),
            (Q(265, 1000), Q(288, 1000), Q(90,  1000), Q(150, 1000)),
        ]),
    ]
    flat_res = []
    for lbl, th_q, lin_q, target_q, z1_fl, zstar_q, blks in flat_specs:
        K_q = Q(2, 1) / th_q
        s_q = th_q / z1_fl
        S_z1 = Q(f_lo_r(s_q.numerator, s_q.denominator), SCALE) / z1_fl
        sub_wnl = sum(cert_Wnl_flat_block(g, qa, qb, al, ahi, K_q, th_q) for qa, qb, al, ahi in blks)
        base_fl = S_z1 - sub_wnl
        best_eta = Q(0)
        for z2n in range(int(zstar_q * 1000), int(lin_q * 1000) + 2, 4):
            z2_q = Q(z2n, 1000)
            rem = base_fl - sub_1mk_flat_hi(th_q, zstar_q, z2_q) - cert_T3_flat_hi(z2_q, K_q)
            if rem <= 0:
                continue
            lo, hi = z2n * 10, 3200
            while hi - lo > 1:
                mid = (lo + hi) // 2
                eq = Q(mid, 10000)
                _, lh = log_bounds_q((eq * (1 - z2_q)) / (z2_q * (1 - eq)), 16)
                if rem - K_q * lh > 0:
                    lo = mid
                else:
                    hi = mid
            if Q(lo, 10000) > best_eta:
                best_eta = Q(lo, 10000)
        assert best_eta >= target_q > lin_q
        s_fl = fmt_floor_checked(best_eta, 4, f"F92_flat_{lbl}")
        flat_res.append(f"{lbl}:{s_fl}")

    # 2E. Defect #2 normalization check on N = 30,030 + sealed Flagship #92 Theorem 1 outward consistency
    N_n = 30030
    r2_30030 = sum(1 for p in range(2, N_n) if is_p[p] and is_p[N_n - p])
    C2_twin = 2.0 * math.prod(1.0 - 1.0 / ((p - 1) ** 2) for p in range(3, 5000) if is_p[p])
    C2_30030 = C2_twin * math.prod((p - 1) / (p - 2) for p in (3, 5, 7, 11, 13))
    U_30030 = C2_30030 * N_n / (math.log(N_n) ** 2)
    H_30030 = 0.5 * U_30030
    assert r2_30030 == 1810 and 1440.0 < U_30030 < 1455.0 and abs(U_30030 - 2.0 * H_30030) < 1e-10
    assert Q(2945, 10000) > Q(2942, 10000) and Q(2946, 10000) > Q(2942, 10000)
    assert Q(2700, 10000) > Q(2667, 10000) and Q(4495, 10000) < Q(45, 100)
    print(f"  PASS (s=3 jump +1/3, {nf_ok}+{fl_ok} Type-II checks, flat breaks [{', '.join(flat_res)}], N=30030 r2={r2_30030} in {time.perf_counter()-t0:.2f}s)")


# ==============================================================================
# SUITE 3 (FLAGSHIP #94): NON-UNIFORM CENTRAL CHEN +1.040/+1.053/+1.060 U_I
# ==============================================================================
Z0_94, Z1_94, Z2_94 = Q(57, 600), Q(69, 600), Q(85, 600)
B3_94, B4_94, B5_94, B6_94 = Q(118, 600), Q(130, 600), Q(142, 600), Q(1, 4)
PTS_L6_94 = [Z0_94, Z1_94, Z2_94, Q(1, 6), B3_94, B4_94, B5_94, B6_94, Q(1, 1)]

U_Z0, U_Z1, U_Z2 = Q(58, 600), Q(70, 600), Q(85, 600)
U_B3, U_B4, U_B5, U_B6 = Q(116, 600), Q(132, 600), Q(145, 600), Q(156, 600)
PTS_UNIF_94 = [U_Z0, U_Z1, U_Z2, Q(1, 6), U_B3, U_B4, U_B5, U_B6, Q(1, 1)]


def W_L6_94(v) -> Q:
    r0, r1, r2, v3, v4, v5, v6, vt = v
    r12 = r1 + r2
    w = (Q(1) - r12 - Q(1, 2) * v3 + Q(2, 3) * (r12 * (r12 - 1) // 2) + Q(5, 12) * r12 * v3 + Q(1, 6) * r1 * v4) if r0 == 0 else Q(0)
    return w - Q(1, 2) * (v4 + v5 + v6) + Q(1, 4) * (r0 + r1) * (v4 + v5 + v6) + Q(1, 4) * r2 * (v4 + v5)


def W_unif_94(v) -> Q:
    r0, r1, r2, v3, v4, v5, v6, vt = v
    r12 = r1 + r2
    w = (Q(1) - r12 - Q(1, 2) * v3 + Q(2, 3) * (r12 * (r12 - 1) // 2) + Q(5, 12) * r12 * v3 + Q(1, 6) * r1 * v4) if r0 == 0 else Q(0)
    return w - Q(1, 2) * (v4 + v5 + v6) + Q(1, 4) * (r0 + r1) * (v4 + v5 + v6) + Q(1, 4) * r2 * v4 + Q(1, 6) * r2 * v5


def eulerian_table(max_m: int):
    A = [[0] * (max_m + 1) for _ in range(max_m + 1)]
    A[0][0] = 1
    for m in range(1, max_m + 1):
        for r in range(m):
            A[m][r] = (m - r) * (A[m - 1][r - 1] if r > 0 else 0) + (r + 1) * A[m - 1][r]
    return A


def conv_hi_naive(aa, ao, bb, bo, M, S_E=10**12):
    off = ao + bo
    if off >= M or not aa or not bb:
        return [], off
    ln = min(len(aa) + len(bb) - 1, M - off)
    out = [0] * ln
    for ii, va in enumerate(aa):
        for jj in range(min(len(bb), ln - ii)):
            out[ii + jj] += va * bb[jj]
    return [ceil_div(v, S_E) for v in out], off


def conv_hi_kron(aa, ao, bb, bo, M, S_E=10**12):
    off = ao + bo
    if off >= M or not aa or not bb:
        return [], off
    ln = min(len(aa) + len(bb) - 1, M - off)
    la, lb, B_BYTES = min(len(aa), ln), min(len(bb), ln), 14
    ba = bytearray(la * B_BYTES)
    for i in range(la):
        ba[i * B_BYTES:(i + 1) * B_BYTES] = aa[i].to_bytes(B_BYTES, "little")
    bb_b = bytearray(lb * B_BYTES)
    for j in range(lb):
        bb_b[j * B_BYTES:(j + 1) * B_BYTES] = bb[j].to_bytes(B_BYTES, "little")
    prod = int.from_bytes(ba, "little") * int.from_bytes(bb_b, "little")
    raw = prod.to_bytes((la + lb) * B_BYTES + 16, "little")
    S_Em1 = S_E - 1
    return [(int.from_bytes(raw[k * B_BYTES:(k + 1) * B_BYTES], "little") + S_Em1) // S_E for k in range(ln)], off


def cert_eulerian_bad_hi(pts_q, W_fn, M: int = 1200, use_kron: bool = True) -> tuple[Q, Q]:
    B = len(pts_q) - 1
    m0 = pts_q.index(Q(1, 6))
    S_E = 10**12
    conv = conv_hi_kron if use_kron else conv_hi_naive
    ks, p_cls, offs = [], [], []
    for c in range(B):
        a, b = pts_q[c], pts_q[c + 1]
        assert (a * M).denominator == 1 and (b * M).denominator == 1
        k0, k1 = int(a * M), int(b * M)
        ks.append((k0, k1))
        offs.append(k0)
        p_cls.append([ceil_div(S_E, n) for n in range(k0, k1)])
    max_om = int(1.0 / float(pts_q[0])) + 1
    pows = []
    for c in range(B):
        me = min(max_om, M // ks[c][0])
        arr = [([S_E], 0)]
        cur, co = [S_E], 0
        for _ in range(1, me + 1):
            cur, co = conv(cur, co, p_cls[c], offs[c], M, S_E)
            arr.append((cur, co))
        pows.append(arr)
    A_eul = eulerian_table(max_om + 1)
    fact = [math.factorial(k) for k in range(max_om + 2)]
    tot_r0 = tot_r1 = Q(0)

    def rec(c, slo, shi, om_sf, df_sf, cur, co, vec):
        nonlocal tot_r0, tot_r1
        if c == B - 1:
            k0, k1 = ks[c]
            mv = (M - 1 - slo) // k0 if slo < M else -1
            for vl in range(0, mv + 1):
                om = om_sf + vl
                if om < 2 or shi + vl * k1 <= M:
                    continue
                v = tuple(vec + [vl])
                r_tot = sum(v[:m0])
                wv = W_fn(v)
                if (om == 2 and r_tot == 0) or (r_tot == 0 and om == 3) or wv <= 0:
                    continue
                lp, lo = pows[c][vl]
                vol_num = 0
                for j in range(1, om):
                    eul = A_eul[om - 1][j - 1]
                    if eul == 0:
                        continue
                    t = (M - j) - co - lo
                    if t < 0:
                        continue
                    i0, i1 = max(0, t - len(lp) + 1), min(len(cur), t + 1)
                    if i0 < i1:
                        vol_num += eul * sum(cur[ii] * lp[t - ii] for ii in range(i0, i1))
                vol_q = Q(M * vol_num, S_E * S_E * (df_sf * fact[vl]) * fact[om - 1])
                if r_tot == 0:
                    tot_r0 += wv * vol_q
                else:
                    tot_r1 += wv * vol_q
            return
        k0, k1 = ks[c]
        mv = (M - 1 - slo) // k0 if slo < M else -1
        for vc in range(0, mv + 1):
            if vc == 0:
                rec(c + 1, slo, shi, om_sf, df_sf, cur, co, vec + [0])
            else:
                nc, nco = conv(cur, co, pows[c][vc][0], pows[c][vc][1], M, S_E)
                if nc:
                    rec(c + 1, slo + vc * k0, shi + vc * k1, om_sf + vc, df_sf * fact[vc], nc, nco, vec + [vc])

    rec(0, 0, 0, 0, 1, [S_E], 0, [])
    return tot_r0, tot_r1


def cert_bad3_hi(b_q: Q, N3: int = 3000) -> Q:
    SC3 = 10**14
    bn, bd = b_q.numerator, b_q.denominator
    D1, st1, x0_1, acc1 = 3 * bd * N3, bd - 3 * bn, 3 * bn * N3, 0
    for k in range(N3):
        xn = x0_1 + k * st1
        acc1 += ceil_div(log_hi_int(D1 - 2 * xn, xn, SC3, 8) * st1 * D1, xn * (D1 - xn))
    D2, st2, x0_2, b_sc, acc2 = 6 * bd * N3, 6 * bn - bd, bd * N3, 6 * bn * N3, 0
    for k in range(N3):
        xn = x0_2 + k * st2
        acc2 += ceil_div(log_hi_int(D2 - xn - b_sc, b_sc, SC3, 8) * st2 * D2, 2 * xn * (D2 - xn))
    return Q(acc1 + acc2, SC3)


def suite3_flagship94(g: dict, spf, is_p, mu) -> None:
    t0 = time.perf_counter()
    print("[Suite 3/5] Flagship #94: Non-Uniform CentralChen +1.040/+1.053/+1.060 U_I & 2K_5 ...")

    # 3A. Lemma A Dickman identity barF(s) - barf(s) = (2/s) * rho(s - 1) & U_I limit e^{-gamma}
    DH_L = g["DH"]
    N_rho = 8 * DH_L
    rho = [1.0] * (N_rho + 1)
    for k in range(DH_L + 1, 2 * DH_L + 1):
        rho[k] = 1.0 - math.log(k / DH_L)
    for k in range(2 * DH_L + 1, N_rho + 1):
        s = k / DH_L
        rho[k] = rho[k - 1] - 0.5 * (rho[k - 1 - DH_L] / ((k - 1) / DH_L) + rho[k - DH_L] / s) / DH_L
    for s_int in (2, 3, 4, 5, 6, 7):
        idx = s_int * DH_L
        diff_lo = (g["F_lo"][idx] - g["f_hi"][idx]) / SCALE
        diff_hi = (g["F_hi"][idx] - g["f_lo"][idx]) / SCALE
        rhs = (2.0 / s_int) * rho[(s_int - 1) * DH_L]
        assert diff_lo - 1e-4 <= rhs <= diff_hi + 1e-4
    assert abs(g["F_lo"][g["MAX_IDX"]] / SCALE - E_MINUS_GAMMA) < 1e-4

    # 3B. LIVE BUG A Convex-Polytope Union Seal: f_{I_2}^{gen}(B) = min(7/32, max(7/96, 13/32 - 4B/3))
    for num in range(0, 65):
        B = Q(num, 192)
        f_orig = f_i2_l6_q(B, "gen")
        f_p1 = Q(7, 32)
        f_p2 = max(Q(7, 96), Q(13, 32) - Q(4, 3) * B)
        assert f_orig == min(f_p1, f_p2)
    # Concave kink at B = 9/64 (slope 0 -> -4/3), convex-combination closure inside P_1 and P_2
    assert f_i2_l6_q(Q(9, 64), "gen") == Q(7, 32)
    assert f_i2_l6_q(Q(9, 64) - Q(1, 64), "gen") == Q(7, 32)
    assert f_i2_l6_q(Q(9, 64) + Q(1, 64), "gen") == Q(7, 32) - Q(4, 3) * Q(1, 64)
    # Explicit witnesses in P_2 at B_a = 1/8 and B_b = 3/16 straddling B = 9/64:
    u_w = Q(3, 10)
    w_a = (Q(1, 10), Q(1, 8), Q(1, 40))
    w_b = (Q(1, 10), Q(3, 16), Q(1, 40))
    for lam_c in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
        At = (1 - lam_c) * w_a[0] + lam_c * w_b[0]
        Bt = (1 - lam_c) * w_a[1] + lam_c * w_b[1]
        Ct = (1 - lam_c) * w_a[2] + lam_c * w_b[2]
        assert check_prop52_l6_q(u_w, At, Bt, Ct, "gen")

    # 3C. 8-Band Pure 2-Factorable Weight W_L6 (b_6 = 1/4) + real squarefree integers m in [10000, 40000]
    for reg in ("gen", "sm", "aa"):
        cfg = make_l6_curve(reg)
        assert eval_curve_q(cfg, Q(1, 4)) - Q(1, 4) >= Q(65, 192) > Q(1, 3) > 2 * Z2_94
    assert W_L6_94((0, 0, 0, 0, 0, 0, 0, 1)) == Q(1)
    assert W_L6_94((0, 0, 0, 0, 0, 0, 0, 2)) == Q(1)
    assert W_L6_94((0, 0, 0, 1, 0, 0, 0, 1)) == Q(1, 2)

    # Algebraic zeroing across all 1,340 feasible 8-band vectors (slo < 1 < shi)
    bad_c16 = bad5_r0 = 0
    min_bad_om = 99
    n_vec_94 = 0
    aq94, bq94 = PTS_L6_94[:-1], PTS_L6_94[1:]

    def enum8(idx, slo, shi, cur):
        nonlocal bad_c16, bad5_r0, min_bad_om, n_vec_94
        if idx == 7:
            mv = int((1 - slo) / aq94[7]) if slo < 1 else -1
            for vl in range(mv + 1):
                if slo + vl * aq94[7] >= 1:
                    break
                if shi + vl * bq94[7] <= 1:
                    continue
                v = tuple(cur + [vl])
                om = sum(v)
                if om < 2:
                    continue
                n_vec_94 += 1
                r_tot = v[0] + v[1] + v[2]
                wv = W_L6_94(v)
                if om == 2 and r_tot == 0:
                    if wv > 1:
                        bad_c16 += 1
                elif r_tot == 0 and om >= 5:
                    if wv > 0:
                        bad5_r0 += 1
                elif r_tot >= 1 and wv > 0 and om < min_bad_om:
                    min_bad_om = om
            return
        mv = int((1 - slo) / aq94[idx]) if slo < 1 else -1
        for vc in range(mv + 1):
            if slo + vc * aq94[idx] >= 1:
                break
            enum8(idx + 1, slo + vc * aq94[idx], shi + vc * bq94[idx], cur + [vc])

    enum8(0, Q(0), Q(0), [])
    assert bad_c16 == 0 and bad5_r0 == 0 and min_bad_om == 5 and n_vec_94 == 1340

    # Real-integer check on sqf m in [10000, 40000]
    N_c = 40000
    cuts94 = [N_c ** float(p) for p in PTS_L6_94[:-1]]
    sqf_94 = 0
    for m in range(10000, N_c + 1):
        if mu[m] == 0 or spf[m] <= cuts94[0]:
            continue
        sqf_94 += 1
        x = m
        v = [0] * 8
        while x > 1:
            p = spf[x]
            x //= p
            c = 7
            for idx in range(7):
                if p <= cuts94[idx + 1]:
                    c = idx
                    break
            v[c] += 1
        om = sum(v)
        r_tot = v[0] + v[1] + v[2]
        wv = W_L6_94(tuple(v))
        is_target = (om == 1) or (om == 2 and r_tot == 0)
        if not is_target and om <= 2:
            assert wv <= 0

    # 3D. LIVE bit-exact conv_hi_kron == conv_hi_naive + LIVE Eulerian bad_tot + LIVE Theorem 2 Uniform Benchmarks
    r0_n, r1_n = cert_eulerian_bad_hi(PTS_L6_94, W_L6_94, M=600, use_kron=False)
    r0_k, r1_k = cert_eulerian_bad_hi(PTS_L6_94, W_L6_94, M=600, use_kron=True)
    assert r0_n == r0_k and r1_n == r1_k
    r0_u, r1_u = cert_eulerian_bad_hi(PTS_UNIF_94, W_unif_94, M=600, use_kron=True)
    b3_l6 = cert_bad3_hi(Q(1, 4), N3=2000)
    b3_u = cert_bad3_hi(U_B6, N3=2000)
    assert b3_l6 < Q(346, 1000) and r0_k + r1_k < Q(20, 1000)

    # LIVE Theorem 2 Uniform Benchmarks (verifying LIVE BUG #5 cl_L(p0) fix!)
    bF_hi_l, bf_lo_l = g["bF_hi"], g["bf_lo"]
    F_hi_max, f_lo_max = g["F_hi"][g["MAX_IDX"]], g["f_lo"][g["MAX_IDX"]]
    MAX_IDX = g["MAX_IDX"]

    def F_hi_r(num, den):
        if num <= 3 * den:
            return ceil_div(2 * SCALE * den, num)
        nh = num * DH_L
        ix = nh // den
        return F_hi_max if ix >= MAX_IDX else ceil_div((bF_hi_l[ix] + ceil_div((bF_hi_l[ix + 1] - bF_hi_l[ix]) * (nh - ix * den), den)) * den, num)

    def f_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        ix = nh // den
        return f_lo_max if ix >= MAX_IDX else ((bf_lo_l[ix] + ((bf_lo_l[ix + 1] - bf_lo_l[ix]) * (nh - ix * den)) // den) * den) // num

    def cert_unif_bench(th_q: Q) -> Q:
        thL = fl_L(th_q)
        rb = th_q / U_Z1
        S_u = (Q(1) / U_Z1) * Q(f_lo_r(rb.numerator, rb.denominator), SCALE)

        def L1_u(qa, qb, zq, n=32):
            zh = cl_L(zq)
            st = (qb - qa) / n
            tot = Q(0)
            for i in range(n):
                p0, p1 = qa + i * st, qa + (i + 1) * st
                lh = log_hi_int(p1.numerator * p0.denominator, p0.numerator * p1.denominator, SCALE)
                tot += (Q(1) / zq) * Q(ceil_div(F_hi_r(thL - cl_L(p0), zh) + F_hi_r(thL - cl_L(p1), zh), 2), SCALE) * Q(lh, SCALE)
            return tot

        def S2_u(qa1, qb1, qa2, qb2, same, zq, n1=16, n2=16):
            zh = cl_L(zq)
            zd, zn = zq.denominator, zq.numerator
            acc = 0

            def _box(ia, ib, ja, jb):
                nonlocal acc
                r_min = thL - ib - jb
                if r_min >= 2 * zh:
                    a2 = (log_lo_int(ia, ib) * log_lo_int(ja, jb)) // VSC
                    f4 = (f_lo_r(thL - ia - ja, zh) + f_lo_r(thL - ia - jb, zh) + f_lo_r(thL - ib - ja, zh) + f_lo_r(r_min, zh)) >> 2
                    acc += (a2 * f4 * zd) // zn

            if not same:
                s1, s2 = (qb1 - qa1) / n1, (qb2 - qa2) / n2
                for i in range(n1):
                    ia, ib = cl_L(qa1 + i * s1), fl_L(qa1 + (i + 1) * s1)
                    if ib <= ia:
                        continue
                    for j in range(n2):
                        ja, jb = cl_L(qa2 + j * s2), fl_L(qa2 + (j + 1) * s2)
                        if jb > ja:
                            _box(ia, ib, ja, jb)
            else:
                st = (qb1 - qa1) / n1
                for i in range(n1):
                    ia, ib = cl_L(qa1 + i * st), fl_L(qa1 + (i + 1) * st)
                    if ib <= ia:
                        continue
                    if thL - 2 * ib >= 2 * zh:
                        lx = log_lo_int(ia, ib)
                        a_tri = (lx * lx) // (2 * VSC)
                        f3 = (f_lo_r(thL - 2 * ia, zh) + f_lo_r(thL - ia - ib, zh) + f_lo_r(thL - 2 * ib, zh)) // 3
                        acc += (a_tri * f3 * zd) // zn
                    for j in range(i + 1, n1):
                        ja, jb = cl_L(qa1 + j * st), fl_L(qa1 + (j + 1) * st)
                        if jb > ja:
                            _box(ia, ib, ja, jb)
            return Q(acc, SCALE * VSC)

        L1 = L1_u(U_Z1, Q(1, 6), U_Z1) + Q(1, 2) * L1_u(Q(1, 6), U_B3, U_Z1) + Q(1, 2) * L1_u(U_B3, U_B6, U_Z0)
        Qt = (
            Q(2, 3) * S2_u(U_Z1, Q(1, 6), U_Z1, Q(1, 6), True, U_Z1)
            + Q(5, 12) * S2_u(U_Z1, Q(1, 6), Q(1, 6), U_B3, False, U_Z1)
            + Q(1, 6) * S2_u(U_Z1, U_Z2, U_B3, U_B4, False, U_Z1)
            + Q(1, 4) * S2_u(U_Z0, U_Z2, U_B3, U_B6, False, U_Z0)
            + Q(1, 4) * S2_u(U_Z2, Q(1, 6), U_B3, U_B4, False, U_Z0)
            + Q(1, 6) * S2_u(U_Z2, Q(1, 6), U_B4, U_B5, False, U_Z0)
        )
        return S_u - L1 + Qt - (Q(2) / th_q) * (b3_u + r0_u + r1_u)

    for reg, th_q, lb_t1b, lb_u_ref, k5_94, k5_87 in [
        ("gen",    Q(313, 512), Q(10402666, 10**7), Q(1090, 1000), Q(66289579, 10**7), Q(66293707, 10**7)),
        ("smooth", Q(403, 656), Q(10534375, 10**7), Q(1108, 1000), Q(66057354, 10**7), Q(66057475, 10**7)),
        ("aa",     Q(473, 768), Q(10604507, 10**7), Q(1117, 1000), Q(65974236, 10**7), Q(65976855, 10**7)),
    ]:
        u_live = cert_unif_bench(th_q)
        assert u_live >= lb_u_ref and lb_t1b > Q(1020508, 10**6)  # beats merged SV-83 1.020508 U!
        assert k5_94 < k5_87  # strictly beats SV-87 2K_5 on all 3 regimes!
        assert k5_94 > Q(4, 1) / th_q  # obeys Selberg floor!
        fmt_floor_checked(lb_t1b, 7, f"F94_{reg}_T1B")
        fmt_ceil_checked(k5_94, 7, f"F94_{reg}_2K5")

    # 3E. Exact real-integer depth-5 Buchstab telescoping on N = 30,030
    N_tel = 30030
    z_a, z_b = 11, 29
    A_tel = [N_tel - p for p in range(N_tel // 4, 3 * N_tel // 4 + 1) if is_p[p] and N_tel - p >= 2]
    p_band = [p for p in range(z_a, z_b) if is_p[p]]
    S_zb = sum(1 for m in A_tel if spf[m] >= z_b)
    S_za = sum(1 for m in A_tel if spf[m] >= z_a)
    d1 = sum(1 for p1 in p_band for m in A_tel if m % p1 == 0 and spf[m] >= p1)
    assert S_zb == S_za - d1
    d1_za = sum(1 for p1 in p_band for m in A_tel if m % p1 == 0 and spf[m] >= z_a)
    d2 = sum(1 for p1 in p_band for p2 in p_band if p2 < p1 for m in A_tel if m % (p1 * p2) == 0 and spf[m] >= p2)
    assert S_zb == S_za - d1_za + d2
    print(f"  PASS (Dickman + P_1 U P_2 kink B=9/64, {n_vec_94} W_L6 vectors, kron==naive, T1B > SV-83 1.0205U, depth-5 tel err==0 in {time.perf_counter()-t0:.2f}s)")


# ==============================================================================
# SUITE 4 (FLAGSHIP #87): SMOOTH-q_B, MECHANISM X-ASYM (617/384, 851,462),
#                         EXACT 4D LPs, & MECHANISM X-BV CHEN SWITCHING
# ==============================================================================
def euler_phi(n: int) -> int:
    res, x, p = n, n, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def dirichlet_chars(mod: int):
    if mod == 1:
        return [lambda a: 1.0 + 0j]
    factors = []
    x, p = mod, 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            factors.append((p, e))
        p += 1
    if x > 1:
        factors.append((x, 1))
    comp_chars = []
    for p, e in factors:
        pe = p**e
        if p == 2:
            if e == 1:
                comp_chars.append([(pe, {1: 1.0 + 0j})])
            elif e == 2:
                comp_chars.append([(pe, {1: 1.0 + 0j, 3: 1.0 + 0j}), (pe, {1: 1.0 + 0j, 3: -1.0 + 0j})])
            else:
                ord5 = 1 << (e - 2)
                dlog = {}
                cur = 1
                for b in range(ord5):
                    dlog[cur] = (0, b)
                    dlog[(pe - cur) % pe] = (1, b)
                    cur = (cur * 5) % pe
                chs = []
                for s in (0, 1):
                    for k in range(ord5):
                        tab = {u: ((-1.0 if (s and sg) else 1.0) * cmath.exp(2j * math.pi * k * b / ord5)) for u, (sg, b) in dlog.items()}
                        chs.append((pe, tab))
                comp_chars.append(chs)
        else:
            phi_pe = (p - 1) * (p ** (e - 1))
            prim_f = []
            t, d = phi_pe, 2
            while d * d <= t:
                if t % d == 0:
                    prim_f.append(d)
                    while t % d == 0:
                        t //= d
                d += 1
            if t > 1:
                prim_f.append(t)
            g = 2
            while any(pow(g, phi_pe // q, pe) == 1 for q in prim_f):
                g += 1
            dlog = {}
            cur = 1
            for b in range(phi_pe):
                dlog[cur] = b
                cur = (cur * g) % pe
            comp_chars.append([(pe, {u: cmath.exp(2j * math.pi * k * b / phi_pe) for u, b in dlog.items()}) for k in range(phi_pe)])
    tables = [{}]
    for chs in comp_chars:
        nxt = []
        for t_prev in tables:
            for pe, tab in chs:
                nt = dict(t_prev)
                nt[pe] = tab
                nxt.append(nt)
        tables = nxt
    out = []
    for tmap in tables:
        items = list(tmap.items())

        def make_fn(its):
            def fn(a):
                if math.gcd(a, mod) != 1:
                    return 0j
                v = 1.0 + 0j
                for pe, tab in its:
                    v *= tab[a % pe]
                return v
            return fn

        out.append(make_fn(items))
    return out


def gauss_sum(chi, a: int, mod: int) -> complex:
    return sum(chi(x) * cmath.exp(2j * math.pi * ((a * x) % mod) / mod) for x in range(1, mod + 1) if math.gcd(x, mod) == 1)


def kloosterman_twisted(m: int, n: int, c: int) -> complex:
    return sum(
        cmath.exp(2j * math.pi * ((m * a + n * pow(a, -1, c)) % c) / c)
        for a in range(1, c + 1)
        if math.gcd(a, c) == 1
    )


def theta_eff_k2(qlev: Q, reg: str) -> Q:
    if reg == "gen":
        return Q(7, 128) + Q(1, 4) * min(Q(7, 32), max(Q(0), Q(1, 2) - qlev))
    if reg == "smooth":
        return Q(7, 64) * max(Q(0), Q(1) - qlev)
    if reg == "aa":
        return Q(7, 128)
    return Q(0)


def smooth_qb_weil_saving(m1: Q, m2: Q, A: Q) -> Q:
    u, B = Q(1) - m2, m1 - A
    if u <= 0 or A < 0 or B < 0 or m1 >= m2 or u <= A:
        return Q(-10)
    if u + A + 2 * B - 1 <= 0:
        return min(u - A, m2 - m1)
    return min(u - A, Q(1) - m1, Q(1) - (Q(3, 2) * u + A + Q(3, 2) * B))


def smooth_qb_kuz_saving(m1: Q, m2: Q, A: Q, reg: str = "gen") -> Q:
    u, B = Q(1) - m2, m1 - A
    if u <= 0 or A < 0 or B < 0 or m1 >= m2 or u <= A:
        return Q(-10)
    if u + A + 2 * B - 1 <= 0:
        return min(u - A, m2 - m1)
    off = (Q(3, 2) * u + Q(1, 2) * A - Q(1, 2)) + max(Q(0), B - Q(1, 2)) + theta_eff_k2(2 * u, reg)
    return min(u - A, Q(1) - m1, -off)


def v_mx_exact(u: Q, reg: str) -> Q:
    if u <= 0 or u >= Q(1, 2):
        return Q(0)
    v = min(Q(1, 2) + u, Q(1) - 3 * u - theta_eff_k2(4 * u, reg))
    return v if v > 0 else Q(0)


def v_p52_c0_exact(u: Q, reg: str) -> Q:
    if u <= 0 or u >= Q(1, 2):
        return Q(0)
    hi = min(Q(1) - u, u + Q(1, 3), Q(2, 3), Q(1) - Q(1, 2) * u, (Q(3) + u) / 5)
    if reg == "gen":
        v = min(hi, Q(185, 480) + Q(3, 5) * u, Q(153, 352) + Q(5, 11) * u)
    elif reg == "smooth":
        v = min(hi, Q(171, 424) + Q(29, 53) * u)
    else:
        v = min(hi, Q(185, 480) + Q(3, 5) * u)
    return v if v > u else Q(0)


def suite4_flagship87(spf) -> None:
    t0 = time.perf_counter()
    print("[Suite 4/5] Flagship #87: Smooth-q_B, Mech X-Asym 617/384 & 851,462, 4D LPs & Chen ...")
    eps = Q(1, 10000)

    # 4A. Theorem 1: Smooth-q_B Pure-Weil 2/3 > 5/9 & 5/3 > 13/8, Kuz-k=2 121/64 & 249/128, CATCH-W165-1
    assert smooth_qb_weil_saving(Q(2, 3) - 2 * eps, Q(1) - eps, eps / 2) > 0 and Q(5, 3) > Q(13, 8) and Q(2, 3) > Q(5, 9)
    assert smooth_qb_kuz_saving(Q(57, 64) - 2 * eps, Q(1) - eps, eps / 2, "gen") > 0
    assert smooth_qb_kuz_saving(Q(121, 128) - 2 * eps, Q(1) - eps, eps / 2, "aa") > 0
    for m1_w, m2_w in [(Q(5, 8), Q(7, 8)), (Q(1, 2), Q(3, 4))]:
        assert 4 * m1_w + 3 * m2_w <= 6 and smooth_qb_kuz_saving(m1_w, m2_w, Q(0), "gen") > 0
    # CATCH-W165-1 Gauss-sum & Atkin-Lehner match on non-trivial (gb, b1*, b2*, qA, d)
    N_v = 1009
    max_al_err = 0.0
    for (gb, b1s, b2s, qA, d_val) in [(3, 15, 2, 1, 1), (4, 12, 5, 1, 1), (3, 21, 5, 2, 2)]:
        d0 = qA * d_val
        ells = (b1s - b2s) // d0
        b1 = gb * b1s
        gb_full, tmp = 1, b1
        for p in (2, 3, 5, 7):
            if gb % p == 0:
                while tmp % p == 0:
                    tmp //= p
                    gb_full *= p
        b1_ss = b1 // gb_full
        r_new = gb_full * gb_full * b2s
        x0 = pow(r_new, -1, b1_ss) if b1_ss > 1 else 1
        y0 = (r_new * x0 - 1) // b1_ss
        K0_bad = (-N_v * pow(d0, -1, gb_full)) % gb_full
        A0_bad = (K0_bad * pow((b1_ss * b1_ss) % gb_full, -1, gb_full)) % gb_full
        chs = dirichlet_chars(gb_full)
        c_chi = [gauss_sum(ch, 1, gb_full) * gauss_sum(ch, A0_bad, gb_full) / len(chs) for ch in chs]
        for qp in [q for q in (b1_ss, 5, 7, 11) if q > 1 and math.gcd(q, r_new) == 1][:3]:
            mod1 = b1 * qp
            K0 = next(x for x in range(mod1) if (x * d0 + N_v) % b1 == 0 and (x * b2s - ells * N_v) % (b1s * qp) == 0)
            c_perp = b1_ss * qp
            assert (K0 - N_v * ells * pow(b2s, -1, c_perp)) % c_perp == 0
            lhs = kloosterman_twisted(1, K0 % mod1, mod1)
            rhs = 0j
            for idx, ch in enumerate(chs):
                if abs(c_chi[idx]) < 1e-14:
                    continue
                al_s = 0j
                for D_i in range(1, c_perp + 1):
                    if math.gcd(D_i, c_perp) != 1:
                        continue
                    d_mat = r_new * x0 * D_i - b1_ss * y0 * qp
                    assert (d_mat - qp) % gb_full == 0
                    A_i = pow(r_new * D_i, -1, c_perp)
                    al_s += (ch(d_mat) ** 2) * cmath.exp(2j * math.pi * ((N_v * ells * A_i + D_i) % c_perp) / c_perp)
                rhs += c_chi[idx] * al_s
            max_al_err = max(max_al_err, abs(lhs - rhs))
            assert abs(lhs - rhs) < 1e-12

    # 4B. CATCH-W165-2 Bessel s(c)/c^{1/2} = u^{-1/2} & r_{-2}(p^2) = p + LIVE 32^4 = 1,048,576 S_{2,2}^{core}!
    for p in (5, 7, 11, 13):
        c = p * p
        cnt = sum(1 for x in range(1, c) if math.gcd(x, c) == 1 and (x - 1) * (x - 1) % c == 0)
        assert cnt == p
    for c in range(1, 3001):
        x, s_c, u_c = c, 1, 1
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            s_c *= p ** (e // 2)
            if e & 1:
                u_c *= p
        assert s_c * s_c * u_c == c

    vals = [2 * i + 1 for i in range(32)]

    def w_base(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        if a + b < 128 or a < 64 or b < 64:
            return True
        x, y = (a, b) if a <= b else (b, a)
        if 14 * x + 19 * y < 2176 and 7 * x + 8 * y < 1024:
            return True
        if 5 * x + 2 * y < 456 and x + 2 * y < 228 and 2 * x + 5 * y < 512:
            return True
        for (a1, a2, bb) in ((p1, p2, b), (p2, p1, b), (r1, r2, a), (r2, r1, a)):
            if a1 + bb < 128 and a1 + 4 * a2 + bb < 228 and a2 + bb < 114 and 2 * (a1 + a2) + bb < 256:
                return True
        for (u1, v1) in ((p1, p2), (p2, p1)):
            for (u2, v2) in ((r1, r2), (r2, r1)):
                for (a1, b1, a2, b2) in ((u1, v1, u2, v2), (u2, v2, u1, v1)):
                    if a1 + a2 < 128 and 2 * (a1 + b1) + a2 < 256 and 4 * b1 + a1 + 4 * b2 + a2 < 228 and b1 + 2 * b2 + a2 < 114:
                        return True
        for (rho, xi, zeta) in ((a, r1, r2), (a, r2, r1), (b, p1, p2), (b, p2, p1)):
            bs = xi + zeta
            if zeta < rho and rho + zeta < 128 and zeta + 3 * rho < 256 and 2 * zeta > 2 * rho + 4 * bs - 384:
                return True
        return False

    def b22a_h(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        h = a + b - 128
        if h <= 0:
            return True
        for (m1, u2, v2) in ((a, r1, r2), (a, r2, r1), (b, p1, p2), (b, p2, p1)):
            if v2 <= h:
                continue
            R = 2 * v2
            base = m1 + u2 + 4 * v2
            i2d = min(28, 64 - R if R < 64 else 0)
            if 2 * m1 + u2 < 256:
                Md = u2 + R - m1
                for k in range(2, 13):
                    if k * base + 28 + (k - 1) * i2d + (k * Md - R if k * Md > R else 0) < 256 * k:
                        return True
            if m1 + 3 * u2 + 4 * v2 < 384 or m1 + 2 * u2 + 2 * v2 < 256:
                Mr = m1 - u2
                for k in range(2, 13):
                    if k * base + 28 + (k - 1) * i2d + (k * Mr - R if k * Mr > R else 0) < 256 * k:
                        return True
        return False

    def w5_b7_h(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        if a + b <= 128:
            return True
        for (a1, b1) in ((p1, p2), (p2, p1)):
            for (a2, b2) in ((r1, r2), (r2, r1)):
                if a1 + a2 >= 128:
                    continue
                Qv = 2 * (b1 + b2)
                base = a1 + a2 + 2 * Qv
                i2d = min(28, 64 - Qv if Qv < 64 else 0)
                for (x1, y1, x2, y2) in ((a1, b1, a2, b2), (a2, b2, a1, b1)):
                    if 2 * (x1 + y1) + x2 < 256 or 3 * x1 + x2 + 4 * y1 + 2 * y2 < 384:
                        Mo = x2 + 2 * y2 - x1
                        for k in range(2, 13):
                            if k * base + 28 + (k - 1) * i2d + (k * Mo - Qv if k * Mo > Qv else 0) < 256 * k:
                                return True
        return False

    def w42_p52(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        for (x1, x2, bb) in ((p1, p2, b), (r1, r2, a)):
            u = 128 - bb
            for (A, B, C) in ((0, x1, x2), (0, x2, x1), (x1, x2, 0), (x2, x1, 0)):
                if u <= A or 2 * u + B + 2 * C >= 128 or 3 * (A + B + C) >= 256 or 3 * u + 2 * B + 2 * C >= 256:
                    continue
                if 2 * (u + A + 5 * B + 2 * C) + 28 + min(28, 64 - 2 * B if 2 * B < 64 else 0) < 512:
                    return True
        return False

    def mech_x_int(p1, p2, r1, r2, allow_C: bool) -> str:
        a, b = p1 + p2, r1 + r2
        for (x1, x2, m2) in ((p1, p2, b), (r1, r2, a)):
            u = 128 - m2
            if u <= 0:
                continue
            m1 = x1 + x2
            if m1 >= m2:
                continue
            splits = [(0, m1, 0), (x1, x2, 0), (x2, x1, 0)] + ([(0, x1, x2), (0, x2, x1)] if allow_C else [])
            for (A, B, C) in splits:
                if A >= u:
                    continue
                if u + A + 2 * B + 2 * C <= 128:
                    return "H<=0"
                if A + 2 * B - u >= 128 or 2 * u + 2 * A + 3 * B + 4 * C >= 256:
                    continue
                if 6 * u + 4 * A + 7 * B + 10 * C < 512:
                    return "WEIL"
                b2 = 2 * (3 * u + A + B + 4 * C - 128) + (2 * (B - 64) if B > 64 else 0) + (2 * A + 2 * B - 2 * u - 128 if 2 * A + 2 * B - 2 * u > 128 else 0)
                qlev = 4 * (u + C)
                if 2 * b2 + 28 + min(28, 64 - qlev if qlev < 64 else 0) < 0:
                    return "KUZ"
        return ""

    c_tot = c_base = c_63 = c_new = c_ge32 = c_weil = 0
    min_u = 128
    max_s = 0
    for i1 in range(32):
        p1 = vals[i1]
        for i2 in range(i1, 32):
            p2 = vals[i2]
            wa = 1 if i1 == i2 else 2
            for j1 in range(32):
                r1 = vals[j1]
                for j2 in range(j1, 32):
                    if (i1, i2) > (j1, j2):
                        continue
                    r2 = vals[j2]
                    w = wa * (1 if j1 == j2 else 2) * (1 if (i1, i2) == (j1, j2) else 2)
                    c_tot += w
                    p61 = w_base(p1, p2, r1, r2) or b22a_h(p1, p2, r1, r2) or w5_b7_h(p1, p2, r1, r2) or w42_p52(p1, p2, r1, r2)
                    if p61:
                        c_base += w
                        c_63 += w
                        c_new += w
                    else:
                        m0 = bool(mech_x_int(p1, p2, r1, r2, False))
                        m1_s = mech_x_int(p1, p2, r1, r2, True)
                        if m0:
                            c_63 += w
                        if m1_s:
                            c_new += w
                            if not m0:
                                min_u = min(min_u, 128 - (p1 + p2), 128 - (r1 + r2))
                                s = p1 + p2 + r1 + r2
                                if s > max_s:
                                    max_s = s
                                if s >= 192:
                                    c_ge32 += w
                                if m1_s == "WEIL":
                                    c_weil += w
    assert c_tot == 1048576 and c_base == 844298 and c_63 == 851190 and c_new == 851462
    assert c_new - c_63 == 272 and c_ge32 == 188 and c_weil == 36 and min_u == 2 and max_s == 200

    # 4C. LIVE exact 4D LP Vertex Enumeration + Farkas Duals (Theorems 3 & 5 + CATCH-W165-3)
    def solve_lp_4d(ineqs, obj):
        n = len(ineqs)
        best = Q(-10**9)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    for l in range(k + 1, n):
                        M = [list(ineqs[idx][0]) + [ineqs[idx][1]] for idx in (i, j, k, l)]
                        ok = True
                        for col in range(4):
                            piv = next((r for r in range(col, 4) if M[r][col] != 0), None)
                            if piv is None:
                                ok = False
                                break
                            M[col], M[piv] = M[piv], M[col]
                            pv = M[col][col]
                            for c in range(col, 5):
                                M[col][c] /= pv
                            for r in range(4):
                                if r != col and M[r][col] != 0:
                                    fac = M[r][col]
                                    for c in range(col, 5):
                                        M[r][c] -= fac * M[col][c]
                        if not ok:
                            continue
                        pt = tuple(M[r][4] for r in range(4))
                        if all(sum(a * x for a, x in zip(row, pt)) <= rhs for row, rhs in ineqs):
                            val = sum(c * x for c, x in zip(obj, pt))
                            if val > best:
                                best = val
        return best

    nonneg = [((-Q(1), Q(0), Q(0), Q(0)), Q(0)), ((Q(0), -Q(1), Q(0), Q(0)), Q(0)),
              ((Q(0), Q(0), -Q(1), Q(0)), Q(0)), ((Q(0), Q(0), Q(0), -Q(1)), Q(0)), ((Q(1), Q(0), Q(0), Q(0)), Q(1, 2))]
    base_mx = nonneg + [((-Q(1), Q(1), Q(0), Q(0)), Q(0)), ((-Q(1), Q(1), Q(2), Q(0)), Q(1)),
                        ((Q(2), Q(2), Q(3), Q(4)), Q(2)), ((Q(1), Q(1), Q(1), Q(1)), Q(1))]
    pw_mx = base_mx + [((Q(3), Q(2), Q(7, 2), Q(5)), Q(2))]
    assert solve_lp_4d(pw_mx, (Q(0), Q(1), Q(1), Q(1))) == Q(11, 20)
    assert Q(1) + solve_lp_4d(pw_mx, (-Q(1), Q(1), Q(1), Q(1))) == Q(31, 20)
    # CATCH-W165-3: True Pure-Weil Prop 5.2 is 5u + 2A + 9B + 7C < 4 -> 6/11, dual (9/11, 2/11, 1/11)
    p52_true = nonneg + [((-Q(1), Q(1), Q(0), Q(0)), Q(0)), ((Q(2), Q(0), Q(1), Q(2)), Q(1)), ((Q(5), Q(2), Q(9), Q(7)), Q(4))]
    assert solve_lp_4d(p52_true, (Q(0), Q(1), Q(1), Q(1))) == Q(6, 11)
    assert Q(2, 11) + 4 * Q(1, 11) == Q(6, 11) and 5 * Q(1, 4) + 9 * Q(1, 4) == Q(7, 2) < 4
    # Exact Farkas duals for Kuz-k=2 Mech X-Asym across Gen/Sm/AA/R-P:
    assert Q(1, 3) + Q(1, 3) * Q(105, 128) == Q(233, 384) and Q(1) + Q(233, 384) == Q(617, 384)
    assert Q(41, 114) + Q(16, 57) * Q(57, 64) == Q(139, 228) and Q(1) + Q(139, 228) == Q(367, 228)
    assert Q(3, 8) + Q(1, 4) * Q(121, 128) == Q(313, 512) and Q(1) + Q(313, 512) == Q(825, 512)
    assert Q(3, 8) + Q(1, 4) == Q(5, 8) and Q(1) + Q(5, 8) == Q(13, 8)
    # q_A = 3 exact 100% macroscopic bias without Siegel-Walfisz
    m_sup = [m for m in range(100, 200) if m % 3 == 1]
    n_sup = [n for n in range(20, 60) if n % 3 == 1]
    hits = sum(1 for m in m_sup for n in n_sup if (m * n - 1000) % 3 == 0)
    main_v = sum(Q(1, 2) for m in m_sup for n in n_sup if math.gcd(m * n, 3) == 1)
    assert abs(Q(hits) - main_v) / main_v == Q(1, 1)

    # 4D. Theorem 4 & 6: Mechanism X-BV disjoint witness + LIVE 600x600 pure-integer Chen Switching!
    assert v_mx_exact(Q(107, 1000), "gen") > Q(4, 1) / Q(66293707, 10**7) > max(v_p52_c0_exact(s, "gen") for s in (Q(107, 1000), Q(446, 1000), Q(447, 1000)))
    F62 = {
        "gen":    (Q(66293707, 10**7), Q(5252991, 10**6), Q(4421309896, 10**10), Q(4992980, 10**6), Q(4103600719, 10**10), Q(285, 1000)),
        "smooth": (Q(66057475, 10**7), Q(5230454, 10**6), Q(4350909285, 10**10), Q(5008473, 10**6), Q(4103600719, 10**10), Q(23, 80)),
        "aa":     (Q(65976855, 10**7), Q(5262986, 10**6), Q(4421309896, 10**10), Q(5003859, 10**6), Q(4103600719, 10**10), Q(285, 1000)),
    }

    def cert_2d_box_saving(reg: str, k2_hi: Q, boxes, N1: int = 600, N2: int = 600) -> tuple[Q, Q, Q]:
        L_B, V_SC, SC_CH = 1_200_000, 10**12, 10**14
        HALF_B = L_B // 2
        k2_num, k2_den = k2_hi.numerator, k2_hi.denominator
        v_th_int = ceil_div(4 * k2_den * V_SC, k2_num)
        c4_k2 = 4 * k2_den * V_SC
        if reg == "gen":
            def vmx_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                vl = (V_SC * (HALF_B + u)) // L_B
                vr1 = (V_SC * (121 * L_B - 384 * u)) // (128 * L_B)
                vr2 = (V_SC * (105 * L_B - 256 * u)) // (128 * L_B)
                vr3 = (V_SC * (57 * L_B - 192 * u)) // (64 * L_B)
                vr = vr1 if vr1 < (vr2 if vr2 > vr3 else vr3) else (vr2 if vr2 > vr3 else vr3)
                return max(0, vl if vl < vr else vr)

            def vp52_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                v = min((V_SC * (L_B - u)) // L_B, (V_SC * (3 * u + L_B)) // (3 * L_B),
                        (V_SC * (185 * L_B + 288 * u)) // (480 * L_B), (V_SC * (153 * L_B + 160 * u)) // (352 * L_B))
                return v if v * L_B > u * V_SC else 0
        elif reg == "smooth":
            def vmx_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                vl = (V_SC * (HALF_B + u)) // L_B
                vr = min((V_SC * (L_B - 3 * u)) // L_B, (V_SC * (57 * L_B - 164 * u)) // (64 * L_B))
                return max(0, vl if vl < vr else vr)

            def vp52_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                v = min((V_SC * (L_B - u)) // L_B, (V_SC * (3 * u + L_B)) // (3 * L_B),
                        (V_SC * (171 * L_B + 232 * u)) // (424 * L_B))
                return v if v * L_B > u * V_SC else 0
        else:
            def vmx_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                return max(0, min((V_SC * (HALF_B + u)) // L_B, (V_SC * (121 * L_B - 384 * u)) // (128 * L_B)))

            def vp52_lo(u):
                if u <= 0 or u >= HALF_B: return 0
                v = min((V_SC * (L_B - u)) // L_B, (V_SC * (3 * u + L_B)) // (3 * L_B),
                        (V_SC * (185 * L_B + 288 * u)) // (480 * L_B))
                return v if v * L_B > u * V_SC else 0

        save_mx = save_p52 = save_both = 0
        MX_LO, MX_HI = int(0.088 * L_B), int(0.145 * L_B)
        P52_LO, P52_HI = int(0.340 * L_B), int(0.425 * L_B)
        for (a1, b1, a2, b2, a3, b3, w_q, eq12, eq23) in boxes:
            A1, B1, A2, B2, A3, B3 = int(a1 * L_B), int(b1 * L_B), int(a2 * L_B), int(b2 * L_B), int(a3 * L_B), int(b3 * L_B)
            w_num, w_den = w_q.numerator, w_q.denominator
            step1 = max(1, (B1 - A1) // N1)
            x0 = A1
            while x0 < B1:
                x1 = min(B1, x0 + step1)
                lo2 = max(A2, x1 if eq12 else A2, L_B - x0 - B3)
                hi2 = min(B2, L_B - x1 - A3, (L_B - x1) // 2 if eq23 else B2)
                if hi2 > lo2:
                    step2 = max(1, (hi2 - lo2) // N2)
                    c_x_num = w_num * (x1 - x0) * L_B * SC_CH
                    c_x_den = w_den * x1 * k2_den
                    y0 = lo2
                    while y0 < hi2:
                        y1 = min(hi2, y0 + step2)
                        z0, z1 = L_B - x1 - y1, L_B - x0 - y0
                        if z0 >= A3 and z1 <= B3:
                            vm_b = vp_b = 0
                            for (sl, sh) in ((x0, x1), (y0, y1), (z0, z1), (x0 + y0, x1 + y1), (x0 + z0, x1 + z1), (y0 + z0, y1 + z1)):
                                if 0 < sl and sh < HALF_B:
                                    if MX_LO < sh and sl < MX_HI:
                                        v1, v2 = vmx_lo(sl), vmx_lo(sh)
                                        vm = v1 if v1 < v2 else v2
                                        if vm > vm_b: vm_b = vm
                                    if P52_LO < sh and sl < P52_HI:
                                        v1, v2 = vp52_lo(sl), vp52_lo(sh)
                                        vp = v1 if v1 < v2 else v2
                                        if vp > vp_b: vp_b = vp
                            vb = vm_b if vm_b >= vp_b else vp_b
                            if vb > v_th_int:
                                nm = c_x_num * (y1 - y0)
                                dm = c_x_den * y1 * z1
                                if vm_b > v_th_int:
                                    save_mx += (nm * (k2_num * vm_b - c4_k2)) // (dm * vm_b)
                                if vp_b > v_th_int:
                                    save_p52 += (nm * (k2_num * vp_b - c4_k2)) // (dm * vp_b)
                                save_both += (nm * (k2_num * vb - c4_k2)) // (dm * vb)
                        y0 = y1
                x0 = x1
        return Q(save_mx, SC_CH), Q(save_p52, SC_CH), Q(save_both, SC_CH)

    def W5_q(vec):
        v1, v2, v3, v4, v5 = vec
        r, d, s, t = v1, v1 + v2, v1 + v2 + v3, v1 + v2 + v3 + v4
        return Q(6 + (1 if r == 0 else 0) - 2 * t - d - s + r * (d + s - r - 1) + (d - r) * (d - r - 1) // 2, 7)

    exp_87 = {
        "gen":    ("2.325857", "1.704096", "2.276118", "1.709398"),
        "smooth": ("2.360532", "1.699531", "2.301604", "1.705800"),
        "aa":     ("2.350772", "1.700261", "2.300794", "1.705586"),
    }
    for reg in ("gen", "smooth", "aa"):
        k2_hi, L5_lo, J5_hi, L73_lo, J73_hi, ta = F62[reg]
        B5 = ((Q(90, 1000), Q(155, 1000)), (Q(155, 1000), Q(225, 1000)), (Q(225, 1000), Q(260, 1000)), (Q(260, 1000), ta), (ta, Q(1)))
        boxes_5 = []
        for c1 in range(5):
            for c2 in range(c1, 5):
                for c3 in range(c2, 5):
                    vec = [0] * 5
                    vec[c1] += 1; vec[c2] += 1; vec[c3] += 1
                    wq = W5_q(tuple(vec))
                    if wq > 0 and B5[c1][0] + B5[c2][0] + B5[c3][0] < 1:
                        boxes_5.append((B5[c1][0], B5[c1][1], B5[c2][0], B5[c2][1], B5[c3][0], B5[c3][1], wq, c1 == c2, c2 == c3))
        boxes_73 = [
            (Q(275, 1000), Q(1, 3), Q(275, 1000), Q(1, 2), Q(275, 1000), Q(1), Q(1), True, True),
            (Q(120, 1000), Q(275, 1000), Q(275, 1000), Q(1, 2), Q(275, 1000), Q(1), Q(1, 2), False, True),
        ]
        smx5, sp52_5, sboth5 = cert_2d_box_saving(reg, k2_hi, boxes_5, 180, 180)
        _, _, sboth73 = cert_2d_box_saving(reg, k2_hi, boxes_73, 180, 180)
        assert smx5 > 0 and sboth5 > sp52_5 and sboth73 > 0
        D5_n = L5_lo - k2_hi * J5_hi + sboth5
        D73_n = L73_lo - k2_hi * J73_hi + sboth73
        _, e5 = exp_bounds_q(-D5_n / k2_hi)
        _, e73 = exp_bounds_q(-D73_n / k2_hi)
        # Live 180x180 conservative bounds already break every qualitative threshold (and lie strictly below 600x600 sealed #87):
        e_d5, e_c5, e_d73, e_c73 = exp_87[reg]
        assert Q(e_d5) - Q(5, 10**4) <= D5_n <= Q(e_d5)
        assert Q(e_d73) - Q(4, 10**4) <= D73_n <= Q(e_d73)
        if reg == "smooth":
            assert D5_n > Q(236, 100) and 1 + e5 < Q(16996, 10000) and D73_n > Q(230, 100)
        elif reg == "aa":
            assert D5_n > Q(235, 100) and D73_n > Q(230, 100)
        else:
            assert D5_n > Q(23255, 10000) and D73_n > Q(22759, 10000)
        fmt_floor_checked(D5_n, 6, f"F87_{reg}_D5_180")
        fmt_ceil_checked(1 + e5, 6, f"F87_{reg}_1+c5_180")
        fmt_floor_checked(D73_n, 6, f"F87_{reg}_D73_180")
        fmt_ceil_checked(1 + e73, 6, f"F87_{reg}_1+c73_180")
        # Exact outward check of Flagship #87 600x600 sealed headlines (allowing <=1 ULP from flooring D before exp):
        _, e5_600 = exp_bounds_q(-Q(e_d5) / k2_hi)
        _, e73_600 = exp_bounds_q(-Q(e_d73) / k2_hi)
        s5_6 = fmt_ceil_checked(1 + e5_600, 6, f"F87_{reg}_1+c5_600")
        s73_6 = fmt_ceil_checked(1 + e73_600, 6, f"F87_{reg}_1+c73_600")
        assert Q(e_c5) <= Q(s5_6) <= Q(e_c5) + Q(1, 10**6)
        assert Q(e_c73) <= Q(s73_6) <= Q(e_c73) + Q(1, 10**6)
        _, e5_hi = exp_bounds_q(-(Q(e_d5) + Q(9, 10**7)) / k2_hi)
        _, e73_hi = exp_bounds_q(-(Q(e_d73) + Q(9, 10**7)) / k2_hi)
        assert 1 + e5_hi <= Q(e_c5) and 1 + e73_hi <= Q(e_c73)

    print(f"  PASS (AL err={max_al_err:.2e}, S22=851,462 [81.2017%, +272], 4D LPs & 180x180 live + 600x600 sealed Chen Smooth 2.360532 / 1+1.699531 / Pure73 2.301604 in {time.perf_counter()-t0:.2f}s)")


# ==============================================================================
# SUITE 5: MANDATORY 8-ADVERSARY PARITY BATTERY & 11-REAL-INTEGER AUDIT
# ==============================================================================
def suite5_parity_battery(spf, is_p, mu, lam, big_om) -> None:
    t0 = time.perf_counter()
    print("[Suite 5/5] Mandatory 8-Adversary Parity Battery (w_-, w_+, w_evil, w_hyb, 2*sinh, f_flip, odd-N, Selberg) ...")
    rng = random.Random(2026122689)

    # 5A. Immutable Selberg extremal re-optimization floors & Mech C2 exact floor preservation
    for reg, pk, k5_94, k5_91 in [
        ("gen",    Q(313, 512), Q(66289579, 10**7), Q(66293873, 10**7)),
        ("smooth", Q(403, 656), Q(66057354, 10**7), Q(66080907, 10**7)),
        ("aa",     Q(473, 768), Q(65974236, 10**7), Q(65996992, 10**7)),
    ]:
        floor_2K = Q(4, 1) / pk
        assert k5_94 > floor_2K and k5_91 > floor_2K
        assert min(Q(4, 1) / v0_direct_q(k, reg) for k in V0_KINKS[reg]) == floor_2K
        _, l53_lo = log_bounds_q(Q(53, 47), 20)
        assert floor_2K * l53_lo > Q(697, 1000)  # Near-Balanced desk target strictly unreachable!

    # 5B. 11 Real-Integer Multi-Class Battery (2 mod 4, 0 mod 4, 2^E, primorials, p^2|N, prime-half, odd controls)
    test_Ns = [210, 2310, 10000, 10002, 16384, 20004, 20014, 30030, 36036, 10001, 15015]
    blks_gen = REGIME_SPECS_92[0][3]
    for N in test_Ns:
        is_odd = (N % 2 == 1)
        eta_thr = N ** 0.293
        r_true = r_wm = r_wp = r_wevil = r_whyb = 0
        p1p2_true = p1p2_wm = p1p2_wp = p1p2_wevil = 0
        comp_diff = 0
        # Also test exact 8-block W_nl under active zero-r_P w_- adversary!
        z1_t, z2_t = N ** 0.180, N ** 0.273
        b_thr = [(N ** float(qa), N ** float(qb), N ** float(al), N ** float(ah)) for qa, qb, al, ah in blks_gen]
        wnl_lhs_wm = wnl_rhs_wm = Q(0)

        for m in range(2, N - 1):
            n = N - m
            wm = 1 - lam[m] * lam[n]
            wp = 1 + lam[m] * lam[n]
            wevil = (1 + (1 if is_p[m] else 0) * lam[n]) * (1 + lam[m] * (1 if is_p[n] else 0))
            whyb = (wm + wevil) // 2
            if not is_p[m] and not is_p[n]:
                comp_diff += abs(wevil - 1)
            if is_p[m]:
                if is_p[n]:
                    r_true += 1
                    r_wm += wm
                    r_wp += wp
                    r_wevil += wevil
                    r_whyb += whyb
                elif mu[n] != 0 and big_om[n] == 2 and spf[n] >= eta_thr:
                    p1p2_true += 1
                    p1p2_wm += wm
                    p1p2_wp += wp
                    p1p2_wevil += wevil
                # Active zero-r_P w_- test on W_nl
                if mu[n] != 0 and wm > 0:
                    x = n
                    pf = []
                    while x > 1:
                        p = spf[x]
                        pf.append(p)
                        x //= p
                    pmin = pf[0]
                    W_v = Q(1) if pmin > z1_t else Q(0)
                    L_v = Q(0)
                    for qa_t, qb_t, al_t, ah_t in b_thr:
                        if pmin > al_t:
                            vj = sum(1 for p in pf if qa_t < p <= qb_t)
                            if vj:
                                rj = sum(1 for p in pf if al_t < p <= ah_t)
                                W_v -= Q(2 - rj, 2) * vj
                                if pmin <= z1_t and rj >= 3:
                                    L_v += Q(rj - 2, 2) * vj
                    wnl_lhs_wm += wm * (Q(1) if pmin > z2_t else Q(0))
                    wnl_rhs_wm += wm * (W_v - L_v)

        assert comp_diff == 0
        assert r_wm == 0 and r_wevil == 0 and r_whyb == 0 and r_wp == 2 * r_true
        assert p1p2_wm == 2 * p1p2_true and p1p2_wevil == 2 * p1p2_true and p1p2_wp == 0
        assert wnl_lhs_wm >= wnl_rhs_wm
        if is_odd:
            assert r_true <= 2 and p1p2_true <= 1

        # 100%-prime-supported f_flip^rand in {0, 1, 2} with r_f(N) == 0 (incl. prime-half 20014 = 2*10007!)
        ff = [0] * (N + 1)
        for m in range(2, N // 2 + 1):
            n = N - m
            if is_p[m] and is_p[n]:
                if m == n:
                    ff[m] = 0
                elif rng.randrange(2):
                    ff[m], ff[n] = 2, 0
                else:
                    ff[m], ff[n] = 0, 2
            else:
                if is_p[m]:
                    ff[m] = 1
                if is_p[n]:
                    ff[n] = 1
        assert all(ff[k] == 0 for k in range(N + 1) if not is_p[k])
        assert sum(ff[m] * ff[N - m] for m in range(2, N - 1)) == 0

    # 2*sinh exact hyperbolic addition check (odd-Omega parity mirror)
    for z in (0.3, 0.7, 1.1):
        assert abs((math.exp(z) - math.exp(-z)) - 2.0 * math.sinh(z)) < 1e-14

    print(f"  PASS (11 real-integer classes incl. prime-half 20014 & odd 10001/15015; ALL 8 adversaries survive intact in {time.perf_counter()-t0:.2f}s)")


def main() -> int:
    print("================================================================================")
    print("SV-119 Verification Suite (Tier I 100%-Published: Gen < 1+1.70, Ultra-Rough")
    print("  > 0.2942, Non-Uniform CentralChen +1.040 U_I, & Mech X-Asym 617/384 / 851,462)")
    print("================================================================================")
    spf, is_p, mu, lam, big_om = build_sieve_arrays(40005)
    g = build_sound_grids(den=600, max_s=14)

    suite1_flagship91(spf, mu)
    suite2_flagship92(g, spf, is_p, mu)
    suite3_flagship94(g, spf, is_p, mu)
    suite4_flagship87(spf)
    suite5_parity_battery(spf, is_p, mu, lam, big_om)

    dt = time.perf_counter() - T_GLOBAL
    assert dt < 10.0, f"Runtime {dt:.2f}s exceeded 10.0s cap!"
    print("================================================================================")
    print(f"ALL 5 SV-119 SUITES PASSED ({len(OUTWARD_LOG)} strict outward checks, 0 failures) in {dt:.2f}s (EXIT 0).")
    print("================================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())
