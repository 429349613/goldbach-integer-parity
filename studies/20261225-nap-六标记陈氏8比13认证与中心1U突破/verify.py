#!/usr/bin/env python3
"""
verify.py — Pure Python 3 stdlib directed-integer verifier for SV-83:
  Chen model: 2K upper sieve, D_{1,2}(N)/H_N, Unbalanced Chen Exponent,
  Balanced [0.47, 0.50] Box, and Central Sixth-Root Chen Mass G(N) + C_{1/6}(N)
  D uses the full range with U_full=2H_N.  Central counts use
  I=[N/4,3N/4] with U_mid=H_N.  H_N=C_0 D_N N/log(N)^2.
  These are arithmetic checks of a conditional model. They do not establish
  the SV-82 distribution estimates, the passage from the central-value
  BHKM moment to shifted moments, or the WZS six-mark extension.

  Suite 1: six-mark directed integer model, 2K, and balanced/unbalanced terms.
  Suite 2: the fourteen WZS rows with the same five endpoints and the
           externally supplied J <= 0.473468915 from SV-70.
  Suite 3: sixth-root model at beta=1/4, rational 40-bin primal value and
           the separate 25-candidate floating-point flat-level scans.
  Suite 4 [C][N]: Independent High-Precision Quadrature Audit (new slope 7/12
                  antiderivatives Psi_F_hi / Psi_f_lo & single-branch fast paths),
                  6,000-Box Directed-Integer Soundness Audit (v_single, v_subsum, w_NEW2),
                  Adversarial Monte Carlo Slice Audits (2K G4/G5/G6, S(1/6) g4/g5/g6,
                  L_cert S4/S5/S6/S10), Conservative Floor/Ceiling Rounding Check,
                  and Real Even-N (40014, 60666) 0-Error 6-Mark Telescoping & Parity Check.

Integer binary Goldbach remains open. The Chen outputs are still within 1+2.
The joint finite KKT witness is checked in certificates/finite/shift/check.py.
Author: nap
Policy: Zero-PII, UTF-8 (no BOM), LF line endings, pure Python 3 stdlib, offline.
Run:    py -3.14 -I -B -X utf8 verify.py
"""

from array import array
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
import math
import os
import random
import time

# ---------------------------------------------------------------------------
# Exact global rational constants & directed-integer parameters
# ---------------------------------------------------------------------------
SCALE = 10**14
DEN = 500
MAX_S = 14
L = 10**9
SLACK_L = 500          # strict 5e-7 distribution-level safety cushion
VSC = 10**12
GUARD_MUL = 10**12
GUARD_V = VSC * GUARD_MUL

# Lichtman preprint (arXiv:2309.08522), reference inputs
MU_LICH = Q(25, 128)
PEAK_LICH = Q(153, 256)
V_LICH_C0 = Q(57, 64)

# SV-82 conditional model 8/13 constants (Pure Selberg 1/2, nu <= 1/3)
PEAK_NEW2 = Q(8, 13)
MU_NEW2 = Q(3, 13)
V_NEW2_C0 = Q(3, 4)        # 3/4 - (7/12) t on [0, 1/4] (exact integer in L!)
V_NEW2_SLOPE = Q(7, 12)    # p_num = 19, p_den = 12 in Psi antiderivatives
T_934 = Q(9, 34)           # upper end of repaired (1/4, 9/34] branch

# Sieve parameters & benchmarks
RHO_813 = Q(1, 5)          # chosen splitting cutoff: (1 - 3*rho)/2 = 1/5 = rho, rho < 3/13
THETA_REF_813 = PEAK_NEW2  # 8/13 > 3 * (1/5) = 3/5
H1_Q = Q(1, 100)
A6 = Q(1, 6)
BETA_OPT = Q(1, 4)         # chosen switch beta = 1/4 (e_5 === 0, w=1 e_4 === 0!)
T0_WZS = Q(49, 100)
H_WZS = Q(1, 500)

# WZS arXiv:2612.04863v1 §5-§8 fixed bin endpoints (SV-70 J input is reused)
ALPHA_WZS = Q(9, 100)
BETA_WZS = Q(31, 200)
D0_WZS = Q(25, 128)
SIGMA_WZS = Q(29, 125)
TAU_WZS = Q(29, 100)

# Historical Benchmarks
LICHTMAN_2K = Q(68780560, 10**7)
SV70_2K_CERT = Q(675734042, 10**8)
SV70_K_CERT = SV70_2K_CERT / 2         # 3.37867021
BENCH_8527_2K = Q(66999738, 10**7)     # Historical input 8527/14080 6-mark benchmark
SV70_L_CERT = Q(520572726, 10**8)      # Independently certified in SV-70
SV70_J_CERT = Q(473468915, 10**9)      # Independently certified upper bound in SV-70
SV81_COEFFICIENT = Q(871578, 10**6)         # SV-81 conditional four-mark coefficient
BENCH_8527_G_C6 = Q(927266, 10**6)     # Historical input 8527/14080 benchmark
FLAT_153_2K = Q(4, 1) / PEAK_LICH      # 1024/153 = 6.69281046
FLAT_35_2K = Q(20, 3)                  # 6.66666667
FLAT_813_2K = Q(13, 2)                 # 6.50000000
FLAT_58_2K = Q(32, 5)                  # 6.40000000


def ceil_div(a, b):
    return -(-a // b)


def floor_L(q):
    return (q.numerator * L) // q.denominator


def ceil_L(q):
    return -(-(q.numerator * L) // q.denominator)


def fmt_lo(q, digits=6):
    """Strictly conservative FLOOR decimal string of exact Fraction q (NEVER rounds up!)."""
    p10 = 10**digits
    if q < 0:
        qa = -q
        n = ceil_div(qa.numerator * p10, qa.denominator)
        return f"-{n // p10}.{n % p10:0{digits}d}"
    n = (q.numerator * p10) // q.denominator
    return f"{n // p10}.{n % p10:0{digits}d}"


def fmt_hi(q, digits=6):
    """Strictly conservative CEILING decimal string of exact Fraction q (NEVER rounds down!)."""
    p10 = 10**digits
    if q < 0:
        qa = -q
        n = (qa.numerator * p10) // qa.denominator
        if n == 0:
            return f"0.{'0' * digits}"
        return f"-{n // p10}.{n % p10:0{digits}d}"
    n = ceil_div(q.numerator * p10, q.denominator)
    return f"{n // p10}.{n % p10:0{digits}d}"


V_LICH_C0_L = floor_L(V_LICH_C0)
MU_NEW2_LO = floor_L(MU_NEW2)
MU_NEW2_HI = ceil_L(MU_NEW2)
PEAK_NEW2_LO = floor_L(PEAK_NEW2)
PEAK_NEW2_HI = ceil_L(PEAK_NEW2)
V_NEW2_C0_L = floor_L(V_NEW2_C0)
assert V_NEW2_C0_L == ceil_L(V_NEW2_C0) == 750_000_000
QTR_L = L // 4
HALF_L = L // 2
T_934_LO = floor_L(T_934)
T_934_HI = ceil_L(T_934)
H1_LO = floor_L(H1_Q)
THETA_REF_813_HI = ceil_L(THETA_REF_813)


def log_bounds_q(val):
    """Certified rational bounds (lo, hi) for log(val), val >= 1."""
    if val == 1:
        return Q(0), Q(0)
    y = (val - 1) / (val + 1)
    y2 = y * y
    one_m_y2 = 1 - y2
    p = y
    lo = Q(0)
    for k in range(1, 120, 2):
        lo += 2 * p / k
        p *= y2
        rem = 2 * p / ((k + 2) * one_m_y2)
        if rem.numerator * 10**19 < rem.denominator:
            return lo, lo + rem
    return lo, lo + 2 * p / (121 * one_m_y2)


def exp_bounds_q(x):
    """Certified rational bounds (lo, hi) for exp(x), x <= 0."""
    assert x <= 0
    a = -x
    assert a <= 2
    term = Q(1)
    s = Q(1)
    for k in range(1, 30):
        term = term * a / k
        s += term
    rem = (term * a / 30) / (1 - a / 31)
    return 1 / (s + rem), 1 / s


def log_bounds_int_V(a, b):
    """Directed-integer bounds lo/VSC <= log(b/a) <= hi/VSC for integers b >= a > 0."""
    if b == a:
        return 0, 0
    u = b - a
    v = b + a
    u2 = u * u
    v2 = v * v
    den_tail = v2 - u2
    t_lo = (2 * GUARD_V * u) // v
    t_hi = ceil_div(2 * GUARD_V * u, v)
    lo = 0
    hi = 0
    k = 1
    while k <= 301:
        lo += t_lo // k
        hi += ceil_div(t_hi, k)
        t_lo = (t_lo * u2) // v2
        t_hi = ceil_div(t_hi * u2, v2)
        rem_hi = ceil_div(t_hi * v2, (k + 2) * den_tail)
        if rem_hi <= 10**6:
            hi += rem_hi
            break
        k += 2
    else:
        hi += ceil_div(t_hi * v2, 303 * den_tail)
    return lo // GUARD_MUL, ceil_div(hi, GUARD_MUL)


def log_lo_V(a, b):
    return log_bounds_int_V(a, b)[0]


def log_hi_V(a, b):
    return log_bounds_int_V(a, b)[1]


# ---------------------------------------------------------------------------
# O(h^2) directed-integer linear-sieve & antiderivative tables
# ---------------------------------------------------------------------------
def build_sieve_grids(den=DEN, s_max=MAX_S):
    H = 2 * den
    N = s_max * H
    bF_lo = array("q", [SCALE]) * (N + 1)
    bF_hi = array("q", [SCALE]) * (N + 1)
    bf_lo = array("q", [0]) * (N + 1)
    bf_hi = array("q", [0]) * (N + 1)
    F_lo = array("q", [SCALE]) * (N + 1)
    F_hi = array("q", [SCALE]) * (N + 1)
    f_lo = array("q", [0]) * (N + 1)
    f_hi = array("q", [0]) * (N + 1)
    IF_lo = array("q", [0]) * (N + 1)
    IF_hi = array("q", [0]) * (N + 1)
    If_lo = array("q", [0]) * (N + 1)
    If_hi = array("q", [0]) * (N + 1)

    for k in range(H + 1, 3 * H + 1):
        F_lo[k] = (SCALE * H) // k
        F_hi[k] = ceil_div(SCALE * H, k)
    for k in range(2 * H + 1, 4 * H + 1):
        lo, hi = log_bounds_q(Q(k - H, H))
        bf_lo[k] = (lo.numerator * SCALE) // lo.denominator
        bf_hi[k] = ceil_div(hi.numerator * SCALE, hi.denominator)
        f_lo[k] = (bf_lo[k] * H) // k
        f_hi[k] = ceil_div(bf_hi[k] * H, k)

    Mseed = 64
    HM = H * Mseed
    s0_lo = s0_hi = 0
    for m in range(Mseed):
        qa, qb = Q(2 * HM + m, HM), Q(2 * HM + m + 1, HM)
        qm = Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1)
        lb, _ = log_bounds_q(qb - 1)
        _, hm = log_bounds_q(qm - 1)
        fl = (la / qa + lb / qb) / (2 * HM)
        fh = (hm / qm) / HM
        s0_lo += (fl.numerator * SCALE) // fl.denominator
        s0_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    bF_lo[3 * H + 1] = SCALE + s0_lo
    bF_hi[3 * H + 1] = SCALE + s0_hi
    F_lo[3 * H + 1] = (bF_lo[3 * H + 1] * H) // (3 * H + 1)
    F_hi[3 * H + 1] = ceil_div(bF_hi[3 * H + 1] * H, 3 * H + 1)

    s1_lo = s1_hi = 0
    for m in range(Mseed):
        qa, qb = Q(3 * HM + m, HM), Q(3 * HM + m + 1, HM)
        qm = Q(6 * HM + 2 * m + 1, 2 * HM)
        fl = (1 / qm) / HM
        fh = (1 / qa + 1 / qb) / (2 * HM)
        s1_lo += (fl.numerator * SCALE) // fl.denominator
        s1_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    bf_lo[4 * H + 1] = bf_lo[4 * H] + s1_lo
    # F(3+u) = (1 + integral_0^u f(2+v) dv)/(3+u).
    # The trapezoids above bound only the 1/(3+u) term. Since
    # 0 <= f(2+v) = log(1+v)/(2+v) <= v/2, the missing integral
    # from 0 to 1/H is in [0,1/(36 H^3)].
    seed_tail = ceil_div(SCALE, 36 * H**3)
    bf_hi[4 * H + 1] = bf_hi[4 * H] + s1_hi + seed_tail
    h = Q(1, H)
    base_lo, base_hi = log_bounds_q(3+h)
    # log(1+v) >= v/(1+v) gives a separate lower enclosure.
    tail_lo = h**3 / (6*(1+h)*(2+h)*(3+h))
    assert Q(bf_lo[4*H+1],SCALE) <= base_lo + tail_lo
    assert base_hi + h**3/36 <= Q(bf_hi[4*H+1], SCALE)
    if H == 1000:
        assert Q(bf_hi[4*H+1]-seed_tail, SCALE) < base_lo + tail_lo
        assert seed_tail == 2778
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

    if_seed_lo, if_seed_hi = log_bounds_q(Q(H + 1, H))
    IF_lo[H + 1] = (if_seed_lo.numerator * SCALE) // if_seed_lo.denominator
    IF_hi[H + 1] = ceil_div(if_seed_hi.numerator * SCALE, if_seed_hi.denominator)
    for i in range(H + 2, N + 1):
        IF_lo[i] = IF_lo[i - 2] + F_lo[i - 1] // den
        IF_hi[i] = IF_hi[i - 2] + ceil_div(F_hi[i - 2] + F_hi[i], 2 * den)

    if0_lo = if0_hi = 0
    for m in range(Mseed):
        qa, qb = Q(2 * HM + m, HM), Q(2 * HM + m + 1, HM)
        qm = Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1) if qa > 2 else (Q(0), Q(0))
        lb, _ = log_bounds_q(qb - 1)
        _, hm = log_bounds_q(qm - 1)
        fl = (la / qa + lb / qb) / (2 * HM)
        fh = (hm / qm) / HM
        if0_lo += (fl.numerator * SCALE) // fl.denominator
        if0_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    If_lo[2 * H + 1] = if0_lo
    If_hi[2 * H + 1] = if0_hi
    for i in range(2 * H + 2, N + 1):
        If_lo[i] = If_lo[i - 2] + (f_lo[i - 2] + f_lo[i]) // (2 * den)
        If_hi[i] = If_hi[i - 2] + ceil_div(f_hi[i - 1], den)

    return bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, If_lo, If_hi, H


def make_sieve_ops(grids):
    bF_lo_a, bF_hi_a, bf_lo_a, bf_hi_a, F_lo_a, F_hi_a, f_lo_a, f_hi_a, IF_lo_a, IF_hi_a, If_lo_a, If_hi_a, DH = grids
    bF_lo = bF_lo_a.tolist(); bF_hi = bF_hi_a.tolist()
    bf_lo = bf_lo_a.tolist(); bf_hi = bf_hi_a.tolist()
    F_lo = F_lo_a.tolist(); F_hi = F_hi_a.tolist()
    f_lo = f_lo_a.tolist(); f_hi = f_hi_a.tolist()
    IF_lo = IF_lo_a.tolist(); IF_hi = IF_hi_a.tolist()
    If_lo = If_lo_a.tolist(); If_hi = If_hi_a.tolist()
    MAX_IDX = len(F_lo) - 1
    f_lo_max = f_lo[MAX_IDX]
    F_hi_max = F_hi[MAX_IDX]
    IF_lo_max = IF_lo[MAX_IDX]
    IF_hi_max = IF_hi[MAX_IDX]
    If_lo_max = If_lo[MAX_IDX]
    If_hi_max = If_hi[MAX_IDX]

    def F_lo_r(num, den):
        if num <= den: return SCALE
        if num <= 3 * den: return (SCALE * den) // num
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return f_lo_max
        rem = nh - idx * den
        return ((bF_lo[idx] + (f_lo[idx - DH] * rem) // (den * DH)) * den) // num

    def F_hi_r(num, den):
        if num <= den: return SCALE
        if num <= 3 * den: return (SCALE * den + num - 1) // num
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return F_hi_max
        rem = nh - idx * den
        bfh = bF_hi[idx] + ((bF_hi[idx + 1] - bF_hi[idx]) * rem + den - 1) // den
        return (bfh * den + num - 1) // num

    def f_lo_r(num, den):
        if num <= 2 * den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return f_lo_max
        rem = nh - idx * den
        return ((bf_lo[idx] + ((bf_lo[idx + 1] - bf_lo[idx]) * rem) // den) * den) // num

    def f_hi_r(num, den):
        if num <= 2 * den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return F_hi_max
        rem = nh - idx * den
        bfh = bf_hi[idx] + (F_hi[idx - DH] * rem + den * DH - 1) // (den * DH)
        return (bfh * den + num - 1) // num

    def IF_lo_r(num, den):
        if num <= den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return IF_lo_max + (f_lo_max * (num - MAX_S * den)) // den
        rem = nh - idx * den
        return IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * rem) // den

    def IF_hi_r(num, den):
        if num <= den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return IF_hi_max + (F_hi_max * (num - MAX_S * den) + den - 1) // den
        rem = nh - idx * den
        dd = den * DH
        return IF_hi[idx] + (F_hi[idx] * rem + dd - 1) // dd

    def If_lo_r(num, den):
        if num <= 2 * den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return If_lo_max + (f_lo_max * (num - MAX_S * den)) // den
        rem = nh - idx * den
        return If_lo[idx] + (f_lo[idx] * rem) // (den * DH)

    def If_hi_r(num, den):
        if num <= 2 * den: return 0
        nh = num * DH; idx = nh // den
        if idx >= MAX_IDX: return If_hi_max + (F_hi_max * (num - MAX_S * den) + den - 1) // den
        rem = nh - idx * den
        return If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * rem + den - 1) // den

    def Phi_F_lo(R, a, b):
        if R <= 3 * a or b <= a: return 0
        be = b if R >= 3 * b else R // 3
        if be <= a: return 0
        va = (F_lo_r(R, a) * L) // a
        vb = ceil_div(F_hi_r(R, be) * L, be)
        return va - vb if va > vb else 0

    def Phi_F_hi(R, a, b):
        if R <= 3 * a or b <= a: return 0
        be = b if R >= 3 * b else ceil_div(R, 3)
        if be <= a: return 0
        va = ceil_div(F_hi_r(R, a) * L, a)
        vb = (F_lo_r(R, be) * L) // be
        return va - vb if va > vb else 0

    def Phi_f_lo(R, a, b):
        # Returning zero for a partially active interval is conservative here.
        if R <= 2 * b or b <= a: return 0
        va = (f_lo_r(R, a) * L) // a
        vb = ceil_div(f_hi_r(R, b) * L, b)
        return va - vb if va > vb else 0

    def Phi_f_hi(R, a, b):
        # For 2a < R <= 2b the right term vanishes but the left is positive.
        if R <= 2 * a or b <= a: return 0
        va = ceil_div(f_hi_r(R, a) * L, a)
        vb = (f_lo_r(R, b) * L) // b
        return va - vb if va > vb else 0

    # Exact antiderivatives for 8/13 concave branch on [0, 1/4]:
    #   min(A1/u - 1/2, A2/u - 19/12)  (slope -7/12 => p_num=19, p_den=12, cn=13, cd=12)
    #   Crossover u_* = 12 * (A2 - A1) / 13.
    def Psi_F_hi_813(A1, A2, a, b):
        if b <= a: return 0
        diffA = A2 - A1
        cd_d = 12 * diffA
        tot = 0
        if cd_d > 13 * a:
            if 13 * b <= cd_d:
                n1, d1 = 2 * A1 - b, 2 * b
            else:
                n1, d1 = 13 * A1 - 6 * diffA, cd_d
            assert A1 > 0 and n1 >= d1
            d = IF_hi_r(2 * A1 - a, 2 * a) - IF_lo_r(n1, d1)
            if d > 0:
                tot += (d * L + A1 - 1) // A1
        if cd_d < 13 * b:
            if 13 * a >= cd_d:
                n0, d0 = 12 * A2 - 19 * a, 12 * a
            else:
                n0, d0 = 13 * A2 - 19 * diffA, cd_d
            n1, d1 = 12 * A2 - 19 * b, 12 * b
            assert A2 > 0 and n1 >= d1
            d = IF_hi_r(n0, d0) - IF_lo_r(n1, d1)
            if d > 0:
                tot += (d * L + A2 - 1) // A2
        return tot

    def Psi_F_hi_813_b1(A1, a, b):
        d = IF_hi_r(2 * A1 - a, 2 * a) - IF_lo_r(2 * A1 - b, 2 * b)
        return (d * L + A1 - 1) // A1 if d > 0 else 0

    def Psi_F_hi_813_b2(A2, a, b):
        d = IF_hi_r(12 * A2 - 19 * a, 12 * a) - IF_lo_r(12 * A2 - 19 * b, 12 * b)
        return (d * L + A2 - 1) // A2 if d > 0 else 0

    def Psi_f_lo_813(A1, A2, a, b):
        if b <= a: return 0
        diffA = A2 - A1
        cd_d = 12 * diffA
        tot = 0
        if cd_d > 13 * a:
            if 13 * b <= cd_d:
                n1, d1 = 2 * A1 - b, 2 * b
            else:
                n1, d1 = 13 * A1 - 6 * diffA, cd_d
            assert A1 > 0 and n1 >= 2 * d1
            d = If_lo_r(2 * A1 - a, 2 * a) - If_hi_r(n1, d1)
            if d > 0:
                tot += (d * L) // A1
        if cd_d < 13 * b:
            if 13 * a >= cd_d:
                n0, d0 = 12 * A2 - 19 * a, 12 * a
            else:
                n0, d0 = 13 * A2 - 19 * diffA, cd_d
            n1, d1 = 12 * A2 - 19 * b, 12 * b
            assert A2 > 0 and n1 >= 2 * d1
            d = If_lo_r(n0, d0) - If_hi_r(n1, d1)
            if d > 0:
                tot += (d * L) // A2
        return tot

    def Psi_f_lo_813_b1(A1, a, b):
        d = If_lo_r(2 * A1 - a, 2 * a) - If_hi_r(2 * A1 - b, 2 * b)
        return (d * L) // A1 if d > 0 else 0

    def Psi_f_lo_813_b2(A2, a, b):
        d = If_lo_r(12 * A2 - 19 * a, 12 * a) - If_hi_r(12 * A2 - 19 * b, 12 * b)
        return (d * L) // A2 if d > 0 else 0

    def F_mid(s):
        if s <= 1.0: return 1.0
        if s <= 3.0: return 1.0 / s
        idx = int(s * DH)
        if idx >= MAX_IDX: return 0.5 * (F_lo[MAX_IDX] + F_hi[MAX_IDX]) / SCALE
        r = s * DH - idx
        return (0.5 * (F_lo[idx] + F_hi[idx]) * (1.0 - r) + 0.5 * (F_lo[idx + 1] + F_hi[idx + 1]) * r) / SCALE

    def f_mid(s):
        if s <= 2.0: return 0.0
        idx = int(s * DH)
        if idx >= MAX_IDX: return 0.5 * (f_lo[MAX_IDX] + f_hi[MAX_IDX]) / SCALE
        r = s * DH - idx
        return (0.5 * (f_lo[idx] + f_hi[idx]) * (1.0 - r) + 0.5 * (f_lo[idx + 1] + f_hi[idx + 1]) * r) / SCALE

    return (
        F_lo_r, F_hi_r, f_lo_r, f_hi_r, IF_lo_r, IF_hi_r, If_lo_r, If_hi_r,
        Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi,
        Psi_F_hi_813, Psi_F_hi_813_b1, Psi_F_hi_813_b2,
        Psi_f_lo_813, Psi_f_lo_813_b1, Psi_f_lo_813_b2,
        F_mid, f_mid,
    )


# ---------------------------------------------------------------------------
# Directed-integer model functions (SV-82 assumed inputs)
#   Discipline:
#     - _v_new2_single_lo/hi: full v_NEW2_rev incl. repaired (1/4, 9/34] branch,
#       used EXCLUSIVELY for single primes p_1 = x^{t_1}!
#     - _v_new2_subsum_lo/hi: piecewise-linear concave [0, 1/4] branch (falling back to
#       max(v_lich, 1/2) above 1/4), used for all multi-prime subsums!
# ---------------------------------------------------------------------------
def _v_lich_lo(tl, th):
    return min((L + tl) // 2, (32 * L - 34 * th) // 39, V_LICH_C0_L - (3 * th + 1) // 2)


def _v_lich_hi(tl, th):
    return min((L + th + 1) // 2, (32 * L - 34 * tl + 38) // 39, V_LICH_C0_L - (3 * tl) // 2)


def _v_new2_single_lo(tl, th):
    vl = _v_lich_lo(tl, th)
    if th <= QTR_L:
        vb = min((L + tl) // 2, (9 * L - 7 * th) // 12)
    elif th <= T_934_LO:
        # Sound across [0, 1/4] U (1/4, 9/34]: on (1/4, 9/34], ext <= 13/24 < 29/48!
        ext = min((7 * L - 15 * th) // 6, (6 * L - 17 * th) // 3)
        vb = min((L + tl) // 2, ext)
    else:
        vb = 0
    return max(vl, vb, HALF_L)


def _v_new2_single_hi(tl, th):
    vl = _v_lich_hi(tl, th)
    if tl <= QTR_L:
        vb = min((L + th + 1) // 2, (9 * L - 7 * tl + 11) // 12)
    elif tl <= T_934_HI:
        vb = min((7 * L - 15 * tl + 5) // 6, (6 * L - 17 * tl + 2) // 3)
    else:
        vb = 0
    return max(vl, vb, HALF_L)


def _v_new2_subsum_lo(tl, th):
    vl = _v_lich_lo(tl, th)
    vb = min((L + tl) // 2, (9 * L - 7 * th) // 12) if th <= QTR_L else 0
    return max(vl, vb, HALF_L)


def _v_new2_subsum_hi(tl, th):
    vl = _v_lich_hi(tl, th)
    vb = min((L + th + 1) // 2, (9 * L - 7 * tl + 11) // 12) if tl <= QTR_L else 0
    return max(vl, vb, HALF_L)


def _v_new2_pt_lo(s):
    """Exact pointwise lower bound on piecewise-linear concave domain s in [0, 1/4]."""
    assert s <= QTR_L
    a = (L + s) // 2
    c = V_NEW2_C0_L - (7 * s + 11) // 12
    return a if a <= c else c


def _v_new2_pt_hi(s):
    """Exact pointwise upper bound on piecewise-linear concave domain s in [0, 1/4]."""
    assert s <= QTR_L
    a = (L + s + 1) // 2
    c = V_NEW2_C0_L - (7 * s) // 12
    return a if a <= c else c


def _w_new2_lo(xl, xh, yl, yh, zl, zh):
    # Use only the model w_NEW2 on ordered arguments. Transfer remains conditional.
    val = min(PEAK_NEW2_LO - (7 * zh + 25) // 26, (5 * L - 4 * zh) // 8, L - 2 * yh)
    return val if val >= (L + xh + 1) // 2 else 0


def _w_new2_hi(xl, xh, yl, yh, zl, zh):
    val = min(PEAK_NEW2_HI - (7 * zl) // 26, (5 * L - 4 * zl + 7) // 8, L - 2 * yl)
    return val if val >= (L + xl) // 2 else 0


def _safe_b_clip_813(sIl, sIh, mc, Ph, sq, b, cb):
    """Exact directed-integer upper clip keeping s_I + t in concave [0, 1/4)
    and satisfying T(s_I + t) > max(mc + t, Ph + cb*t + SLACK, sq + SLACK)."""
    return min(
        b, QTR_L - sIh - 1,
        (12 * (V_NEW2_C0_L - SLACK_L - mc) - 7 * sIh - 1) // 19,
        (12 * (V_NEW2_C0_L - 2 * SLACK_L - Ph) - 7 * sIh - 1) // (12 * cb + 7),
        (12 * (V_NEW2_C0_L - 2 * SLACK_L - sq) - 7 * sIh - 1) // 7,
        (L + sIl - 2 * (Ph + 2 * SLACK_L) - 1) // (2 * cb - 1),
        L + sIl - 2 * (mc + SLACK_L) - 1,
    )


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


# ---------------------------------------------------------------------------
# Worker pool global state
# ---------------------------------------------------------------------------
_G = None
_OPS = None


def _init_worker(grids):
    global _G, _OPS
    _G = grids
    _OPS = make_sieve_ops(grids)


# ---------------------------------------------------------------------------
# SUITE 1: 6-Mark Directed-Integer Upper Sieve 2K_cert_8_13 (rho=1/5, M=160)
# ---------------------------------------------------------------------------
def _work_2K_813_row(args):
    i, j0, j1, M, elo, ehi, n_sl4, n_sl5, n_sl6 = args
    (
        Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi,
        Psi_F_hi_813, Psi_F_hi_b1, Psi_F_hi_b2,
        Psi_f_lo_813, Psi_f_lo_b1, Psi_f_lo_b2,
    ) = _OPS[8:18]
    F_lo_a, F_hi_a, f_lo_a, f_hi_a, IF_lo_a, IF_hi_a, If_lo_a, If_hi_a, DH_L = _G[4:13]
    F_hi_t = F_hi_a.tolist(); f_lo_t = f_lo_a.tolist()
    IF_lo_t = IF_lo_a.tolist(); IF_hi_t = IF_hi_a.tolist()
    If_lo_t = If_lo_a.tolist(); If_hi_t = If_hi_a.tolist()
    MAX_IDX = len(F_hi_t) - 1
    f_lo_max = f_lo_t[MAX_IDX]; F_hi_max = F_hi_t[MAX_IDX]
    IF_lo_max = IF_lo_t[MAX_IDX]; IF_hi_max = IF_hi_t[MAX_IDX]
    If_lo_max = If_lo_t[MAX_IDX]; If_hi_max = If_hi_t[MAX_IDX]
    L_LOC = L; MS = MAX_S
    t4_min = int(0.018 * L)
    t5_min = int(0.016 * L)
    t6_min = int(0.015 * L)
    TRH = THETA_REF_813_HI
    PK_LO, PK_HI = PEAK_NEW2_LO, PEAK_NEW2_HI
    MU_L, MU_H = MU_NEW2_LO, MU_NEW2_HI
    MU_B1 = MU_L - 10
    MU_B2 = MU_H + 10
    SL = SLACK_L

    def vmax_on(slo, shi):
        if slo <= MU_H and MU_L <= shi:
            return PK_HI - SL
        v1, v2 = _v_new2_pt_hi(slo), _v_new2_pt_hi(shi)
        return (v1 if v1 >= v2 else v2) - SL

    def T3_813_lo(xlo, xhi, ylo, yhi, zlo, zhi):
        best = _v_new2_single_lo(xlo, xhi)
        if xhi <= MU_L:
            for cand in (
                _v_new2_single_lo(ylo, yhi),
                _v_new2_subsum_lo(xlo + ylo, xhi + yhi),
                _v_new2_subsum_lo(xlo + ylo + zlo, xhi + yhi + zhi),
                _w_new2_lo(xlo, xhi, ylo, yhi, zlo, zhi),
                _w_new2_lo(xlo, xhi, zlo, zhi, ylo, yhi),
            ):
                if cand > best:
                    best = cand
            vxz = _v_new2_subsum_lo(xlo + zlo, xhi + zhi)
            if vxz >= xhi + 2 * yhi + zhi and vxz > best:
                best = vxz
            vyz = _v_new2_subsum_lo(ylo + zlo, yhi + zhi)
            if vyz >= 2 * xhi + yhi + zhi and vyz > best:
                best = vyz
        return best - SL

    def U_diff_hi(t3c, P2l, P2h, za, zb):
        if zb <= za:
            return 0
        b_cap = min(zb, (t3c - P2h) // 3)
        tot = 0
        if b_cap > za:
            d = Phi_F_hi(TRH - P2h, za, b_cap) - Phi_F_lo(t3c - P2h, za, b_cap)
            if d > 0:
                tot = d
        z2 = b_cap if b_cap > za else za
        if zb > z2:
            d2 = Phi_F_hi(TRH - P2l, z2, zb) - Phi_F_lo(t3c - P2h, z2, zb)
            if d2 > 0:
                tot += d2
        return tot

    min_g5_ub = (SCALE * VSC) // (4 * 10**9)       # 1.0e-9 gate (zero soundness loss!)
    min_g6_ub = (SCALE * VSC) // (4 * 25 * 10**7)  # 4.0e-9 gate (fast & tight!)

    u_tot = g4 = g5 = g6_u = g6_m = g6_s = 0
    c4 = c5 = c6_u = c6_m = c6_s = 0
    xlo, xhi = elo[i], ehi[i + 1]
    if xhi <= H1_LO:
        return 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
    il, ih = ehi[i], elo[i + 1]
    xa0 = max(xlo, H1_LO)
    lx_hi = ((xhi - xa0) * (xhi + xa0) * VSC + 2 * xa0 * xhi - 1) // (2 * xa0 * xhi)
    x_lo_g4, y_lo_g4, z_lo_g4, z_hi_g4 = int(0.064 * L), int(0.048 * L), int(0.030 * L), int(0.125 * L)

    for j in range(j0, j1):
        ylo, yhi = elo[j], ehi[j + 1]
        if yhi <= H1_LO:
            continue
        jl, jh = ehi[j], elo[j + 1]
        ya0 = max(ylo, H1_LO)
        ly_hi = ((yhi - ya0) * (yhi + ya0) * VSC + 2 * ya0 * yhi - 1) // (2 * ya0 * yhi)
        area_hi = ((lx_hi * lx_hi + 2 * VSC - 1) // (2 * VSC)) if i == j else ((lx_hi * ly_hi + VSC - 1) // VSC)
        P2_lo, P2_hi = xlo + ylo, xhi + yhi
        u_hi_max = min(yhi, (TRH - P2_lo) // 3)

        for k in range(j + 1):
            zlo, zhi = elo[k], ehi[k + 1]
            if zhi <= H1_LO:
                continue
            za = max(zlo, H1_LO)
            if za >= u_hi_max:
                continue
            zb = min(zhi, u_hi_max)
            kl, kh = ehi[k], elo[k + 1]
            t3c = T3_813_lo(xlo, xhi, ylo, yhi, zlo, zhi)
            in_g4 = (
                i > j > k and k >= 1 and xhi <= MU_L
                and xlo >= x_lo_g4 and ylo >= y_lo_g4 and zlo >= z_lo_g4 and zhi <= z_hi_g4
                and t3c > ih + jh + 3 * kh + SL and il < ih and jl < jh and kl < kh
            )
            if not in_g4:
                if xlo > H1_LO and ylo > H1_LO and zlo > H1_LO and (xhi - xlo) > 1500:
                    xm, ym, zm = (xlo + xhi) // 2, (ylo + yhi) // 2, (za + zb) // 2
                    for xa, xb in ((xlo, xm), (xm, xhi)):
                        lxs = ((xb - xa) * (xb + xa) * VSC + 2 * xa * xb - 1) // (2 * xa * xb)
                        for ya, yb in ((ylo, ym), (ym, yhi)):
                            if i == j and ya >= xb:
                                continue
                            lys = ((yb - ya) * (yb + ya) * VSC + 2 * ya * yb - 1) // (2 * ya * yb)
                            asub = ((lxs * lxs + 2 * VSC - 1) // (2 * VSC)) if (i == j and xa == ya and xb == yb) else ((lxs * lys + VSC - 1) // VSC)
                            p2l, p2h = xa + ya, xb + yb
                            uhm = min(yb, (TRH - p2l) // 3)
                            for za2, zb2 in ((za, zm), (zm, zb)):
                                if j == k and za2 >= yb:
                                    continue
                                z2b = min(zb2, uhm)
                                if za2 < z2b:
                                    u_tot += asub * U_diff_hi(T3_813_lo(xa, xb, ya, yb, za2, zb2), p2l, p2h, za2, z2b)
                else:
                    u_tot += area_hi * U_diff_hi(t3c, P2_lo, P2_hi, za, zb)
                continue

            # Disjoint-box exact choice: min(Choice A: box-const t3c - G4 - G5 - G6, Choice B: 2x2x2 T3)
            u_coarse_box = u_222_box = 0
            xm, ym, zm = (xlo + xhi) // 2, (ylo + yhi) // 2, (za + zb) // 2
            for xa, xb in ((xlo, xm), (xm, xhi)):
                lxs = ((xb - xa) * (xb + xa) * VSC + 2 * xa * xb - 1) // (2 * xa * xb)
                for ya, yb in ((ylo, ym), (ym, yhi)):
                    lys = ((yb - ya) * (yb + ya) * VSC + 2 * ya * yb - 1) // (2 * ya * yb)
                    asub = (lxs * lys + VSC - 1) // VSC
                    p2l, p2h = xa + ya, xb + yb
                    uhm = min(yb, (TRH - p2l) // 3)
                    for za2, zb2 in ((za, zm), (zm, zb)):
                        z2b = min(zb2, uhm)
                        if za2 < z2b:
                            u_coarse_box += asub * U_diff_hi(t3c, p2l, p2h, za2, z2b)
                            u_222_box += asub * U_diff_hi(T3_813_lo(xa, xb, ya, yb, za2, zb2), p2l, p2h, za2, z2b)

            g4_box = g5_box = g6u_box = g6m_box = g6s_box = 0
            c4_box = c5_box = c6u_box = c6m_box = c6s_box = 0

            lx_lo = (2 * (ih - il) * VSC) // (il + ih)
            ly_lo = (2 * (jh - jl) * VSC) // (jl + jh)
            lz_lo = (2 * (kh - kl) * VSC) // (kl + kh)
            vol3 = (((lx_lo * ly_lo) // VSC) * lz_lo) // VSC
            tl0, tl1, tl2 = (2 * il * ih) // (il + ih), (2 * jl * jh) // (jl + jh), (2 * kl * kh) // (kl + kh)
            P3_tlo, P3_hi = tl0 + tl1 + tl2, ih + jh + kh
            P3_lo = il + jl + kl
            mid0, mid1, mid2 = (il + ih) >> 1, (jl + jh) >> 1, (kl + kh) >> 1
            sq3 = max(2 * ih, ih + 2 * jh, ih + jh + 2 * kh)
            sub3 = []
            for mask in range(8):
                m0, m1, m2 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
                sIh = (ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0)
                if sIh >= QTR_L:
                    continue
                mc = 0; rh = sIh
                if not m0:
                    if rh + 2 * ih > mc: mc = rh + 2 * ih
                    rh += ih
                if not m1:
                    if rh + 2 * jh > mc: mc = rh + 2 * jh
                    rh += jh
                if not m2:
                    if rh + 2 * kh > mc: mc = rh + 2 * kh
                if mc < PK_LO:
                    sIl = (il if m0 else 0) + (jl if m1 else 0) + (kl if m2 else 0)
                    mm = (mid0 if m0 else 0) + (mid1 if m1 else 0) + (mid2 if m2 else 0)
                    sub3.append((mask, sIl, sIh, mc, mm, m0, m1, m2))
            if not sub3:
                u_tot += u_222_box
                continue
            t4_max = min(kl, (t3c - P3_hi - SL) // 2)
            if t4_max <= t4_min + 1000:
                u_tot += u_222_box
                continue

            for s4 in range(n_sl4):
                a4 = t4_min + (t4_max - t4_min) * s4 // n_sl4
                b4 = t4_min + (t4_max - t4_min) * (s4 + 1) // n_sl4
                if b4 <= a4 + 500 or 2 * b4 > t3c - P3_hi - SL or P3_hi + 2 * b4 + SL >= PK_LO:
                    continue
                best_d4 = 0; m4 = None; cands4 = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3:
                    if sIh + a4 >= QTR_L: continue
                    bs = _safe_b_clip_813(sIl, sIh, mc, P3_hi, sq3, b4, 2)
                    if bs <= a4 + 500 or _v_new2_pt_lo(sIl + a4) - SL <= sq3 + SL: continue
                    gain = _v_new2_pt_lo(((a4 + bs) >> 1) + mm) - SL - t3c
                    if gain > 0:
                        cands4.append(((bs - a4) * gain, mask, sIl, sIh, bs, m0, m1, m2))
                cands4.sort(reverse=True)
                for _, mask, sIl, sIh, bs, m0, m1, m2 in cands4[:2]:
                    phi_base = Phi_f_lo(t3c - P3_tlo, a4, bs)
                    if phi_base <= 0: continue
                    cap8 = 8 * phi_base
                    vmax_b = vmax_on(sIl + a4, sIh + bs)
                    p4_lb_r = vmax_b + SL - P3_lo
                    phi_lb4 = Phi_f_lo(p4_lb_r, a4, bs) if 2 * bs <= p4_lb_r else 0
                    if phi_lb4 >= phi_base: continue
                    b1_only = (sIh + bs <= MU_B1)
                    b2_only = (sIl + a4 >= MU_B2)
                    d0_ab = 2 * a4; d1_ab = 2 * bs; d0_dd = d0_ab * DH_L
                    sum_hi = 0; k4 = 0; early4 = False
                    for c0 in (ih, il):
                        s0 = c0 if m0 else 0
                        for c1 in (jh, jl):
                            s1 = s0 + (c1 if m1 else 0); p01 = c0 + c1
                            for c2 in (kh, kl):
                                sIw = s1 + (c2 if m2 else 0); P3w = p01 + c2
                                if b1_only:
                                    A1 = (L_LOC + sIw) // 2 - SL - P3w
                                    n0 = 2 * A1 - a4; nh = n0 * DH_L; ix = nh // d0_ab
                                    ih0 = (IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab) if ix >= MAX_IDX else (IF_hi_t[ix] + (F_hi_t[ix] * (nh - ix * d0_ab) + d0_dd - 1) // d0_dd)
                                    n1 = 2 * A1 - bs; nh = n1 * DH_L; ix = nh // d1_ab
                                    il1 = (IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab) if ix >= MAX_IDX else (IF_lo_t[ix] + ((IF_lo_t[ix + 1] - IF_lo_t[ix]) * (nh - ix * d1_ab)) // d1_ab)
                                    if ih0 > il1: sum_hi += ((ih0 - il1) * L_LOC + A1 - 1) // A1
                                elif b2_only:
                                    sum_hi += Psi_F_hi_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
                                else:
                                    sum_hi += Psi_F_hi_813((L_LOC + sIw) // 2 - SL - P3w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
                                k4 += 1
                                if sum_hi + (8 - k4) * phi_lb4 >= cap8:
                                    early4 = True; break
                            if early4: break
                        if early4: break
                    if not early4 and sum_hi < cap8:
                        d4 = phi_base - ((sum_hi + 7) >> 3)
                        if d4 > best_d4:
                            best_d4 = d4
                            vl = _v_new2_pt_lo(sIl + a4) - SL
                            vh = _v_new2_pt_lo(sIh + bs) - SL
                            m4 = (mask, vl if vl <= vh else vh, vmax_b) if bs == b4 else (-1, vmax_b)
                if best_d4 > 0:
                    g4_box += vol3 * best_d4
                    c4_box += 1

                # --- G_5 (lower, +) ---
                if n_sl5 <= 0 or a4 < int(0.022 * L): continue
                P4h = P3_hi + b4
                t5_max = min(a4, (PK_LO - P4h - SL) // 3)
                if t5_max <= t5_min + 1000: continue
                sq4 = max(sq3, P3_hi + 2 * b4)
                if sq4 + SL >= PK_LO: continue
                P4l = P3_lo + a4
                tl3 = (2 * a4 * b4) // (a4 + b4)
                P4_J = P3_tlo + tl3
                mid3 = (a4 + b4) >> 1
                t4_hi_b = t3c if m4 is None else max(t3c, m4[2] if m4[0] != -1 else m4[1])
                if t4_hi_b >= PK_LO - SL: continue
                vol4 = (vol3 * ((2 * (b4 - a4) * VSC) // (a4 + b4))) // VSC
                if vol4 * Phi_F_hi(PK_LO - P4l, t5_min, t5_max) < min_g5_ub:
                    continue
                m4_exact = (m4 is not None and m4[0] != -1 and m4[1] >= t3c)
                if m4_exact:
                    mask4, v4_min, _ = m4
                    p1_4 = (tl0 >> 1 if mask4 & 1 else tl0) + (tl1 >> 1 if mask4 & 2 else tl1) + (tl2 >> 1 if mask4 & 4 else tl2) + (tl3 >> 1)
                    p2_4 = (
                        ((19 * tl0) // 12 if mask4 & 1 else tl0)
                        + ((19 * tl1) // 12 if mask4 & 2 else tl1)
                        + ((19 * tl2) // 12 if mask4 & 4 else tl2)
                        + ((19 * tl3) // 12)
                    )
                    rj_4 = min(HALF_L - SL - p1_4, V_NEW2_C0_L - SL - p2_4)
                sub4 = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3:
                    rh0 = sIh + ((0 if m0 else ih) + (0 if m1 else jh) + (0 if m2 else kh))
                    mc0 = max(mc, rh0 + 2 * b4)
                    if mc0 < PK_LO: sub4.append((mask, sIl, sIh, mc0, mm, m0, m1, m2, 0))
                    sIh1 = sIh + b4
                    if sIh1 < QTR_L:
                        mc1 = mc + b4
                        if mc1 < PK_LO: sub4.append((mask | 8, sIl + a4, sIh1, mc1, mm + mid3, m0, m1, m2, 1))
                if not sub4: continue

                for s5 in range(n_sl5):
                    a5 = t5_min + (t5_max - t5_min) * s5 // n_sl5
                    b5 = t5_min + (t5_max - t5_min) * (s5 + 1) // n_sl5
                    if b5 <= a5 + 500 or P4h + 3 * a5 + SL >= PK_LO: continue
                    best_sc5 = 0; best_c5 = None
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4:
                        if sIh + a5 >= QTR_L: continue
                        bs = _safe_b_clip_813(sIl, sIh, mc, P4h, sq4, b5, 3)
                        if bs <= a5 + 500 or _v_new2_pt_lo(sIl + a5) - SL <= sq4 + SL: continue
                        gain = _v_new2_pt_lo(((a5 + bs) >> 1) + mm) - SL - t4_hi_b
                        if gain > 0 and (bs - a5) * gain > best_sc5:
                            best_sc5 = (bs - a5) * gain
                            best_c5 = (mask, sIl, sIh, bs, m0, m1, m2, m3)
                    best_d5 = 0; m5 = None
                    if best_c5 is not None:
                        mask, sIl, sIh, bs, m0, m1, m2, m3 = best_c5
                        if t4_hi_b - P4l <= 3 * a5: pbh5 = 0
                        elif m4_exact and v4_min - P4h >= 3 * bs: pbh5 = Phi_F_hi(rj_4, a5, bs)
                        elif m4_exact:
                            zm = (v4_min - P4h) // 3
                            pbh5 = (Phi_F_hi(rj_4, a5, zm) + Phi_F_hi(t4_hi_b - P4l, zm, bs)) if zm > a5 else Phi_F_hi(t4_hi_b - P4l, a5, bs)
                        elif t4_hi_b - P4h >= 3 * bs: pbh5 = Phi_F_hi(t4_hi_b - P4_J, a5, bs)
                        else:
                            zm = (t4_hi_b - P4h) // 3
                            pbh5 = (Phi_F_hi(t4_hi_b - P4_J, a5, zm) + Phi_F_hi(t4_hi_b - P4l, zm, bs)) if zm > a5 else Phi_F_hi(t4_hi_b - P4l, a5, bs)
                        phi_ub5 = Phi_F_hi(vmax_on(sIl + a5, sIh + bs) + SL - P4l, a5, bs)
                        if phi_ub5 > pbh5 and vol4 * (phi_ub5 - pbh5) >= min_g5_ub:
                            need16 = 16 * pbh5
                            b1_only = (sIh + bs <= MU_B1)
                            b2_only = (sIl + a5 >= MU_B2)
                            d0_ab = 2 * a5; d1_ab = 2 * bs; d0_dd = d0_ab * DH_L
                            sp5 = 0; k5 = 0; early5 = False
                            for c0 in (ih, il):
                                s0 = c0 if m0 else 0
                                for c1 in (jh, jl):
                                    s1 = s0 + (c1 if m1 else 0); p01 = c0 + c1
                                    for c2 in (kh, kl):
                                        s2 = s1 + (c2 if m2 else 0); p012 = p01 + c2
                                        for c3 in (b4, a4):
                                            sIw = s2 + (c3 if m3 else 0); P4w = p012 + c3
                                            if b1_only:
                                                A1 = (L_LOC + sIw) // 2 - SL - P4w
                                                n0 = 2 * A1 - a5; nh = n0 * DH_L; ix = nh // d0_ab
                                                il0 = (If_lo_max + (f_lo_max * (n0 - MS * d0_ab)) // d0_ab) if ix >= MAX_IDX else (If_lo_t[ix] + (f_lo_t[ix] * (nh - ix * d0_ab)) // d0_dd)
                                                n1 = 2 * A1 - bs; nh = n1 * DH_L; ix = nh // d1_ab
                                                ih1 = (If_hi_max + (F_hi_max * (n1 - MS * d1_ab) + d1_ab - 1) // d1_ab) if ix >= MAX_IDX else (If_hi_t[ix] + ((If_hi_t[ix + 1] - If_hi_t[ix]) * (nh - ix * d1_ab) + d1_ab - 1) // d1_ab)
                                                if il0 > ih1: sp5 += ((il0 - ih1) * L_LOC) // A1
                                            elif b2_only:
                                                sp5 += Psi_f_lo_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P4w, a5, bs)
                                            else:
                                                sp5 += Psi_f_lo_813((L_LOC + sIw) // 2 - SL - P4w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P4w, a5, bs)
                                            k5 += 1
                                            if sp5 + (16 - k5) * phi_ub5 <= need16:
                                                early5 = True; break
                                        if early5: break
                                    if early5: break
                                if early5: break
                            if not early5:
                                d5 = (sp5 >> 4) - pbh5
                                if d5 > 0:
                                    best_d5 = d5
                                    vl = _v_new2_pt_lo(sIl + a5) - SL
                                    vh = _v_new2_pt_lo(sIh + bs) - SL
                                    m5 = (mask, vl if vl <= vh else vh, bs)
                                    g5_box += vol4 * d5
                                    c5_box += 1

                    # --- G_6 (upper, -): up / mid / same modes ---
                    if n_sl6 <= 0 or a5 < int(0.019 * L): continue
                    if best_d5 > 0 and m5[1] >= t4_hi_b:
                        mode6 = 1; mask5, t5_req, bs5 = m5
                        tl4 = (2 * a5 * bs5) // (a5 + bs5)
                        p1_5 = (tl0 >> 1 if mask5 & 1 else tl0) + (tl1 >> 1 if mask5 & 2 else tl1) + (tl2 >> 1 if mask5 & 4 else tl2) + (tl3 >> 1 if mask5 & 8 else tl3) + (tl4 >> 1)
                        p2_5 = (
                            ((19 * tl0) // 12 if mask5 & 1 else tl0)
                            + ((19 * tl1) // 12 if mask5 & 2 else tl1)
                            + ((19 * tl2) // 12 if mask5 & 4 else tl2)
                            + ((19 * tl3) // 12 if mask5 & 8 else tl3)
                            + ((19 * tl4) // 12)
                        )
                        rj5 = min(HALF_L - SL - p1_5, V_NEW2_C0_L - SL - p2_5)
                    elif m4_exact and v4_min > P4h + 3 * b5 + SL:
                        mode6 = 2; bs5 = b5; t5_req = v4_min; rj5 = rj_4 - (2 * a5 * b5) // (a5 + b5)
                    elif m4 is None and t3c > P4h + 3 * b5 + SL:
                        mode6 = 3; bs5 = b5; t5_req = t3c; rj5 = t3c - (P4_J + (2 * a5 * b5) // (a5 + b5))
                    else:
                        continue
                    if t5_req >= PK_LO - SL: continue
                    P5h = P4h + bs5
                    t6_max = min(a5, (t5_req - P5h - SL) // 2)
                    if t6_max <= t6_min + 2000: continue
                    sq5 = max(sq4, P4h + 2 * bs5)
                    if sq5 + SL >= PK_LO or P5h + 2 * t6_min + SL >= PK_LO: continue
                    rem_h4 = ih + jh + kh + b4
                    mid4 = (a5 + bs5) >> 1
                    sub5 = []
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4:
                        rh0 = rem_h4 - ((ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0) + (b4 if m3 else 0)) + sIh
                        mc0 = max(mc, rh0 + 2 * bs5)
                        if mc0 < PK_LO and sIh + t6_min < QTR_L:
                            sub5.append((sIl, sIh, mc0, mm, m0, m1, m2, m3, 0))
                        sIh1 = sIh + bs5
                        if sIh1 + t6_min < QTR_L:
                            mc1 = mc + bs5
                            if mc1 < PK_LO:
                                sub5.append((sIl + a5, sIh1, mc1, mm + mid4, m0, m1, m2, m3, 1))
                    if not sub5: continue
                    vol5 = (vol4 * ((2 * (bs5 - a5) * VSC) // (a5 + bs5))) // VSC
                    P5l = P4l + a5
                    if vol5 * (Phi_f_lo(rj5, t6_min, t6_max) - Phi_f_lo(PK_LO - P5l, t6_min, t6_max)) < min_g6_ub:
                        continue
                    for s6 in range(n_sl6):
                        a6 = t6_min + (t6_max - t6_min) * s6 // n_sl6
                        b6 = min(t6_min + (t6_max - t6_min) * (s6 + 1) // n_sl6, (t5_req - P5h - SL) // 2)
                        if b6 <= a6 + 500 or P5h + 2 * a6 + SL >= PK_LO: continue
                        best_sc6 = 0; best_c6 = None
                        for (sIl, sIh, mc, mm, m0, m1, m2, m3, m4b) in sub5:
                            if sIh + a6 >= QTR_L: continue
                            bs = _safe_b_clip_813(sIl, sIh, mc, P5h, sq5, b6, 2)
                            if bs <= a6 + 500 or _v_new2_pt_lo(sIl + a6) - SL <= sq5 + SL: continue
                            gain = _v_new2_pt_lo(((a6 + bs) >> 1) + mm) - SL - t5_req
                            if gain > 0 and (bs - a6) * gain > best_sc6:
                                best_sc6 = (bs - a6) * gain
                                best_c6 = (sIl, sIh, bs, m0, m1, m2, m3, m4b)
                        if best_c6 is None: continue
                        sIl, sIh, bs, m0, m1, m2, m3, m4b = best_c6
                        phi_base = Phi_f_lo(rj5, a6, bs)
                        if phi_base <= 0: continue
                        p5_lb_r = vmax_on(sIl + a6, sIh + bs) + SL - P5l
                        phi_lb6 = Phi_f_lo(p5_lb_r, a6, bs) if 2 * bs <= p5_lb_r else 0
                        if phi_lb6 >= phi_base or vol5 * (phi_base - phi_lb6) < min_g6_ub:
                            continue
                        cap32 = 32 * phi_base
                        b1_only = (sIh + bs <= MU_B1)
                        b2_only = (sIl + a6 >= MU_B2)
                        d0_ab = 2 * a6; d1_ab = 2 * bs; d0_dd = d0_ab * DH_L
                        sum_hi = 0; k6 = 0; early6 = False
                        for c0 in (ih, il):
                            s0 = c0 if m0 else 0
                            for c1 in (jh, jl):
                                s1 = s0 + (c1 if m1 else 0); p1_ = c0 + c1
                                for c2 in (kh, kl):
                                    s2 = s1 + (c2 if m2 else 0); p2_ = p1_ + c2
                                    for c3 in (b4, a4):
                                        s3 = s2 + (c3 if m3 else 0); p3_ = p2_ + c3
                                        for c4_ in (bs5, a5):
                                            sIw = s3 + (c4_ if m4b else 0); P5w = p3_ + c4_
                                            if b1_only:
                                                A1 = (L_LOC + sIw) // 2 - SL - P5w
                                                n0 = 2 * A1 - a6; nh = n0 * DH_L; ix = nh // d0_ab
                                                ih0 = (IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab) if ix >= MAX_IDX else (IF_hi_t[ix] + (F_hi_t[ix] * (nh - ix * d0_ab) + d0_dd - 1) // d0_dd)
                                                n1 = 2 * A1 - bs; nh = n1 * DH_L; ix = nh // d1_ab
                                                il1 = (IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab) if ix >= MAX_IDX else (IF_lo_t[ix] + ((IF_lo_t[ix + 1] - IF_lo_t[ix]) * (nh - ix * d1_ab)) // d1_ab)
                                                if ih0 > il1: sum_hi += ((ih0 - il1) * L_LOC + A1 - 1) // A1
                                            elif b2_only:
                                                sum_hi += Psi_F_hi_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P5w, a6, bs)
                                            else:
                                                sum_hi += Psi_F_hi_813((L_LOC + sIw) // 2 - SL - P5w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P5w, a6, bs)
                                            k6 += 1
                                            if sum_hi + (32 - k6) * phi_lb6 >= cap32:
                                                early6 = True; break
                                        if early6: break
                                    if early6: break
                                if early6: break
                            if early6: break
                        if not early6 and sum_hi < cap32:
                            d6 = phi_base - ((sum_hi + 31) >> 5)
                            if d6 > 0:
                                if mode6 == 1:
                                    g6u_box += vol5 * d6; c6u_box += 1
                                elif mode6 == 2:
                                    g6m_box += vol5 * d6; c6m_box += 1
                                else:
                                    g6s_box += vol5 * d6; c6s_box += 1

            g6_box = g6u_box + g6m_box + g6s_box
            if g4_box + g5_box + g6_box > u_coarse_box - u_222_box:
                u_tot += u_coarse_box
                g4 += g4_box; g5 += g5_box
                g6_u += g6u_box; g6_m += g6m_box; g6_s += g6s_box
                c4 += c4_box; c5 += c5_box
                c6_u += c6u_box; c6_m += c6m_box; c6_s += c6s_box
            else:
                u_tot += u_222_box
    return u_tot, g4, g5, g6_u, g6_m, g6_s, c4, c5, c6_u, c6_m, c6_s


def solve_chen_corollaries(L_val, J_val, twoK_val):
    """Exact directed rational Chen D_{1,2}/H_N and unbalanced exponent b_cert."""
    d12 = L_val - twoK_val * J_val
    tgt = L_val / twoK_val - J_val
    blo, bhi = exp_bounds_q(-tgt)
    b_cert = Q(ceil_div(bhi.numerator * 10**6, bhi.denominator), 10**6)
    _, li_hi = log_bounds_q(1 / b_cert)
    while L_val - twoK_val * (J_val + li_hi) <= 0:
        b_cert += Q(1, 10**6)
        _, li_hi = log_bounds_q(1 / b_cert)
    db = L_val - twoK_val * (J_val + li_hi)
    assert db > 0
    return d12, b_cert, db


def run_suite1(ex, grids):
    print("=== SUITE 1: 6-Mark Directed-Integer Upper Sieve 2K_cert_8_13 (rho=1/5, Theta_ref=8/13) ===")
    t0 = time.perf_counter()
    DH = grids[12]; bF_hi = grids[1]; F_hi = grids[5]; f_lo = grids[6]

    # Exact algebraic preconditions for WZS §4 3-step Buchstab & eq (4.6) tail:
    assert THETA_REF_813 > 3 * RHO_813
    assert 2 * RHO_813 < Q(1, 2)
    assert RHO_813 < MU_NEW2
    assert (1 - 3 * RHO_813) / 2 == RHO_813

    tr_r = THETA_REF_813 / RHO_813
    nh = tr_r.numerator * DH
    idx = nh // tr_r.denominator
    rem = nh - idx * tr_r.denominator
    bfh = bF_hi[idx] + ceil_div((bF_hi[idx + 1] - bF_hi[idx]) * rem, tr_r.denominator)
    base_hi = Q(4, 1) / RHO_813 * Q(ceil_div(bfh * tr_r.denominator, tr_r.numerator), SCALE)

    D10_hi = F_hi[10 * DH] - f_lo[10 * DH]
    _, log_hi = log_bounds_q(RHO_813 / H1_Q)
    slack_q = Q(SLACK_L, L)
    R_min = (1 - 3 * RHO_813) / 2 - slack_q
    assert (R_min - H1_Q) / H1_Q >= 10
    tail_q = (
        Q(200 * D10_hi, SCALE) * H1_Q / ((R_min - H1_Q) ** 2)
        * (log_hi * log_hi + 2 * log_hi + 2)
    )
    assert tail_q < Q(1, 10**4)

    M = 160
    H = RHO_813 / M
    elo = [floor_L(i * H) for i in range(M + 1)]
    ehi = [ceil_L(i * H) for i in range(M + 1)]

    tasks = []
    for i in range(M - 1, -1, -1):
        if i < int(0.52 * M):
            cfg = (4, 0, 0)
        elif i < int(0.70 * M):
            cfg = (6, 3, 0)
        elif i < int(0.84 * M):
            cfg = (8, 4, 1)
        else:
            cfg = (10, 6, 2)
        if i >= 64:
            step_j = 6 if i >= int(0.84 * M) else (10 if i >= int(0.70 * M) else 16)
            for j0 in range(0, i + 1, step_j):
                tasks.append((i, j0, min(i + 1, j0 + step_j), M, elo, ehi, cfg[0], cfg[1], cfg[2]))
        else:
            tasks.append((i, 0, i + 1, M, elo, ehi, cfg[0], cfg[1], cfg[2]))
    outs = list(ex.map(_work_2K_813_row, tasks, chunksize=1))
    u_tot = sum(r[0] for r in outs)
    g4 = sum(r[1] for r in outs)
    g5 = sum(r[2] for r in outs)
    g6u = sum(r[3] for r in outs)
    g6m = sum(r[4] for r in outs)
    g6s = sum(r[5] for r in outs)
    c4 = sum(r[6] for r in outs)
    c5 = sum(r[7] for r in outs)
    c6u = sum(r[8] for r in outs)
    c6m = sum(r[9] for r in outs)
    c6s = sum(r[10] for r in outs)

    U_hi = base_hi + Q(4 * u_tot, SCALE * VSC) + tail_q
    G4 = Q(4 * g4, SCALE * VSC)
    G5 = Q(4 * g5, SCALE * VSC)
    G6_u = Q(4 * g6u, SCALE * VSC)
    G6_m = Q(4 * g6m, SCALE * VSC)
    G6_s = Q(4 * g6s, SCALE * VSC)
    G6 = G6_u + G6_m + G6_s
    twoK_813 = U_hi - G4 - G5 - G6
    K_813 = twoK_813 / 2

    _, l53_hi = log_bounds_q(Q(53, 47))
    bal_813 = 2 * l53_hi * K_813
    d12_fixedL, b_fixedL, _ = solve_chen_corollaries(SV70_L_CERT, SV70_J_CERT, twoK_813)

    dt = time.perf_counter() - t0
    print(f"  [PASS] CERT_8_13 (M={M}, rho=1/5, Theta_ref=8/13) [{dt:.2f}s]:")
    print(f"         base_hi   <= {fmt_hi(base_hi, 7)}, U_*+tail <= {fmt_hi(U_hi, 7)} (tail <= {fmt_hi(tail_q, 8)})")
    print(f"         G4        >= {fmt_lo(G4, 7)} [{c4}]")
    print(f"         G5        >= {fmt_lo(G5, 7)} [{c5}]")
    print(f"         G6        >= {fmt_lo(G6, 7)} (up={fmt_lo(G6_u, 7)}[{c6u}], mid={fmt_lo(G6_m, 7)}[{c6m}], same={fmt_lo(G6_s, 7)}[{c6s}])")
    print(f"  [PASS] 2K_cert_8_13 <= {fmt_hi(twoK_813, 7)}  ->  K_cert_8_13 <= {fmt_hi(K_813, 7)}")
    print(f"         Model difference vs SV-70 (6.75734042) by {float(twoK_813 - SV70_2K_CERT):+.7f} | 8527/14080 (6.6999738) by {float(twoK_813 - BENCH_8527_2K):+.7f}")
    print(f"         Model difference vs FLAT 153/256 (6.6928105) by {float(twoK_813 - FLAT_153_2K):+.7f} | FLAT 3/5 (6.6666667) by {float(twoK_813 - FLAT_35_2K):+.7f}!")
    print(f"         Distance to infinite-mark FLAT 8/13 (6.5000000): {float(twoK_813 - FLAT_813_2K):+.7f}")
    print(f"  [PASS] Balanced [0.47, 0.50] <= {fmt_hi(bal_813, 6)} H_N (gap to 0.697 H_N: +{fmt_hi(bal_813 - Q(697, 1000), 6)} H_N)")
    print(f"  [PASS] With fixed SV-70 L_cert: D_{{1,2}}/H_N >= {fmt_lo(d12_fixedL, 6)}, unbalanced Chen 1 + {fmt_hi(1 + b_fixedL, 6)}")

    assert twoK_813 < FLAT_35_2K < FLAT_153_2K < BENCH_8527_2K < SV70_2K_CERT
    assert d12_fixedL >= Q("2.097242") and b_fixedL <= Q("0.726555")
    assert bal_813 <= Q("0.788789") and K_813 <= Q("3.2826706")
    print(f"  Directed upper components: U_hi={fmt_hi(U_hi,15)}, "
          f"G4_lo={fmt_lo(G4,15)}, G5_lo={fmt_lo(G5,15)}, G6_lo={fmt_lo(G6,15)}")
    for name, val, fmt in (('twoK_813', twoK_813, fmt_hi), ('bal_813', bal_813, fmt_hi)):
        print(f'         {name} {fmt(val, 15)} ({fmt.__name__})')
    assert Q("6.5653411") < twoK_813 <= Q("6.5653412")
    assert Q("6.5653412")*l53_hi <= Q(".788789")
    for ref, floor in [(SV70_2K_CERT, "2.006336"), (BENCH_8527_2K, "2.033497")]:
        ref_d = SV70_L_CERT - ref * SV70_J_CERT
        assert fmt_lo(ref_d, 6) == floor
    assert fmt_hi(SV70_2K_CERT * l53_hi, 6) == "0.811857"
    print("  [PASS] Displayed inputs: old D >= 2.006336, intermediate D >= 2.033497, old box <= 0.811857")
    return {
        "base_hi": base_hi, "U_hi": U_hi, "tail_q": tail_q,
        "G4": G4, "G5": G5, "G6": G6, "G6_u": G6_u, "G6_m": G6_m, "G6_s": G6_s,
        "counts": (c4, c5, c6u, c6m, c6s),
        "twoK": twoK_813, "K": K_813, "bal": bal_813,
        "d12_fixedL": d12_fixedL, "b_fixedL": b_fixedL,
        "grid": (elo, ehi, M),
    }


# ---------------------------------------------------------------------------
# SUITE 2: Upgraded Directed-Integer L_cert_8_13 (All 14 WZS Table 1 Rows)
#          + Full 8/13 Chen D_{1,2}(N)/H_N & Unbalanced Chen Exponent
# ---------------------------------------------------------------------------
def _work_s2_g3_813(args):
    i, elo3, ehi3 = args
    Phi_f_lo, Phi_f_hi = _OPS[10], _OPS[11]
    SL = SLACK_L
    T0_lo = floor_L(T0_WZS)

    def T1_lo(xl, xh): return max(T0_lo, max(_v_new2_single_lo(xl, xh), _w_new2_lo(xl, xh, xl, xh, xl, xh)) - SL)
    def T1_hi(xl, xh): return max(T0_lo, max(_v_new2_single_hi(xl, xh), _w_new2_hi(xl, xh, xl, xh, xl, xh)) - SL)
    def T2_lo(xl, xh, yl, yh):
        return max(T1_lo(xl, xh), max(_v_new2_single_lo(yl, yh), _v_new2_subsum_lo(xl + yl, xh + yh), _w_new2_lo(xl, xh, yl, yh, yl, yh)) - SL)
    def T2_hi(xl, xh, yl, yh):
        return max(T1_hi(xl, xh), max(_v_new2_single_hi(yl, yh), _v_new2_subsum_hi(xl + yl, xh + yh), _w_new2_hi(xl, xh, yl, yh, yl, yh)) - SL)
    def T3_lo(xl, xh, yl, yh, zl, zh):
        best = max(T0_lo + SL, _v_new2_single_lo(xl, xh))
        if xh <= MU_NEW2_LO:
            best = max(best, _v_new2_single_lo(yl, yh), _v_new2_single_lo(zl, zh),
                       _v_new2_subsum_lo(xl + yl, xh + yh), _v_new2_subsum_lo(xl + yl + zl, xh + yh + zh),
                       _w_new2_lo(xl, xh, yl, yh, zl, zh), _w_new2_lo(xl, xh, zl, zh, yl, yh))
            vxz = _v_new2_subsum_lo(xl + zl, xh + zh)
            if vxz >= xh + 2 * yh + zh and vxz > best: best = vxz
            vyz = _v_new2_subsum_lo(yl + zl, yh + zh)
            if vyz >= 2 * xh + yh + zh and vyz > best: best = vyz
        return best - SL

    x0, x1 = elo3[i], ehi3[i + 1]; ia, ib = ehi3[i], elo3[i + 1]
    if ib <= ia: return 0
    lx = (2 * (ib - ia) * VSC) // (ia + ib)
    g3_int = 0
    for j in range(i):
        y0, y1 = elo3[j], ehi3[j + 1]; ja, jb = ehi3[j], elo3[j + 1]
        if jb <= ja: continue
        t2l = T2_lo(x0, x1, y0, y1)
        if t2l <= x1 + 3 * y1 + SL: continue
        t2h = T2_hi(x0, x1, y0, y1); P2l = x0 + y0
        ar = (lx * ((2 * (jb - ja) * VSC) // (ja + jb))) // VSC
        for k in range(j):
            z0, z1 = elo3[k], ehi3[k + 1]; ka, kb = ehi3[k], elo3[k + 1]
            if kb <= ka: continue
            t3l = T3_lo(x0, x1, y0, y1, z0, z1)
            if t3l <= t2h: continue
            d = Phi_f_lo(t2h - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
            if d > 0: g3_int += ar * d
    return g3_int


def run_suite2(ex, ops, twoK_813):
    print("\n=== SUITE 2: Upgraded Directed-Integer L_cert_8_13 (WZS Table 1) & Full 8/13 Chen Bound ===")
    t0 = time.perf_counter()
    F_hi_r, f_lo_r = ops[1], ops[2]
    Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi = ops[8:12]
    SL = SLACK_L
    aL, aH = floor_L(ALPHA_WZS), ceil_L(ALPHA_WZS)
    T0_lo = floor_L(T0_WZS)

    def T1_lo(xl, xh): return max(T0_lo, max(_v_new2_single_lo(xl, xh), _w_new2_lo(xl, xh, xl, xh, xl, xh)) - SL)
    def T1_hi(xl, xh): return max(T0_lo, max(_v_new2_single_hi(xl, xh), _w_new2_hi(xl, xh, xl, xh, xl, xh)) - SL)
    def T2_lo(xl, xh, yl, yh):
        return max(T1_lo(xl, xh), max(_v_new2_single_lo(yl, yh), _v_new2_subsum_lo(xl + yl, xh + yh), _w_new2_lo(xl, xh, yl, yh, yl, yh)) - SL)
    def T2_hi(xl, xh, yl, yh):
        return max(T1_hi(xl, xh), max(_v_new2_single_hi(yl, yh), _v_new2_subsum_hi(xl + yl, xh + yh), _w_new2_hi(xl, xh, yl, yh, yl, yh)) - SL)
    def T3_lo(xl, xh, yl, yh, zl, zh):
        best = max(T0_lo + SL, _v_new2_single_lo(xl, xh))
        if xh <= MU_NEW2_LO:
            best = max(best, _v_new2_single_lo(yl, yh), _v_new2_single_lo(zl, zh),
                       _v_new2_subsum_lo(xl + yl, xh + yh), _v_new2_subsum_lo(xl + yl + zl, xh + yh + zh),
                       _w_new2_lo(xl, xh, yl, yh, zl, zh), _w_new2_lo(xl, xh, zl, zh, yl, yh))
            vxz = _v_new2_subsum_lo(xl + zl, xh + zh)
            if vxz >= xh + 2 * yh + zh and vxz > best: best = vxz
            vyz = _v_new2_subsum_lo(yl + zl, yh + zh)
            if vyz >= 2 * xh + yh + zh and vyz > best: best = vyz
        return best - SL

    res = {}
    for name, zq, zh in (("S1", ALPHA_WZS, aH), ("S2", BETA_WZS, ceil_L(BETA_WZS))):
        base = Q(4, 1) / zq * Q(f_lo_r(T0_lo, zh), SCALE)
        elo, ehi = make_exp_grid(H_WZS, zq, 400)
        g1_int = 0
        for i in range(len(elo) - 1):
            x0, x1 = elo[i], ehi[i + 1]; ia, ib = ehi[i], elo[i + 1]
            if ib <= ia: continue
            d = Phi_f_lo(T0_lo, ia, ib) - Phi_f_hi(T1_lo(x0, x1), ia, ib)
            if d > 0: g1_int += d
        g1 = Q(4 * g1_int, SCALE)

        elo2, ehi2 = make_exp_grid(H_WZS, zq, 200)
        g2_int = 0
        for i in range(len(elo2) - 1):
            x0, x1 = elo2[i], ehi2[i + 1]; ia, ib = ehi2[i], elo2[i + 1]
            if ib <= ia: continue
            lx = (2 * (ib - ia) * VSC) // (ia + ib); t1h = T1_hi(x0, x1)
            for j in range(i):
                y0, y1 = elo2[j], ehi2[j + 1]; ja, jb = ehi2[j], elo2[j + 1]
                if jb <= ja: continue
                t2l = T2_lo(x0, x1, y0, y1)
                if t2l <= x1 + 3 * y1 + SL: continue
                d = Phi_F_lo(t2l - x1, ja, jb) - Phi_F_hi(t1h - x0, ja, jb)
                if d > 0: g2_int += lx * d
        g2 = Q(4 * g2_int, SCALE * VSC)

        if name == "S2":
            elo3, ehi3 = make_exp_grid(Q(1, 25), zq, 220)
            g3_int = sum(ex.map(_work_s2_g3_813, [(ii, elo3, ehi3) for ii in range(len(elo3) - 1)], chunksize=8))
        else:
            elo3, ehi3 = make_exp_grid(H_WZS, zq, 24)
            g3_int = 0
            for i in range(len(elo3) - 1):
                x0, x1 = elo3[i], ehi3[i + 1]; ia, ib = ehi3[i], elo3[i + 1]
                if ib <= ia: continue
                lx = (2 * (ib - ia) * VSC) // (ia + ib)
                for j in range(i):
                    y0, y1 = elo3[j], ehi3[j + 1]; ja, jb = ehi3[j], elo3[j + 1]
                    if jb <= ja: continue
                    t2l = T2_lo(x0, x1, y0, y1)
                    if t2l <= x1 + 3 * y1 + SL: continue
                    t2h = T2_hi(x0, x1, y0, y1); P2l = x0 + y0
                    ar = (lx * ((2 * (jb - ja) * VSC) // (ja + jb))) // VSC
                    for k in range(j):
                        z0, z1 = elo3[k], ehi3[k + 1]; ka, kb = ehi3[k], elo3[k + 1]
                        if kb <= ka: continue
                        t3l = T3_lo(x0, x1, y0, y1, z0, z1)
                        if t3l <= t2h: continue
                        d = Phi_f_lo(t2h - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
                        if d > 0: g3_int += ar * d
        g3 = Q(4 * g3_int, SCALE * VSC)
        res[name] = base + g1 + g2 + g3

    # Single-marked upper bounds S3..S7 (using repaired single-prime v_NEW2_rev - SLACK_L!)
    def sing_hi(qa, qb, n=2000):
        elo, ehi = make_lin_grid(qa, qb, n); acc = 0
        for i in range(n):
            u0, u1 = elo[i], ehi[i + 1]
            vl = _v_new2_single_lo(u0, u1) - SL
            cm = vl if vl >= HALF_L else HALF_L
            Tu = cm if cm > 2 * u1 + SL else HALF_L
            acc += log_hi_V(u0, u1) * F_hi_r(Tu - u1, aH)
        return Q(4, 1) / ALPHA_WZS * Q(acc, SCALE * VSC)

    res["S3"] = sing_hi(ALPHA_WZS, D0_WZS, 2000)
    res["S4"] = sing_hi(D0_WZS, Q(1, 4), 2000)
    res["S5"] = sing_hi(Q(1, 4), Q(57, 224), 500)
    res["S6"] = sing_hi(Q(57, 224), TAU_WZS, 2000)
    res["S7"] = sing_hi(D0_WZS, SIGMA_WZS, 2000)

    # S3_sav (1-mark lower bound on Buchstab saving in S3)
    elo1, ehi1 = make_lin_grid(ALPHA_WZS, D0_WZS, 160)
    elo2, ehi2 = make_exp_grid(H_WZS, ALPHA_WZS, 120)
    s3s_int = 0
    for i in range(len(elo1) - 1):
        x0, x1 = elo1[i], ehi1[i + 1]; ia, ib = ehi1[i], elo1[i + 1]
        if ib <= ia: continue
        vl = _v_new2_single_lo(x0, x1) - SL
        if vl <= x1 + 3 * aH + SL: continue
        vh = _v_new2_single_hi(x0, x1) - SL
        lx = (2 * (ib - ia) * VSC) // (ia + ib)
        for j in range(len(elo2) - 1):
            y0, y1 = elo2[j], ehi2[j + 1]; ja, jb = ehi2[j], elo2[j + 1]
            if jb <= ja: continue
            t2sl = max(vl, max(_v_new2_single_lo(y0, y1), _v_new2_subsum_lo(x0 + y0, x1 + y1), _w_new2_lo(x0, x1, y0, y1, y0, y1)) - SL)
            if t2sl <= vh: continue
            d = Phi_F_lo(t2sl - x0, ja, jb) - Phi_F_hi(vh - x0, ja, jb)
            if d > 0: s3s_int += lx * d
    res["S3_sav"] = Q(4 * s3s_int, SCALE * VSC)

    # Double-marked 4-corner concavity lower bounds S8, S9, S10, SBB (piecewise-linear concave [0, 1/4]!)
    def dbl_concave_lo(qa, qb, qc, qd, tri, lt_d0, n=220):
        ex0, ex1 = make_lin_grid(qa, qb, n)
        ey0, ey1 = (ex0, ex1) if tri else make_lin_grid(qc, qd, n)
        acc = 0
        for i in range(n):
            x0, x1 = ex0[i], ex1[i + 1]; ia, ib = ex1[i], ex0[i + 1]
            if ib <= ia: continue
            lx = (2 * (ib - ia) * VSC) // (ia + ib); jmax = i if tri else n
            for j in range(jmax):
                y0, y1 = ey0[j], ey1[j + 1]; ja, jb = ey1[j], ey0[j + 1]
                if jb <= ja: continue
                ar = (lx * ((2 * (jb - ja) * VSC) // (ja + jb))) // VSC
                best_f = 0
                cands = [
                    (HALF_L - x1 - y1, (HALF_L - ia - ja, HALF_L - ib - ja, HALF_L - ia - jb, HALF_L - ib - jb)),
                    (_v_new2_pt_lo(x1) - SL - x1 - y1, (
                        _v_new2_pt_lo(ia) - SL - ia - ja, _v_new2_pt_lo(ib) - SL - ib - ja,
                        _v_new2_pt_lo(ia) - SL - ia - jb, _v_new2_pt_lo(ib) - SL - ib - jb,
                    )),
                ]
                if lt_d0:
                    cands.append((_v_new2_pt_lo(y1) - SL - x1 - y1, (
                        _v_new2_pt_lo(ja) - SL - ia - ja, _v_new2_pt_lo(ja) - SL - ib - ja,
                        _v_new2_pt_lo(jb) - SL - ia - jb, _v_new2_pt_lo(jb) - SL - ib - jb,
                    )))
                    # Strict concavity guard: x + y <= 1/4!
                    if ib + jb <= QTR_L:
                        cands.append((_v_new2_pt_lo(x1 + y1) - SL - x1 - y1, (
                            _v_new2_pt_lo(ia + ja) - SL - ia - ja, _v_new2_pt_lo(ib + ja) - SL - ib - ja,
                            _v_new2_pt_lo(ia + jb) - SL - ia - jb, _v_new2_pt_lo(ib + jb) - SL - ib - jb,
                        )))
                    wl1 = _w_new2_lo(x0, x1, y0, y1, aL, aH)
                    if wl1 > 0:
                        cands.append((wl1 - SL - x1 - y1, (
                            _w_new2_lo(ia, ia, ja, ja, aL, aH) - SL - ia - ja, _w_new2_lo(ib, ib, ja, ja, aL, aH) - SL - ib - ja,
                            _w_new2_lo(ia, ia, jb, jb, aL, aH) - SL - ia - jb, _w_new2_lo(ib, ib, jb, jb, aL, aH) - SL - ib - jb,
                        )))
                    wl2 = _w_new2_lo(x0, x1, aL, aH, y0, y1)
                    if wl2 > 0:
                        cands.append((wl2 - SL - x1 - y1, (
                            _w_new2_lo(ia, ia, aL, aH, ja, ja) - SL - ia - ja, _w_new2_lo(ib, ib, aL, aH, ja, ja) - SL - ib - ja,
                            _w_new2_lo(ia, ia, aL, aH, jb, jb) - SL - ia - jb, _w_new2_lo(ib, ib, aL, aH, jb, jb) - SL - ib - jb,
                        )))
                for r_min, rs in cands:
                    if r_min > 2 * aH:
                        fv = (f_lo_r(rs[0], aH) + f_lo_r(rs[1], aH) + f_lo_r(rs[2], aH) + f_lo_r(rs[3], aH)) >> 2
                        if fv > best_f: best_f = fv
                if best_f > 0: acc += ar * best_f
            if tri:
                Tl_d = max(HALF_L, max(_v_new2_single_lo(x0, x1), _v_new2_subsum_lo(2 * x0, 2 * x1),
                           _w_new2_lo(x0, x1, x0, x1, aL, aH), _w_new2_lo(x0, x1, aL, aH, x0, x1)) - SL)
                if Tl_d > 2 * x1 + 2 * aH:
                    acc += ((lx * lx) // (2 * VSC)) * f_lo_r(Tl_d - 2 * x1, aH)
        return Q(4, 1) / ALPHA_WZS * Q(acc, SCALE * VSC)

    res["S8"] = dbl_concave_lo(ALPHA_WZS, BETA_WZS, ALPHA_WZS, BETA_WZS, True, True, 240)
    res["S9"] = dbl_concave_lo(BETA_WZS, D0_WZS, ALPHA_WZS, BETA_WZS, False, True, 200)
    res["S10"] = dbl_concave_lo(D0_WZS, SIGMA_WZS, ALPHA_WZS, BETA_WZS, False, False, 200)
    res["SBB"] = dbl_concave_lo(BETA_WZS, D0_WZS, BETA_WZS, D0_WZS, True, True, 200)

    def T_pair_lo(x0, x1, y0, y1):
        return max(HALF_L, max(_v_new2_single_lo(x0, x1), _v_new2_single_lo(y0, y1), _v_new2_subsum_lo(x0 + y0, x1 + y1),
                   _w_new2_lo(x0, x1, y0, y1, aL, aH), _w_new2_lo(x0, x1, aL, aH, y0, y1)) - SL)

    def T_pair_hi(x0, x1, y0, y1):
        return max(HALF_L, max(_v_new2_single_hi(x0, x1), _v_new2_single_hi(y0, y1), _v_new2_subsum_hi(x0 + y0, x1 + y1),
                   _w_new2_hi(x0, x1, y0, y1, aL, aH), _w_new2_hi(x0, x1, aL, aH, y0, y1)) - SL)

    for name, qa, qb, qc, qd, tri, nxy, nz in (
        ("S8_gain", ALPHA_WZS, BETA_WZS, ALPHA_WZS, BETA_WZS, True, 64, 56),
        ("S9_gain", BETA_WZS, D0_WZS, ALPHA_WZS, BETA_WZS, False, 56, 52),
    ):
        ex0, ex1 = make_lin_grid(qa, qb, nxy)
        ey0, ey1 = (ex0, ex1) if tri else make_lin_grid(qc, qd, nxy)
        ez0, ez1 = make_exp_grid(Q(1, 25), ALPHA_WZS, nz)
        g_int = 0
        for i in range(nxy):
            x0, x1 = ex0[i], ex1[i + 1]; ia, ib = ex1[i], ex0[i + 1]
            if ib <= ia: continue
            lx = (2 * (ib - ia) * VSC) // (ia + ib); jmax = i if tri else nxy
            for j in range(jmax):
                y0, y1 = ey0[j], ey1[j + 1]; ja, jb = ey1[j], ey0[j + 1]
                if jb <= ja: continue
                Tpl = T_pair_lo(x0, x1, y0, y1)
                if Tpl <= x1 + y1 + 2 * aH + SL: continue
                Tph = T_pair_hi(x0, x1, y0, y1); P2l = x0 + y0
                ar = (lx * ((2 * (jb - ja) * VSC) // (ja + jb))) // VSC
                for k in range(len(ez0) - 1):
                    z0, z1 = ez0[k], ez1[k + 1]; ka, kb = ez1[k], ez0[k + 1]
                    if kb <= ka: continue
                    t3l = T3_lo(x0, x1, y0, y1, z0, z1)
                    if t3l <= Tph: continue
                    d = Phi_f_lo(Tph - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
                    if d > 0: g_int += ar * d
        res[name] = Q(4 * g_int, SCALE * VSC)

    L_813 = (
        6 * res["S1"] + res["S2"] - 4 * (res["S3"] - res["S3_sav"])
        - 2 * res["S4"] - 2 * res["S5"] - 2 * res["S6"] - res["S7"]
        + 2 * (res["S8"] + res["S8_gain"]) + 2 * (res["S9"] + res["S9_gain"])
        + res["S10"] + res["SBB"]
    ) / 7
    d12_full, b_full, db_full = solve_chen_corollaries(L_813, SV70_J_CERT, twoK_813)

    dt = time.perf_counter() - t0
    hi_keys = {"S3", "S4", "S5", "S6", "S7"}
    for k in ("S1", "S2", "S3", "S4", "S5", "S6", "S7", "S8", "S9", "S10", "SBB", "S3_sav", "S8_gain", "S9_gain"):
        s_val = fmt_hi(res[k], 6) if k in hi_keys else fmt_lo(res[k], 6)
        dir_s = "<=" if k in hi_keys else ">="
        print(f"  {k:8s} {dir_s} {s_val}")
    print(f"  [PASS] L_cert_8_13 >= {fmt_lo(L_813, 8)} (vs SV-70 5.20572726: +{fmt_lo(L_813 - SV70_L_CERT, 8)}) [{dt:.2f}s]")
    print(f"  [PASS] Conditional 8/13 Chen model: D_{{1,2}}(N)/H_N >= {fmt_lo(d12_full, 7)} (>= {fmt_lo(d12_full * 50, 6)}% of U_full=2H_N)")
    print(f"  [PASS] Conditional unbalanced exponent: 1 + {fmt_hi(1 + b_full, 6)} (b_cert <= {fmt_hi(b_full, 6)}, vs SV-70 1+1.743110, 8527/14080 1+1.738224)")
    for name, val, fmt in (('L_813', L_813, fmt_lo), ('d12_full', d12_full, fmt_lo)):
        print(f'         {name} {fmt(val, 15)} ({fmt.__name__})')
    assert L_813 >= Q("5.33903290") and d12_full >= Q("2.2305479")
    assert b_full <= Q("0.711952")
    displayed = Q(fmt_lo(L_813, 8)) - Q(fmt_hi(twoK_813, 7))*SV70_J_CERT
    assert Q("2.2305479") <= displayed < Q("2.230548")
    assert displayed <= d12_full
    rounded = Q("6.5653412")
    assert solve_chen_corollaries(Q("5.33903290"), SV70_J_CERT, rounded)[1] <= Q(".711952")
    assert solve_chen_corollaries(SV70_L_CERT, SV70_J_CERT, rounded)[1] <= Q(".726555")
    print(f"  [PASS] Displayed D floor {fmt_lo(displayed,7)}, internal floor {fmt_lo(d12_full,7)}")
    return {"rows": res, "L_813": L_813, "d12_full": d12_full, "b_full": b_full}


# ---------------------------------------------------------------------------
# SUITE 3: sixth-root model and separate finite switching diagnostic
# ---------------------------------------------------------------------------
def finite_switch_cost(k):
    """Primal cost at the candidate vector, with indices computed over integers.

    Endpoints are multiples of 1/240. The separate finite/shift certificate
    checks a simultaneous subgradient for all 40 coordinates, not just slopes
    along one coordinate at a time. There is no limiting optimization here.
    """
    from collections import Counter
    from itertools import combinations_with_replacement
    size = 10
    assert Q("6.5653411") < 2*k <= Q("6.5653412")
    linear = Q(0)
    for i in range(size):
        t = Q(41 + 2*i, 240)
        assert t < Q(1, 4)
        T = max(Q(1, 2), min((1+t)/2, (32-34*t)/39, Q(57, 64)-3*t/2),
                min((1+t)/2, Q(3, 4)-7*t/12))
        assert T > 2*t
        s = 6*(T-t)
        assert 0 < s < 3
        linear += Q(1, 20) / t / max(1, s)
    penalty = Q(0)
    count = ties = 0
    for r in (2, 3, 4):
        for ix in combinations_with_replacement(range(40), r):
            t = tuple(41 + 2*j for j in ix)
            if r >= 3 and t[0] + 3*t[1] > 242:
                continue
            if r == 4 and t[0] + t[1] + 3*t[2] > 242:
                continue
            last = 240-sum(t)
            if last < t[-1]-1:
                continue
            col = (last-40)//2
            assert col >= 0
            if ix == (1, 29):
                assert (last, col) == (98, 29)
            count += 1
            hits = sum(j < size for j in ix) + int(col < size)
            ties += int(hits == 2)
            if hits < 2:
                mult = math.prod(math.factorial(x) for x in Counter(ix).values())
                if last < t[-1]+1:
                    mult *= 2
                penalty += Q((2-hits)*120*2**r, mult*last*math.prod(t))
    assert (count, ties) == (1012, 345)
    cost = linear + k*penalty
    assert Q('2.19272611') < cost < Q('2.19272614')
    return cost


def _work_s6_813_row(args):
    i, j0, j1, elo3, ehi3, log_bins, t1c_arr, ns4, ns5, ns6 = args
    (
        Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi,
        Psi_F_hi_813, Psi_F_hi_b1, Psi_F_hi_b2,
        Psi_f_lo_813, Psi_f_lo_b1, Psi_f_lo_b2,
    ) = _OPS[8:18]
    F_hi_a, f_lo_a, IF_lo_a, IF_hi_a, If_lo_a, If_hi_a, DH_L = _G[5], _G[6], _G[8], _G[9], _G[10], _G[11], _G[12]
    F_hi_t = F_hi_a.tolist(); f_lo_t = f_lo_a.tolist()
    IF_lo_t = IF_lo_a.tolist(); IF_hi_t = IF_hi_a.tolist()
    If_lo_t = If_lo_a.tolist(); If_hi_t = If_hi_a.tolist()
    MAX_IDX = len(F_hi_t) - 1
    f_lo_max = f_lo_t[MAX_IDX]; F_hi_max = F_hi_t[MAX_IDX]
    IF_lo_max = IF_lo_t[MAX_IDX]; IF_hi_max = IF_hi_t[MAX_IDX]
    If_lo_max = If_lo_t[MAX_IDX]; If_hi_max = If_hi_t[MAX_IDX]
    L_LOC = L; MS = MAX_S
    PK_LO, PK_HI = PEAK_NEW2_LO, PEAK_NEW2_HI
    MU_L, MU_H = MU_NEW2_LO, MU_NEW2_HI
    MU_B1 = MU_L - 10
    MU_B2 = MU_H + 10
    SL = SLACK_L

    def vmax_on(slo, shi):
        if slo <= MU_H and MU_L <= shi:
            return PK_HI - SL
        v1, v2 = _v_new2_pt_hi(slo), _v_new2_pt_hi(shi)
        return (v1 if v1 >= v2 else v2) - SL

    x0, x1 = elo3[i], ehi3[i + 1]
    ia, ib = ehi3[i], elo3[i + 1]
    if ib <= ia:
        return 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
    lx = log_bins[i]
    t1_box = t1c_arr[i]
    g2_acc = g3_acc = g4_acc = g5_acc = g6_acc = 0
    n2 = n3 = n4 = n5 = n6 = 0
    t4_min = floor_L(Q(3, 250))  # 0.012 > h_1 = 0.010
    t5_min = floor_L(Q(7, 500))  # 0.014
    t6_min = floor_L(Q(3, 250))  # 0.012
    x_g5_min = int(0.045 * L)
    y_g5_min = int(0.032 * L)
    z_g5_min = int(0.020 * L)
    a4_g5_min = int(0.016 * L)
    a5_g6_min = int(0.015 * L)

    for j in range(j0, j1):
        y0, y1 = elo3[j], ehi3[j + 1]
        ja, jb = ehi3[j], elo3[j + 1]
        if jb <= ja: continue
        t2c = max(t1_box,
                  max(_v_new2_single_lo(y0, y1), _v_new2_subsum_lo(x0 + y0, x1 + y1), _w_new2_lo(x0, x1, y0, y1, y0, y1)) - SL)
        if t2c <= x1 + 3 * y1 + SL: continue
        d2 = Phi_F_lo(t2c - x1, ja, jb) - Phi_F_hi(t1_box - x0, ja, jb)
        if d2 > 0:
            g2_acc += lx * d2; n2 += 1
        t2_hi = t2c
        ar2 = (lx * log_bins[j]) // VSC
        P2_lo, P2_hi = ia + ja, ib + jb
        tl0 = (2 * ia * ib) // (ia + ib)
        tl1 = (2 * ja * jb) // (ja + jb)
        mid0, mid1 = (ia + ib) >> 1, (ja + jb) >> 1

        for k in range(j):
            z0, z1 = elo3[k], ehi3[k + 1]
            ka, kb = ehi3[k], elo3[k + 1]
            if kb <= ka: continue
            best3 = t2c + SL
            if x1 <= MU_L:
                for cand in (_v_new2_single_lo(z0, z1), _v_new2_subsum_lo(x0 + y0 + z0, x1 + y1 + z1),
                             _w_new2_lo(x0, x1, y0, y1, z0, z1), _w_new2_lo(x0, x1, z0, z1, y0, y1)):
                    if cand > best3: best3 = cand
                vxz = _v_new2_subsum_lo(x0 + z0, x1 + z1)
                if vxz >= x1 + 2 * y1 + z1 and vxz > best3: best3 = vxz
                vyz = _v_new2_subsum_lo(y0 + z0, y1 + z1)
                if vyz >= 2 * x1 + y1 + z1 and vyz > best3: best3 = vyz
            t3c = best3 - SL
            t3_hi = t3c
            if t3c > t2_hi and t2_hi > P2_hi + 2 * kb:
                d3 = Phi_f_lo(t2_hi - P2_lo, ka, kb) - Phi_f_hi(t3c - P2_lo, ka, kb)
                if d3 > 0:
                    g3_acc += ar2 * d3; n3 += 1
            P3_hi, P3_lo = P2_hi + kb, P2_lo + ka
            t4_max = min(ka, (PK_LO - P3_hi - SL) // 3)
            if t4_max <= t4_min + 1000: continue
            sq3 = max(2 * ib, ib + 2 * jb, ib + jb + 2 * kb)
            if sq3 + SL >= PK_LO: continue
            tl2 = (2 * ka * kb) // (ka + kb)
            P3_tlo = tl0 + tl1 + tl2
            mid2 = (ka + kb) >> 1
            sub3 = []
            for mask in range(8):
                m0, m1, m2 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
                sIh = (ib if m0 else 0) + (jb if m1 else 0) + (kb if m2 else 0)
                if sIh >= QTR_L: continue
                mc = 0; rh = sIh
                if not m0:
                    if rh + 2 * ib > mc: mc = rh + 2 * ib
                    rh += ib
                if not m1:
                    if rh + 2 * jb > mc: mc = rh + 2 * jb
                    rh += jb
                if not m2:
                    if rh + 2 * kb > mc: mc = rh + 2 * kb
                if mc < PK_LO:
                    sIl = (ia if m0 else 0) + (ja if m1 else 0) + (ka if m2 else 0)
                    mm = (mid0 if m0 else 0) + (mid1 if m1 else 0) + (mid2 if m2 else 0)
                    sub3.append((mask, sIl, sIh, mc, mm, m0, m1, m2))
            if not sub3: continue
            ar3 = (ar2 * log_bins[k]) // VSC

            for s4 in range(ns4):
                a4 = t4_min + (t4_max - t4_min) * s4 // ns4
                b4 = t4_min + (t4_max - t4_min) * (s4 + 1) // ns4
                if b4 <= a4 + 500 or P3_hi + 3 * a4 + SL >= PK_LO: continue
                best_d4 = 0; m4 = None; cands4 = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3:
                    if sIh + a4 >= QTR_L: continue
                    bs = _safe_b_clip_813(sIl, sIh, mc, P3_hi, sq3, b4, 3)
                    if bs <= a4 + 500 or _v_new2_pt_lo(sIl + a4) - SL <= sq3 + SL: continue
                    gain = _v_new2_pt_lo(((a4 + bs) >> 1) + mm) - SL - t3_hi
                    if gain > 0:
                        cands4.append(((bs - a4) * gain, mask, sIl, sIh, bs, m0, m1, m2))
                cands4.sort(reverse=True)
                for _, mask, sIl, sIh, bs, m0, m1, m2 in cands4[:2]:
                    if t3_hi - P3_lo <= 3 * a4: pbh = 0
                    elif t3_hi - P3_hi >= 3 * bs: pbh = Phi_F_hi(t3_hi - P3_tlo, a4, bs)
                    else:
                        zm = (t3_hi - P3_hi) // 3
                        pbh = (Phi_F_hi(t3_hi - P3_tlo, a4, zm) + Phi_F_hi(t3_hi - P3_lo, zm, bs)) if zm > a4 else Phi_F_hi(t3_hi - P3_lo, a4, bs)
                    b1_only = (sIh + bs <= MU_B1)
                    b2_only = (sIl + a4 >= MU_B2)
                    d0_ab = 2 * a4; d1_ab = 2 * bs; d0_dd = d0_ab * DH_L
                    sp = 0
                    for c0 in (ib, ia):
                        s0 = c0 if m0 else 0
                        for c1 in (jb, ja):
                            s1 = s0 + (c1 if m1 else 0); p01 = c0 + c1
                            for c2 in (kb, ka):
                                sIw = s1 + (c2 if m2 else 0); P3w = p01 + c2
                                if b1_only:
                                    A1 = (L_LOC + sIw) // 2 - SL - P3w
                                    n0 = 2 * A1 - a4; nh = n0 * DH_L; ix = nh // d0_ab
                                    il0 = (If_lo_max + (f_lo_max * (n0 - MS * d0_ab)) // d0_ab) if ix >= MAX_IDX else (If_lo_t[ix] + (f_lo_t[ix] * (nh - ix * d0_ab)) // d0_dd)
                                    n1 = 2 * A1 - bs; nh = n1 * DH_L; ix = nh // d1_ab
                                    ih1 = (If_hi_max + (F_hi_max * (n1 - MS * d1_ab) + d1_ab - 1) // d1_ab) if ix >= MAX_IDX else (If_hi_t[ix] + ((If_hi_t[ix + 1] - If_hi_t[ix]) * (nh - ix * d1_ab) + d1_ab - 1) // d1_ab)
                                    if il0 > ih1: sp += ((il0 - ih1) * L_LOC) // A1
                                elif b2_only:
                                    sp += Psi_f_lo_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
                                else:
                                    sp += Psi_f_lo_813((L_LOC + sIw) // 2 - SL - P3w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
                    dd = (sp >> 3) - pbh
                    if dd > best_d4:
                        best_d4 = dd
                        vl = _v_new2_pt_lo(sIl + a4) - SL
                        vh = _v_new2_pt_lo(sIh + bs) - SL
                        vmax_b = vmax_on(sIl + a4, sIh + bs)
                        m4 = (mask, vl if vl <= vh else vh, vmax_b) if bs == b4 else (-1, vmax_b)
                if best_d4 > 0:
                    g4_acc += ar3 * best_d4; n4 += 1

                if ns5 <= 0 or x0 < x_g5_min or y0 < y_g5_min or z0 < z_g5_min or a4 < a4_g5_min: continue
                P4_hi = P3_hi + b4; P4_lo = P3_lo + a4
                sq4 = max(sq3, P3_hi + 2 * b4)
                if sq4 + SL >= PK_LO: continue
                tl3 = (2 * a4 * b4) // (a4 + b4)
                P4_tlo = P3_tlo + tl3; mid3 = (a4 + b4) >> 1
                m4_exact = (m4 is not None and m4[0] != -1 and m4[1] >= t3_hi)
                if m4_exact:
                    mask4, t4_req, t4_hi_b = m4
                    p1_4 = (tl0 >> 1 if mask4 & 1 else tl0) + (tl1 >> 1 if mask4 & 2 else tl1) + (tl2 >> 1 if mask4 & 4 else tl2) + (tl3 >> 1)
                    p2_4 = (
                        ((19 * tl0) // 12 if mask4 & 1 else tl0)
                        + ((19 * tl1) // 12 if mask4 & 2 else tl1)
                        + ((19 * tl2) // 12 if mask4 & 4 else tl2)
                        + ((19 * tl3) // 12)
                    )
                    rj4 = min(HALF_L - SL - p1_4, V_NEW2_C0_L - SL - p2_4)
                elif m4 is None and t3c > P3_hi + 3 * b4 + SL:
                    t4_req = t3c; t4_hi_b = t3_hi; rj4 = t3_hi - P4_tlo
                else:
                    continue
                if t4_req <= P3_hi + 3 * b4 + SL or t4_hi_b >= PK_LO - SL: continue
                t5_max = min(a4, (t4_req - P4_hi - SL) // 2)
                if t5_max <= t5_min + 1000: continue
                sub4 = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3:
                    rh0 = sIh + ((0 if m0 else ib) + (0 if m1 else jb) + (0 if m2 else kb))
                    mc0 = max(mc, rh0 + 2 * b4)
                    if mc0 < PK_LO: sub4.append((mask, sIl, sIh, mc0, mm, m0, m1, m2, 0))
                    sIh1 = sIh + b4
                    if sIh1 < QTR_L:
                        mc1 = mc + b4
                        if mc1 < PK_LO: sub4.append((mask | 8, sIl + a4, sIh1, mc1, mm + mid3, m0, m1, m2, 1))
                if not sub4: continue
                ar4 = (ar3 * ((2 * (b4 - a4) * VSC) // (a4 + b4))) // VSC

                for s5 in range(ns5):
                    a5 = t5_min + (t5_max - t5_min) * s5 // ns5
                    b5 = t5_min + (t5_max - t5_min) * (s5 + 1) // ns5
                    if b5 <= a5 + 500 or P4_hi + 2 * b5 + SL >= PK_LO: continue
                    best_d5 = 0; m5 = None; cands5 = []
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4:
                        if sIh + a5 >= QTR_L: continue
                        bs = _safe_b_clip_813(sIl, sIh, mc, P4_hi, sq4, b5, 2)
                        if bs <= a5 + 500 or _v_new2_pt_lo(sIl + a5) - SL <= sq4 + SL: continue
                        gain = _v_new2_pt_lo(((a5 + bs) >> 1) + mm) - SL - t4_req
                        if gain > 0: cands5.append(((bs - a5) * gain, mask, sIl, sIh, bs, m0, m1, m2, m3))
                    if cands5:
                        cands5.sort(reverse=True)
                        _, mask, sIl, sIh, bs, m0, m1, m2, m3 = cands5[0]
                        phi_base = Phi_f_lo(rj4, a5, bs)
                        if phi_base > 0:
                            cap16 = 16 * phi_base
                            b1_only = (sIh + bs <= MU_B1)
                            b2_only = (sIl + a5 >= MU_B2)
                            d0_ab = 2 * a5; d1_ab = 2 * bs; d0_dd = d0_ab * DH_L
                            sum_hi = 0; early5 = False
                            for c0 in (ib, ia):
                                s0 = c0 if m0 else 0
                                for c1 in (jb, ja):
                                    s1 = s0 + (c1 if m1 else 0); p01 = c0 + c1
                                    for c2 in (kb, ka):
                                        s2 = s1 + (c2 if m2 else 0); p012 = p01 + c2
                                        for c3 in (b4, a4):
                                            sIw = s2 + (c3 if m3 else 0); P4w = p012 + c3
                                            if b1_only:
                                                A1 = (L_LOC + sIw) // 2 - SL - P4w
                                                n0 = 2 * A1 - a5; nh = n0 * DH_L; ix = nh // d0_ab
                                                ih0 = (IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab) if ix >= MAX_IDX else (IF_hi_t[ix] + (F_hi_t[ix] * (nh - ix * d0_ab) + d0_dd - 1) // d0_dd)
                                                n1 = 2 * A1 - bs; nh = n1 * DH_L; ix = nh // d1_ab
                                                il1 = (IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab) if ix >= MAX_IDX else (IF_lo_t[ix] + ((IF_lo_t[ix + 1] - IF_lo_t[ix]) * (nh - ix * d1_ab)) // d1_ab)
                                                if ih0 > il1: sum_hi += ((ih0 - il1) * L_LOC + A1 - 1) // A1
                                            elif b2_only:
                                                sum_hi += Psi_F_hi_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P4w, a5, bs)
                                            else:
                                                sum_hi += Psi_F_hi_813((L_LOC + sIw) // 2 - SL - P4w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P4w, a5, bs)
                                            if sum_hi >= cap16: early5 = True; break
                                        if early5: break
                                    if early5: break
                                if early5: break
                            if not early5 and sum_hi < cap16:
                                d5 = phi_base - ((sum_hi + 15) >> 4)
                                if d5 > 0:
                                    best_d5 = d5
                                    vl = _v_new2_pt_lo(sIl + a5) - SL
                                    vh = _v_new2_pt_lo(sIh + bs) - SL
                                    vmax_b = vmax_on(sIl + a5, sIh + bs)
                                    m5 = (mask, vl if vl <= vh else vh, vmax_b) if bs == b5 else (-1, vmax_b)
                                    g5_acc += ar4 * best_d5; n5 += 1

                    if ns6 <= 0 or a5 < a5_g6_min or best_d5 <= 0: continue
                    P5_hi = P4_hi + b5; P5_lo = P4_lo + a5
                    sq5 = max(sq4, P4_hi + 2 * b5)
                    if sq5 + SL >= PK_LO: continue
                    t5_hi_b = t4_hi_b if m5 is None else max(t4_hi_b, m5[2] if m5[0] != -1 else m5[1])
                    if t5_hi_b >= PK_LO - SL: continue
                    t6_max = min(a5, (PK_LO - P5_hi - SL) // 3)
                    if t6_max <= t6_min + 1500: continue
                    rem4h = ib + jb + kb + b4; mid4 = (a5 + b5) >> 1; sub5 = []
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4:
                        rh0 = rem4h - ((ib if m0 else 0) + (jb if m1 else 0) + (kb if m2 else 0) + (b4 if m3 else 0)) + sIh
                        mc0 = max(mc, rh0 + 2 * b5)
                        if mc0 < PK_LO and sIh + t6_min < QTR_L: sub5.append((sIl, sIh, mc0, mm, m0, m1, m2, m3, 0))
                        sIh1 = sIh + b5
                        if sIh1 + t6_min < QTR_L:
                            mc1 = mc + b5
                            if mc1 < PK_LO: sub5.append((sIl + a5, sIh1, mc1, mm + mid4, m0, m1, m2, m3, 1))
                    if not sub5: continue
                    ar5 = (ar4 * ((2 * (b5 - a5) * VSC) // (a5 + b5))) // VSC
                    P5_tlo = P4_tlo + (2 * a5 * b5) // (a5 + b5)
                    for s6 in range(ns6):
                        a6 = t6_min + (t6_max - t6_min) * s6 // ns6
                        b6 = t6_min + (t6_max - t6_min) * (s6 + 1) // ns6
                        if b6 <= a6 + 500 or P5_hi + 3 * a6 + SL >= PK_LO: continue
                        best_sc6 = 0; best_c6 = None
                        for (sIl, sIh, mc, mm, m0, m1, m2, m3, m4b) in sub5:
                            if sIh + a6 >= QTR_L: continue
                            bs = _safe_b_clip_813(sIl, sIh, mc, P5_hi, sq5, b6, 3)
                            if bs <= a6 + 500 or _v_new2_pt_lo(sIl + a6) - SL <= sq5 + SL: continue
                            gain = _v_new2_pt_lo(((a6 + bs) >> 1) + mm) - SL - t5_hi_b
                            if gain > 0 and (bs - a6) * gain > best_sc6:
                                best_sc6 = (bs - a6) * gain; best_c6 = (sIl, sIh, bs, m0, m1, m2, m3, m4b)
                        if best_c6 is None: continue
                        sIl, sIh, bs, m0, m1, m2, m3, m4b = best_c6
                        if t5_hi_b - P5_lo <= 3 * a6: pbh6 = 0
                        elif t5_hi_b - P5_hi >= 3 * bs: pbh6 = Phi_F_hi(t5_hi_b - P5_tlo, a6, bs)
                        else:
                            zm = (t5_hi_b - P5_hi) // 3
                            pbh6 = (Phi_F_hi(t5_hi_b - P5_tlo, a6, zm) + Phi_F_hi(t5_hi_b - P5_lo, zm, bs)) if zm > a6 else Phi_F_hi(t5_hi_b - P5_lo, a6, bs)
                        b1_only = (sIh + bs <= MU_B1)
                        b2_only = (sIl + a6 >= MU_B2)
                        sp6 = 0
                        for c0 in (ib, ia):
                            s0 = c0 if m0 else 0
                            for c1 in (jb, ja):
                                s1 = s0 + (c1 if m1 else 0); p01 = c0 + c1
                                for c2 in (kb, ka):
                                    s2 = s1 + (c2 if m2 else 0); p012 = p01 + c2
                                    for c3 in (b4, a4):
                                        s3 = s2 + (c3 if m3 else 0); p0123 = p012 + c3
                                        for c4 in (b5, a5):
                                            sIw = s3 + (c4 if m4b else 0); P5w = p0123 + c4
                                            if b1_only:
                                                sp6 += Psi_f_lo_b1((L + sIw) // 2 - SL - P5w, a6, bs)
                                            elif b2_only:
                                                sp6 += Psi_f_lo_b2(V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P5w, a6, bs)
                                            else:
                                                sp6 += Psi_f_lo_813((L + sIw) // 2 - SL - P5w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P5w, a6, bs)
                        d6 = (sp6 >> 5) - pbh6
                        if d6 > 0:
                            g6_acc += ar5 * d6; n6 += 1
    return g2_acc, g3_acc, g4_acc, g5_acc, g6_acc, n2, n3, n4, n5, n6


def cert_sub_and_E_813(beta_q, ops):
    F_hi_r = ops[1]
    a6_H = ceil_L(A6)
    SL = SLACK_L
    n_sub = 2000
    eu0, eu1 = make_lin_grid(A6, beta_q, n_sub)
    sub_acc = 0
    for i in range(n_sub):
        u0, u1 = eu0[i], eu1[i + 1]
        vl = _v_new2_single_lo(u0, u1) - SL
        cm = vl if vl >= HALF_L else HALF_L
        Tu = cm if cm > 2 * u1 + SL else HALF_L
        sub_acc += log_hi_V(u0, u1) * F_hi_r(Tu - u1, a6_H)
    sub_cert = (Q(1, 1) / A6) * Q(sub_acc, SCALE * VSC)

    # For ALL beta > 5/24, e_5 === 0 identically (since 1/6 + 4*beta > 1)!
    assert beta_q > Q(5, 24), "Require beta > 5/24 so e_5 === 0!"
    beta_L = floor_L(beta_q)

    def e3_hi_int(qa, qb, w_num, w_den, lo_mode, n=2400):
        if qb <= qa: return Q(0)
        step, acc = (qb - qa) / n, 0
        for i in range(n):
            a_q = qa + i * step
            aL, bL = floor_L(a_q), ceil_L(a_q + step)
            if lo_mode == "beta":
                if 2 * beta_L >= L - aL: continue
                r_num, r_den = L - aL - beta_L, beta_L
            else:
                if 3 * aL >= L: continue
                r_num, r_den = L - 2 * aL, aL
            acc += ceil_div(w_num * log_hi_V(aL, bL) * log_hi_V(r_den, r_num) * L, w_den * (L - bL))
        return Q(acc, VSC * VSC)

    e3_hi = e3_hi_int(A6, beta_q, 1, 2, "beta", 2400) + e3_hi_int(beta_q, Q(1, 3), 1, 1, "t1", 2400)

    def e4_hi_int(t1_lo, t1_hi, w_num, w_den, n1, n2):
        if t1_hi <= t1_lo: return Q(0)
        acc, st1 = 0, (t1_hi - t1_lo) / n1
        for i in range(n1):
            a1_q = t1_lo + i * st1; b1_q = a1_q + st1
            a1L, b1L = floor_L(a1_q), ceil_L(b1_q)
            t2_min_q = beta_q if (w_num == 1 and w_den == 2) else a1_q
            t2_max_q = (1 - a1_q) / 3
            if t2_max_q <= t2_min_q: continue
            dl1_hi, st2, inner = log_hi_V(a1L, b1L), (t2_max_q - t2_min_q) / n2, 0
            for j in range(n2):
                a2_q = t2_min_q + j * st2
                a2L, b2L = floor_L(a2_q), ceil_L(a2_q + st2)
                if 3 * a2L >= L - a1L: continue
                inner += ceil_div(log_hi_V(a2L, b2L) * log_hi_V(a2L, L - a1L - 2 * a2L) * L, L - b1L - b2L)
            acc += ceil_div(w_num * dl1_hi * inner, w_den * VSC)
        return Q(acc, VSC * VSC)

    e4_hi = e4_hi_int(A6, beta_q, 1, 2, 140, 140) + e4_hi_int(beta_q, Q(1, 4), 1, 1, 80, 80)
    return sub_cert, e3_hi, e4_hi, e3_hi + e4_hi


def run_suite3(ex, ops, K_813):
    print("\n=== SUITE 3: Conditional sixth-root model and finite switch cost ===")
    t0 = time.perf_counter()
    f_lo_r, Phi_f_lo, Phi_f_hi = ops[2], ops[10], ops[11]
    F_mid, f_mid = ops[18], ops[19]
    T0_lo, a6_H = floor_L(T0_WZS), ceil_L(A6)
    base0 = (Q(2, 1) / A6) * Q(f_lo_r(T0_lo, a6_H), SCALE)

    elo_lo, ehi_lo = make_exp_grid(H_WZS, Q(1, 100), 200)
    g1_int = 0
    for i in range(len(elo_lo) - 1):
        ia, ib = ehi_lo[i], elo_lo[i + 1]
        if ib > ia:
            t1c = max(T0_lo, max(_v_new2_single_lo(elo_lo[i], ehi_lo[i + 1]), _w_new2_lo(elo_lo[i], ehi_lo[i + 1], elo_lo[i], ehi_lo[i + 1], elo_lo[i], ehi_lo[i + 1])) - SLACK_L)
            d = Phi_f_lo(T0_lo, ia, ib) - Phi_f_hi(t1c, ia, ib)
            if d > 0: g1_int += d

    M_bins = 144
    elo3, ehi3 = make_exp_grid(Q(1, 100), A6, M_bins)
    t1c_arr = []
    for i in range(len(elo3) - 1):
        ia, ib = ehi3[i], elo3[i + 1]
        t1c = max(T0_lo, max(_v_new2_single_lo(elo3[i], ehi3[i + 1]), _w_new2_lo(elo3[i], ehi3[i + 1], elo3[i], ehi3[i + 1], elo3[i], ehi3[i + 1])) - SLACK_L)
        t1c_arr.append(t1c)
        if ib > ia:
            d = Phi_f_lo(T0_lo, ia, ib) - Phi_f_hi(t1c, ia, ib)
            if d > 0: g1_int += d
    g1 = Q(2 * g1_int, SCALE)

    log_bins = [log_lo_V(ehi3[i], elo3[i + 1]) if elo3[i + 1] > ehi3[i] else 0 for i in range(len(elo3) - 1)]
    tasks = []
    for i in range(len(elo3) - 2, -1, -1):
        if i >= 64:
            for j0 in range(0, i, 16):
                tasks.append((i, j0, min(i, j0 + 16), elo3, ehi3, log_bins, t1c_arr, 6, 4, 2))
        else:
            tasks.append((i, 0, i, elo3, ehi3, log_bins, t1c_arr, 6, 4, 2))
    outs = list(ex.map(_work_s6_813_row, tasks, chunksize=1))
    g2 = Q(2 * sum(r[0] for r in outs), SCALE * VSC)
    g3 = Q(2 * sum(r[1] for r in outs), SCALE * VSC)
    g4 = Q(2 * sum(r[2] for r in outs), SCALE * VSC)
    g5 = Q(2 * sum(r[3] for r in outs), SCALE * VSC)
    g6 = Q(2 * sum(r[4] for r in outs), SCALE * VSC)
    cnts = tuple(sum(r[k] for r in outs) for k in range(5, 10))
    S6_813 = base0 + g1 + g2 + g3 + g4 + g5 + g6

    sub_813, e3_813, e4_813, E_813 = cert_sub_and_E_813(BETA_OPT, ops)
    chen_sv70k = S6_813 - sub_813 - SV70_K_CERT * E_813
    chen_full = S6_813 - sub_813 - K_813 * E_813

    for name, val, fmt in (('S6_813', S6_813, fmt_lo), ('sub_813', sub_813, fmt_hi), ('e3_813', e3_813, fmt_hi), ('e4_813', e4_813, fmt_hi), ('E_813', E_813, fmt_hi), ('chen_full', chen_full, fmt_lo), ('chen_sv70k', chen_sv70k, fmt_lo)):
        print(f'         {name} {fmt(val, 15)} ({fmt.__name__})')
    switch_cost = finite_switch_cost(K_813)
    # A 25-point beta scan with midpoint quadrature, not a continuous bound.
    flat_table = []
    for lbl, th_q in (("flat 153/256", PEAK_LICH), ("flat 3/5", Q(3, 5)), ("flat 8/13", PEAK_NEW2), ("flat 5/8", Q(5, 8))):
        th_f = float(th_q)
        twoK_fl = Q(4, 1) / th_q
        K_fl = twoK_fl / 2
        _, l53_hi = log_bounds_q(Q(53, 47))
        bal_fl = 2 * l53_hi * K_fl
        S6_fl = 12.0 * f_mid(6.0 * th_f)
        best_g = -99.0; best_b = 0.0
        for ib in range(245, 270):
            beta = ib / 1000.0
            ns = 400; du = (beta - 1.0 / 6.0) / ns
            sub_f = sum(6.0 * F_mid(6.0 * ((th_f if th_f > 2.0 * (1.0 / 6.0 + (j + 0.5) * du) else 0.5) - (1.0 / 6.0 + (j + 0.5) * du))) * du / (1.0 / 6.0 + (j + 0.5) * du) for j in range(ns))
            e3_f = 0.0
            for a_, b_, wt_, md_ in ((1.0 / 6.0, beta, 0.5, "b"), (beta, 1.0 / 3.0, 1.0, "t")):
                d1 = (b_ - a_) / 400
                for j in range(400):
                    t1 = a_ + (j + 0.5) * d1
                    lo = beta if md_ == "b" else t1
                    if 1.0 - t1 - lo > lo:
                        e3_f += wt_ * math.log((1.0 - t1 - lo) / lo) / (1.0 - t1) * d1 / t1
            e4_f = 0.0
            for a_, b_, wt_, md_ in ((1.0 / 6.0, beta, 0.5, "b"), (beta, 0.25, 1.0, "t")):
                if b_ <= a_: continue
                d1 = (b_ - a_) / 80
                for j in range(80):
                    t1 = a_ + (j + 0.5) * d1
                    t2min = beta if md_ == "b" else t1
                    t2max = (1.0 - t1) / 3.0
                    if t2max <= t2min: continue
                    d2 = (t2max - t2min) / 80
                    for k in range(80):
                        t2 = t2min + (k + 0.5) * d2
                        if 1.0 - t1 - 2 * t2 > t2:
                            e4_f += wt_ * math.log((1.0 - t1 - 2 * t2) / t2) / (1.0 - t1 - t2) * d2 / t2 * d1 / t1
            val = S6_fl - sub_f - float(K_fl) * (e3_f + e4_f)
            if val > best_g:
                best_g = val; best_b = beta
        flat_table.append((lbl, twoK_fl, bal_fl, S6_fl, best_g, best_b))

    assert S6_813 >= Q("3.189712") and sub_813 <= Q("1.027723") and E_813 <= Q("0.347730")
    assert chen_sv70k >= Q("0.987126") and chen_full >= Q("1.020508")
    displayed = (Q(fmt_lo(S6_813, 6)) - Q(fmt_hi(sub_813, 6)) -
                 Q(fmt_hi(2*K_813, 7))*Q(fmt_hi(E_813, 6))/2)
    assert Q("1.020505") <= displayed < Q("1.020508") <= chen_full
    a, b, c = Q("3.18971256"), Q("1.02772243"), Q(".34772950")
    assert S6_813 >= a and sub_813 <= b and E_813 <= c
    assert a-b-Q("6.5653412")*c/2 >= Q("1.020508")
    assert a-b-SV70_K_CERT*c >= Q(".987126")
    print("  [PASS] Eight-place inputs S6 >= 3.18971256, sub <= 1.02772243, E <= .34772950")
    print(f"  [PASS] Six-place central floor {fmt_lo(displayed,6)}, internal floor {fmt_lo(chen_full,6)}")
    dt = time.perf_counter() - t0
    print(f"  [PASS] 6-Mark S_cert_8_13(1/6) (M={M_bins}) >= {fmt_lo(S6_813, 6)} U_mid [{dt:.2f}s]")
    print(f"         b0={fmt_lo(base0, 5)} g1={fmt_lo(g1, 5)} g2={fmt_lo(g2, 5)}[{cnts[0]}] g3={fmt_lo(g3, 5)}[{cnts[1]}] g4={fmt_lo(g4, 5)}[{cnts[2]}] g5={fmt_lo(g5, 5)}[{cnts[3]}] g6={fmt_lo(g6, 5)}[{cnts[4]}]")
    print(f"  [PASS] Chosen beta = 1/4: sub_cert <= {fmt_hi(sub_813, 6)} U_mid, E_cert <= {fmt_hi(E_813, 6)} (e3<={fmt_hi(e3_813, 6)}, e4<={fmt_hi(e4_813, 6)}, e5=0)")
    print(f"  [PASS] With corrected SV-70 K (3.37867021): G_I + C_{{1/6,I}} >= {fmt_lo(chen_sv70k, 6)} U_mid")
    print(f"  [PASS] Conditional fixed-half-window estimate: G_I + C_{{1/6,I}} >= {fmt_lo(chen_full, 6)} U_mid")
    print(f"         Coefficient differences vs SV-81 (0.871578): +{fmt_lo(chen_full - SV81_COEFFICIENT, 6)} U_mid | vs historical 8527/14080 input (0.927266): +{fmt_lo(chen_full - BENCH_8527_G_C6, 6)} U_mid!")
    print(f"  [PASS] Rational 40-bin cost at 10 half-weights: {fmt_lo(switch_cost,9)}..{fmt_hi(switch_cost,9)} "
          f"(S6 minus discrete cost ~ {float(S6_813-switch_cost):.6f}, no continuous ceiling)")
    print("  --- Flat levels: midpoint estimates, 25 candidate cutoffs ---")
    for lbl, twoK_fl, bal_fl, S6_fl, best_g, best_b in flat_table:
        print(f"    {lbl:14s}: 2K={float(twoK_fl):.7f}, bal={fmt_hi(bal_fl, 6)} H_N (>0.697), S6={S6_fl:.6f}, G_I+C1/6,I={best_g:.6f} U_mid (beta={best_b:.3f})")

    assert chen_sv70k > Q(98, 100) and chen_full > Q(102, 100)
    return {
        "b0": base0, "g1": g1, "g2": g2, "g3": g3, "g4": g4, "g5": g5, "g6": g6, "cnts": cnts,
        "S6": S6_813, "sub": sub_813, "e3": e3_813, "e4": e4_813, "E": E_813,
        "chen_sv70k": chen_sv70k, "chen_full": chen_full,
        "switch_cost": switch_cost, "flat_table": flat_table,
        "grid": (elo3, ehi3),
    }


# ---------------------------------------------------------------------------
# SUITE 4: Independent Quadrature, 6,000-Box Audit, Adversarial MC Slice
#          Audits (G4/G5/G6, g4/g5/g6, L_cert), Display-Rounding & Real Even-N
# ---------------------------------------------------------------------------
def run_suite4(ops, r1, r2, r3):
    print("\n=== SUITE 4: Quadrature, 6,000-Box Soundness, Adversarial MC Slice Audits & Real Even-N ===")
    t0 = time.perf_counter()
    (
        Phi_F_lo, Phi_F_hi, Phi_f_lo, Phi_f_hi,
        Psi_F_hi_813, Psi_F_hi_b1, Psi_F_hi_b2,
        Psi_f_lo_813, Psi_f_lo_b1, Psi_f_lo_b2,
        F_mid, f_mid,
    ) = ops[8:20]
    rng = random.Random(20261225)
    SL = SLACK_L

    # 4.1 High-precision quadrature audit of NEW slope -7/12 (p_num=19, p_den=12) antiderivatives across MU_NEW2 = 3/13!
    sI_t, P_t = int(0.16 * L), int(0.30 * L)
    A1_t = (L + sI_t) // 2 - SL - P_t
    A2_t = V_NEW2_C0_L - (7 * sI_t + 11) // 12 - SL - P_t
    a_t, b_t = int(0.025 * L), int(0.088 * L)
    u_star = 12.0 * (A2_t - A1_t) / (13.0 * L)
    assert a_t / L < u_star < b_t / L
    K_q = 3000
    du_q = (b_t - a_t) / (K_q * L)
    num_F = num_f = 0.0
    for k in range(K_q):
        u = a_t / L + (k + 0.5) * du_q
        s_arg = min(A1_t / (L * u) - 0.5, A2_t / (L * u) - 19.0 / 12.0)
        num_F += F_mid(s_arg) * du_q / (u * u)
        num_f += f_mid(s_arg) * du_q / (u * u)
    psiF_hi = Psi_F_hi_813(A1_t, A2_t, a_t, b_t) / SCALE
    psif_lo = Psi_f_lo_813(A1_t, A2_t, a_t, b_t) / SCALE
    assert psiF_hi >= num_F - 2e-5 and psiF_hi - num_F < 2e-4
    assert psif_lo <= num_f + 2e-5 and num_f - psif_lo < 2e-4
    # Single-branch exact equivalence check on pure-branch subintervals:
    b1_a, b1_b = int(0.025 * L), int(0.060 * L)  # sI + b1_b = 0.220 < 3/13
    b2_a, b2_b = int(0.075 * L), int(0.088 * L)  # sI + b2_a = 0.235 > 3/13
    assert Psi_F_hi_b1(A1_t, b1_a, b1_b) == Psi_F_hi_813(A1_t, A2_t, b1_a, b1_b)
    assert Psi_f_lo_b1(A1_t, b1_a, b1_b) == Psi_f_lo_813(A1_t, A2_t, b1_a, b1_b)
    assert Psi_F_hi_b2(A2_t, b2_a, b2_b) == Psi_F_hi_813(A1_t, A2_t, b2_a, b2_b)
    assert Psi_f_lo_b2(A2_t, b2_a, b2_b) == Psi_f_lo_813(A1_t, A2_t, b2_a, b2_b)

    # 4.2 6,000-box directed-integer soundness audit (incl. boxes straddling t=1/4 jump!)
    def v_lich_ex(t): return min((1 + t) / 2, (32 - 34 * t) / 39, Q(57, 64) - Q(3, 2) * t)
    def v_single_ex(t):
        if t <= Q(1, 4): vb = min((1 + t) / 2, Q(3, 4) - Q(7, 12) * t)
        elif t <= T_934: vb = min(Q(7, 6) - Q(5, 2) * t, Q(2) - Q(17, 3) * t)
        else: vb = Q(0)
        return max(v_lich_ex(t), vb, Q(1, 2))
    def v_subsum_ex(t):
        vb = min((1 + t) / 2, Q(3, 4) - Q(7, 12) * t) if t <= Q(1, 4) else Q(0)
        return max(v_lich_ex(t), vb, Q(1, 2))
    def w_ex(t1, t2, t3):
        v = min(PEAK_NEW2 - Q(7, 26) * t3, Q(5, 8) - Q(1, 2) * t3, 1 - 2 * t2)
        return v if v >= (1 + t1) / 2 else Q(0)

    for it in range(3000):
        if it < 500:
            # Deliberately straddle t = 1/4!
            tl = QTR_L - rng.randint(0, 3000000)
            thi = QTR_L + rng.randint(1, 3000000)
        else:
            tl = rng.randint(1, HALF_L - 1000)
            thi = tl + rng.randint(0, 5000000)
        tm = Q(rng.randint(tl, thi), L)
        assert Q(_v_new2_single_lo(tl, thi), L) <= v_single_ex(tm) <= Q(_v_new2_single_hi(tl, thi), L)
        assert Q(_v_new2_subsum_lo(tl, thi), L) <= v_subsum_ex(tm) <= Q(_v_new2_subsum_hi(tl, thi), L)
    for _ in range(3000):
        xl = rng.randint(1, QTR_L); xh = xl + rng.randint(0, 2000000)
        yl = rng.randint(1, xl); yh = yl + rng.randint(0, 2000000)
        zl = rng.randint(1, yl); zh = zl + rng.randint(0, 2000000)
        xm, ym, zm = Q(rng.randint(xl, xh), L), Q(rng.randint(yl, yh), L), Q(rng.randint(zl, zh), L)
        assert Q(_w_new2_lo(xl, xh, yl, yh, zl, zh), L) <= w_ex(xm, ym, zm) <= Q(_w_new2_hi(xl, xh, yl, yh, zl, zh), L)

    # 4.3 Adversarial Monte Carlo slice audits on active 2K (G4, G5, G6) & S(1/6) (g4, g5) slices
    def v_conc_f(s): return min(0.5 * (1.0 + s), 0.75 - (7.0 / 12.0) * s)
    def best_mask_T(ts, prev_T, coef_last):
        best = prev_T; P = sum(ts); sq = acc = 0.0
        for x in ts:
            if acc + 2.0 * x > sq: sq = acc + 2.0 * x
            acc += x
        if sq >= float(PEAK_NEW2) or P + coef_last * ts[-1] >= float(PEAK_NEW2): return best
        r = len(ts)
        for mask in range(1 << (r - 1)):
            sI = ts[-1] + sum(ts[ax] for ax in range(r - 1) if (mask >> ax) & 1)
            if sI > 0.25: continue
            mc = 0.0; rh = sI
            for ax in range(r - 1):
                if not ((mask >> ax) & 1):
                    if rh + 2.0 * ts[ax] > mc: mc = rh + 2.0 * ts[ax]
                    rh += ts[ax]
            c = v_conc_f(sI) - SL / L
            if c > best and c > mc and c > sq and c > P + coef_last * ts[-1]: best = c
        return best

    elo2k, ehi2k, M2k = r1["grid"]
    cnt_2k = [0, 0, 0, 0, 0]  # G4, G5, G6_up, G6_mid, G6_same
    for (ii, jj, kk) in ((148, 108, 60), (140, 96, 88), (136, 100, 72)):
        if ii >= M2k: continue
        il, ih = ehi2k[ii], elo2k[ii + 1]
        jl, jh = ehi2k[jj], elo2k[jj + 1]
        kl, kh = ehi2k[kk], elo2k[kk + 1]
        if not (il < ih and jl < jh and kl < kh): continue
        xlo, xhi, ylo, yhi, zlo, zhi = elo2k[ii], ehi2k[ii + 1], elo2k[jj], ehi2k[jj + 1], elo2k[kk], ehi2k[kk + 1]
        best = max(_v_new2_single_lo(xlo, xhi), _v_new2_single_lo(ylo, yhi),
                   _v_new2_subsum_lo(xlo + ylo, xhi + yhi), _v_new2_subsum_lo(xlo + ylo + zlo, xhi + yhi + zhi),
                   _w_new2_lo(xlo, xhi, ylo, yhi, zlo, zhi), _w_new2_lo(xlo, xhi, zlo, zhi, ylo, yhi))
        vxz = _v_new2_subsum_lo(xlo + zlo, xhi + zhi)
        if vxz >= xhi + 2 * yhi + zhi and vxz > best: best = vxz
        vyz = _v_new2_subsum_lo(ylo + zlo, yhi + zhi)
        if vyz >= 2 * xhi + yhi + zhi and vyz > best: best = vyz
        t3c = best - SL
        P3_hi, P3_lo = ih + jh + kh, il + jl + kl
        tl0, tl1, tl2 = (2 * il * ih) // (il + ih), (2 * jl * jh) // (jl + jh), (2 * kl * kh) // (kl + kh)
        P3_tlo = tl0 + tl1 + tl2
        sq3 = max(2 * ih, ih + 2 * jh, ih + jh + 2 * kh)
        t4_min = int(0.018 * L); t4_max = min(kl, (t3c - P3_hi - SL) // 2)
        if t4_max <= t4_min + 2000: continue
        for s4_i in range(2, 8):
            a4 = t4_min + (t4_max - t4_min) * s4_i // 8
            b4 = t4_min + (t4_max - t4_min) * (s4_i + 1) // 8
            if b4 <= a4 + 500 or 2 * b4 > t3c - P3_hi - SL: continue
            best_d4 = 0; m4 = None
            for mask in range(8):
                m0, m1, m2 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
                sIl = (il if m0 else 0) + (jl if m1 else 0) + (kl if m2 else 0)
                sIh = (ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0)
                if sIh + a4 >= QTR_L: continue
                mc = 0; rh = sIh
                if not m0: mc = max(mc, rh + 2 * ih); rh += ih
                if not m1: mc = max(mc, rh + 2 * jh); rh += jh
                if not m2: mc = max(mc, rh + 2 * kh)
                bs = _safe_b_clip_813(sIl, sIh, mc, P3_hi, sq3, b4, 2)
                if bs <= a4 + 500 or _v_new2_pt_lo(sIl + a4) - SL <= sq3 + SL: continue
                pb = Phi_f_lo(t3c - P3_tlo, a4, bs)
                if pb <= 0: continue
                sh = 0
                for c0 in (ih, il):
                    for c1 in (jh, jl):
                        for c2 in (kh, kl):
                            sIw = (c0 if m0 else 0) + (c1 if m1 else 0) + (c2 if m2 else 0)
                            P3w = c0 + c1 + c2
                            sh += Psi_F_hi_813((L + sIw) // 2 - SL - P3w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
                dd = pb - ((sh + 7) >> 3)
                if dd > best_d4:
                    best_d4 = dd
                    vl, vh = _v_new2_pt_lo(sIl + a4) - SL, _v_new2_pt_lo(sIh + bs) - SL
                    vmax_4 = (PEAK_NEW2_HI - SL) if (sIl + a4 <= MU_NEW2_HI and MU_NEW2_LO <= sIh + bs) else max(_v_new2_pt_hi(sIl + a4), _v_new2_pt_hi(sIh + bs)) - SL
                    m4 = (mask, min(vl, vh), bs == b4, vmax_4)
            if best_d4 > 0 and cnt_2k[0] < 6:
                acc = 0.0
                for _ in range(2500):
                    t0f = math.exp(math.log(il) + rng.random() * math.log(ih / il)) / L
                    t1f = math.exp(math.log(jl) + rng.random() * math.log(jh / jl)) / L
                    t2f = math.exp(math.log(kl) + rng.random() * math.log(kh / kl)) / L
                    t4f = (a4 + rng.random() * (b4 - a4)) / L
                    T4f = best_mask_T((t0f, t1f, t2f, t4f), t3c / L, 1)
                    if T4f > t3c / L:
                        P4f = t0f + t1f + t2f + t4f
                        acc += (F_mid((t3c / L - P4f) / t4f) - F_mid((T4f - P4f) / t4f)) / (t4f * t4f)
                dt_mc = acc * (b4 - a4) / (L * 2500)
                assert best_d4 / SCALE <= dt_mc + 2e-4, f"2K G4 violation: {best_d4/SCALE} > {dt_mc}"
                cnt_2k[0] += 1

            # Check G5 & G6 on same box
            P4h, P4l = P3_hi + b4, P3_lo + a4
            sq4 = max(sq3, P3_hi + 2 * b4)
            tl3 = (2 * a4 * b4) // (a4 + b4); P4_J = P3_tlo + tl3
            m4_ex = (m4 is not None and m4[2] and m4[1] >= t3c)
            if m4 is None:
                t4hb = t3c
            elif m4_ex:
                mask4, v4_min, _, vmax_4 = m4
                p1_4 = (tl0 >> 1 if mask4 & 1 else tl0) + (tl1 >> 1 if mask4 & 2 else tl1) + (tl2 >> 1 if mask4 & 4 else tl2) + (tl3 >> 1)
                p2_4 = ((19 * tl0) // 12 if mask4 & 1 else tl0) + ((19 * tl1) // 12 if mask4 & 2 else tl1) + ((19 * tl2) // 12 if mask4 & 4 else tl2) + ((19 * tl3) // 12)
                rj4 = min(HALF_L - SL - p1_4, V_NEW2_C0_L - SL - p2_4)
                t4hb = max(t3c, vmax_4)
            else:
                t4hb = max(t3c, m4[3])
            t5_min = int(0.016 * L); t5_max = min(a4, (PEAK_NEW2_LO - P4h - SL) // 3)
            if t5_max <= t5_min + 2000 or sq4 + SL >= PEAK_NEW2_LO: continue
            for s5_i in range(1, 5):
                a5 = t5_min + (t5_max - t5_min) * s5_i // 5
                b5 = t5_min + (t5_max - t5_min) * (s5_i + 1) // 5
                if b5 <= a5 + 500 or a5 < int(0.019 * L): continue
                best_d5 = 0; m5_info = None
                for mask in range(16):
                    m0, m1, m2, m3 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1
                    sIl = (il if m0 else 0) + (jl if m1 else 0) + (kl if m2 else 0) + (a4 if m3 else 0)
                    sIh = (ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0) + (b4 if m3 else 0)
                    if sIh + a5 >= QTR_L: continue
                    mc = 0; rh = sIh
                    for flag, hv in ((m0, ih), (m1, jh), (m2, kh), (m3, b4)):
                        if not flag: mc = max(mc, rh + 2 * hv); rh += hv
                    bs = _safe_b_clip_813(sIl, sIh, mc, P4h, sq4, b5, 3)
                    if bs <= a5 + 500 or _v_new2_pt_lo(sIl + a5) - SL <= sq4 + SL: continue
                    if t4hb - P4l <= 3 * a5: pbh5 = 0
                    elif m4_ex and v4_min - P4h >= 3 * bs: pbh5 = Phi_F_hi(rj4, a5, bs)
                    elif m4_ex:
                        zm = (v4_min - P4h) // 3
                        pbh5 = (Phi_F_hi(rj4, a5, zm) + Phi_F_hi(t4hb - P4l, zm, bs)) if zm > a5 else Phi_F_hi(t4hb - P4l, a5, bs)
                    elif t4hb - P4h >= 3 * bs: pbh5 = Phi_F_hi(t4hb - P4_J, a5, bs)
                    else:
                        zm = (t4hb - P4h) // 3
                        pbh5 = (Phi_F_hi(t4hb - P4_J, a5, zm) + Phi_F_hi(t4hb - P4l, zm, bs)) if zm > a5 else Phi_F_hi(t4hb - P4l, a5, bs)
                    sp5 = 0
                    for c0 in (ih, il):
                        for c1 in (jh, jl):
                            for c2 in (kh, kl):
                                for c3 in (b4, a4):
                                    sIw = (c0 if m0 else 0) + (c1 if m1 else 0) + (c2 if m2 else 0) + (c3 if m3 else 0)
                                    P4w = c0 + c1 + c2 + c3
                                    sp5 += Psi_f_lo_813((L + sIw) // 2 - SL - P4w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P4w, a5, bs)
                    d5 = (sp5 >> 4) - pbh5
                    if d5 > best_d5:
                        best_d5 = d5
                        vl, vh = _v_new2_pt_lo(sIl + a5) - SL, _v_new2_pt_lo(sIh + bs) - SL
                        m5_info = (mask, min(vl, vh), bs)
                if best_d5 > 0 and cnt_2k[1] < 6:
                    acc5 = 0.0
                    for _ in range(2500):
                        t0f = math.exp(math.log(il) + rng.random() * math.log(ih / il)) / L
                        t1f = math.exp(math.log(jl) + rng.random() * math.log(jh / jl)) / L
                        t2f = math.exp(math.log(kl) + rng.random() * math.log(kh / kl)) / L
                        t4f = math.exp(math.log(a4) + rng.random() * math.log(b4 / a4)) / L
                        t5f = (a5 + rng.random() * (b5 - a5)) / L
                        if m4 is None:
                            T4f = t3c / L
                        elif m4_ex:
                            s4f = (t0f if mask4 & 1 else 0.0) + (t1f if mask4 & 2 else 0.0) + (t2f if mask4 & 4 else 0.0) + t4f
                            T4f = v_conc_f(s4f) - SL / L
                        else:
                            T4f = best_mask_T((t0f, t1f, t2f, t4f), t3c / L, 1)
                        T5f = best_mask_T((t0f, t1f, t2f, t4f, t5f), T4f, 2)
                        if T5f > T4f:
                            P5f = t0f + t1f + t2f + t4f + t5f
                            acc5 += (f_mid((T5f - P5f) / t5f) - f_mid((T4f - P5f) / t5f)) / (t5f * t5f)
                    dt5_mc = acc5 * (b5 - a5) / (L * 2500)
                    assert best_d5 / SCALE <= dt5_mc + 2e-4, f"2K G5 violation: {best_d5/SCALE} > {dt5_mc}"
                    cnt_2k[1] += 1

                if best_d5 > 0 and m5_info[1] >= t4hb:
                    m6_mode = 1; mask5, t5_req, bs5 = m5_info
                    tl4_v = (2 * a5 * bs5) // (a5 + bs5)
                    p1_5 = (tl0 >> 1 if mask5 & 1 else tl0) + (tl1 >> 1 if mask5 & 2 else tl1) + (tl2 >> 1 if mask5 & 4 else tl2) + (tl3 >> 1 if mask5 & 8 else tl3) + (tl4_v >> 1)
                    p2_5 = ((19 * tl0) // 12 if mask5 & 1 else tl0) + ((19 * tl1) // 12 if mask5 & 2 else tl1) + ((19 * tl2) // 12 if mask5 & 4 else tl2) + ((19 * tl3) // 12 if mask5 & 8 else tl3) + ((19 * tl4_v) // 12)
                    rj5 = min(HALF_L - SL - p1_5, V_NEW2_C0_L - SL - p2_5)
                elif m4_ex and v4_min > P4h + 3 * b5 + SL:
                    m6_mode = 2; bs5 = b5; t5_req = v4_min; rj5 = rj4 - (2 * a5 * b5) // (a5 + b5)
                elif m4 is None and t3c > P4h + 3 * b5 + SL:
                    m6_mode = 3; bs5 = b5; t5_req = t3c; rj5 = t3c - (P4_J + (2 * a5 * b5) // (a5 + b5))
                else:
                    m6_mode = 0
                if m6_mode > 0 and cnt_2k[1 + m6_mode] < 2:
                    P5h = P4h + bs5; t6_min = int(0.015 * L); t6_max = min(a5, (t5_req - P5h - SL) // 2)
                    sq5 = max(sq4, P4h + 2 * bs5)
                    if t6_max > t6_min + 1500 and sq5 + SL < PEAK_NEW2_LO:
                        a6 = t6_min; b6 = min(t6_max, t6_min + (t6_max - t6_min) // 2)
                        best_d6 = 0
                        for mask in range(32):
                            m0, m1, m2, m3, m4b = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1, (mask >> 4) & 1
                            sIl = (il if m0 else 0) + (jl if m1 else 0) + (kl if m2 else 0) + (a4 if m3 else 0) + (a5 if m4b else 0)
                            sIh = (ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0) + (b4 if m3 else 0) + (bs5 if m4b else 0)
                            if sIh + a6 >= QTR_L: continue
                            mc = 0; rh = sIh
                            for flag, hv in ((m0, ih), (m1, jh), (m2, kh), (m3, b4), (m4b, bs5)):
                                if not flag: mc = max(mc, rh + 2 * hv); rh += hv
                            bs = _safe_b_clip_813(sIl, sIh, mc, P5h, sq5, b6, 2)
                            if bs <= a6 + 500 or _v_new2_pt_lo(sIl + a6) - SL <= sq5 + SL: continue
                            pb6 = Phi_f_lo(rj5, a6, bs)
                            if pb6 <= 0: continue
                            sh6 = 0
                            for c0 in (ih, il):
                                for c1 in (jh, jl):
                                    for c2 in (kh, kl):
                                        for c3 in (b4, a4):
                                            for c4_ in (bs5, a5):
                                                sIw = (c0 if m0 else 0) + (c1 if m1 else 0) + (c2 if m2 else 0) + (c3 if m3 else 0) + (c4_ if m4b else 0)
                                                P5w = c0 + c1 + c2 + c3 + c4_
                                                sh6 += Psi_F_hi_813((L + sIw) // 2 - SL - P5w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P5w, a6, bs)
                            d6 = pb6 - ((sh6 + 31) >> 5)
                            if d6 > best_d6: best_d6 = d6
                        if best_d6 > 0:
                            acc6 = 0.0
                            for _ in range(2500):
                                t0f = math.exp(math.log(il) + rng.random() * math.log(ih / il)) / L
                                t1f = math.exp(math.log(jl) + rng.random() * math.log(jh / jl)) / L
                                t2f = math.exp(math.log(kl) + rng.random() * math.log(kh / kl)) / L
                                t4f = math.exp(math.log(a4) + rng.random() * math.log(b4 / a4)) / L
                                t5f = math.exp(math.log(a5) + rng.random() * math.log(bs5 / a5)) / L
                                t6f = (a6 + rng.random() * (b6 - a6)) / L
                                if m6_mode == 1:
                                    s5f = (t0f if mask5 & 1 else 0.0) + (t1f if mask5 & 2 else 0.0) + (t2f if mask5 & 4 else 0.0) + (t4f if mask5 & 8 else 0.0) + t5f
                                    T5f = v_conc_f(s5f) - SL / L
                                elif m6_mode == 2:
                                    s4f = (t0f if mask4 & 1 else 0.0) + (t1f if mask4 & 2 else 0.0) + (t2f if mask4 & 4 else 0.0) + t4f
                                    T5f = v_conc_f(s4f) - SL / L
                                else:
                                    T5f = t3c / L
                                T6f = best_mask_T((t0f, t1f, t2f, t4f, t5f, t6f), T5f, 1)
                                if T6f > T5f:
                                    P6f = t0f + t1f + t2f + t4f + t5f + t6f
                                    acc6 += (F_mid((T5f - P6f) / t6f) - F_mid((T6f - P6f) / t6f)) / (t6f * t6f)
                            dt6_mc = acc6 * (b6 - a6) / (L * 2500)
                            assert best_d6 / SCALE <= dt6_mc + 2e-4, f"2K G6 violation: {best_d6/SCALE} > {dt6_mc}"
                            cnt_2k[1 + m6_mode] += 1
    assert cnt_2k[0] >= 2 and cnt_2k[1] >= 2 and cnt_2k[2] >= 1 and cnt_2k[3] >= 1 and cnt_2k[4] >= 1

    # 4.3b Adversarial MC slice audit on S_cert_8_13(1/6) active g4 & g5 Jensen slices
    elo_s, ehi_s = r3["grid"]
    cnt_s6 = [0, 0]
    for (ii, jj, kk) in ((135, 118, 100), (138, 120, 102), (138, 122, 96)):
        if ii >= len(elo_s) - 1: continue
        x0, x1, ia, ib = elo_s[ii], ehi_s[ii + 1], ehi_s[ii], elo_s[ii + 1]
        y0, y1, ja, jb = elo_s[jj], ehi_s[jj + 1], ehi_s[jj], elo_s[jj + 1]
        z0, z1, ka, kb = elo_s[kk], ehi_s[kk + 1], ehi_s[kk], elo_s[kk + 1]
        T0_lo = floor_L(T0_WZS)
        t1_b = max(T0_lo, max(_v_new2_single_lo(x0, x1), _w_new2_lo(x0, x1, x0, x1, x0, x1)) - SL)
        t2c = max(t1_b, max(_v_new2_single_lo(y0, y1), _v_new2_subsum_lo(x0 + y0, x1 + y1), _w_new2_lo(x0, x1, y0, y1, y0, y1)) - SL)
        best3 = max(t2c + SL, _v_new2_single_lo(z0, z1), _v_new2_subsum_lo(x0 + y0 + z0, x1 + y1 + z1),
                    _w_new2_lo(x0, x1, y0, y1, z0, z1), _w_new2_lo(x0, x1, z0, z1, y0, y1))
        t3c = best3 - SL
        P3_lo, P3_hi = ia + ja + ka, ib + jb + kb
        tl0, tl1, tl2 = (2 * ia * ib) // (ia + ib), (2 * ja * jb) // (ja + jb), (2 * ka * kb) // (ka + kb)
        P3_tlo = tl0 + tl1 + tl2
        sq3 = max(2 * ib, ib + 2 * jb, ib + jb + 2 * kb)
        t4_max = min(ka, (PEAK_NEW2_LO - P3_hi - SL) // 3)
        a4, b4 = int(0.020 * L), min(t4_max, int(0.036 * L))
        if b4 <= a4 + 1000: continue
        for mask in (1, 2, 6):
            m0, m1, m2 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
            sIl = (ia if m0 else 0) + (ja if m1 else 0) + (ka if m2 else 0)
            sIh = (ib if m0 else 0) + (jb if m1 else 0) + (kb if m2 else 0)
            if sIh + a4 >= QTR_L: continue
            mc = 0; rh = sIh
            if not m0: mc = max(mc, rh + 2 * ib); rh += ib
            if not m1: mc = max(mc, rh + 2 * jb); rh += jb
            if not m2: mc = max(mc, rh + 2 * kb)
            bs = _safe_b_clip_813(sIl, sIh, mc, P3_hi, sq3, b4, 3)
            if bs <= a4 + 500 or _v_new2_pt_lo(sIl + a4) - SL <= sq3 + SL: continue
            if t3c - P3_lo <= 3 * a4: pbh = 0
            elif t3c - P3_hi >= 3 * bs: pbh = Phi_F_hi(t3c - P3_tlo, a4, bs)
            else:
                zm = (t3c - P3_hi) // 3
                pbh = (Phi_F_hi(t3c - P3_tlo, a4, zm) + Phi_F_hi(t3c - P3_lo, zm, bs)) if zm > a4 else Phi_F_hi(t3c - P3_lo, a4, bs)
            sp = 0
            for c0 in (ib, ia):
                for c1 in (jb, ja):
                    for c2 in (kb, ka):
                        sIw = (c0 if m0 else 0) + (c1 if m1 else 0) + (c2 if m2 else 0)
                        P3w = c0 + c1 + c2
                        sp += Psi_f_lo_813((L + sIw) // 2 - SL - P3w, V_NEW2_C0_L - (7 * sIw + 11) // 12 - SL - P3w, a4, bs)
            dc4 = ((sp >> 3) - pbh) / SCALE
            if dc4 <= 0: continue
            acc4 = 0.0
            for _ in range(2500):
                t0f = math.exp(math.log(ia) + rng.random() * math.log(ib / ia)) / L
                t1f = math.exp(math.log(ja) + rng.random() * math.log(jb / ja)) / L
                t2f = math.exp(math.log(ka) + rng.random() * math.log(kb / ka)) / L
                t4f = (a4 + rng.random() * (bs - a4)) / L
                sIf = (t0f if m0 else 0.0) + (t1f if m1 else 0.0) + (t2f if m2 else 0.0) + t4f
                T4f = v_conc_f(sIf) - SL / L
                P4f = t0f + t1f + t2f + t4f
                acc4 += (f_mid((T4f - P4f) / t4f) - f_mid((t3c / L - P4f) / t4f)) / (t4f * t4f)
            dt4_mc = acc4 * (bs - a4) / (L * 2500)
            assert dc4 <= dt4_mc + 2e-4, f"S6 g4 violation: {dc4} > {dt4_mc}"
            cnt_s6[0] += 1
            vl4, vh4 = _v_new2_pt_lo(sIl + a4) - SL, _v_new2_pt_lo(sIh + bs) - SL
            t4_req = min(vl4, vh4)
            if bs == b4 and t4_req >= t3c and t4_req > P3_hi + 3 * b4 + SL:
                tl3 = (2 * a4 * b4) // (a4 + b4)
                p1_4 = (tl0 >> 1 if m0 else tl0) + (tl1 >> 1 if m1 else tl1) + (tl2 >> 1 if m2 else tl2) + (tl3 >> 1)
                p2_4 = ((19 * tl0) // 12 if m0 else tl0) + ((19 * tl1) // 12 if m1 else tl1) + ((19 * tl2) // 12 if m2 else tl2) + ((19 * tl3) // 12)
                rj4 = min(HALF_L - SL - p1_4, V_NEW2_C0_L - SL - p2_4)
                a5, b5 = int(0.015 * L), min(a4, (t4_req - (P3_hi + b4) - SL) // 2)
                if b5 > a5 + 2000:
                    pb5 = Phi_f_lo(rj4, a5, b5) / SCALE
                    acc5 = 0.0; n_q5 = 32; du5 = (b5 - a5) / (n_q5 * L)
                    t5_pts = [a5 / L + (q + 0.5) * du5 for q in range(n_q5)]
                    for _ in range(1000):
                        t0f = math.exp(math.log(ia) + rng.random() * math.log(ib / ia)) / L
                        t1f = math.exp(math.log(ja) + rng.random() * math.log(jb / ja)) / L
                        t2f = math.exp(math.log(ka) + rng.random() * math.log(kb / ka)) / L
                        t4f = math.exp(math.log(a4) + rng.random() * math.log(b4 / a4)) / L
                        sIf = (t0f if m0 else 0.0) + (t1f if m1 else 0.0) + (t2f if m2 else 0.0) + t4f
                        Rf = (v_conc_f(sIf) - SL / L) - (t0f + t1f + t2f + t4f)
                        acc5 += sum(F_mid(Rf / t5f - 1.0) / (t5f * t5f) for t5f in t5_pts) * du5
                    assert pb5 <= acc5 / 1000.0 + 2e-4
                    cnt_s6[1] += 1
    assert cnt_s6[0] >= 3 and cnt_s6[1] >= 2

    # 4.3c Independent numerical quadrature check of L_cert_8_13 key upgraded rows (S4, S5, S6, S7, S10)!
    def quad_sing(qa, qb):
        n = 4000; du = (float(qb) - float(qa)) / n; acc = 0.0
        for j in range(n):
            u = float(qa) + (j + 0.5) * du
            if u <= 0.25: v = min(0.5 * (1.0 + u), 0.75 - (7.0 / 12.0) * u)
            elif u <= 9.0 / 34.0: v = min(7.0 / 6.0 - 2.5 * u, 2.0 - (17.0 / 3.0) * u)
            else: v = 0.5
            v = max(0.5, v - SL / L)
            Tu = v if v > 2.0 * u + SL / L else 0.5
            acc += F_mid((Tu - u) / float(ALPHA_WZS)) * du / u
        return (4.0 / float(ALPHA_WZS)) * acc

    for nm, qa, qb in (("S4", D0_WZS, Q(1, 4)), ("S5", Q(1, 4), Q(57, 224)), ("S6", Q(57, 224), TAU_WZS), ("S7", D0_WZS, SIGMA_WZS)):
        qval = quad_sing(qa, qb)
        cval = float(r2["rows"][nm])
        assert cval >= qval - 1e-4 and cval - qval < 3e-3, f"L_cert {nm} quad fail: cert={cval}, quad={qval}"
    # Independent 2D midpoint quadrature of S10:
    nx = ny = 120
    dx = (float(SIGMA_WZS) - float(D0_WZS)) / nx
    dy = (float(BETA_WZS) - float(ALPHA_WZS)) / ny
    s10_q = 0.0
    for ix in range(nx):
        x = float(D0_WZS) + (ix + 0.5) * dx
        Tx = max(0.5, v_conc_f(x) - SL / L)
        for iy in range(ny):
            y = float(ALPHA_WZS) + (iy + 0.5) * dy
            s10_q += f_mid((Tx - x - y) / float(ALPHA_WZS)) * (dx / x) * (dy / y)
    s10_q *= 4.0 / float(ALPHA_WZS)
    assert float(r2["rows"]["S10"]) <= s10_q + 5e-4 and s10_q - float(r2["rows"]["S10"]) < 5e-3

    # 4.4 Strictly conservative display-rounding verification for selected main bounds
    for val, dig in (
        (r1["twoK"], 7), (r1["K"], 7), (r1["bal"], 6), (r1["b_fixedL"], 6),
        (r2["b_full"], 6), (r3["sub"], 6), (r3["E"], 6),
    ):
        assert val <= Q(fmt_hi(val, dig))
    for val, dig in (
        (r1["G4"], 7), (r1["G5"], 7), (r1["G6"], 7), (r1["d12_fixedL"], 6),
        (r2["L_813"], 8), (r2["d12_full"], 6),
        (r3["S6"], 6), (r3["chen_sv70k"], 6), (r3["chen_full"], 6),
    ):
        assert Q(fmt_lo(val, dig)) <= val

    # 4.5 Real even-N (40014, 60666) exact 0-error 6-mark Buchstab telescoping & w_- parity envelope check
    max_n = 60666
    spf = array("I", range(max_n + 1))
    for i in range(2, math.isqrt(max_n) + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j: spf[j] = i
    om = [0] * (max_n + 1)
    lam = [1] * (max_n + 1)
    for n in range(2, max_n + 1):
        p = spf[n]; om[n] = om[n // p] + 1; lam[n] = -lam[n // p]
    ps = [3, 5, 7, 11, 13, 17, 19]
    z_top, z_bot = ps[-1] + 1, ps[0]
    for N_t in (40014, 60666):
        lo4, hi4 = ceil_div(N_t,4), (3 * N_t) // 4
        assert 4*(lo4-1) < N_t <= 4*lo4 and 4*hi4 <= 3*N_t < 4*(hi4+1)
        z6 = 1
        while (z6 + 1)**6 <= N_t:
            z6 += 1
        assert z6**6 <= N_t < (z6+1)**6
        A_pts = [N_t - p for p in range(lo4, hi4 + 1) if spf[p] == p and N_t - p > 1]
        g_true = sum(1 for a in A_pts if spf[a] == a)
        g_wm = sum(1 - lam[N_t - a] * lam[a] for a in A_pts if spf[a] == a)
        c6_true = sum(1 for a in A_pts if om[a] == 2 and spf[a] > z6)
        c6_wm = sum(1 - lam[N_t - a] * lam[a] for a in A_pts if om[a] == 2 and spf[a] > z6)
        assert g_true > 0 and g_wm == 0 and c6_wm == 2 * c6_true
        print(f"  [PASS] N={N_t}, I=[{lo4},{hi4}], G_I={g_true}, C6_I={c6_true}, "
              f"weighted={g_wm},{c6_wm}")

        def S_cnt(d_list, zc):
            pd = 1
            for d in d_list: pd *= d
            t0_ = t1_ = t2_ = 0
            for a in A_pts:
                if a % pd != 0: continue
                rem = a // pd
                if (spf[rem] if rem > 1 else 10**18) >= zc:
                    w = lam[N_t - a] * lam[a]
                    t0_ += 1; t1_ += 1 - w; t2_ += 1 + w
            return (t0_, t1_, t2_)

        def add3(u, v): return (u[0] + v[0], u[1] + v[1], u[2] + v[2])
        def sub3(u, v): return (u[0] - v[0], u[1] - v[1], u[2] - v[2])
        acc = S_cnt([], z_bot)
        for i1 in range(len(ps)):
            p1 = ps[i1]; acc = sub3(acc, S_cnt([p1], z_bot))
            for i2 in range(i1):
                p2 = ps[i2]; acc = add3(acc, S_cnt([p1, p2], z_bot))
                for i3 in range(i2):
                    p3 = ps[i3]
                    if i1 >= 4 and i3 >= 1:
                        acc = sub3(acc, S_cnt([p1, p2, p3], z_bot))
                        for i4 in range(i3):
                            p4 = ps[i4]
                            if i4 >= 1:
                                acc = add3(acc, S_cnt([p1, p2, p3, p4], z_bot))
                                for i5 in range(i4):
                                    p5 = ps[i5]
                                    if i5 >= 1:
                                        acc = sub3(acc, S_cnt([p1, p2, p3, p4, p5], z_bot))
                                        for i6 in range(i5):
                                            acc = add3(acc, S_cnt([p1, p2, p3, p4, p5, ps[i6]], ps[i6]))
                                    else:
                                        acc = sub3(acc, S_cnt([p1, p2, p3, p4, p5], p5))
                            else:
                                acc = add3(acc, S_cnt([p1, p2, p3, p4], p4))
                    else:
                        acc = sub3(acc, S_cnt([p1, p2, p3], p3))
        assert S_cnt([], z_top) == acc

    dt = time.perf_counter() - t0
    print(f"  [PASS] Slope -7/12 (p=19/12) Psi quadrature: Psi_F_hi={psiF_hi:.6f} >= {num_F:.6f}, Psi_f_lo={psif_lo:.6f} <= {num_f:.6f}; b1/b2 exact match")
    print("  [PASS] 6,000-box directed-integer soundness (v_single incl. 500 straddling 1/4, v_subsum, w_NEW2): 0 violations")
    print(f"  [PASS] Adversarial MC slice audit: 2K G4({cnt_2k[0]}), G5({cnt_2k[1]}), G6(up={cnt_2k[2]},mid={cnt_2k[3]},same={cnt_2k[4]}); S6 g4({cnt_s6[0]}), g5-Jensen({cnt_s6[1]}); L_cert S4/S5/S6/S7/S10 — 0 violations")
    print("  [PASS] Strictly conservative floor/ceiling display rounding verified on selected directed bounds")
    print(f"  [PASS] Real even-N (40014, 60666): 0-error 6-mark telescoping & w_- parity check (G_wm=0, C6_wm=2*C6) [{dt:.2f}s]")


def main():
    t_all = time.perf_counter()
    print("=" * 90)
    print("SV-83 — DIRECTED-INTEGER 6-MARK CHEN, 2K, & CENTRAL G + C_{1/6} UNDER 8/13")
    print("=" * 90)
    print("[SCOPE] Conditional on SV-82 and the six-mark transfer. No new prime distribution theorem.")
    print("[UNITS] D/H_N uses the full range, U_full=2H_N. I=[N/4,3N/4] uses U_mid=H_N.")
    grids = build_sieve_grids()
    ops = make_sieve_ops(grids)
    # At (R,a,b)=(3,1,2) the value is f(3)=log(2)/3.
    log2_lo, log2_hi = log_bounds_q(Q(2))
    assert Q(ops[10](3*L, L, 2*L), SCALE) <= log2_lo/3
    assert Q(ops[11](3*L, L, 2*L), SCALE) >= log2_hi/3
    print(f"[PASS] s=4+1/H upper seed corrected by {ceil_div(SCALE,36*grids[12]**3)} units; crossing Phi_f bounds.")
    workers = min(16, os.cpu_count() or 4)
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(grids,)) as ex:
        r1 = run_suite1(ex, grids)
        r2 = run_suite2(ex, ops, r1["twoK"])
        r3 = run_suite3(ex, ops, r1["K"])
    run_suite4(ops, r1, r2, r3)

    dt = time.perf_counter() - t_all
    print("\n" + "=" * 90)
    print(f"ALL 4 SUITES PASSED [{dt:.2f}s] (Honest status: integer 1+1 OPEN, 0% parity barrier removed)")
    print(f"  2K_cert_8_13 <= {fmt_hi(r1['twoK'], 7)} (K <= {fmt_hi(r1['K'], 7)}) | Balanced [0.47,0.50] <= {fmt_hi(r1['bal'], 6)} H_N")
    print(f"  D_{{1,2}}/H_N >= {fmt_lo(r1['d12_fixedL'], 6)} (fixed SV-70 L, 1+{fmt_hi(1+r1['b_fixedL'], 6)}) | >= {fmt_lo(r2['d12_full'], 7)} (L_cert_8_13 >= {fmt_lo(r2['L_813'], 8)}, 1+{fmt_hi(1+r2['b_full'], 6)})")
    print(f"  G_I + C_{{1/6,I}}  >= {fmt_lo(r3['chen_sv70k'], 6)} U_mid (SV-70 K) | >= {fmt_lo(r3['chen_full'], 6)} U_mid (K_cert_8_13, conditional)")
    print("=" * 90)


if __name__ == "__main__":
    main()
