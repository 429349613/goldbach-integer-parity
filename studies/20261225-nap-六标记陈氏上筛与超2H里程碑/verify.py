#!/usr/bin/env python3
"""
verify_ip5_chen_2H.py — Pure Python 3 stdlib verifier for Wave IP-5, Prong 1:
  Part A: Tightened directed-integer-interval 6-mark Buchstab upper-sieve certificate
          pushing 2K_cert strictly below 6.7578133 (historic Chen D_{1,2} > 2 H_N
          threshold under WZS L, J) and toward <= 6.750, conditional on the Lichtman preprint
          arXiv:2309.08522v1 (Prop 5.2, Prop 6.1, Lemma 6.3) + WZS arXiv:2612.04863v1
          (§3.2-§4), with zero Chan/Jain inputs and all Phase A safeguards intact
          (t_min >= 0.015 > h_1 = 0.01, SLACK_L = 500, T_r <= 153/256 - 5e-7).
  Part B: Independent adversarial audit & from-scratch directed-integer/rational
          certification of WZS arXiv:2612.04863v1 §5-§8:
            - Lemma 5.1 (W - E <= 7 * 1_{Omega <= 2}) & identity (5.4) across all
              4367 tuples (1 <= Omega <= 11) and all squarefree N^alpha-rough m <= 50000
            - Exact Kronecker-packed O(1/M^2) Eulerian simplex enclosure for J
              at M = 16000 (all 5 bin endpoints exact integers!)
            - All 14 rows of WZS Table 1 & signed Chen lower-sieve constant L_cert
            - Combined D_{1,2}(N)/H_N and unbalanced semiprime exponent b_cert
              (under BOTH WZS reported (L, J) and our independently certified (L_cert, J_cert)).

Note: Crossing D_{1,2}(N) > 2 H_N remains strictly inside Chen's 1+2 parity envelope
(w_- doubles P_2) and does NOT break the integer 1+1 Goldbach parity barrier.

Author: nap
Policy: Zero-PII, UTF-8 (no BOM), LF line endings, stdlib only.
Run:    python -I -B -X utf8 verify.py
"""

from array import array
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
import math
import os
import random
import time

# ---------------------------------------------------------------------------
# Exact global rational constants
# ---------------------------------------------------------------------------
SCALE = 10**14
DEN = 1000
MAX_S = 14
THETA_KS = Q(7, 32)
MU = Q(25, 128)
PEAK = Q(153, 256)
RHO = Q(19, 96)
THETA_REF = Q(299, 500)
L = 10**9
SLACK_L = 500
VSC = 10**12
H1_Q = Q(1, 100)

# Benchmarks (all normalization in WZS H(N) = C(N) N / (log N)^2 units)
LICHTMAN_2K = Q(68780560, 10**7)
WZS_2K = Q(678273257, 10**8)
CHAN_2K = Q(67617368, 10**7)
IP4_2K = Q(67599793, 10**7)
CHEN_2H_THRESHOLD = Q(67578133, 10**7)

# WZS arXiv:2612.04863v1 §5-§8 exact endpoints (audited independently in Part B)
ALPHA = Q(9, 100)
BETA = Q(31, 200)
D0 = Q(25, 128)
SIGMA = Q(29, 125)
TAU = Q(29, 100)
H_WZS = Q(1, 500)
T0_WZS = Q(49, 100)
WZS_L = Q(520025515, 10**8)
WZS_J_EXACT = Q(396966088350619, 838252800000000)
WZS_B = Q(93241, 125000)
WZS_BOUNDS = ((ALPHA, BETA), (BETA, D0), (D0, SIGMA), (SIGMA, TAU), (TAU, Q(1, 1)))

TABLE1_WZS = (
    ("S1", "lo", Q(12475796, 10**6)),
    ("S2", "lo", Q(6951911, 10**6)),
    ("S3", "hi", Q(9699736, 10**6)),
    ("S4", "hi", Q(3259341, 10**6)),
    ("S5", "hi", Q(272400, 10**6)),
    ("S6", "hi", Q(2296754, 10**6)),
    ("S7", "hi", Q(2207973, 10**6)),
    ("S8", "lo", Q(1744428, 10**6)),
    ("S9", "lo", Q(1382621, 10**6)),
    ("S10", "lo", Q(712449, 10**6)),
    ("SBB", "lo", Q(228061, 10**6)),
    ("S3_sav", "lo", Q(4271, 10**6)),
    ("S8_gain", "lo", Q(17663, 10**6)),
    ("S9_gain", "lo", Q(5986, 10**6)),
)


def ceil_div(a, b):
    return -(-a // b)


def directed(q, digits=9, *, upper=False):
    """Outward decimal for a nonnegative rational endpoint."""
    assert q >= 0
    scale = 10**digits
    a = q.numerator * scale
    n = ceil_div(a, q.denominator) if upper else a // q.denominator
    assert (Q(n-1, scale) < q <= Q(n, scale)) if upper else (Q(n, scale) <= q < Q(n+1, scale))
    return f"{n // scale}.{n % scale:0{digits}d}"


def floor_L(q):
    return (q.numerator * L) // q.denominator


def ceil_L(q):
    return -(-(q.numerator * L) // q.denominator)


MU_LO = floor_L(MU)
MU_HI = ceil_L(MU)
PEAK_LO = floor_L(PEAK)
PEAK_HI = ceil_L(PEAK)
THETA_REF_HI = ceil_L(THETA_REF)
H1_LO = floor_L(H1_Q)
V_CONST_L = floor_L(Q(57, 64))
assert V_CONST_L == 890625000
assert floor_L(PEAK) == 597656250 and ceil_L(PEAK) == 597656250


def log_bounds_q(val):
    """Certified rational bounds (lo, hi) for log(val), val >= 1."""
    if val == 1:
        return Q(0), Q(0)
    y = (val - 1) / (val + 1)
    y2 = y * y
    p = y
    lo = Q(0)
    for k in range(1, 60, 2):
        lo += 2 * p / k
        p *= y2
    return lo, lo + 2 * p / (61 * (1 - y2))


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


def W_of_vec(v):
    v1, v2, v3, v4, v5 = v
    r = v1
    d = v1 + v2
    s = d + v3
    t = s + v4
    om = t + v5
    W = 6 + (1 if r == 0 else 0) - 2 * t - d - s + r * (d + s - r - 1) + (d - r) * (d - r - 1) // 2
    E = max(W, 0) if om >= 3 else 0
    return W, E, om


# ---------------------------------------------------------------------------
# O(h^2) directed-integer sieve & antiderivative tables
# ---------------------------------------------------------------------------
def build_sieve_grids_o2_plus(den=DEN, s_max=MAX_S):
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
        qa = Q(2 * HM + m, HM)
        qb = Q(2 * HM + m + 1, HM)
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
        qa = Q(3 * HM + m, HM)
        qb = Q(3 * HM + m + 1, HM)
        qm = Q(6 * HM + 2 * m + 1, 2 * HM)
        fl = (1 / qm) / HM
        fh = (1 / qa + 1 / qb) / (2 * HM)
        s1_lo += (fl.numerator * SCALE) // fl.denominator
        s1_hi += ceil_div(fh.numerator * SCALE, fh.denominator)
    bf_lo[4 * H + 1] = bf_lo[4 * H] + s1_lo
    # At 4+h, bf' = F(3+t), not just 1/(3+t), for 0 < t <= h = 1/H.
    # f(2+v) = log(1+v)/(2+v) <= v/2. Thus the extra integral of
    # (integral_0^t f(2+v) dv)/(3+t) lies in [0, h^3/36].
    seed_tail = ceil_div(SCALE, 36 * H**3)
    assert (seed_tail - 1) * 36 * H**3 < SCALE <= seed_tail * 36 * H**3
    bf_hi[4 * H + 1] = bf_hi[4 * H] + s1_hi + seed_tail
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
        qa = Q(2 * HM + m, HM)
        qb = Q(2 * HM + m + 1, HM)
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
    bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, If_lo, If_hi, DH = grids
    MAX_IDX = len(F_lo) - 1
    f_lo_max = f_lo[MAX_IDX]
    F_hi_max = F_hi[MAX_IDX]
    IF_lo_max = IF_lo[MAX_IDX]
    IF_hi_max = IF_hi[MAX_IDX]
    If_lo_max = If_lo[MAX_IDX]
    If_hi_max = If_hi[MAX_IDX]

    def F_lo_r(num, den):
        if num <= den:
            return SCALE
        if num <= 3 * den:
            return (SCALE * den) // num
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bF_lo[idx] + (f_lo[idx - DH] * rem) // (den * DH)) * den) // num

    def F_hi_r(num, den):
        if num <= den:
            return SCALE
        if num <= 3 * den:
            return (SCALE * den + num - 1) // num
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bF_hi[idx] + ((bF_hi[idx + 1] - bF_hi[idx]) * rem + den - 1) // den
        return (bfh * den + num - 1) // num

    def f_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bf_lo[idx] + ((bf_lo[idx + 1] - bf_lo[idx]) * rem) // den) * den) // num

    def f_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bf_hi[idx] + (F_hi[idx - DH] * rem + den * DH - 1) // (den * DH)
        return (bfh * den + num - 1) // num

    def IF_lo_r(num, den):
        if num <= den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return IF_lo_max + (f_lo_max * (num - MAX_S * den)) // den
        rem = nh - idx * den
        return IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * rem) // den

    def IF_hi_r(num, den):
        if num <= den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return IF_hi_max + (F_hi_max * (num - MAX_S * den) + den - 1) // den
        rem = nh - idx * den
        dd = den * DH
        return IF_hi[idx] + (F_hi[idx] * rem + dd - 1) // dd

    def If_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return If_lo_max + (f_lo_max * (num - MAX_S * den)) // den
        rem = nh - idx * den
        return If_lo[idx] + (f_lo[idx] * rem) // (den * DH)

    def If_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH
        idx = nh // den
        if idx >= MAX_IDX:
            return If_hi_max + (F_hi_max * (num - MAX_S * den) + den - 1) // den
        rem = nh - idx * den
        return If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * rem + den - 1) // den

    def Phi_F_hi(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        # Beyond R/3 the second endpoint is 1/R. Round up on this side.
        b2 = (R + 2) // 3 if 3 * b > R else b
        if b2 <= a:
            return 0
        return ((F_hi_r(R, a) * L + a - 1) // a) - (F_lo_r(R, b2) * L) // b2

    def Phi_F_lo(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        b2 = R // 3 if 3 * b > R else b
        if b2 <= a:
            return 0
        v = (F_lo_r(R, a) * L) // a - ((F_hi_r(R, b2) * L + b2 - 1) // b2)
        return v if v > 0 else 0

    def Phi_f_lo(R, a, b):
        if b <= a or 2 * b > R:
            return 0
        v = (f_lo_r(R, a) * L) // a - ((f_hi_r(R, b) * L + b - 1) // b)
        return v if v > 0 else 0

    def Phi_f_hi(R, a, b):
        # The right endpoint can vanish while the left one is positive.
        if b <= a or R <= 2 * a:
            return 0
        return ((f_hi_r(R, a) * L + a - 1) // a) - (f_lo_r(R, b) * L) // b

    def Psi_F_hi(A1, A3, a, b):
        if b <= a:
            return 0
        t2 = A3 - A1
        tot = 0
        if t2 > 2 * a:
            n1, d1 = (2 * A1 - b, 2 * b) if 2 * b <= t2 else (4 * A1 - t2, 2 * t2)
            assert A1 > 0 and n1 >= d1
            diff = IF_hi_r(2 * A1 - a, 2 * a) - IF_lo_r(n1, d1)
            if diff > 0:
                tot += (diff * L + A1 - 1) // A1
        if t2 < 2 * b:
            n0, d0 = (2 * A3 - 5 * a, 2 * a) if 2 * a >= t2 else (4 * A3 - 5 * t2, 2 * t2)
            n1, d1 = 2 * A3 - 5 * b, 2 * b
            assert A3 > 0 and n1 >= d1
            diff = IF_hi_r(n0, d0) - IF_lo_r(n1, d1)
            if diff > 0:
                tot += (diff * L + A3 - 1) // A3
        return tot

    def Psi_f_lo(A1, A3, a, b):
        if b <= a:
            return 0
        t2 = A3 - A1
        tot = 0
        if t2 > 2 * a:
            n1, d1 = (2 * A1 - b, 2 * b) if 2 * b <= t2 else (4 * A1 - t2, 2 * t2)
            assert A1 > 0 and n1 >= 2 * d1
            diff = If_lo_r(2 * A1 - a, 2 * a) - If_hi_r(n1, d1)
            if diff > 0:
                tot += (diff * L) // A1
        if t2 < 2 * b:
            n0, d0 = (2 * A3 - 5 * a, 2 * a) if 2 * a >= t2 else (4 * A3 - 5 * t2, 2 * t2)
            n1, d1 = 2 * A3 - 5 * b, 2 * b
            assert A3 > 0 and n1 >= 2 * d1
            diff = If_lo_r(n0, d0) - If_hi_r(n1, d1)
            if diff > 0:
                tot += (diff * L) // A3
        return tot

    return (
        F_lo_r, F_hi_r, f_lo_r, f_hi_r,
        IF_lo_r, IF_hi_r, If_lo_r, If_hi_r,
        Phi_F_hi, Phi_F_lo, Phi_f_lo, Phi_f_hi,
        Psi_F_hi, Psi_f_lo,
    )


# ---------------------------------------------------------------------------
# Suite 1: Sieve grids, antiderivative checks, tail & 1-mark Lichtman
# ---------------------------------------------------------------------------
def suite1_sieve_and_lichtman(grids):
    print("=== SUITE 1: O(h^2) Sieve & Antiderivative Grids, Tail & 1-Mark Lichtman ===")
    bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi, IF_lo, IF_hi, If_lo, If_hi, DH = grids
    MAX_IDX = len(F_lo) - 1

    for i in range(DH, MAX_IDX + 1):
        assert bF_lo[i] <= bF_hi[i] and bf_lo[i] <= bf_hi[i]
        assert F_lo[i] <= F_hi[i] and f_lo[i] <= f_hi[i]
        assert IF_lo[i] <= IF_hi[i] and If_lo[i] <= If_hi[i]
        if i > DH:
            assert F_lo[i] <= F_hi[i - 1]
            assert f_hi[i] >= f_lo[i - 1]
            assert IF_lo[i] >= IF_lo[i - 1] and IF_hi[i] >= IF_hi[i - 1]
            assert If_lo[i] >= If_lo[i - 1] and If_hi[i] >= If_hi[i - 1]
    assert f_lo[MAX_IDX] <= F_hi[MAX_IDX]

    l3_lo, l3_hi = log_bounds_q(Q(3))
    assert IF_lo[3 * DH] <= ceil_div(l3_hi.numerator * SCALE, l3_hi.denominator)
    assert IF_hi[3 * DH] >= (l3_lo.numerator * SCALE) // l3_lo.denominator

    step = DH // 4
    for i in range(DH + step, MAX_IDX - step + 1, step):
        assert F_hi[i - step] + F_hi[i + step] >= 2 * F_lo[i]
        assert IF_lo[i - step] + IF_lo[i + step] <= 2 * IF_hi[i]
        if i >= 2 * DH + step:
            assert f_lo[i - step] + f_lo[i + step] <= 2 * f_hi[i]
            assert If_hi[i - step] + If_hi[i + step] >= 2 * If_lo[i]
        if i >= 3 * DH + step:
            assert bF_hi[i - step] + bF_hi[i + step] >= 2 * bF_lo[i]
        if i >= 2 * DH + step:
            assert bf_lo[i - step] + bf_lo[i + step] <= 2 * bf_hi[i]

    ops = make_sieve_ops(grids)
    F_lo_r, F_hi_r, f_lo_r, f_hi_r = ops[:4]
    _, _, _, _, _, _, _, _, Psi_F_hi, Psi_f_lo = ops[4:]

    # Check both endpoint transitions with exact positive values.
    assert ops[11](2*L, L, 2*L) == 0 < ops[11](3*L, L, 2*L)
    assert ops[11](4*L, L, 2*L) > 0
    assert ops[8](3*L, L, 2*L) == 0 < ops[8](3*L + 1, L, 2*L)

    # Cross-check Psi_F_hi / Psi_f_lo across mu crossover against midpoint quadrature
    sI_t, P_t = int(0.14 * L), int(0.32 * L)
    A1_t = (L + sI_t) // 2 - SLACK_L - P_t
    A3_t = V_CONST_L - (3 * sI_t + 1) // 2 - SLACK_L - P_t
    a_t, b_t = int(0.020 * L), int(0.080 * L)
    assert a_t / L < (A3_t - A1_t) / (2 * L) < b_t / L
    K = 1500
    du = (b_t - a_t) / (K * L)
    num_F = num_f = 0.0
    for k in range(K):
        u = a_t / L + (k + 0.5) * du
        s_arg = min(A1_t / (L * u) - 0.5, A3_t / (L * u) - 2.5)
        rn = int(round(s_arg * L))
        num_F += 0.5 * (F_lo_r(rn, L) + F_hi_r(rn, L)) / SCALE * du / (u * u)
        num_f += 0.5 * (f_lo_r(rn, L) + f_hi_r(rn, L)) / SCALE * du / (u * u)
    psiF_hi_v = Psi_F_hi(A1_t, A3_t, a_t, b_t) / SCALE
    psif_lo_v = Psi_f_lo(A1_t, A3_t, a_t, b_t) / SCALE
    assert psiF_hi_v >= num_F - 2e-5 and psiF_hi_v - num_F < 1e-4
    assert psif_lo_v <= num_f + 2e-5 and num_f - psif_lo_v < 1e-4

    # Tail bound for t_3 < h_1 = 0.01 (WZS eq 4.6)
    D10_hi = F_hi[10 * DH] - f_lo[10 * DH]
    _, log_hi = log_bounds_q(RHO / H1_Q)
    slack_q = Q(SLACK_L, L)
    tail_q = (
        Q(200 * D10_hi, SCALE) * H1_Q / ((RHO - H1_Q - slack_q) ** 2)
        * (log_hi * log_hi + 2 * log_hi + 2)
    )
    assert Q(D10_hi, SCALE) < Q(82, 10**10)
    assert tail_q < Q(78, 10**7)

    # Exact algebraic check: v(t) == min((1+t)/2, 57/64 - 3t/2) on [0, 1/3]
    for s_pt in (Q(0), MU, Q(1, 3)):
        assert min((1 + s_pt) / 2, Q(57, 64) - Q(3, 2) * s_pt) < (32 - 34 * s_pt) / 39
    assert (1 + MU) / 2 == Q(57, 64) - Q(3, 2) * MU == PEAK < Q(3, 5)
    assert 2 + 2 * THETA_KS == Q(39, 16) > 0
    assert 3 - 4 * THETA_KS == Q(17, 8) > 0
    assert Q(1, 3) + Q(3, 5) == Q(14, 15) < 1

    # Exact Fraction reproduction of Lichtman 1-mark P_2 x P_1 bound
    lvl = Q(249, 448)
    start, end = Q(25, 224), Q(19, 96)
    ksc = 10**12

    def marked_level(t):
        return min((1 + t) / 2, (1 - (Q(3, 2) - 2 * THETA_KS) * t) / (1 + THETA_KS), 1 - (THETA_KS + 3 * t) / 2)

    def log_fast_q(y):
        z = (y - 1) / (y + 1)
        z2 = z * z
        p = z
        lo = Q(0)
        for k in range(1, 26, 2):
            lo += 2 * p / k
            p *= z2
        return lo, lo + 2 * p / (27 * (1 - z2))

    def kernel_bounds(t, level):
        y = level / t - 2
        if y <= 1:
            return 0, 0
        lo, hi = log_fast_q(y)
        sc = Q(2 * ksc, 1) / (t * (level - t))
        lv, hv = sc * lo, sc * hi
        return lv.numerator // lv.denominator, ceil_div(hv.numerator, hv.denominator)

    cells = 8192
    stp = (end - start) / cells
    d_lo = d_hi = 0
    last_m = last_b = None
    for idx in range(cells + 1):
        t = start + idx * stp
        mk = kernel_bounds(t, marked_level(t))
        bs = kernel_bounds(t, lvl)
        if idx:
            d_lo += mk[0] - last_b[1]
            d_hi += last_m[1] - bs[0]
        last_m, last_b = mk, bs
    lich_lo = 2 / lvl - stp * d_hi / ksc
    lich_hi = 2 / lvl - stp * d_lo / ksc
    assert Q(34385, 10000) < lich_lo <= lich_hi < Q(34395, 10000)

    print(f"  IF(3) in [{directed(Q(IF_lo[3*DH], SCALE), 10)}, {directed(Q(IF_hi[3*DH], SCALE), 10, upper=True)}] vs log(3)={float(l3_lo):.8f}")
    print(f"  Psi_F_hi={psiF_hi_v:.6f} vs midpoint {num_F:.6f}; Psi_f_lo={psif_lo_v:.6f} vs midpoint {num_f:.6f}")
    print(f"  D(10) <= {directed(Q(D10_hi, SCALE), 14, upper=True)}, "
          f"tail(t3<0.01) <= {directed(tail_q, 14, upper=True)}")
    print(f"  Lichtman 1-mark 2K in [{directed(2*lich_lo, 8)}, {directed(2*lich_hi, 8, upper=True)}]")
    return tail_q


# ---------------------------------------------------------------------------
# Shared worker pool initializer
# ---------------------------------------------------------------------------
_G = None


def _init_worker(grids):
    global _G
    _G = grids


# ---------------------------------------------------------------------------
# Part A Worker: Row-adaptive j-chunked exact 6-mark Buchstab kernel
#   (All Phase A safeguards preserved: t_min >= 0.015 > h_1 = 0.01,
#    SLACK_L = 500, T_r <= 153/256 - 5e-7, zero Chan/Jain inputs!)
# ---------------------------------------------------------------------------
def _work_ij_cert(args):
    (
        i, j0, j1, M,
        dw4_t, n_sl4, dw5_t, n_sl5, n_sl6, dw6_t, g6_gate,
        elo, ehi, t4_min, t5_min, t6_min, a4_g5_min, a5_g6_min,
    ) = args
    (bF_lo_a, bF_hi_a, bf_lo_a, bf_hi_a, F_lo_a, F_hi_a, f_lo_a, f_hi_a,
     IF_lo_a, IF_hi_a, If_lo_a, If_hi_a, DH_L) = _G
    bF_lo = bF_lo_a.tolist()
    bF_hi = bF_hi_a.tolist()
    bf_lo = bf_lo_a.tolist()
    bf_hi = bf_hi_a.tolist()
    F_lo = F_lo_a.tolist()
    F_hi = F_hi_a.tolist()
    f_lo = f_lo_a.tolist()
    f_hi = f_hi_a.tolist()
    IF_lo = IF_lo_a.tolist()
    IF_hi = IF_hi_a.tolist()
    If_lo = If_lo_a.tolist()
    If_hi = If_hi_a.tolist()
    MAX_IDX = len(F_lo) - 1
    f_lo_max = f_lo[MAX_IDX]
    F_hi_max = F_hi[MAX_IDX]
    IF_lo_max = IF_lo[MAX_IDX]
    IF_hi_max = IF_hi[MAX_IDX]
    If_lo_max = If_lo[MAX_IDX]
    If_hi_max = If_hi[MAX_IDX]
    L_LOC = L
    L2 = L_LOC // 2
    L3 = L_LOC // 3
    SC = SCALE
    VSC_L = VSC
    SL = SLACK_L
    SL2 = 2 * SL
    VC = V_CONST_L
    PK_LO = PEAK_LO
    PK_HI = PEAK_HI
    MU_L = MU_LO
    MU_H = MU_HI
    MS = MAX_S
    TRH = THETA_REF_HI
    H1_L = H1_LO

    def F_lo_r(num, den):
        if num <= den:
            return SC
        if num <= 3 * den:
            return (SC * den) // num
        nh = num * DH_L
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bF_lo[idx] + (f_lo[idx - DH_L] * rem) // (den * DH_L)) * den) // num

    def F_hi_r(num, den):
        if num <= den:
            return SC
        if num <= 3 * den:
            return (SC * den + num - 1) // num
        nh = num * DH_L
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bF_hi[idx] + ((bF_hi[idx + 1] - bF_hi[idx]) * rem + den - 1) // den
        return (bfh * den + num - 1) // num

    def f_lo_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        idx = nh // den
        if idx >= MAX_IDX:
            return f_lo_max
        rem = nh - idx * den
        return ((bf_lo[idx] + ((bf_lo[idx + 1] - bf_lo[idx]) * rem) // den) * den) // num

    def f_hi_r(num, den):
        if num <= 2 * den:
            return 0
        nh = num * DH_L
        idx = nh // den
        if idx >= MAX_IDX:
            return F_hi_max
        rem = nh - idx * den
        bfh = bf_hi[idx] + (F_hi[idx - DH_L] * rem + den * DH_L - 1) // (den * DH_L)
        return (bfh * den + num - 1) // num

    def Phi_F_hi(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        # Beyond R/3 the second endpoint is 1/R. Round up on this side.
        b2 = (R + 2) // 3 if 3 * b > R else b
        if b2 <= a:
            return 0
        return ((F_hi_r(R, a) * L_LOC + a - 1) // a) - (F_lo_r(R, b2) * L_LOC) // b2

    def Phi_F_lo(R, a, b):
        if R <= 3 * a or b <= a:
            return 0
        b2 = R // 3 if 3 * b > R else b
        if b2 <= a:
            return 0
        v = (F_lo_r(R, a) * L_LOC) // a - ((F_hi_r(R, b2) * L_LOC + b2 - 1) // b2)
        return v if v > 0 else 0

    def Phi_f_lo(R, a, b):
        if b <= a or 2 * b > R:
            return 0
        v = (f_lo_r(R, a) * L_LOC) // a - ((f_hi_r(R, b) * L_LOC + b - 1) // b)
        return v if v > 0 else 0

    def psi_F_hi(A1, A3, a, b, d0_ab, d1_ab, d0_dd, d1_dd):
        t2 = A3 - A1
        tot = 0
        if t2 > d0_ab:
            n0 = 2 * A1 - a
            nh = n0 * DH_L
            idx = nh // d0_ab
            if idx >= MAX_IDX:
                ih0 = IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab
            else:
                ih0 = IF_hi[idx] + (F_hi[idx] * (nh - idx * d0_ab) + d0_dd - 1) // d0_dd
            if d1_ab <= t2:
                n1 = 2 * A1 - b
                d1 = d1_ab
            else:
                n1 = 4 * A1 - t2
                d1 = 2 * t2
            nh = n1 * DH_L
            idx = nh // d1
            if idx >= MAX_IDX:
                il1 = IF_lo_max + (f_lo_max * (n1 - MS * d1)) // d1
            else:
                il1 = IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * (nh - idx * d1)) // d1
            diff = ih0 - il1
            if diff > 0:
                tot = (diff * L_LOC + A1 - 1) // A1
        if t2 < d1_ab:
            if d0_ab >= t2:
                n0 = 2 * A3 - 5 * a
                d0 = d0_ab
                dd0 = d0_dd
            else:
                n0 = 4 * A3 - 5 * t2
                d0 = 2 * t2
                dd0 = d0 * DH_L
            nh = n0 * DH_L
            idx = nh // d0
            if idx >= MAX_IDX:
                ih0 = IF_hi_max + (F_hi_max * (n0 - MS * d0) + d0 - 1) // d0
            else:
                ih0 = IF_hi[idx] + (F_hi[idx] * (nh - idx * d0) + dd0 - 1) // dd0
            n1 = 2 * A3 - 5 * b
            nh = n1 * DH_L
            idx = nh // d1_ab
            if idx >= MAX_IDX:
                il1 = IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab
            else:
                il1 = IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * (nh - idx * d1_ab)) // d1_ab
            diff = ih0 - il1
            if diff > 0:
                tot += (diff * L_LOC + A3 - 1) // A3
        return tot

    def psi_F_hi_b1(A1, a, b, d0_ab, d1_ab, d0_dd):
        n0 = 2 * A1 - a
        nh = n0 * DH_L
        idx = nh // d0_ab
        if idx >= MAX_IDX:
            ih0 = IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab
        else:
            ih0 = IF_hi[idx] + (F_hi[idx] * (nh - idx * d0_ab) + d0_dd - 1) // d0_dd
        n1 = 2 * A1 - b
        nh = n1 * DH_L
        idx = nh // d1_ab
        if idx >= MAX_IDX:
            il1 = IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab
        else:
            il1 = IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * (nh - idx * d1_ab)) // d1_ab
        diff = ih0 - il1
        return (diff * L_LOC + A1 - 1) // A1 if diff > 0 else 0

    def psi_F_hi_b3(A3, a, b, d0_ab, d1_ab, d0_dd):
        n0 = 2 * A3 - 5 * a
        nh = n0 * DH_L
        idx = nh // d0_ab
        if idx >= MAX_IDX:
            ih0 = IF_hi_max + (F_hi_max * (n0 - MS * d0_ab) + d0_ab - 1) // d0_ab
        else:
            ih0 = IF_hi[idx] + (F_hi[idx] * (nh - idx * d0_ab) + d0_dd - 1) // d0_dd
        n1 = 2 * A3 - 5 * b
        nh = n1 * DH_L
        idx = nh // d1_ab
        if idx >= MAX_IDX:
            il1 = IF_lo_max + (f_lo_max * (n1 - MS * d1_ab)) // d1_ab
        else:
            il1 = IF_lo[idx] + ((IF_lo[idx + 1] - IF_lo[idx]) * (nh - idx * d1_ab)) // d1_ab
        diff = ih0 - il1
        return (diff * L_LOC + A3 - 1) // A3 if diff > 0 else 0

    def psi_f_lo(A1, A3, a, b, d0_ab, d1_ab, d0_dd):
        t2 = A3 - A1
        tot = 0
        if t2 > d0_ab:
            n0 = 2 * A1 - a
            nh = n0 * DH_L
            idx = nh // d0_ab
            if idx >= MAX_IDX:
                il0 = If_lo_max + (f_lo_max * (n0 - MS * d0_ab)) // d0_ab
            else:
                il0 = If_lo[idx] + (f_lo[idx] * (nh - idx * d0_ab)) // d0_dd
            if d1_ab <= t2:
                n1 = 2 * A1 - b
                d1 = d1_ab
            else:
                n1 = 4 * A1 - t2
                d1 = 2 * t2
            nh = n1 * DH_L
            idx = nh // d1
            if idx >= MAX_IDX:
                ih1 = If_hi_max + (F_hi_max * (n1 - MS * d1) + d1 - 1) // d1
            else:
                ih1 = If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * (nh - idx * d1) + d1 - 1) // d1
            diff = il0 - ih1
            if diff > 0:
                tot = (diff * L_LOC) // A1
        if t2 < d1_ab:
            if d0_ab >= t2:
                n0 = 2 * A3 - 5 * a
                d0 = d0_ab
                dd0 = d0_dd
            else:
                n0 = 4 * A3 - 5 * t2
                d0 = 2 * t2
                dd0 = d0 * DH_L
            nh = n0 * DH_L
            idx = nh // d0
            if idx >= MAX_IDX:
                il0 = If_lo_max + (f_lo_max * (n0 - MS * d0)) // d0
            else:
                il0 = If_lo[idx] + (f_lo[idx] * (nh - idx * d0)) // dd0
            n1 = 2 * A3 - 5 * b
            nh = n1 * DH_L
            idx = nh // d1_ab
            if idx >= MAX_IDX:
                ih1 = If_hi_max + (F_hi_max * (n1 - MS * d1_ab) + d1_ab - 1) // d1_ab
            else:
                ih1 = If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * (nh - idx * d1_ab) + d1_ab - 1) // d1_ab
            diff = il0 - ih1
            if diff > 0:
                tot += (diff * L_LOC) // A3
        return tot

    def psi_f_lo_b1(A1, a, b, d0_ab, d1_ab, d0_dd):
        n0 = 2 * A1 - a
        nh = n0 * DH_L
        idx = nh // d0_ab
        if idx >= MAX_IDX:
            il0 = If_lo_max + (f_lo_max * (n0 - MS * d0_ab)) // d0_ab
        else:
            il0 = If_lo[idx] + (f_lo[idx] * (nh - idx * d0_ab)) // d0_dd
        n1 = 2 * A1 - b
        nh = n1 * DH_L
        idx = nh // d1_ab
        if idx >= MAX_IDX:
            ih1 = If_hi_max + (F_hi_max * (n1 - MS * d1_ab) + d1_ab - 1) // d1_ab
        else:
            ih1 = If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * (nh - idx * d1_ab) + d1_ab - 1) // d1_ab
        diff = il0 - ih1
        return (diff * L_LOC) // A1 if diff > 0 else 0

    def psi_f_lo_b3(A3, a, b, d0_ab, d1_ab, d0_dd):
        n0 = 2 * A3 - 5 * a
        nh = n0 * DH_L
        idx = nh // d0_ab
        if idx >= MAX_IDX:
            il0 = If_lo_max + (f_lo_max * (n0 - MS * d0_ab)) // d0_ab
        else:
            il0 = If_lo[idx] + (f_lo[idx] * (nh - idx * d0_ab)) // d0_dd
        n1 = 2 * A3 - 5 * b
        nh = n1 * DH_L
        idx = nh // d1_ab
        if idx >= MAX_IDX:
            ih1 = If_hi_max + (F_hi_max * (n1 - MS * d1_ab) + d1_ab - 1) // d1_ab
        else:
            ih1 = If_hi[idx] + ((If_hi[idx + 1] - If_hi[idx]) * (nh - idx * d1_ab) + d1_ab - 1) // d1_ab
        diff = il0 - ih1
        return (diff * L_LOC) // A3 if diff > 0 else 0

    def v_lo_L(t_lo, t_hi):
        a = (L_LOC + t_lo) // 2
        b = (32 * L_LOC - 34 * t_hi) // 39
        c = VC - (3 * t_hi + 1) // 2
        return a if (a <= b and a <= c) else (b if b <= c else c)

    def v_pt_lo(s):
        a = (L_LOC + s) // 2
        c = VC - (3 * s + 1) // 2
        return a if a <= c else c

    def v_pt_hi(s):
        a = (L_LOC + s + 1) // 2
        c = VC - (3 * s) // 2
        return a if a <= c else c

    def vmax_on(slo, shi):
        if slo <= MU_H and MU_L <= shi:
            return PK_HI - SL
        v1 = v_pt_hi(slo)
        v2 = v_pt_hi(shi)
        return (v1 if v1 >= v2 else v2) - SL

    def w_lo_L(xlo, xhi, ylo, yhi, zlo, zhi):
        a = (66 * L_LOC - 34 * zhi) // 107
        b = 597656250 - (3 * zhi + 7) // 8
        c = L_LOC - 2 * yhi
        val = a if (a <= b and a <= c) else (b if b <= c else c)
        return val if val >= (L_LOC + xhi + 1) // 2 else 0

    def T3_lo_L(xlo, xhi, ylo, yhi, zlo, zhi):
        best = v_lo_L(xlo, xhi)
        if xhi <= MU_L:
            for cand in (
                v_lo_L(ylo, yhi),
                v_lo_L(xlo + ylo, xhi + yhi),
                v_lo_L(xlo + ylo + zlo, xhi + yhi + zhi),
                w_lo_L(xlo, xhi, ylo, yhi, zlo, zhi),
                w_lo_L(xlo, xhi, zlo, zhi, ylo, yhi),
            ):
                if cand > best:
                    best = cand
            vxz = v_lo_L(xlo + zlo, xhi + zhi)
            if vxz >= xhi + 2 * yhi + zhi and vxz > best:
                best = vxz
            vyz = v_lo_L(ylo + zlo, yhi + zhi)
            if vyz >= 2 * xhi + yhi + zhi and vyz > best:
                best = vyz
        return best - SL

    def U_diff_hi(t3c, P2l, P2h, za, zb):
        if zb <= za:
            return 0
        b_cap = (t3c - P2h) // 3
        if zb < b_cap:
            b_cap = zb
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

    def t4_hi_of(m4, t3c):
        if m4 is None:
            return t3c
        if m4[0] == -1:
            return m4[1] if m4[1] > t3c else t3c
        _, v4_min, v4_max = m4
        return v4_max if (v4_min >= t3c or v4_max > t3c) else t3c

    u_tot = g4 = g5 = g6_up = g6_mid = g6_same = 0
    c4 = c5 = c6_u = c6_m = c6_s = 0
    xlo, xhi = elo[i], ehi[i + 1]
    if xhi <= H1_L:
        return 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
    il, ih = ehi[i], elo[i + 1]
    xa0 = xlo if xlo > H1_L else H1_L
    lx_hi = ((xhi - xa0) * (xhi + xa0) * VSC_L + 2 * xa0 * xhi - 1) // (2 * xa0 * xhi)
    VC_SL = VC - SL
    VC_SL2 = VC - SL2
    L_SL2 = L_LOC - 2 * SL2
    L_SL_2 = L_LOC - 2 * SL
    PK_SL = PK_LO - SL
    z_lo_g4 = int(0.032 * L_LOC)
    x_lo_g4 = int(0.068 * L_LOC)
    y_lo_g4 = int(0.052 * L_LOC)
    z_hi_g4 = int(0.118 * L_LOC)
    # Exact branch-and-bound upper-bound gate on G5 / G6 contribution (in units of H(N)):
    # Since 4*vol*(phi_ub - phi_base)/(SC*VSC_L) is a strict upper bound on a slice's contribution,
    # skipping slices below min_g*_ub avoids millions of tiny-volume corner evaluations.
    min_g5_ub = (SC * VSC_L) // (4 * 5 * 10**9)   # 2.0e-10 upper bound on vol4*d5
    min_g6_ub = (SC * VSC_L) // (4 * 3 * 10**9)   # 3.33e-10 upper bound on vol5*d6

    for j in range(j0, j1):
        ylo, yhi = elo[j], ehi[j + 1]
        if yhi <= H1_L:
            continue
        jl, jh = ehi[j], elo[j + 1]
        ya0 = ylo if ylo > H1_L else H1_L
        ly_hi = ((yhi - ya0) * (yhi + ya0) * VSC_L + 2 * ya0 * yhi - 1) // (2 * ya0 * yhi)
        area_hi = (
            (lx_hi * lx_hi + 2 * VSC_L - 1) // (2 * VSC_L)
            if i == j
            else (lx_hi * ly_hi + VSC_L - 1) // VSC_L
        )
        P2_lo = xlo + ylo
        P2_hi = xhi + yhi
        u_hi_max = (TRH - P2_lo) // 3
        if yhi < u_hi_max:
            u_hi_max = yhi
        for k in range(j + 1):
            zlo, zhi = elo[k], ehi[k + 1]
            if zhi <= H1_L:
                continue
            za = zlo if zlo > H1_L else H1_L
            if za >= u_hi_max:
                continue
            zb = zhi if zhi < u_hi_max else u_hi_max
            kl, kh = ehi[k], elo[k + 1]
            t3c = T3_lo_L(xlo, xhi, ylo, yhi, zlo, zhi)
            in_g4 = (
                i > j > k
                and k >= 1
                and xhi <= MU_L
                and xlo >= x_lo_g4
                and ylo >= y_lo_g4
                and zlo >= z_lo_g4
                and zhi <= z_hi_g4
                and t3c > ih + jh + 3 * kh + SL
                and il < ih
                and jl < jh
                and kl < kh
            )
            if not in_g4:
                if i > j > k and xlo > H1_L and ylo > H1_L and zlo > H1_L and (xhi - xlo) > 2000:
                    xm = (xlo + xhi) // 2
                    ym = (ylo + yhi) // 2
                    zm = (za + zb) // 2
                    for xa, xb in ((xlo, xm), (xm, xhi)):
                        lxs = ((xb - xa) * (xb + xa) * VSC_L + 2 * xa * xb - 1) // (2 * xa * xb)
                        for ya, yb in ((ylo, ym), (ym, yhi)):
                            lys = ((yb - ya) * (yb + ya) * VSC_L + 2 * ya * yb - 1) // (2 * ya * yb)
                            asub = (lxs * lys + VSC_L - 1) // VSC_L
                            p2l, p2h = xa + ya, xb + yb
                            uhm = (TRH - p2l) // 3
                            if yb < uhm:
                                uhm = yb
                            for za2, zb2 in ((za, zm), (zm, zb)):
                                z2b = zb2 if zb2 < uhm else uhm
                                if za2 < z2b:
                                    u_tot += asub * U_diff_hi(T3_lo_L(xa, xb, ya, yb, za2, zb2), p2l, p2h, za2, z2b)
                else:
                    u_tot += area_hi * U_diff_hi(t3c, P2_lo, P2_hi, za, zb)
                continue

            # Exact T_3^* === t3c cancellation inside in_g4 (2x2x2 tighter P_2/t_3)
            xm = (xlo + xhi) // 2
            ym = (ylo + yhi) // 2
            zm = (za + zb) // 2
            for xa, xb in ((xlo, xm), (xm, xhi)):
                lxs = ((xb - xa) * (xb + xa) * VSC_L + 2 * xa * xb - 1) // (2 * xa * xb)
                for ya, yb in ((ylo, ym), (ym, yhi)):
                    lys = ((yb - ya) * (yb + ya) * VSC_L + 2 * ya * yb - 1) // (2 * ya * yb)
                    asub = (lxs * lys + VSC_L - 1) // VSC_L
                    p2l, p2h = xa + ya, xb + yb
                    uhm = (TRH - p2l) // 3
                    if yb < uhm:
                        uhm = yb
                    for za2, zb2 in ((za, zm), (zm, zb)):
                        z2b = zb2 if zb2 < uhm else uhm
                        if za2 < z2b:
                            u_tot += asub * U_diff_hi(t3c, p2l, p2h, za2, z2b)

            lx_lo = (2 * (ih - il) * VSC_L) // (il + ih)
            ly_lo = (2 * (jh - jl) * VSC_L) // (jl + jh)
            lz_lo = (2 * (kh - kl) * VSC_L) // (kl + kh)
            vol3 = (((lx_lo * ly_lo) // VSC_L) * lz_lo) // VSC_L
            tl0 = (2 * il * ih) // (il + ih)
            tl1 = (2 * jl * jh) // (jl + jh)
            tl2 = (2 * kl * kh) // (kl + kh)
            P3_tlo = tl0 + tl1 + tl2
            P3_hi = ih + jh + kh
            mid0 = (il + ih) >> 1
            mid1 = (jl + jh) >> 1
            mid2 = (kl + kh) >> 1
            sq3 = 2 * ih
            if ih + 2 * jh > sq3:
                sq3 = ih + 2 * jh
            if ih + jh + 2 * kh > sq3:
                sq3 = ih + jh + 2 * kh
            sub3_masks = []
            for mask in range(8):
                m0 = mask & 1
                m1 = (mask >> 1) & 1
                m2 = (mask >> 2) & 1
                sIh = (ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0)
                if sIh >= L3:
                    continue
                mc = 0
                rh = sIh
                if not m0:
                    if rh + 2 * ih > mc:
                        mc = rh + 2 * ih
                    rh += ih
                if not m1:
                    if rh + 2 * jh > mc:
                        mc = rh + 2 * jh
                    rh += jh
                if not m2:
                    if rh + 2 * kh > mc:
                        mc = rh + 2 * kh
                if mc < PK_LO:
                    sIl = (il if m0 else 0) + (jl if m1 else 0) + (kl if m2 else 0)
                    mm = (mid0 if m0 else 0) + (mid1 if m1 else 0) + (mid2 if m2 else 0)
                    sub3_masks.append((mask, sIl, sIh, mc, mm, m0, m1, m2))

            t4_max = (t3c - P3_hi - SL) // 2
            if kl < t4_max:
                t4_max = kl
            if t4_max <= t4_min + 500:
                continue
            step4 = t4_max - t4_min
            n_sl4_eff = (step4 + dw4_t - 1) // dw4_t
            if n_sl4_eff < 4:
                n_sl4_eff = 4
            elif n_sl4_eff > n_sl4:
                n_sl4_eff = n_sl4
            sq3_lim_c = 2 * (VC_SL2 - sq3) - 1
            P3_lim_b3_2 = 2 * (VC_SL2 - P3_hi) - 1
            P3_lim_b1_2 = L_SL2 - 2 * P3_hi - 1
            T_sq3 = sq3 + SL2
            lo_sq3 = 2 * T_sq3 + 2 - L_LOC
            hi_sq3 = (2 * (VC - T_sq3 - 1)) // 3
            T_g4 = t3c + SL
            lo_g4 = 2 * T_g4 + 2 - L_LOC
            hi_g4 = (2 * (VC - T_g4 - 1)) // 3
            sub3_g4 = None
            if sq3 + SL < PK_LO and P3_hi + 2 * t4_min + SL < PK_LO:
                sub3_g4 = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3_masks:
                    if sIh + t4_min >= L3:
                        continue
                    bs_m = L3 - sIh - 1
                    v_ = (2 * (VC_SL - mc) - 3 * sIh - 1) // 5
                    if v_ < bs_m: bs_m = v_
                    v_ = (P3_lim_b3_2 - 3 * sIh) // 7
                    if v_ < bs_m: bs_m = v_
                    v_ = (sq3_lim_c - 3 * sIh) // 3
                    if v_ < bs_m: bs_m = v_
                    v_ = (P3_lim_b1_2 + sIl) // 3
                    if v_ < bs_m: bs_m = v_
                    v_ = L_SL_2 + sIl - 2 * mc - 1
                    if v_ < bs_m: bs_m = v_
                    if bs_m <= t4_min + 500:
                        continue
                    bt = t4_max if t4_max < bs_m else bs_m
                    if sIl + bt < lo_sq3 or sIl + t4_min > hi_sq3:
                        continue
                    if bt + mm < lo_g4 or t4_min + mm > hi_g4:
                        continue
                    sub3_g4.append((mask, sIl, sIh, bs_m, mm, m0, m1, m2))
            for s4 in range(n_sl4_eff):
                a4 = t4_min + step4 * s4 // n_sl4_eff
                b4 = t4_min + step4 * (s4 + 1) // n_sl4_eff
                if b4 <= a4:
                    continue
                # --- G_4 ---
                best_d4 = 0
                m4 = None
                if sub3_g4 and 2 * b4 <= t3c - P3_hi - SL and P3_hi + 2 * b4 + SL < PK_LO:
                    best_sc = 0
                    best_c4 = None
                    c2_sc = 0
                    c2_c4 = None
                    for (mask, sIl, sIh, bs_m, mm, m0, m1, m2) in sub3_g4:
                        if sIh + a4 >= L3:
                            continue
                        bs = b4 if b4 < bs_m else bs_m
                        if bs <= a4 + 500:
                            continue
                        s_v = sIl + a4
                        if s_v < lo_sq3 or s_v > hi_sq3:
                            continue
                        ms_ = ((a4 + bs) >> 1) + mm
                        if ms_ < lo_g4 or ms_ > hi_g4:
                            continue
                        vl = (L_LOC + s_v) // 2
                        vc_ = VC - (3 * s_v + 1) // 2
                        if vc_ < vl: vl = vc_
                        vl -= SL
                        gv = (L_LOC + ms_) // 2
                        gc_ = VC - (3 * ms_ + 1) // 2
                        if gc_ < gv: gv = gc_
                        gain = gv - T_g4
                        sc = (bs - a4) * gain
                        if sc > best_sc:
                            c2_sc, c2_c4 = best_sc, best_c4
                            best_sc = sc
                            best_c4 = (mask, sIl, sIh, vl, bs, m0, m1, m2)
                        elif sc > c2_sc:
                            c2_sc = sc
                            c2_c4 = (mask, sIl, sIh, vl, bs, m0, m1, m2)
                    for cand in (best_c4, c2_c4):
                        if cand is None or (cand is c2_c4 and best_d4 > 0 and c2_sc * 10 < best_sc * 7):
                            continue
                        mask, sIl, sIh, vl, bs, m0, m1, m2 = cand
                        phi_base = Phi_f_lo(t3c - P3_tlo, a4, bs)
                        if phi_base <= 0:
                            continue
                        cap8 = 8 * phi_base
                        p4_lb_r = vmax_on(sIl + a4, sIh + bs) + SL - (il + jl + kl)
                        phi_lb4 = Phi_f_lo(p4_lb_r, a4, bs) if 2 * bs <= p4_lb_r else 0
                        if phi_lb4 >= phi_base:
                            continue
                        d0_ab = 2 * a4
                        d1_ab = 2 * bs
                        d0_dd = d0_ab * DH_L
                        b1_only = (sIh + bs <= MU_L)
                        b3_only = (sIl + a4 >= MU_H)
                        sum_hi = 0
                        k4 = 0
                        early4 = False
                        # Visit HIGH corners first so failing slices exceed cap8 early!
                        for c0 in (ih, il):
                            s0 = c0 if m0 else 0
                            for c1 in (jh, jl):
                                s1 = s0 + (c1 if m1 else 0)
                                p01 = c0 + c1
                                for c2 in (kh, kl):
                                    sIw = s1 + (c2 if m2 else 0)
                                    P3w = p01 + c2
                                    if b1_only:
                                        sum_hi += psi_F_hi_b1((L_LOC + sIw) // 2 - SL - P3w, a4, bs, d0_ab, d1_ab, d0_dd)
                                    elif b3_only:
                                        sum_hi += psi_F_hi_b3(VC - (3 * sIw + 1) // 2 - SL - P3w, a4, bs, d0_ab, d1_ab, d0_dd)
                                    else:
                                        sum_hi += psi_F_hi((L_LOC + sIw) // 2 - SL - P3w, VC - (3 * sIw + 1) // 2 - SL - P3w, a4, bs, d0_ab, d1_ab, d0_dd, d1_ab * DH_L)
                                    k4 += 1
                                    if sum_hi + (8 - k4) * phi_lb4 >= cap8:
                                        early4 = True
                                        break
                                if early4:
                                    break
                            if early4:
                                break
                        if early4 or sum_hi >= cap8:
                            continue
                        d4 = phi_base - ((sum_hi + 7) >> 3)
                        if d4 > best_d4:
                            best_d4 = d4
                            vh = v_pt_lo(sIh + bs) - SL
                            vmax_b = vmax_on(sIl + a4, sIh + bs)
                            m4 = (mask, vl if vl <= vh else vh, vmax_b) if bs == b4 else (-1, vmax_b)
                    if best_d4 > 0:
                        g4 += vol3 * best_d4
                        c4 += 1

                if n_sl5 <= 0 or a4 < a4_g5_min:
                    continue
                P4h = P3_hi + b4
                t5_max = (PK_LO - P4h - SL) // 3
                if a4 < t5_max:
                    t5_max = a4
                if t5_max <= t5_min + 500:
                    continue
                sq4 = sq3 if sq3 >= P3_hi + 2 * b4 else P3_hi + 2 * b4
                if sq4 + SL >= PK_LO:
                    continue
                P4l = il + jl + kl + a4
                tl3 = (2 * a4 * b4) // (a4 + b4)
                P4_J = P3_tlo + tl3
                mid3 = (a4 + b4) >> 1
                t4_hi_b = t4_hi_of(m4, t3c)
                if t4_hi_b >= PK_SL:
                    continue
                m4_exact = m4 is not None and m4[0] != -1 and m4[1] >= t3c
                if m4_exact:
                    mask4, v4_min, _ = m4
                    p1_4 = (tl0 >> 1 if mask4 & 1 else tl0) + (tl1 >> 1 if mask4 & 2 else tl1) + (tl2 >> 1 if mask4 & 4 else tl2) + (tl3 >> 1)
                    p3_4 = ((5 * tl0) >> 1 if mask4 & 1 else tl0) + ((5 * tl1) >> 1 if mask4 & 2 else tl1) + ((5 * tl2) >> 1 if mask4 & 4 else tl2) + ((5 * tl3) >> 1)
                    rj_4 = L2 - SL - p1_4
                    r3_4 = VC_SL - p3_4
                    if r3_4 < rj_4:
                        rj_4 = r3_4
                sub4_masks = []
                for (mask, sIl, sIh, mc, mm, m0, m1, m2) in sub3_masks:
                    rh0 = sIh + ((0 if m0 else ih) + (0 if m1 else jh) + (0 if m2 else kh))
                    mc0 = mc if mc >= rh0 + 2 * b4 else rh0 + 2 * b4
                    if mc0 < PK_LO:
                        sub4_masks.append((mask, sIl, sIh, mc0, mm, m0, m1, m2, 0))
                    sIh1 = sIh + b4
                    if sIh1 < L3:
                        mc1 = mc + b4
                        if mc1 < PK_LO:
                            sub4_masks.append((mask | 8, sIl + a4, sIh1, mc1, mm + mid3, m0, m1, m2, 1))
                if not sub4_masks:
                    continue
                vol4 = (vol3 * ((2 * (b4 - a4) * VSC_L) // (a4 + b4))) // VSC_L
                step5 = t5_max - t5_min
                n_sl5_eff = (step5 + dw5_t - 1) // dw5_t
                if n_sl5_eff < 2:
                    n_sl5_eff = 2
                elif n_sl5_eff > n_sl5:
                    n_sl5_eff = n_sl5
                sq4_lim_c = 2 * (VC_SL2 - sq4) - 1
                P4_lim_b3_2 = 2 * (VC_SL2 - P4h) - 1
                P4_lim_b1_2 = L_SL2 - 2 * P4h - 1
                T_sq4 = sq4 + SL2
                lo_sq4 = 2 * T_sq4 + 2 - L_LOC
                hi_sq4 = (2 * (VC - T_sq4 - 1)) // 3
                T_g5 = t4_hi_b + SL
                lo_g5 = 2 * T_g5 + 2 - L_LOC
                hi_g5 = (2 * (VC - T_g5 - 1)) // 3
                sub4_g5 = []
                if P4h + 3 * t5_min + SL < PK_LO:
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4_masks:
                        if sIh + t5_min >= L3:
                            continue
                        bs_m = L3 - sIh - 1
                        v_ = (2 * (VC_SL - mc) - 3 * sIh - 1) // 5
                        if v_ < bs_m: bs_m = v_
                        v_ = (P4_lim_b3_2 - 3 * sIh) // 9
                        if v_ < bs_m: bs_m = v_
                        v_ = (sq4_lim_c - 3 * sIh) // 3
                        if v_ < bs_m: bs_m = v_
                        v_ = (P4_lim_b1_2 + sIl) // 5
                        if v_ < bs_m: bs_m = v_
                        v_ = L_SL_2 + sIl - 2 * mc - 1
                        if v_ < bs_m: bs_m = v_
                        if bs_m <= t5_min + 500:
                            continue
                        bt = t5_max if t5_max < bs_m else bs_m
                        if sIl + bt < lo_sq4 or sIl + t5_min > hi_sq4:
                            continue
                        if bt + mm < lo_g5 or t5_min + mm > hi_g5:
                            continue
                        sub4_g5.append((mask, sIl, sIh, bs_m, mm, m0, m1, m2, m3))
                for s5 in range(n_sl5_eff):
                    a5 = t5_min + step5 * s5 // n_sl5_eff
                    b5 = t5_min + step5 * (s5 + 1) // n_sl5_eff
                    if b5 <= a5:
                        continue
                    best_d5 = 0
                    m5 = None
                    if sub4_g5 and P4h + 3 * a5 + SL < PK_LO:
                        best_sc5 = 0
                        best_c5 = None
                        for (mask, sIl, sIh, bs_m, mm, m0, m1, m2, m3) in sub4_g5:
                            if sIh + a5 >= L3:
                                continue
                            bs = b5 if b5 < bs_m else bs_m
                            if bs <= a5 + 500:
                                continue
                            s_v = sIl + a5
                            if s_v < lo_sq4 or s_v > hi_sq4:
                                continue
                            ms_ = ((a5 + bs) >> 1) + mm
                            if ms_ < lo_g5 or ms_ > hi_g5:
                                continue
                            vl = (L_LOC + s_v) // 2
                            vc_ = VC - (3 * s_v + 1) // 2
                            if vc_ < vl: vl = vc_
                            vl -= SL
                            gv = (L_LOC + ms_) // 2
                            gc_ = VC - (3 * ms_ + 1) // 2
                            if gc_ < gv: gv = gc_
                            gain = gv - T_g5
                            sc = (bs - a5) * gain
                            if sc > best_sc5:
                                best_sc5 = sc
                                best_c5 = (mask, sIl, sIh, vl, bs, m0, m1, m2, m3)
                        if best_c5 is not None:
                            mask, sIl, sIh, vl, bs, m0, m1, m2, m3 = best_c5
                            if t4_hi_b - P4l <= 3 * a5:
                                phi_b_hi = 0
                            elif m4_exact and v4_min - P4h >= 3 * bs:
                                phi_b_hi = Phi_F_hi(rj_4, a5, bs)
                            elif m4_exact:
                                z_mid = (v4_min - P4h) // 3
                                phi_b_hi = (
                                    Phi_F_hi(rj_4, a5, z_mid) + Phi_F_hi(t4_hi_b - P4l, z_mid, bs)
                                    if z_mid > a5
                                    else Phi_F_hi(t4_hi_b - P4l, a5, bs)
                                )
                            elif t4_hi_b - P4h >= 3 * bs:
                                phi_b_hi = Phi_F_hi(t4_hi_b - P4_J, a5, bs)
                            else:
                                z_mid = (t4_hi_b - P4h) // 3
                                phi_b_hi = (
                                    Phi_F_hi(t4_hi_b - P4_J, a5, z_mid) + Phi_F_hi(t4_hi_b - P4l, z_mid, bs)
                                    if z_mid > a5
                                    else Phi_F_hi(t4_hi_b - P4l, a5, bs)
                                )
                            phi_ub5 = Phi_F_hi(vmax_on(sIl + a5, sIh + bs) + SL - P4l, a5, bs)
                            if phi_ub5 <= phi_b_hi or vol4 * (phi_ub5 - phi_b_hi) < min_g5_ub:
                                continue
                            need16 = 16 * phi_b_hi
                            d0_ab = 2 * a5
                            d1_ab = 2 * bs
                            d0_dd = d0_ab * DH_L
                            b1_only = (sIh + bs <= MU_L)
                            b3_only = (sIl + a5 >= MU_H)
                            sum_phi = 0
                            k5 = 0
                            early5 = False
                            # Visit HIGH corners first (smallest psi_f_lo) to trip early5 faster!
                            for c0 in (ih, il):
                                s0 = c0 if m0 else 0
                                for c1 in (jh, jl):
                                    s1 = s0 + (c1 if m1 else 0)
                                    p01 = c0 + c1
                                    for c2 in (kh, kl):
                                        s2 = s1 + (c2 if m2 else 0)
                                        p012 = p01 + c2
                                        for c3 in (b4, a4):
                                            sIw = s2 + (c3 if m3 else 0)
                                            P4w = p012 + c3
                                            if b1_only:
                                                sum_phi += psi_f_lo_b1((L_LOC + sIw) // 2 - SL - P4w, a5, bs, d0_ab, d1_ab, d0_dd)
                                            elif b3_only:
                                                sum_phi += psi_f_lo_b3(VC - (3 * sIw + 1) // 2 - SL - P4w, a5, bs, d0_ab, d1_ab, d0_dd)
                                            else:
                                                sum_phi += psi_f_lo((L_LOC + sIw) // 2 - SL - P4w, VC - (3 * sIw + 1) // 2 - SL - P4w, a5, bs, d0_ab, d1_ab, d0_dd)
                                            k5 += 1
                                            if sum_phi + (16 - k5) * phi_ub5 <= need16:
                                                early5 = True
                                                break
                                        if early5:
                                            break
                                    if early5:
                                        break
                                if early5:
                                    break
                            if not early5:
                                d5 = (sum_phi >> 4) - phi_b_hi
                                if d5 > 0:
                                    best_d5 = d5
                                    vh = v_pt_lo(sIh + bs) - SL
                                    vmax_b = vmax_on(sIl + a5, sIh + bs)
                                    m5 = (mask, vl if vl <= vh else vh, vmax_b, t4_hi_b, bs)
                                    g5 += vol4 * best_d5
                                    c5 += 1

                    if n_sl6 <= 0 or a5 < a5_g6_min:
                        continue
                    if best_d5 > 0:
                        if m5[1] < m5[3]:
                            continue
                        mode6 = 1
                        mask5, t5_req, _, _, bs5 = m5
                        tl4_v = (2 * a5 * bs5) // (a5 + bs5)
                        p1_5 = (tl0 >> 1 if mask5 & 1 else tl0) + (tl1 >> 1 if mask5 & 2 else tl1) + (tl2 >> 1 if mask5 & 4 else tl2) + (tl3 >> 1 if mask5 & 8 else tl3) + (tl4_v >> 1)
                        p3_5 = ((5 * tl0) >> 1 if mask5 & 1 else tl0) + ((5 * tl1) >> 1 if mask5 & 2 else tl1) + ((5 * tl2) >> 1 if mask5 & 4 else tl2) + ((5 * tl3) >> 1 if mask5 & 8 else tl3) + ((5 * tl4_v) >> 1)
                        rj5 = L2 - SL - p1_5
                        r3_5 = VC_SL - p3_5
                        if r3_5 < rj5:
                            rj5 = r3_5
                    elif m4 is None and t3c > P4h + 3 * b5 + SL:
                        mode6 = 3
                        bs5 = b5
                        t5_req = t3c
                        rj5 = t3c - (P4_J + (2 * a5 * b5) // (a5 + b5))
                    elif m4_exact and v4_min > P4h + 3 * b5 + SL:
                        mode6 = 2
                        bs5 = b5
                        t5_req = v4_min
                        rj5 = rj_4 - (2 * a5 * b5) // (a5 + b5)
                    else:
                        continue

                    gate_eff = g6_gate if mode6 == 3 else (g6_gate * 4 // 3)
                    if t5_req >= PK_SL or PK_SL - t5_req <= gate_eff:
                        continue
                    P5h = P4h + bs5
                    t6_max = (t5_req - P5h - SL) // 2
                    if a5 < t6_max:
                        t6_max = a5
                    if t6_max <= t6_min + 2000:
                        continue
                    sq5 = sq4 if sq4 >= P4h + 2 * bs5 else P4h + 2 * bs5
                    if sq5 + SL >= PK_LO or P5h + 2 * t6_min + SL >= PK_LO:
                        continue
                    sq5_lim_c = 2 * (VC_SL2 - sq5) - 1
                    P5_lim_b3_2 = 2 * (VC_SL2 - P5h) - 1
                    P5_lim_b1_2 = L_SL2 - 2 * P5h - 1
                    T_sq5 = sq5 + SL2
                    lo_sq5 = 2 * T_sq5 + 2 - L_LOC
                    hi_sq5 = (2 * (VC - T_sq5 - 1)) // 3
                    T_g6 = t5_req + SL + gate_eff
                    lo_g6 = 2 * T_g6 + 2 - L_LOC
                    hi_g6 = (2 * (VC - T_g6 - 1)) // 3
                    mid4 = (a5 + bs5) >> 1
                    rem_h4 = ih + jh + kh + b4
                    t6_lim_min = t6_min + 500
                    sub5_g6 = []
                    for (mask, sIl, sIh, mc, mm, m0, m1, m2, m3) in sub4_masks:
                        rh0 = rem_h4 - ((ih if m0 else 0) + (jh if m1 else 0) + (kh if m2 else 0) + (b4 if m3 else 0)) + sIh
                        mc0 = mc if mc >= rh0 + 2 * bs5 else rh0 + 2 * bs5
                        if mc0 < PK_LO and sIh + t6_min < L3:
                            bs_m = L3 - sIh - 1
                            v_ = (2 * (VC_SL - mc0) - 3 * sIh - 1) // 5
                            if v_ < bs_m: bs_m = v_
                            v_ = (P5_lim_b3_2 - 3 * sIh) // 7
                            if v_ < bs_m: bs_m = v_
                            v_ = (sq5_lim_c - 3 * sIh) // 3
                            if v_ < bs_m: bs_m = v_
                            v_ = (P5_lim_b1_2 + sIl) // 3
                            if v_ < bs_m: bs_m = v_
                            v_ = L_SL_2 + sIl - 2 * mc0 - 1
                            if v_ < bs_m: bs_m = v_
                            if bs_m > t6_lim_min:
                                bt = t6_max if t6_max < bs_m else bs_m
                                if sIl + bt >= lo_sq5 and sIl + t6_min <= hi_sq5 and bt + mm >= lo_g6 and t6_min + mm <= hi_g6:
                                    sub5_g6.append((sIl, sIh, bs_m, mm, m0, m1, m2, m3, 0))
                        sIh1 = sIh + bs5
                        if sIh1 + t6_min < L3:
                            mc1 = mc + bs5
                            if mc1 < PK_LO:
                                sIl1 = sIl + a5
                                mm1 = mm + mid4
                                bs_m = L3 - sIh1 - 1
                                v_ = (2 * (VC_SL - mc1) - 3 * sIh1 - 1) // 5
                                if v_ < bs_m: bs_m = v_
                                v_ = (P5_lim_b3_2 - 3 * sIh1) // 7
                                if v_ < bs_m: bs_m = v_
                                v_ = (sq5_lim_c - 3 * sIh1) // 3
                                if v_ < bs_m: bs_m = v_
                                v_ = (P5_lim_b1_2 + sIl1) // 3
                                if v_ < bs_m: bs_m = v_
                                v_ = L_SL_2 + sIl1 - 2 * mc1 - 1
                                if v_ < bs_m: bs_m = v_
                                if bs_m > t6_lim_min:
                                    bt = t6_max if t6_max < bs_m else bs_m
                                    if sIl1 + bt >= lo_sq5 and sIl1 + t6_min <= hi_sq5 and bt + mm1 >= lo_g6 and t6_min + mm1 <= hi_g6:
                                        sub5_g6.append((sIl1, sIh1, bs_m, mm1, m0, m1, m2, m3, 1))
                    if not sub5_g6:
                        continue
                    vol5 = (vol4 * ((2 * (bs5 - a5) * VSC_L) // (a5 + bs5))) // VSC_L
                    step6 = t6_max - t6_min
                    if mode6 == 3:
                        n6_cap = n_sl6
                        dw6_eff = dw6_t
                    else:
                        n6_cap = min(3, n_sl6) if (i <= 172 and n_sl6 >= 3) else min(2, n_sl6)
                        dw6_eff = dw6_t * 5 // 4
                    n_sl6_eff = (step6 + dw6_eff - 1) // dw6_eff
                    if n_sl6_eff < 1:
                        n_sl6_eff = 1
                    elif n_sl6_eff > n6_cap:
                        n_sl6_eff = n6_cap
                    for s6 in range(n_sl6_eff):
                        a6 = t6_min + step6 * s6 // n_sl6_eff
                        b6 = t6_min + step6 * (s6 + 1) // n_sl6_eff
                        if b6 <= a6 + 500 or P5h + 2 * a6 + SL >= PK_LO:
                            continue
                        b6_cap = (t5_req - P5h - SL) // 2
                        if b6 < b6_cap:
                            b6_cap = b6
                        if b6_cap <= a6 + 500:
                            continue
                        best_sc6 = 0
                        best_c6 = None
                        for (sIl, sIh, bs_m, mm, m0, m1, m2, m3, m4b) in sub5_g6:
                            if sIh + a6 >= L3:
                                continue
                            bs = b6_cap if b6_cap < bs_m else bs_m
                            if bs <= a6 + 500:
                                continue
                            s_v = sIl + a6
                            if s_v < lo_sq5 or s_v > hi_sq5:
                                continue
                            ms_ = ((a6 + bs) >> 1) + mm
                            if ms_ < lo_g6 or ms_ > hi_g6:
                                continue
                            gv = (L_LOC + ms_) // 2
                            gc_ = VC - (3 * ms_ + 1) // 2
                            if gc_ < gv: gv = gc_
                            gain = gv - (t5_req + SL)
                            sc = (bs - a6) * gain
                            if sc > best_sc6:
                                best_sc6 = sc
                                best_c6 = (sIl, sIh, bs, m0, m1, m2, m3, m4b)
                        if best_c6 is None:
                            continue
                        sIl, sIh, bs, m0, m1, m2, m3, m4b = best_c6
                        phi_base = Phi_f_lo(rj5, a6, bs)
                        if phi_base <= 0:
                            continue
                        cap32 = 32 * phi_base
                        p5_lb_r = vmax_on(sIl + a6, sIh + bs) + SL - (P4l + a5)
                        phi_lb6 = Phi_f_lo(p5_lb_r, a6, bs) if 2 * bs <= p5_lb_r else 0
                        if phi_lb6 >= phi_base or vol5 * (phi_base - phi_lb6) < min_g6_ub:
                            continue
                        d0_ab = 2 * a6
                        d1_ab = 2 * bs
                        d0_dd = d0_ab * DH_L
                        b1_only = (sIh + bs <= MU_L)
                        b3_only = (sIl + a6 >= MU_H)
                        sum_hi = 0
                        k6 = 0
                        early6 = False
                        # Visit HIGH corners first so failing slices exceed cap32 early!
                        for c0 in (ih, il):
                            s0 = c0 if m0 else 0
                            for c1 in (jh, jl):
                                s1 = s0 + (c1 if m1 else 0)
                                p1_ = c0 + c1
                                for c2 in (kh, kl):
                                    s2 = s1 + (c2 if m2 else 0)
                                    p2_ = p1_ + c2
                                    for c3 in (b4, a4):
                                        s3 = s2 + (c3 if m3 else 0)
                                        p3_ = p2_ + c3
                                        for c4_ in (bs5, a5):
                                            sIw = s3 + (c4_ if m4b else 0)
                                            P5w = p3_ + c4_
                                            if b1_only:
                                                sum_hi += psi_F_hi_b1((L_LOC + sIw) // 2 - SL - P5w, a6, bs, d0_ab, d1_ab, d0_dd)
                                            elif b3_only:
                                                sum_hi += psi_F_hi_b3(VC - (3 * sIw + 1) // 2 - SL - P5w, a6, bs, d0_ab, d1_ab, d0_dd)
                                            else:
                                                sum_hi += psi_F_hi((L_LOC + sIw) // 2 - SL - P5w, VC - (3 * sIw + 1) // 2 - SL - P5w, a6, bs, d0_ab, d1_ab, d0_dd, d1_ab * DH_L)
                                            k6 += 1
                                            if sum_hi + (32 - k6) * phi_lb6 >= cap32:
                                                early6 = True
                                                break
                                        if early6:
                                            break
                                    if early6:
                                        break
                                if early6:
                                    break
                            if early6:
                                break
                        if early6 or sum_hi >= cap32:
                            continue
                        d6 = phi_base - ((sum_hi + 31) >> 5)
                        if d6 > 0:
                            if mode6 == 1:
                                g6_up += vol5 * d6
                                c6_u += 1
                            elif mode6 == 2:
                                g6_mid += vol5 * d6
                                c6_m += 1
                            else:
                                g6_same += vol5 * d6
                                c6_s += 1
    return u_tot, g4, g5, g6_up, g6_mid, g6_same, c4, c5, c6_u, c6_m, c6_s


# ---------------------------------------------------------------------------
# Part B1: WZS Lemma 5.1 exhaustive audit
# ---------------------------------------------------------------------------
def part_b1_lemma_5_1():
    print("\n=== PART B1: WZS Lemma 5.1 & Expansion Identity (5.4) Exhaustive Audit ===")
    max_w_le2 = -10**9
    max_we_ge3 = -10**9
    max_w_ge3 = -10**9
    max_v = None
    n_tuples = 0
    n_pos_ge3 = 0
    for om in range(1, 12):
        for v1 in range(om + 1):
            for v2 in range(om - v1 + 1):
                for v3 in range(om - v1 - v2 + 1):
                    for v4 in range(om - v1 - v2 - v3 + 1):
                        v5 = om - v1 - v2 - v3 - v4
                        v = (v1, v2, v3, v4, v5)
                        W, E, _ = W_of_vec(v)
                        n_tuples += 1
                        r, d, s, t = v1, v1 + v2, v1 + v2 + v3, v1 + v2 + v3 + v4
                        rhs = (
                            6 + (1 if r == 0 else 0) - 4 * d - 2 * (t - d) - (s - d)
                            + 2 * (r * (r - 1) // 2) + 2 * (v2 * r) + (v3 * r)
                            + (v2 * (v2 - 1) // 2)
                        )
                        assert W == rhs, f"Identity (5.4) failed at {v}"
                        if om <= 2:
                            assert W - E <= 7, f"Lemma 5.1 failed at {v}"
                            if W - E > max_w_le2:
                                max_w_le2 = W - E
                        else:
                            assert W - E <= 0, f"Lemma 5.1 failed at {v}"
                            if W - E > max_we_ge3:
                                max_we_ge3 = W - E
                            min_exp = sum(v[c] * WZS_BOUNDS[c][0] for c in range(5))
                            if min_exp < 1 and W > 0:
                                n_pos_ge3 += 1
                                if W > max_w_ge3:
                                    max_w_ge3 = W
                                    max_v = v
    assert 11 * ALPHA < 1 < 12 * ALPHA
    assert ALPHA < BETA < D0 < Q(1, 4) < Q(57, 224) < TAU < 1
    assert D0 < SIGMA < TAU
    assert min(Q(1, 2) + Q(1, 8), Q(57, 64) - Q(3, 8)) == Q(33, 64) > Q(1, 2)
    assert Q(57, 64) - Q(3, 2) * Q(57, 224) == 2 * Q(57, 224)

    # Check ALL squarefree N^alpha-rough integers m <= 50000 (with N = 50000)
    N = 50000
    spf = array("I", range(N + 1))
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    cuts = [N ** float(x) for x in (ALPHA, BETA, D0, SIGMA, TAU)]
    checked = 0
    for m in range(2, N + 1):
        x = m
        ps = []
        ok = True
        while x > 1:
            p = spf[x]
            if p < cuts[0]:
                ok = False
                break
            x //= p
            if x % p == 0:
                ok = False
                break
            ps.append(p)
        if not ok:
            continue
        v = [0, 0, 0, 0, 0]
        for p in ps:
            if p < cuts[1]: v[0] += 1
            elif p < cuts[2]: v[1] += 1
            elif p < cuts[3]: v[2] += 1
            elif p < cuts[4]: v[3] += 1
            else: v[4] += 1
        W, E, om = W_of_vec(v)
        assert W - E <= (7 if om <= 2 else 0)
        checked += 1
    print(f"  All {n_tuples} tuples (1 <= Omega <= 11): Lemma 5.1 & identity (5.4) EXACT")
    print(f"  max(W-E | Omega<=2)={max_w_le2}, max(W-E | Omega>=3)={max_we_ge3}, feasible Omega>=3 W>0: {n_pos_ge3} (max W={max_w_ge3} at {max_v})")
    print(f"  All {checked} squarefree N^alpha-rough integers m <= {N}: 0 violations")


# ---------------------------------------------------------------------------
# Part B2: Kronecker-packed O(1/M^2) Eulerian simplex enclosure for WZS J
# ---------------------------------------------------------------------------
def _eulerian(n, k):
    if n == 0:
        return 1 if k == 0 else 0
    if k < 0 or k >= n:
        return 0
    row = [1]
    for m in range(2, n + 1):
        new = [0] * m
        for j in range(m):
            new[j] = ((m - j) * row[j - 1] if j > 0 else 0) + ((j + 1) * row[j] if j < m - 1 else 0)
        row = new
    return row[k]


def _kron_pack(arr, nbytes):
    buf = bytearray(len(arr) * nbytes)
    for i, v in enumerate(arr):
        buf[i * nbytes:(i + 1) * nbytes] = v.to_bytes(nbytes, "little")
    return int.from_bytes(buf, "little")


def _kron_mul(p1, o1, p2, o2, M, S, is_hi, nbytes=16):
    off = o1 + o2
    if off >= M:
        return [], off
    ln = min(len(p1) + len(p2) - 1, M - off)
    m1 = max(p1) if p1 else 0
    m2 = max(p2) if p2 else 0
    assert m1 * m2 * min(len(p1), len(p2)) < (1 << (8 * nbytes)), "Kronecker overflow!"
    C = _kron_pack(p1, nbytes) * _kron_pack(p2, nbytes)
    raw = C.to_bytes((len(p1) + len(p2)) * nbytes, "little")
    out = [0] * ln
    if is_hi:
        sm1 = S - 1
        for i in range(ln):
            out[i] = (int.from_bytes(raw[i * nbytes:(i + 1) * nbytes], "little") + sm1) // S
    else:
        for i in range(ln):
            out[i] = int.from_bytes(raw[i * nbytes:(i + 1) * nbytes], "little") // S
    return out, off


def _work_J_k(args):
    k, M, S, nbytes, tuples_w, pows_ph, pows_pl, pows_rl, qp_lo, sr_lo, a_min_cls, eul_row = args

    def dot_w(p1, o1, p2, o2, is_hi):
        out = [0] * (k - 1)
        if not p1 or not p2:
            return out
        base = o1 + o2
        l1, l2 = len(p1), len(p2)
        for j in range(1, k):
            diff = (M - j) - base
            i0 = max(0, diff - l2 + 1)
            i1 = min(l1, diff + 1)
            s = 0
            for i in range(i0, i1):
                s += p1[i] * p2[diff - i]
            out[j - 1] = ceil_div(s, S) if is_hi else (s // S)
        return out

    fk = math.factorial(k - 1)
    sk = Q(M, fk * S)
    klo = khi = Q(0)
    for v, w in tuples_w:
        cur, co = [S], 0
        for c in range(4):
            if v[c]:
                cur, co = _kron_mul(cur, co, pows_ph[c][v[c]][0], pows_ph[c][v[c]][1], M, S, True, nbytes)
        d_ph = dot_w(cur, co, pows_ph[4][v[4]][0], pows_ph[4][v[4]][1], True)

        d_ql = [0] * (k - 1)
        for c in range(5):
            if not v[c]:
                continue
            cur2, co2 = qp_lo[c][v[c]]
            rem = [m for m in range(5) if m != c and v[m]]
            if not rem:
                for j in range(1, k):
                    idx = (M - j) - co2
                    if 0 <= idx < len(cur2):
                        d_ql[j - 1] += v[c] * cur2[idx]
            else:
                for m in rem[:-1]:
                    cur2, co2 = _kron_mul(cur2, co2, pows_pl[m][v[m]][0], pows_pl[m][v[m]][1], M, S, False, nbytes)
                dw = dot_w(cur2, co2, pows_pl[rem[-1]][v[rem[-1]]][0], pows_pl[rem[-1]][v[rem[-1]]][1], False)
                for j in range(k - 1):
                    d_ql[j] += v[c] * dw[j]

        cur_r, co_r = [S], 0
        for c in range(4):
            if v[c]:
                cur_r, co_r = _kron_mul(cur_r, co_r, pows_rl[c][v[c]][0], pows_rl[c][v[c]][1], M, S, False, nbytes)
        d_rl = dot_w(cur_r, co_r, pows_rl[4][v[4]][0], pows_rl[4][v[4]][1], False)

        d_sl = [0] * (k - 1)
        for c in range(5):
            if not v[c]:
                continue
            cur2, co2 = sr_lo[c][v[c]]
            rem = [m for m in range(5) if m != c and v[m]]
            if not rem:
                for j in range(1, k):
                    idx = (M - j) - co2
                    if 0 <= idx < len(cur2):
                        d_sl[j - 1] += v[c] * cur2[idx]
            else:
                for m in rem[:-1]:
                    cur2, co2 = _kron_mul(cur2, co2, pows_rl[m][v[m]][0], pows_rl[m][v[m]][1], M, S, False, nbytes)
                dw = dot_w(cur2, co2, pows_rl[rem[-1]][v[rem[-1]]][0], pows_rl[rem[-1]][v[rem[-1]]][1], False)
                for j in range(k - 1):
                    d_sl[j] += v[c] * dw[j]

        S_v = sum(Q(v[c], a_min_cls[c] + 1) for c in range(5))
        df = 7
        for vc in v:
            df *= math.factorial(vc)
        wt = Q(w, df) * sk
        s_hi_q = s_lo_q = Q(0)
        for j in range(1, k):
            eu = eul_row[j - 1]
            bonf = Q(j * j, 2 * k * k) * S_v * S_v
            s_hi_q += eu * ((1 + bonf) * d_ph[j - 1] - Q(j, k * M) * d_ql[j - 1])
            s_lo_q += eu * (d_rl[j - 1] + Q(k - j, k * M) * d_sl[j - 1])
        khi += wt * s_hi_q
        klo += wt * s_lo_q
    return k, klo, khi


def _work_build_p(args):
    seq, off, max_e, M, S, is_hi, nbytes = args
    arr = [([S], 0)]
    cur, co = [S], 0
    for _ in range(1, max_e + 1):
        cur, co = _kron_mul(cur, co, seq, off, M, S, is_hi, nbytes)
        arr.append((cur, co))
    return arr


def _work_build_qs(args):
    qseq, p_arr, off, max_e, M, S, nbytes = args
    out = [None]
    for e in range(1, max_e + 1):
        out.append(_kron_mul(qseq, off, p_arr[e - 1][0], p_arr[e - 1][1], M, S, False, nbytes))
    return out


def part_b2_cert_J(ex, M=16000):
    print(f"\n=== PART B2: Exact Kronecker O(1/M^2) Directed Certification of WZS J (M={M}) ===")
    t0 = time.time()
    for lo, hi in WZS_BOUNDS:
        assert (lo.numerator * M) % lo.denominator == 0
        assert (hi.numerator * M) % hi.denominator == 0
    S = 10**13
    nbytes = 16  # 128-bit lane; max L1^2 product < (11*10^13)^2 < 2^94 << 2^128
    by_k = {}
    for k in range(3, 12):
        lst = []
        for v1 in range(k + 1):
            for v2 in range(k - v1 + 1):
                for v3 in range(k - v1 - v2 + 1):
                    for v4 in range(k - v1 - v2 - v3 + 1):
                        v5 = k - v1 - v2 - v3 - v4
                        v = (v1, v2, v3, v4, v5)
                        w, _, _ = W_of_vec(v)
                        if w > 0 and sum(v[c] * WZS_BOUNDS[c][0] for c in range(5)) < 1:
                            lst.append((v, w))
        by_k[k] = lst
    max_c = [max(v[c] for k in range(3, 12) for v, _ in by_k[k]) for c in range(5)]
    p_hi, p_lo, q_lo, r_lo, s_lo, offs, a_min_cls = [], [], [], [], [], [], []
    for lo, hi in WZS_BOUNDS:
        a0 = (lo.numerator * M) // lo.denominator
        a1 = (hi.numerator * M) // hi.denominator - 1
        offs.append(a0)
        a_min_cls.append(a0)
        p_hi.append([ceil_div(S, a) for a in range(a0, a1 + 1)])
        p_lo.append([S // a for a in range(a0, a1 + 1)])
        q_lo.append([(S * M) // (a * (a + 1)) for a in range(a0, a1 + 1)])
        r_lo.append([S // (a + 1) for a in range(a0, a1 + 1)])
        s_lo.append([(S * M) // ((a + 1) * (a + 1)) for a in range(a0, a1 + 1)])

    p_futs_ph = [ex.submit(_work_build_p, (p_hi[c], offs[c], max_c[c], M, S, True, nbytes)) for c in range(5)]
    p_futs_pl = [ex.submit(_work_build_p, (p_lo[c], offs[c], max_c[c], M, S, False, nbytes)) for c in range(5)]
    p_futs_rl = [ex.submit(_work_build_p, (r_lo[c], offs[c], max_c[c], M, S, False, nbytes)) for c in range(5)]
    pows_ph = [f.result() for f in p_futs_ph]
    pows_pl = [f.result() for f in p_futs_pl]
    pows_rl = [f.result() for f in p_futs_rl]
    q_futs = [ex.submit(_work_build_qs, (q_lo[c], pows_pl[c], offs[c], max_c[c], M, S, nbytes)) for c in range(5)]
    s_futs = [ex.submit(_work_build_qs, (s_lo[c], pows_rl[c], offs[c], max_c[c], M, S, nbytes)) for c in range(5)]
    qp_lo = [f.result() for f in q_futs]
    sr_lo = [f.result() for f in s_futs]

    eul = [[_eulerian(n, j) for j in range(n)] for n in range(12)]
    futs = [
        ex.submit(_work_J_k, (k, M, S, nbytes, by_k[k], pows_ph, pows_pl, pows_rl, qp_lo, sr_lo, a_min_cls, eul[k - 1]))
        for k in (6, 7, 5, 8, 4, 3, 9, 10, 11)
    ]
    res_k = {}
    for fut in as_completed(futs):
        k, klo, khi = fut.result()
        res_k[k] = (klo, khi)
    j_lo = sum((res_k[k][0] for k in range(3, 12)), Q(0))
    j_hi = sum((res_k[k][1] for k in range(3, 12)), Q(0))
    assert j_lo <= j_hi <= WZS_J_EXACT
    assert j_hi < Q(473563690, 10**9)
    print(f"  Completed [{time.time() - t0:.2f}s] (all 5 bin endpoints exact at M={M}):")
    for k in range(3, 12):
        a, b = res_k[k]
        print(f"    k={k:2d}: [{directed(a, 16)}, {directed(b, 16, upper=True)}] "
              f"(unrounded width ≈ {float(b - a):.2e})")
    assert j_hi <= Q("0.473468914618")
    print(f"  J_cert in [{directed(j_lo, 14)}, {directed(j_hi, 14, upper=True)}] (width {float(j_hi - j_lo):.2e})")
    print(f"  WZS J  <= {directed(WZS_J_EXACT, 14, upper=True)} -> SOUND (conservative by {float(WZS_J_EXACT - j_hi):+.12f})")
    return j_lo, j_hi


# ---------------------------------------------------------------------------
# Part B3: Independent exact directed-integer certification of WZS Table 1 & L
# ---------------------------------------------------------------------------
def _work_s2_g3(args):
    i, elo3, ehi3 = args
    ops = make_sieve_ops(_G)
    Phi_f_lo, Phi_f_hi = ops[10], ops[11]
    def log_lo_V(a, b): return (2 * (b - a) * VSC) // (a + b)
    def v_lo(tl, th):
        a = (L + tl) // 2; c = V_CONST_L - (3 * th + 1) // 2
        return a if a <= c else c
    def v_hi(tl, th):
        if tl <= MU_HI and MU_LO <= th: return PEAK_HI
        a1 = (L + tl + 1) // 2; c1 = V_CONST_L - (3 * tl) // 2
        v1 = a1 if a1 <= c1 else c1
        a2 = (L + th + 1) // 2; c2 = V_CONST_L - (3 * th) // 2
        v2 = a2 if a2 <= c2 else c2
        return v1 if v1 >= v2 else v2
    def w_lo(xl, xh, yl, yh, zl, zh):
        a = (66 * L - 34 * zh) // 107; b = 597656250 - (3 * zh + 7) // 8; c = L - 2 * yh
        val = a if (a <= b and a <= c) else (b if b <= c else c)
        return val if val >= (L + xh + 1) // 2 else 0
    def w_hi(xl, xh, yl, yh, zl, zh):
        a = (66 * L - 34 * zl + 106) // 107; b = 597656250 - (3 * zl) // 8; c = L - 2 * yl
        val = a if (a <= b and a <= c) else (b if b <= c else c)
        return val if val >= (L + xl) // 2 else 0
    def T1_lo(xl, xh): return max(v_lo(xl, xh), w_lo(xl, xh, xl, xh, xl, xh))
    def T1_hi(xl, xh): return max(v_hi(xl, xh), w_hi(xl, xh, xl, xh, xl, xh))
    def T2_lo(xl, xh, yl, yh): return max(T1_lo(xl, xh), v_lo(yl, yh), v_lo(xl + yl, xh + yh), w_lo(xl, xh, yl, yh, yl, yh))
    def T2_hi(xl, xh, yl, yh): return max(T1_hi(xl, xh), v_hi(yl, yh), v_hi(xl + yl, xh + yh), w_hi(xl, xh, yl, yh, yl, yh))
    def T3_lo(xl, xh, yl, yh, zl, zh):
        best = v_lo(xl, xh)
        if xh <= MU_LO:
            best = max(best, v_lo(yl, yh), v_lo(xl + yl, xh + yh), v_lo(xl + yl + zl, xh + yh + zh),
                       w_lo(xl, xh, yl, yh, zl, zh), w_lo(xl, xh, zl, zh, yl, yh))
            vxz = v_lo(xl + zl, xh + zh)
            if vxz >= xh + 2 * yh + zh and vxz > best: best = vxz
            vyz = v_lo(yl + zl, yh + zh)
            if vyz >= 2 * xh + yh + zh and vyz > best: best = vyz
        return best

    x0, x1 = elo3[i], ehi3[i + 1]; ia, ib = ehi3[i], elo3[i + 1]
    if ib <= ia:
        return 0
    lx = log_lo_V(ia, ib)
    g3_int = 0
    for j in range(i):
        y0, y1 = elo3[j], ehi3[j + 1]; ja, jb = ehi3[j], elo3[j + 1]
        if jb <= ja: continue
        t2l = T2_lo(x0, x1, y0, y1)
        if t2l <= x1 + 3 * y1: continue
        t2h = T2_hi(x0, x1, y0, y1); P2l = x0 + y0
        ar = (lx * log_lo_V(ja, jb)) // VSC
        for k in range(j):
            z0, z1 = elo3[k], ehi3[k + 1]; ka, kb = ehi3[k], elo3[k + 1]
            if kb <= ka: continue
            t3l = T3_lo(x0, x1, y0, y1, z0, z1)
            if t3l <= t2h: continue
            d = Phi_f_lo(t2h - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
            if d > 0:
                g3_int += ar * d
    return g3_int


def part_b3_cert_L(ex, grids):
    print("\n=== PART B3: Independent Exact Certification of WZS Table 1 & L ===")
    t0 = time.time()
    ops = make_sieve_ops(grids)
    _, _, f_lo_r, _ = ops[:4]
    F_hi_r = ops[1]
    Phi_F_hi, Phi_F_lo, Phi_f_lo, Phi_f_hi = ops[8:12]
    fl, cl = floor_L, ceil_L

    def log_lo_V(a, b): return (2 * (b - a) * VSC) // (a + b)
    def log_hi_V(a, b): return ((b - a) * (a + b) * VSC + 2 * a * b - 1) // (2 * a * b)
    def v_lo(tl, th):
        a = (L + tl) // 2; c = V_CONST_L - (3 * th + 1) // 2
        return a if a <= c else c
    def v_pt_lo(t):
        a = (L + t) // 2; c = V_CONST_L - (3 * t + 1) // 2
        return a if a <= c else c
    def v_hi(tl, th):
        if tl <= MU_HI and MU_LO <= th:
            return PEAK_HI
        a1 = (L + tl + 1) // 2; c1 = V_CONST_L - (3 * tl) // 2
        v1 = a1 if a1 <= c1 else c1
        a2 = (L + th + 1) // 2; c2 = V_CONST_L - (3 * th) // 2
        v2 = a2 if a2 <= c2 else c2
        return v1 if v1 >= v2 else v2
    def w_lo(xl, xh, yl, yh, zl, zh):
        a = (66 * L - 34 * zh) // 107; b = 597656250 - (3 * zh + 7) // 8; c = L - 2 * yh
        val = a if (a <= b and a <= c) else (b if b <= c else c)
        return val if val >= (L + xh + 1) // 2 else 0
    def w_hi(xl, xh, yl, yh, zl, zh):
        a = (66 * L - 34 * zl + 106) // 107; b = 597656250 - (3 * zl) // 8; c = L - 2 * yl
        val = a if (a <= b and a <= c) else (b if b <= c else c)
        return val if val >= (L + xl) // 2 else 0
    def T1_lo(xl, xh): return max(v_lo(xl, xh), w_lo(xl, xh, xl, xh, xl, xh))
    def T1_hi(xl, xh): return max(v_hi(xl, xh), w_hi(xl, xh, xl, xh, xl, xh))
    def T2_lo(xl, xh, yl, yh): return max(T1_lo(xl, xh), v_lo(yl, yh), v_lo(xl + yl, xh + yh), w_lo(xl, xh, yl, yh, yl, yh))
    def T2_hi(xl, xh, yl, yh): return max(T1_hi(xl, xh), v_hi(yl, yh), v_hi(xl + yl, xh + yh), w_hi(xl, xh, yl, yh, yl, yh))
    def T3_lo(xl, xh, yl, yh, zl, zh):
        best = v_lo(xl, xh)
        if xh <= MU_LO:
            best = max(best, v_lo(yl, yh), v_lo(xl + yl, xh + yh), v_lo(xl + yl + zl, xh + yh + zh),
                       w_lo(xl, xh, yl, yh, zl, zh), w_lo(xl, xh, zl, zh, yl, yh))
            vxz = v_lo(xl + zl, xh + zh)
            if vxz >= xh + 2 * yh + zh and vxz > best: best = vxz
            vyz = v_lo(yl + zl, yh + zh)
            if vyz >= 2 * xh + yh + zh and vyz > best: best = vyz
        return best
    def make_grid(qa, qb, n):
        step = (qb - qa) / n
        return [fl(qa + i * step) for i in range(n + 1)], [cl(qa + i * step) for i in range(n + 1)]
    def grid_on_exp(qa, qb, n):
        pts = [qa]
        r = (float(qb) / float(qa)) ** (1.0 / n)
        for i in range(1, n):
            p = Q(int(round(float(qa) * (r ** i) * 10**9)), 10**9)
            if pts[-1] < p < qb:
                pts.append(p)
        pts.append(qb)
        return [fl(p) for p in pts], [cl(p) for p in pts]

    res = {}
    aL, aH = fl(ALPHA), cl(ALPHA)
    T0_lo = fl(T0_WZS)

    # Unmarked S1, S2 (note g1 uses T1_lo since F is decreasing!)
    for name, zq, zh in (("S1", ALPHA, aH), ("S2", BETA, cl(BETA))):
        base = Q(4, 1) / zq * Q(f_lo_r(T0_lo, zh), SCALE)
        elo, ehi = grid_on_exp(H_WZS, zq, 400)
        g1_int = 0
        for i in range(len(elo) - 1):
            x0, x1 = elo[i], ehi[i + 1]; ia, ib = ehi[i], elo[i + 1]
            if ib <= ia: continue
            d = Phi_f_lo(T0_lo, ia, ib) - Phi_f_hi(T1_lo(x0, x1), ia, ib)
            if d > 0: g1_int += d
        g1 = Q(4 * g1_int, SCALE)

        elo2, ehi2 = grid_on_exp(H_WZS, zq, 200)
        g2_int = 0
        for i in range(len(elo2) - 1):
            x0, x1 = elo2[i], ehi2[i + 1]; ia, ib = ehi2[i], elo2[i + 1]
            if ib <= ia: continue
            lx = log_lo_V(ia, ib); t1h = T1_hi(x0, x1)
            for j in range(i):
                y0, y1 = elo2[j], ehi2[j + 1]; ja, jb = ehi2[j], elo2[j + 1]
                if jb <= ja: continue
                t2l = T2_lo(x0, x1, y0, y1)
                if t2l <= x1 + 3 * y1: continue
                d = Phi_F_lo(t2l - x1, ja, jb) - Phi_F_hi(t1h - x0, ja, jb)
                if d > 0: g2_int += lx * d
        g2 = Q(4 * g2_int, SCALE * VSC)

        if name == "S2":
            elo3, ehi3 = grid_on_exp(Q(1, 25), zq, 360)
            g3_int = sum(ex.map(_work_s2_g3, [(ii, elo3, ehi3) for ii in range(len(elo3) - 1)], chunksize=10))
        else:
            elo3, ehi3 = grid_on_exp(H_WZS, zq, 24)
            g3_int = 0
            for i in range(len(elo3) - 1):
                x0, x1 = elo3[i], ehi3[i + 1]; ia, ib = ehi3[i], elo3[i + 1]
                if ib <= ia: continue
                lx = log_lo_V(ia, ib)
                for j in range(i):
                    y0, y1 = elo3[j], ehi3[j + 1]; ja, jb = ehi3[j], elo3[j + 1]
                    if jb <= ja: continue
                    t2l = T2_lo(x0, x1, y0, y1)
                    if t2l <= x1 + 3 * y1: continue
                    t2h = T2_hi(x0, x1, y0, y1); P2l = x0 + y0
                    ar = (lx * log_lo_V(ja, jb)) // VSC
                    for k in range(j):
                        z0, z1 = elo3[k], ehi3[k + 1]; ka, kb = ehi3[k], elo3[k + 1]
                        if kb <= ka: continue
                        t3l = T3_lo(x0, x1, y0, y1, z0, z1)
                        if t3l <= t2h: continue
                        d = Phi_f_lo(t2h - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
                        if d > 0: g3_int += ar * d
        g3 = Q(4 * g3_int, SCALE * VSC)
        res[name] = base + g1 + g2 + g3
        print(f"  {name}: base>={directed(base, 8)}, g1>={directed(g1, 8)}, "
              f"g2>={directed(g2, 8)}, g3>={directed(g3, 8)}, "
              f"full-precision sum>={directed(res[name], 8)}", flush=True)

    # Single marks S3..S7 (upper)
    def sing_hi(qa, qb, n=2000):
        elo, ehi = make_grid(qa, qb, n); acc = 0
        for i in range(n):
            u0, u1 = elo[i], ehi[i + 1]
            vl = v_lo(u0, u1); cm = vl if vl >= L // 2 else L // 2
            Tu = cm if cm > 2 * u1 else L // 2
            acc += log_hi_V(u0, u1) * F_hi_r(Tu - u1, aH)
        return Q(4, 1) / ALPHA * Q(acc, SCALE * VSC)

    res["S3"] = sing_hi(ALPHA, D0, 2000)
    res["S4"] = sing_hi(D0, Q(1, 4), 2000)
    res["S5"] = sing_hi(Q(1, 4), Q(57, 224), 500)
    res["S6"] = sing_hi(Q(57, 224), TAU, 2000)
    res["S7"] = sing_hi(D0, SIGMA, 2000)

    # S3 saving (lower)
    elo1, ehi1 = make_grid(ALPHA, D0, 160)
    elo2, ehi2 = grid_on_exp(H_WZS, ALPHA, 120)
    s3s_int = 0
    for i in range(len(elo1) - 1):
        x0, x1 = elo1[i], ehi1[i + 1]; ia, ib = ehi1[i], elo1[i + 1]
        if ib <= ia: continue
        vl = v_lo(x0, x1)
        if vl <= x1 + 3 * aH: continue
        vh = v_hi(x0, x1); lx = log_lo_V(ia, ib)
        for j in range(len(elo2) - 1):
            y0, y1 = elo2[j], ehi2[j + 1]; ja, jb = ehi2[j], elo2[j + 1]
            if jb <= ja: continue
            t2sl = max(vl, v_lo(y0, y1), v_lo(x0 + y0, x1 + y1), w_lo(x0, x1, y0, y1, y0, y1))
            if t2sl <= vh: continue
            d = Phi_F_lo(t2sl - x0, ja, jb) - Phi_F_hi(vh - x0, ja, jb)
            if d > 0: s3s_int += lx * d
    res["S3_sav"] = Q(4 * s3s_int, SCALE * VSC)

    # Double marks S8, S9, S10, SBB (O(1/N^2) concavity 4-corner lower bounds!)
    def dbl_concave_lo(qa, qb, qc, qd, tri, lt_d0, n=320):
        ex0, ex1 = make_grid(qa, qb, n)
        ey0, ey1 = (ex0, ex1) if tri else make_grid(qc, qd, n)
        acc = 0
        for i in range(n):
            x0, x1 = ex0[i], ex1[i + 1]; ia, ib = ex1[i], ex0[i + 1]
            if ib <= ia: continue
            lx = log_lo_V(ia, ib); jmax = i if tri else n
            for j in range(jmax):
                y0, y1 = ey0[j], ey1[j + 1]; ja, jb = ey1[j], ey0[j + 1]
                if jb <= ja: continue
                ar = (lx * log_lo_V(ja, jb)) // VSC
                best_f = 0
                cands = [
                    (L // 2 - x1 - y1, (L // 2 - ia - ja, L // 2 - ib - ja, L // 2 - ia - jb, L // 2 - ib - jb)),
                    (v_pt_lo(x1) - x1 - y1, (v_pt_lo(ia) - ia - ja, v_pt_lo(ib) - ib - ja, v_pt_lo(ia) - ia - jb, v_pt_lo(ib) - ib - jb)),
                ]
                if lt_d0:
                    cands.append((v_pt_lo(y1) - x1 - y1, (v_pt_lo(ja) - ia - ja, v_pt_lo(ja) - ib - ja, v_pt_lo(jb) - ia - jb, v_pt_lo(jb) - ib - jb)))
                    cands.append((v_pt_lo(x1 + y1) - x1 - y1, (v_pt_lo(ia + ja) - ia - ja, v_pt_lo(ib + ja) - ib - ja, v_pt_lo(ia + jb) - ia - jb, v_pt_lo(ib + jb) - ib - jb)))
                    wl1 = w_lo(x0, x1, y0, y1, aL, aH)
                    if wl1 > 0:
                        cands.append((wl1 - x1 - y1, (
                            w_lo(ia, ia, ja, ja, aL, aH) - ia - ja, w_lo(ib, ib, ja, ja, aL, aH) - ib - ja,
                            w_lo(ia, ia, jb, jb, aL, aH) - ia - jb, w_lo(ib, ib, jb, jb, aL, aH) - ib - jb,
                        )))
                    wl2 = w_lo(x0, x1, aL, aH, y0, y1)
                    if wl2 > 0:
                        cands.append((wl2 - x1 - y1, (
                            w_lo(ia, ia, aL, aH, ja, ja) - ia - ja, w_lo(ib, ib, aL, aH, ja, ja) - ib - ja,
                            w_lo(ia, ia, aL, aH, jb, jb) - ia - jb, w_lo(ib, ib, aL, aH, jb, jb) - ib - jb,
                        )))
                for r_min, rs in cands:
                    if r_min > 2 * aH:
                        fv = (f_lo_r(rs[0], aH) + f_lo_r(rs[1], aH) + f_lo_r(rs[2], aH) + f_lo_r(rs[3], aH)) >> 2
                        if fv > best_f:
                            best_f = fv
                if best_f > 0:
                    acc += ar * best_f
            if tri:
                # Exact diagonal triangle ia <= y < x <= ib (area >= lx^2 / 2 by symmetry!)
                Tl_d = max(v_lo(x0, x1), v_lo(2 * x0, 2 * x1),
                           w_lo(x0, x1, x0, x1, aL, aH), w_lo(x0, x1, aL, aH, x0, x1), L // 2)
                if Tl_d > 2 * x1 + 2 * aH:
                    acc += ((lx * lx) // (2 * VSC)) * f_lo_r(Tl_d - 2 * x1, aH)
        return Q(4, 1) / ALPHA * Q(acc, SCALE * VSC)

    res["S8"] = dbl_concave_lo(ALPHA, BETA, ALPHA, BETA, True, True, 260)
    res["S9"] = dbl_concave_lo(BETA, D0, ALPHA, BETA, False, True, 220)
    res["S10"] = dbl_concave_lo(D0, SIGMA, ALPHA, BETA, False, False, 220)
    res["SBB"] = dbl_concave_lo(BETA, D0, BETA, D0, True, True, 220)

    # S8_gain, S9_gain (lower)
    def T_pair_lo(x0, x1, y0, y1):
        return max(v_lo(x0, x1), v_lo(y0, y1), v_lo(x0 + y0, x1 + y1),
                   w_lo(x0, x1, y0, y1, aL, aH), w_lo(x0, x1, aL, aH, y0, y1), L // 2)
    def T_pair_hi(x0, x1, y0, y1):
        return max(v_hi(x0, x1), v_hi(y0, y1), v_hi(x0 + y0, x1 + y1),
                   w_hi(x0, x1, y0, y1, aL, aH), w_hi(x0, x1, aL, aH, y0, y1), L // 2)
    for name, qa, qb, qc, qd, tri, nxy, nz in (
        ("S8_gain", ALPHA, BETA, ALPHA, BETA, True, 64, 56),
        ("S9_gain", BETA, D0, ALPHA, BETA, False, 56, 52),
    ):
        ex0, ex1 = make_grid(qa, qb, nxy)
        ey0, ey1 = (ex0, ex1) if tri else make_grid(qc, qd, nxy)
        ez0, ez1 = grid_on_exp(Q(1, 25), ALPHA, nz)
        g_int = 0
        for i in range(nxy):
            x0, x1 = ex0[i], ex1[i + 1]; ia, ib = ex1[i], ex0[i + 1]
            if ib <= ia: continue
            lx = log_lo_V(ia, ib); jmax = i if tri else nxy
            for j in range(jmax):
                y0, y1 = ey0[j], ey1[j + 1]; ja, jb = ey1[j], ey0[j + 1]
                if jb <= ja: continue
                Tpl = T_pair_lo(x0, x1, y0, y1)
                if Tpl <= x1 + y1 + 2 * aH: continue
                Tph = T_pair_hi(x0, x1, y0, y1); P2l = x0 + y0
                ar = (lx * log_lo_V(ja, jb)) // VSC
                for k in range(len(ez0) - 1):
                    z0, z1 = ez0[k], ez1[k + 1]; ka, kb = ez1[k], ez0[k + 1]
                    if kb <= ka: continue
                    t3l = T3_lo(x0, x1, y0, y1, z0, z1)
                    if t3l <= Tph: continue
                    d = Phi_f_lo(Tph - P2l, ka, kb) - Phi_f_hi(t3l - P2l, ka, kb)
                    if d > 0: g_int += ar * d
        res[name] = Q(4 * g_int, SCALE * VSC)

    n_pass = 0
    for name, dr, wv in TABLE1_WZS:
        ok = (res[name] >= wv) if dr == "lo" else (res[name] <= wv)
        n_pass += int(ok)
        print(f"  {name:8s} ({dr}): cert={directed(res[name], 9, upper=dr == 'hi')}  "
              f"WZS={float(wv):.6f}  diff≈{float(res[name]-wv):+.7f}  PASS={ok}")
    L_cert = (
        6 * res["S1"] + res["S2"] - 4 * (res["S3"] - res["S3_sav"])
        - 2 * res["S4"] - 2 * res["S5"] - 2 * res["S6"] - res["S7"]
        + 2 * (res["S8"] + res["S8_gain"]) + 2 * (res["S9"] + res["S9_gain"])
        + res["S10"] + res["SBB"]
    ) / 7
    assert n_pass == 14, f"Table 1 check failed: {n_pass}/14 passed!"
    assert L_cert >= Q("5.20572725")
    assert L_cert >= WZS_L, f"L_cert {float(L_cert)} < WZS_L {float(WZS_L)}"
    print(f"  Table 1: 14/14 PASS [{time.time() - t0:.2f}s] | L_cert >= {directed(L_cert, 12)} (vs WZS {float(WZS_L):.8f}, +{float(L_cert - WZS_L):.8f})")
    return L_cert


# ---------------------------------------------------------------------------
# Suite 2b: Slice-by-slice adversarial audit across all 6 slice types
# ---------------------------------------------------------------------------
def suite2b_slice_audit(grids):
    print("\n=== SUITE 2b: Adversarial Slice-by-Slice Audit (d_cert <= d_true) ===")
    ops = make_sieve_ops(grids)
    Phi_F_hi, _, Phi_f_lo, _, Psi_F_hi, Psi_f_lo = ops[8:]
    _, _, _, _, F_lo, F_hi, f_lo, f_hi, _, _, _, _, DH = grids
    MAX_IDX = len(F_lo) - 1

    def F_mid(s):
        if s <= 1.0: return 1.0
        if s <= 3.0: return 1.0 / s
        idx = int(s * DH)
        return 0.5 * (F_lo[MAX_IDX] + F_hi[MAX_IDX]) / SCALE if idx >= MAX_IDX else 0.5 * (F_lo[idx] + F_hi[idx]) / SCALE
    def f_mid(s):
        if s <= 2.0: return 0.0
        idx = int(s * DH)
        return 0.5 * (f_lo[MAX_IDX] + f_hi[MAX_IDX]) / SCALE if idx >= MAX_IDX else 0.5 * (f_lo[idx] + f_hi[idx]) / SCALE
    def v_f(s): return min(0.5 * (1.0 + s), 57.0 / 64.0 - 1.5 * s)
    def v_pt_lo(s):
        a = (L + s) // 2; c = V_CONST_L - (3 * s + 1) // 2
        return a if a <= c else c
    def v_pt_hi(s):
        a = (L + s + 1) // 2; c = V_CONST_L - (3 * s) // 2
        return a if a <= c else c
    def vmax_on(slo, shi):
        if slo <= MU_HI and MU_LO <= shi: return PEAK_HI - SLACK_L
        return max(v_pt_hi(slo), v_pt_hi(shi)) - SLACK_L
    def safe_b_clip(sIl, sIh, mc, Ph, sq, b, cb):
        return min(b, L // 3 - sIh - 1, (2 * (V_CONST_L - SLACK_L - mc) - 3 * sIh - 1) // 5,
                   (2 * (V_CONST_L - 2 * SLACK_L - Ph) - 3 * sIh - 1) // (2 * cb + 3),
                   (2 * (V_CONST_L - 2 * SLACK_L - sq) - 3 * sIh - 1) // 3,
                   (L + sIl - 2 * (Ph + 2 * SLACK_L) - 1) // (2 * cb - 1),
                   L + sIl - 2 * (mc + SLACK_L) - 1)
    def build_corners(los, his, mask):
        pts = [(0, 0)]
        for ax in range(len(los)):
            lo, hi = los[ax], his[ax]
            if (mask >> ax) & 1:
                pts = [(s + lo, p + lo) for s, p in pts] + [(s + hi, p + hi) for s, p in pts]
            else:
                pts = [(s, p + lo) for s, p in pts] + [(s, p + hi) for s, p in pts]
        return pts
    def make_masks(los, his):
        r1 = len(los); out = []
        for mask in range(1 << r1):
            sIl = sum(los[ax] for ax in range(r1) if (mask >> ax) & 1)
            sIh = sum(his[ax] for ax in range(r1) if (mask >> ax) & 1)
            if sIh >= L // 3: continue
            mc = 0; rh = sIh
            for ax in range(r1):
                if not ((mask >> ax) & 1):
                    if rh + 2 * his[ax] > mc: mc = rh + 2 * his[ax]
                    rh += his[ax]
            if mc < PEAK_LO: out.append((mask, sIl, sIh, mc))
        return out
    def best_mask_T(ts, prev_T, coef_last):
        best = prev_T; P = sum(ts); sq = acc = 0.0
        for x in ts:
            if acc + 2.0 * x > sq: sq = acc + 2.0 * x
            acc += x
        if sq >= float(PEAK) or P + coef_last * ts[-1] >= float(PEAK): return best
        r = len(ts)
        for mask in range(1 << (r - 1)):
            sI = ts[-1] + sum(ts[ax] for ax in range(r - 1) if (mask >> ax) & 1)
            if sI >= 1.0 / 3.0: continue
            mc = 0.0; rh = sI
            for ax in range(r - 1):
                if not ((mask >> ax) & 1):
                    if rh + 2.0 * ts[ax] > mc: mc = rh + 2.0 * ts[ax]
                    rh += ts[ax]
            c = v_f(sI)
            if c > best and c > mc and c > sq and c > P + coef_last * ts[-1]: best = c
        return best
    def v_lo_L(tl, th):
        return min((L + tl) // 2, (32 * L - 34 * th) // 39, V_CONST_L - (3 * th + 1) // 2)
    def w_lo_L(xl, xh, yl, yh, zl, zh):
        val = min((66 * L - 34 * zh) // 107, 597656250 - (3 * zh + 7) // 8, L - 2 * yh)
        return val if val >= (L + xh + 1) // 2 else 0
    def T3_lo_L(xl, xh, yl, yh, zl, zh):
        best = v_lo_L(xl, xh)
        if xh <= MU_LO:
            best = max(best, v_lo_L(yl, yh), v_lo_L(xl + yl, xh + yh), v_lo_L(xl + yl + zl, xh + yh + zh),
                       w_lo_L(xl, xh, yl, yh, zl, zh), w_lo_L(xl, xh, zl, zh, yl, yh))
            vxz = v_lo_L(xl + zl, xh + zh)
            if vxz >= xh + 2 * yh + zh and vxz > best: best = vxz
            vyz = v_lo_L(yl + zl, yh + zh)
            if vyz >= 2 * xh + yh + zh and vyz > best: best = vyz
        return best - SLACK_L
    def t4_hi_of(m4, t3c):
        if m4 is None: return t3c
        if m4[0] == "PARTIAL": return max(m4[1], t3c)
        return max(m4[2], t3c)

    rng = random.Random(20261229)
    M = 192; H = RHO / M
    elo = [floor_L(i * H) for i in range(M + 1)]
    ehi = [ceil_L(i * H) for i in range(M + 1)]
    counts = [0, 0, 0, 0, 0, 0]  # g4, g5(>2), g5(1..2], g6_up, g6_mid, g6_same
    worst_slack = 1e9
    for (ii, jj, kk) in ((140, 128, 82), (162, 132, 86)):
        il, ih, jl, jh, kl, kh = ehi[ii], elo[ii + 1], ehi[jj], elo[jj + 1], ehi[kk], elo[kk + 1]
        t3c = T3_lo_L(elo[ii], ehi[ii + 1], elo[jj], ehi[jj + 1], elo[kk], ehi[kk + 1])
        P3h = ih + jh + kh
        if not (t3c > ih + jh + 3 * kh + SLACK_L and il < ih and jl < jh and kl < kh): continue
        los3, his3 = (il, jl, kl), (ih, jh, kh)
        P3_tlo = sum((2 * a * b) // (a + b) for a, b in zip(los3, his3))
        mids3 = [(il + ih) // 2, (jl + jh) // 2, (kl + kh) // 2]
        sq3 = max(2 * ih, ih + 2 * jh, ih + jh + 2 * kh)
        sub3 = make_masks(los3, his3)
        t4_min = int(0.016 * L); t4_max = min(kl, (t3c - P3h - SLACK_L) // 2)
        if t4_max <= t4_min + 500: continue
        for s4 in range(8):
            a4 = t4_min + (t4_max - t4_min) * s4 // 8
            b4 = t4_min + (t4_max - t4_min) * (s4 + 1) // 8
            d4 = 0; m4 = None
            if 2 * b4 <= t3c - P3h - SLACK_L and max(sq3 + SLACK_L, P3h + 2 * b4 + SLACK_L) < PEAK_LO:
                cands = []
                for (mask, sIl, sIh, mc) in sub3:
                    if sIh + a4 >= L // 3: continue
                    bs = safe_b_clip(sIl, sIh, mc, P3h, sq3, b4, 2)
                    if bs <= a4 + 500: continue
                    vl = v_pt_lo(sIl + a4) - SLACK_L
                    if vl <= sq3 + SLACK_L: continue
                    gain = v_pt_lo(((a4 + bs) // 2) + sum(mids3[ax] for ax in range(3) if (mask >> ax) & 1)) - SLACK_L - t3c
                    if gain > 0: cands.append(((bs - a4) * gain, mask, sIl, sIh, vl, bs))
                cands.sort(reverse=True)
                for (_, mask, sIl, sIh, vl, bs) in cands[:2]:
                    pb = Phi_f_lo(t3c - P3_tlo, a4, bs)
                    if pb <= 0: continue
                    sh = sum(Psi_F_hi((L + sIw) // 2 - SLACK_L - P3w, V_CONST_L - (3 * sIw + 1) // 2 - SLACK_L - P3w, a4, bs)
                             for sIw, P3w in build_corners(los3, his3, mask))
                    dd = pb - (sh + 7) // 8
                    if dd > d4:
                        d4 = dd; vh = v_pt_lo(sIh + bs) - SLACK_L; vm = vmax_on(sIl + a4, sIh + bs)
                        m4 = (mask, min(vl, vh), vm) if bs == b4 else ("PARTIAL", vm)
            if d4 > 0:
                acc = 0.0
                for _ in range(1500):
                    ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los3, his3)]
                    t4_f = (a4 + rng.random() * (b4 - a4)) / L
                    T4_f = best_mask_T(ts_f + [t4_f], t3c / L, 1)
                    if T4_f > t3c / L:
                        P4 = sum(ts_f) + t4_f
                        acc += (F_mid((t3c / L - P4) / t4_f) - F_mid((T4_f - P4) / t4_f)) / (t4_f ** 2)
                dt_ = acc * (b4 - a4) / (L * 1500); dc_ = d4 / SCALE
                if dc_ > dt_:
                    acc2 = 0.0
                    for _ in range(25000):
                        ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los3, his3)]
                        t4_f = (a4 + rng.random() * (b4 - a4)) / L
                        T4_f = best_mask_T(ts_f + [t4_f], t3c / L, 1)
                        if T4_f > t3c / L:
                            P4 = sum(ts_f) + t4_f
                            acc2 += (F_mid((t3c / L - P4) / t4_f) - F_mid((T4_f - P4) / t4_f)) / (t4_f ** 2)
                    dt_ = acc2 * (b4 - a4) / (L * 25000)
                assert dc_ <= dt_ + 1e-4, f"G4 violation: {dc_} > {dt_}"
                worst_slack = min(worst_slack, dt_ - dc_); counts[0] += 1

            P4h = P3h + b4; P4l = il + jl + kl + a4
            t5_min = int(0.015 * L); t5_max = min(a4, (PEAK_LO - P4h - SLACK_L) // 3)
            sq4 = max(sq3, P3h + 2 * b4)
            if t5_max <= t5_min + 500 or sq4 + SLACK_L >= PEAK_LO: continue
            los4, his4 = los3 + (a4,), his3 + (b4,)
            tl4 = [(2 * a * b) // (a + b) for a, b in zip(los4, his4)]
            mids4 = [(los4[ax] + his4[ax]) // 2 for ax in range(4)]
            sub4 = make_masks(los4, his4)
            m4_ex = m4 is not None and m4[0] != "PARTIAL" and m4[1] >= t3c
            if m4_ex:
                mask4, v4_min, _ = m4; m4f = mask4 | 8
                rj4 = min(L // 2 - SLACK_L - sum(tl4[ax] // 2 if (m4f >> ax) & 1 else tl4[ax] for ax in range(4)),
                          V_CONST_L - SLACK_L - sum((5 * tl4[ax]) // 2 if (m4f >> ax) & 1 else tl4[ax] for ax in range(4)))
            t4hb = t4_hi_of(m4, t3c)
            for s5 in range(4):
                a5 = t5_min + (t5_max - t5_min) * s5 // 4
                b5 = t5_min + (t5_max - t5_min) * (s5 + 1) // 4
                d5 = 0; m5 = None
                if P4h + 3 * a5 + SLACK_L < PEAK_LO and t4hb < PEAK_LO - SLACK_L:
                    cands5 = []
                    for (mask, sIl, sIh, mc) in sub4:
                        if sIh + a5 >= L // 3: continue
                        bs = safe_b_clip(sIl, sIh, mc, P4h, sq4, b5, 3)
                        if bs <= a5 + 500: continue
                        vl = v_pt_lo(sIl + a5) - SLACK_L
                        if vl <= sq4 + SLACK_L: continue
                        gain = v_pt_lo(((a5 + bs) // 2) + sum(mids4[ax] for ax in range(4) if (mask >> ax) & 1)) - SLACK_L - t4hb
                        if gain > 0: cands5.append(((bs - a5) * gain, mask, sIl, sIh, vl, bs))
                    if cands5:
                        cands5.sort(reverse=True)
                        _, mask, sIl, sIh, vl, bs = cands5[0]
                        if t4hb - P4l <= 3 * a5: pbh = 0
                        elif m4_ex and v4_min - P4h >= 3 * bs: pbh = Phi_F_hi(rj4, a5, bs)
                        elif m4_ex:
                            zm = (v4_min - P4h) // 3
                            pbh = Phi_F_hi(rj4, a5, zm) + Phi_F_hi(t4hb - P4l, zm, bs) if zm > a5 else Phi_F_hi(t4hb - P4l, a5, bs)
                        elif t4hb - P4h >= 3 * bs: pbh = Phi_F_hi(t4hb - sum(tl4), a5, bs)
                        else:
                            zm = (t4hb - P4h) // 3
                            pbh = Phi_F_hi(t4hb - sum(tl4), a5, zm) + Phi_F_hi(t4hb - P4l, zm, bs) if zm > a5 else Phi_F_hi(t4hb - P4l, a5, bs)
                        sp = sum(Psi_f_lo((L + sIw) // 2 - SLACK_L - P4w, V_CONST_L - (3 * sIw + 1) // 2 - SLACK_L - P4w, a5, bs)
                                 for sIw, P4w in build_corners(los4, his4, mask))
                        dd = (sp // 16) - pbh
                        if dd > 0:
                            d5 = dd; vh = v_pt_lo(sIh + bs) - SLACK_L; vm = vmax_on(sIl + a5, sIh + bs)
                            m5 = (mask, min(vl, vh), vm, t4hb, bs)
                if d5 > 0:
                    s4_12 = (t4hb - P4l <= 3 * a4) or (t3c <= P3h + 3 * b4)
                    acc5 = 0.0
                    for _ in range(1500):
                        ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los4, his4)]
                        t5_f = (a5 + rng.random() * (b5 - a5)) / L
                        if m4 is None: T4_f = t3c / L
                        elif m4_ex: T4_f = v_f(sum(ts_f[ax] for ax in range(4) if (m4f >> ax) & 1)) - SLACK_L / L
                        else: T4_f = best_mask_T(ts_f, t3c / L, 1)
                        T5_f = best_mask_T(ts_f + [t5_f], T4_f, 2)
                        if T5_f > T4_f:
                            P5 = sum(ts_f) + t5_f
                            acc5 += (f_mid((T5_f - P5) / t5_f) - f_mid((T4_f - P5) / t5_f)) / (t5_f ** 2)
                    dt_ = acc5 * (b5 - a5) / (L * 1500); dc_ = d5 / SCALE
                    if dc_ > dt_:
                        acc5b = 0.0
                        for _ in range(25000):
                            ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los4, his4)]
                            t5_f = (a5 + rng.random() * (b5 - a5)) / L
                            if m4 is None: T4_f = t3c / L
                            elif m4_ex: T4_f = v_f(sum(ts_f[ax] for ax in range(4) if (m4f >> ax) & 1)) - SLACK_L / L
                            else: T4_f = best_mask_T(ts_f, t3c / L, 1)
                            T5_f = best_mask_T(ts_f + [t5_f], T4_f, 2)
                            if T5_f > T4_f:
                                P5 = sum(ts_f) + t5_f
                                acc5b += (f_mid((T5_f - P5) / t5_f) - f_mid((T4_f - P5) / t5_f)) / (t5_f ** 2)
                        dt_ = acc5b * (b5 - a5) / (L * 25000)
                    assert dc_ <= dt_ + 1e-4, f"G5 violation: {dc_} > {dt_}"
                    worst_slack = min(worst_slack, dt_ - dc_); counts[2 if s4_12 else 1] += 1

                if a5 < int(0.016 * L): continue
                if d5 > 0 and m5[1] >= m5[3]:
                    m_idx, mask5, t5_req, bs5 = 3, m5[0], m5[1], m5[4]
                    tl5 = tl4 + [(2 * a5 * bs5) // (a5 + bs5)]; m5f = mask5 | 16
                    rj5 = min(L // 2 - SLACK_L - sum(tl5[ax] // 2 if (m5f >> ax) & 1 else tl5[ax] for ax in range(5)),
                              V_CONST_L - SLACK_L - sum((5 * tl5[ax]) // 2 if (m5f >> ax) & 1 else tl5[ax] for ax in range(5)))
                elif m4_ex and v4_min > P4h + 3 * b5 + SLACK_L:
                    m_idx, t5_req, bs5 = 4, v4_min, b5; rj5 = rj4 - (2 * a5 * b5) // (a5 + b5)
                elif m4 is None and t3c > P4h + 3 * b5 + SLACK_L:
                    m_idx, t5_req, bs5 = 5, t3c, b5; rj5 = t3c - (sum(tl4) + (2 * a5 * b5) // (a5 + b5))
                else:
                    continue
                P5h = P4h + bs5; t6_min = int(0.015 * L); t6_max = min(a5, (t5_req - P5h - SLACK_L) // 2)
                if t6_max <= t6_min + 2000: continue
                los5, his5 = los4 + (a5,), his4 + (bs5,)
                mids5 = [(los5[ax] + his5[ax]) // 2 for ax in range(5)]
                sub5 = make_masks(los5, his5); sq5 = max(sq4, P4h + 2 * bs5)
                for s6 in range(2):
                    a6 = t6_min + (t6_max - t6_min) * s6 // 2; b6 = t6_min + (t6_max - t6_min) * (s6 + 1) // 2
                    b6c = min(b6, (t5_req - P5h - SLACK_L) // 2)
                    if b6c <= a6 + 500 or P5h + 2 * a6 + SLACK_L >= PEAK_LO: continue
                    cands6 = []
                    for (mask, sIl, sIh, mc) in sub5:
                        if sIh + a6 >= L // 3: continue
                        bs = safe_b_clip(sIl, sIh, mc, P5h, sq5, b6c, 2)
                        if bs <= a6 + 500: continue
                        if v_pt_lo(sIl + a6) - SLACK_L <= sq5 + SLACK_L: continue
                        gain = v_pt_lo(((a6 + bs) // 2) + sum(mids5[ax] for ax in range(5) if (mask >> ax) & 1)) - SLACK_L - t5_req
                        if gain > 0: cands6.append(((bs - a6) * gain, mask, bs))
                    if not cands6: continue
                    cands6.sort(reverse=True)
                    _, mask, bs = cands6[0]
                    pb = Phi_f_lo(rj5, a6, bs)
                    if pb <= 0: continue
                    sh = sum(Psi_F_hi((L + sIw) // 2 - SLACK_L - P5w, V_CONST_L - (3 * sIw + 1) // 2 - SLACK_L - P5w, a6, bs)
                             for sIw, P5w in build_corners(los5, his5, mask))
                    d6 = pb - (sh + 31) // 32
                    if d6 > 0:
                        acc6 = 0.0
                        for _ in range(1200):
                            ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los5, his5)]
                            t6_f = (a6 + rng.random() * (b6 - a6)) / L
                            if m_idx == 3: T5_f = v_f(sum(ts_f[ax] for ax in range(5) if (m5f >> ax) & 1)) - SLACK_L / L
                            elif m_idx == 4: T5_f = v_f(sum(ts_f[ax] for ax in range(4) if (m4f >> ax) & 1)) - SLACK_L / L
                            else: T5_f = t3c / L
                            T6_f = best_mask_T(ts_f + [t6_f], T5_f, 1)
                            if T6_f > T5_f:
                                P6 = sum(ts_f) + t6_f
                                acc6 += (F_mid((T5_f - P6) / t6_f) - F_mid((T6_f - P6) / t6_f)) / (t6_f ** 2)
                        dt_ = acc6 * (b6 - a6) / (L * 1200); dc_ = d6 / SCALE
                        if dc_ > dt_:
                            acc6b = 0.0
                            for _ in range(25000):
                                ts_f = [math.exp(math.log(lo) + rng.random() * math.log(hi / lo)) / L for lo, hi in zip(los5, his5)]
                                t6_f = (a6 + rng.random() * (b6 - a6)) / L
                                if m_idx == 3: T5_f = v_f(sum(ts_f[ax] for ax in range(5) if (m5f >> ax) & 1)) - SLACK_L / L
                                elif m_idx == 4: T5_f = v_f(sum(ts_f[ax] for ax in range(4) if (m4f >> ax) & 1)) - SLACK_L / L
                                else: T5_f = t3c / L
                                T6_f = best_mask_T(ts_f + [t6_f], T5_f, 1)
                                if T6_f > T5_f:
                                    P6 = sum(ts_f) + t6_f
                                    acc6b += (F_mid((T5_f - P6) / t6_f) - F_mid((T6_f - P6) / t6_f)) / (t6_f ** 2)
                            dt_ = acc6b * (b6 - a6) / (L * 25000)
                        assert dc_ <= dt_ + 2e-4, f"G6[{m_idx}] violation: {dc_} > {dt_}"
                        counts[m_idx] += 1
    print(f"  Verified slices with ZERO violation: G4={counts[0]}, G5(s4>2)={counts[1]}, "
          f"G5(1<s4<=2)={counts[2]}, G6_up={counts[3]}, G6_mid={counts[4]}, G6_same={counts[5]}")
    print(f"  Minimum signed slack (d_true - d_cert): {worst_slack:+.6f}")


# ---------------------------------------------------------------------------
# Suite 2: Full certified 6-mark Buchstab theorem (row-adaptive j-chunked)
# ---------------------------------------------------------------------------
def suite2_certified_6mark(ex, grids, tail_q, M=192):
    print("\n=== SUITE 2: 6-Mark Buchstab model with preprint inputs (Row-Adaptive j-Chunked Exact Intervals) ===")
    t0 = time.time()
    DH = grids[12]
    bF_hi = grids[1]
    tr_r = THETA_REF / RHO
    nh = tr_r.numerator * DH
    idx = nh // tr_r.denominator
    rem = nh - idx * tr_r.denominator
    bfh = bF_hi[idx] + ceil_div((bF_hi[idx + 1] - bF_hi[idx]) * rem, tr_r.denominator)
    base_hi = Q(4, 1) / RHO * Q(ceil_div(bfh * tr_r.denominator, tr_r.numerator), SCALE)

    H = RHO / M
    elo = [floor_L(i * H) for i in range(M + 1)]
    ehi = [ceil_L(i * H) for i in range(M + 1)]

    # All cutoffs strictly >= 0.015 > h_1 = 0.01 (Phase A safeguard!)
    t4_min = int(0.020 * L)
    t5_min = int(0.018 * L)
    t6_min = int(0.015 * L)
    a4_g5_min = int(0.022 * L)
    a5_g6_min = int(0.019 * L)

    # Row-adaptive exact slicing schedule grounded in Pareto profiling:
    #  - i < 106:           G5, G6 negligible, focus on U_* + G4
    #  - 106 <= i < 130:    G6 negligible (< 0.00003), light G5
    #  - 130 <= i < 148:    moderate G5, light G6 (n6=1)
    #  - 148 <= i <= 180:   golden core holding >90% of G6 and >75% of G5 (j-chunked!)
    #  - i > 180:           G6 negligible, light G5
    # Balanced j-chunking: y_lo_g4 = 0.052 => j < j_act has zero G4/G5/G6 work!
    j_act = max(0, int(0.052 * M / float(RHO)) - 2)
    tasks = []
    for i in range(M - 1, -1, -1):
        if i < 108:
            cfg = (int(0.0040 * L), 6, int(0.0050 * L), 0, 0, int(0.010 * L), int(0.0020 * L), 1)
        elif i < 130:
            cfg = (int(0.0028 * L), 14, int(0.0045 * L), 3, 0, int(0.010 * L), int(0.0020 * L), 1)
        elif i < 148:
            cfg = (int(0.0024 * L), 16, int(0.0026 * L), 9, 1, int(0.0038 * L), int(0.0009 * L), 2)
        elif i <= 180:
            if 150 <= i <= 177:
                cfg = (int(0.0022 * L), 18, int(0.0021 * L), 13, 5, int(0.0022 * L), int(0.0005 * L), 8)
            else:
                cfg = (int(0.0025 * L), 16, int(0.0025 * L), 10, 2, int(0.0030 * L), int(0.0007 * L), 3)
        else:
            cfg = (int(0.0028 * L), 14, int(0.0032 * L), 5, 0, int(0.010 * L), int(0.0020 * L), 1)
        dw4_t, n4, dw5_t, n5, n6, dw6_t, g6g, nchunks = cfg
        j_hi = i + 1
        if nchunks == 1 or j_hi <= j_act + 1:
            tasks.append((
                0 if 148 <= i <= 180 else (1 if 130 <= i < 148 else 2),
                -i, 0,
                (i, 0, j_hi, M, dw4_t, n4, dw5_t, n5, n6, dw6_t, g6g,
                 elo, ehi, t4_min, t5_min, t6_min, a4_g5_min, a5_g6_min),
            ))
        else:
            # Fast U_*-only prefix [0, j_act]
            tasks.append((
                2, -i, 1,
                (i, 0, j_act, M, dw4_t, 0, dw5_t, 0, 0, dw6_t, g6g,
                 elo, ehi, t4_min, t5_min, t6_min, a4_g5_min, a5_g6_min),
            ))
            span = j_hi - j_act
            for c in range(nchunks):
                j0 = j_act + span * c // nchunks
                j1 = j_act + span * (c + 1) // nchunks
                if j1 > j0:
                    tasks.append((
                        0 if 148 <= i <= 180 else 1,
                        -c, -i,
                        (i, j0, j1, M, dw4_t, n4, dw5_t, n5, n6, dw6_t, g6g,
                         elo, ehi, t4_min, t5_min, t6_min, a4_g5_min, a5_g6_min),
                    ))
    tasks.sort()
    futs = [ex.submit(_work_ij_cert, tk[3]) for tk in tasks]
    u_tot = g4 = g5 = g6u = g6m = g6s = 0
    c4 = c5 = c6u = c6m = c6s = 0
    done = 0
    for fut in as_completed(futs):
        ut, x4, x5, x6u, x6m, x6s, n4, n5, n6u, n6m, n6s = fut.result()
        u_tot += ut; g4 += x4; g5 += x5; g6u += x6u; g6m += x6m; g6s += x6s
        c4 += n4; c5 += n5; c6u += n6u; c6m += n6m; c6s += n6s
        done += 1
        if done % 80 == 0 or done == len(futs):
            print(f"    [progress {done}/{len(futs)} tasks, {time.time() - t0:.1f}s]", flush=True)

    U_hi = base_hi + Q(4 * u_tot, SCALE * VSC) + tail_q
    G4 = Q(4 * g4, SCALE * VSC)
    G5 = Q(4 * g5, SCALE * VSC)
    G6_up = Q(4 * g6u, SCALE * VSC)
    G6_mid = Q(4 * g6m, SCALE * VSC)
    G6_same = Q(4 * g6s, SCALE * VSC)
    G6 = G6_up + G6_mid + G6_same
    net_2K = U_hi - G4 - G5 - G6
    K_cert = net_2K / 2

    assert Q(4, 1) < net_2K < CHEN_2H_THRESHOLD
    assert net_2K < IP4_2K
    assert net_2K <= Q('6.75734042') and K_cert <= Q('3.37867021')
    print(f"    Meets historical Lean hK premise twoK <= 6.7573404: {net_2K <= Q('6.7573404')}")
    print(f"    Full precision 2K upper rounded outward: {directed(net_2K, 15, upper=True)}", flush=True)
    assert G4 < Q(1, 10) and G5 < Q(1, 10) and G6 < Q(1, 10)

    print(f"  CERT(M={M}, row-adaptive j-chunked, {len(tasks)} tasks) [{time.time() - t0:.2f}s]:")
    print(f"    base_hi   <= {directed(base_hi, 11, upper=True)}")
    print(f"    U_*+tail  <= {directed(U_hi, 11, upper=True)}")
    print(f"    G4        >= {directed(G4, 11)}  ({c4} slices)")
    print(f"    G5        >= {directed(G5, 11)}  ({c5} slices)")
    print(f"    G6        >= {directed(G6, 11)}  (up>={directed(G6_up, 11)}[{c6u}], mid>={directed(G6_mid, 11)}[{c6m}], same>={directed(G6_same, 11)}[{c6s}])")
    print(f"    2K_cert   <= {directed(net_2K, 11, upper=True)}  ->  K_cert <= {directed(K_cert, 11, upper=True)}")
    print(f"    vs Lichtman 6.8780560: {float(net_2K - LICHTMAN_2K):+.7f}")
    print(f"    vs WZS      6.7827326: {float(net_2K - WZS_2K):+.7f}")
    print(f"    vs Chan     6.7617368: {float(net_2K - CHAN_2K):+.7f}")
    print(f"    vs IP-4     6.7599793: {float(net_2K - IP4_2K):+.7f}")
    print(f"    vs 2H_N     6.7578133: {float(net_2K - CHEN_2H_THRESHOLD):+.7f}")
    return net_2K, K_cert, U_hi, G4, G5, G6_up, G6_mid, G6_same


# ---------------------------------------------------------------------------
# Suite 3: Combined milestone corollaries (exact rationals)
# ---------------------------------------------------------------------------
def suite3_downstream(net_2K, K_cert, L_cert, J_hi):
    print("\n=== SUITE 3: Combined Milestone Corollaries (Exact Rationals) ===")
    l53_lo, l53_hi = log_bounds_q(Q(53, 47))
    bal_hi = 2 * l53_hi * K_cert
    assert bal_hi < Q("0.811857")
    print(f"  1) Balanced semiprime box [0.47, 0.50] (no L, J dependency):")
    print(f"     balanced(N)/H(N) <= {directed(bal_hi, 10, upper=True)}  (gap to 0.697 H(N): +{float(bal_hi - Q(697, 1000)):.6f})")

    def solve_b(Lv, Jv, twoK):
        d12 = Lv - twoK * Jv
        tgt = Lv / twoK - Jv
        blo, bhi = exp_bounds_q(-tgt)
        bc = Q(ceil_div(bhi.numerator * 10**6, bhi.denominator), 10**6)
        _, li_hi = log_bounds_q(1 / bc)
        db = Lv - twoK * (Jv + li_hi)
        if db <= 0:
            bc += Q(1, 10**6)
            _, li_hi = log_bounds_q(1 / bc)
            db = Lv - twoK * (Jv + li_hi)
        assert db > 0
        return d12, blo, bhi, bc, db

    d12_wzs_lj, b0_wl, b0_wh, bc_w, db_w = solve_b(WZS_L, WZS_J_EXACT, net_2K)
    d12_ind, b0_il, b0_ih, bc_i, db_i = solve_b(L_cert, J_hi, net_2K)
    _, li_bwzs = log_bounds_q(1 / WZS_B)
    assert WZS_L - WZS_2K * (WZS_J_EXACT + li_bwzs) > Q(1, 400000)

    print(f"  2) With WZS reported (L > 5.20025515, J <= 0.473563690):")
    print(f"     D_{{1,2}}(N)/H_N >= {directed(d12_wzs_lj, 10)}  (beats 2.000? {d12_wzs_lj > 2})")
    print(f"     b_0 in [{directed(b0_wl, 10)}, {directed(b0_wh, 10, upper=True)}] -> b_cert = {float(bc_w):.6f} (1+{1+float(bc_w):.6f}), D_b/H_N >= {directed(db_w, 10)}")
    print(f"  3) With OUR independently certified (L_cert >= {directed(L_cert, 12)}, J_cert <= {directed(J_hi, 14, upper=True)}):")
    print(f"     D_{{1,2}}(N)/H_N >= {directed(d12_ind, 10)}  (={float(d12_ind/2*100):.4f}% of U_full=2H_N; beats 2.000? {d12_ind > 2})")
    print(f"     b_0 in [{directed(b0_il, 10)}, {directed(b0_ih, 10, upper=True)}] -> b_cert = {float(bc_i):.6f} (1+{1+float(bc_i):.6f}), D_b/H_N >= {directed(db_i, 10)}")
    assert d12_wzs_lj > Q('2.000224') and d12_ind > Q('2.0063366')
    assert bc_i <= Q('.743110') and bc_w <= Q('.743782')
    assert d12_ind > 2, f"Expected D_{{1,2}}/H_N > 2, got {float(d12_ind)}"


# ---------------------------------------------------------------------------
# Suite 4: Exact real-even-N selective 6-mark telescoping (true / w_- / w_+)
# ---------------------------------------------------------------------------
def suite4_real_even_N_telescoping():
    print("\n=== SUITE 4: Real Even-N Selective 6-Mark Buchstab Telescoping (true / w_- / w_+) ===")
    targets = (40014, 60666, 200004)
    max_n = max(targets)
    spf = array("I", [0]) * (max_n + 1)
    for i in range(2, math.isqrt(max_n) + 1):
        if spf[i] == 0:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == 0:
                    spf[j] = i
    for i in range(2, max_n + 1):
        if spf[i] == 0:
            spf[i] = i

    def lam(x):
        c = 0
        while x > 1:
            x //= spf[x]
            c += 1
        return -1 if (c & 1) else 1

    p_small = [3, 5, 7, 11, 13, 17, 19]
    z_top, z_bot = p_small[-1] + 1, p_small[0]
    for N in targets:
        r_lo, r_hi = max(2, int(N ** 0.45)), math.isqrt(N)
        bal_ms = []
        for r in range(r_lo, r_hi + 1):
            if spf[r] != r: continue
            for q in range(r, (N - 2) // r + 1):
                if spf[q] == q and pow(q, 47) <= pow(r, 53):
                    bal_ms.append(r * q)

        def S_of(d_list, z):
            pd = 1
            for d in d_list: pd *= d
            t0 = t1 = t2 = 0
            for m in bal_ms:
                a = N - m
                if a <= 0 or a % pd != 0: continue
                rem = a // pd
                if (spf[rem] if rem > 1 else 10**18) >= z:
                    w = lam(a) * lam(m)
                    t0 += 1; t1 += 1 - w; t2 += 1 + w
            return (t0, t1, t2)

        def add3(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
        def sub3(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

        counts = {"g4": 0, "g5": 0, "g6_up": 0, "g6_mid": 0, "g6_same": 0}
        acc = S_of([], z_bot)
        for i1 in range(len(p_small)):
            p1 = p_small[i1]; acc = sub3(acc, S_of([p1], z_bot))
            for i2 in range(i1):
                p2 = p_small[i2]; acc = add3(acc, S_of([p1, p2], z_bot))
                for i3 in range(i2):
                    p3 = p_small[i3]
                    if i1 >= 4 and i3 >= 1:
                        acc = sub3(acc, S_of([p1, p2, p3], z_bot))
                        for i4 in range(i3):
                            p4 = p_small[i4]
                            t4_r = ((i1 + i4) % 2 == 0)
                            if t4_r: counts["g4"] += 1
                            if i4 >= 1:
                                acc = add3(acc, S_of([p1, p2, p3, p4], z_bot))
                                for i5 in range(i4):
                                    p5 = p_small[i5]
                                    t5_r = ((i2 + i5) % 2 == 0)
                                    if t5_r: counts["g5"] += 1
                                    if i5 >= 1:
                                        acc = sub3(acc, S_of([p1, p2, p3, p4, p5], z_bot))
                                        if t5_r: counts["g6_up"] += 1
                                        elif t4_r: counts["g6_mid"] += 1
                                        else: counts["g6_same"] += 1
                                        for i6 in range(i5):
                                            acc = add3(acc, S_of([p1, p2, p3, p4, p5, p_small[i6]], p_small[i6]))
                                    else:
                                        acc = sub3(acc, S_of([p1, p2, p3, p4, p5], p5))
                            else:
                                acc = add3(acc, S_of([p1, p2, p3, p4], p4))
                    else:
                        acc = sub3(acc, S_of([p1, p2, p3], p3))
        lhs = S_of([], z_top)
        assert lhs == acc and all(v > 0 for v in counts.values())
        print(f"  N={N:6d} | #bal={len(bal_ms):4d} | S({z_top})={lhs} == selective 6-mark RHS (err=0) | {counts}")


# ---------------------------------------------------------------------------
# Suite 5: Unbiased MC cross-check [N]
# ---------------------------------------------------------------------------
def suite5_mc_diagnostic(grids, U_hi, G4, G5, G6, n_samples=10000):
    print("\n=== SUITE 5: [N] Unbiased MC Diagnostic (6-Mark Cross-Check) ===")
    _, _, _, _, F_lo, F_hi, f_lo, f_hi, _, _, _, _, DH = grids
    MAX_IDX = len(F_lo) - 1
    e2g = 0.5 * (F_lo[MAX_IDX] + F_hi[MAX_IDX]) / SCALE

    def F_m(s): return 1.0 if s <= 1.0 else (1.0 / s if s <= 3.0 else (e2g if int(s * DH) >= MAX_IDX else 0.5 * (F_lo[int(s * DH)] + F_hi[int(s * DH)]) / SCALE))
    def f_m(s): return 0.0 if s <= 2.0 else (e2g if int(s * DH) >= MAX_IDX else 0.5 * (f_lo[int(s * DH)] + f_hi[int(s * DH)]) / SCALE)
    rho, mu, peak, th_ref = float(RHO), float(MU), float(PEAK), float(THETA_REF)
    def vf(t): return min(0.5 * (1.0 + t), 57.0 / 64.0 - 1.5 * t)
    def wf(x, y, z):
        val = min((66.0 - 34.0 * z) / 107.0, 153.0 / 256.0 - 0.375 * z, 1.0 - 2.0 * y)
        return val if val >= 0.5 * (1.0 + x) else 0.0
    def T3f(x, y, z):
        b = vf(x)
        if x <= mu:
            b = max(b, vf(y), vf(x + y), vf(x + y + z), wf(x, y, z), wf(x, z, y),
                    vf(x + z) if vf(x + z) >= x + 2 * y + z else 0.0,
                    vf(y + z) if vf(y + z) >= 2 * x + y + z else 0.0)
        return b
    def best(ts, pT, cl):
        b = pT; P = sum(ts); sq = acc = 0.0
        for x in ts:
            if acc + 2.0 * x > sq: sq = acc + 2.0 * x
            acc += x
        if sq >= peak or P + cl * ts[-1] >= peak: return b
        r = len(ts)
        for m in range(1 << (r - 1)):
            sI = ts[-1] + sum(ts[a] for a in range(r - 1) if (m >> a) & 1)
            if sI >= 1.0 / 3.0: continue
            mc = 0.0; rh = sI
            for a in range(r - 1):
                if not ((m >> a) & 1):
                    if rh + 2.0 * ts[a] > mc: mc = rh + 2.0 * ts[a]
                    rh += ts[a]
            c = vf(sI)
            if c > b and c > mc and c > sq and c > P + cl * ts[-1]: b = c
        return b

    rng = random.Random(20261228)
    lspan = math.log(rho / 0.01)
    su = sg4 = sg5 = sg6 = 0.0
    for _ in range(n_samples):
        t1, t2, t3 = (math.exp(u) for u in sorted((math.log(0.01) + rng.random() * lspan for _ in range(3)), reverse=True))
        P2 = t1 + t2; P3 = P2 + t3; T3 = T3f(t1, t2, t3)
        su += (f_m((th_ref - P3) / t3) - f_m((T3 - P3) / t3)) / t3
        if T3 > P2 + 3.0 * t3 and t3 > 0.015:
            sp4 = math.log(t3 / 0.015); t4 = 0.015 * math.exp(rng.random() * sp4); P4 = P3 + t4; T4 = best((t1, t2, t3, t4), T3, 1)
            if T4 > T3: sg4 += sp4 * (F_m((T3 - P4) / t4) - F_m((T4 - P4) / t4)) / t4
            if t4 > 0.015:
                sp5 = math.log(t4 / 0.015); t5 = 0.015 * math.exp(rng.random() * sp5); P5 = P4 + t5; T5 = best((t1, t2, t3, t4, t5), T4, 2)
                if T5 > T4: sg5 += sp4 * sp5 * (f_m((T5 - P5) / t5) - f_m((T4 - P5) / t5)) / t5
                if t5 > 0.015 and T5 > P4 + 3.0 * t5:
                    sp6 = math.log(t5 / 0.015); t6 = 0.015 * math.exp(rng.random() * sp6); P6 = P5 + t6; T6 = best((t1, t2, t3, t4, t5, t6), T5, 1)
                    if T6 > T5: sg6 += sp4 * sp5 * sp6 * (F_m((T5 - P6) / t6) - F_m((T6 - P6) / t6)) / t6
    sc = 4.0 * (lspan ** 3 / 6.0) / n_samples
    u_mc = 4.0 / rho * F_m(th_ref / rho) + sc * su
    g4_mc, g5_mc, g6_mc = sc * sg4, sc * sg5, sc * sg6
    assert float(U_hi) >= u_mc - 0.015
    assert float(G4) <= g4_mc + 0.006
    assert float(G5) <= g5_mc + 0.006
    assert float(G6) <= g6_mc + 0.006
    print(f"  MC ({n_samples}, t_min=0.015): U*={u_mc:.5f}, G4={g4_mc:.5f}, G5={g5_mc:.5f}, G6={g6_mc:.5f}, 2K_6~{u_mc-g4_mc-g5_mc-g6_mc:.5f}")
    print(f"  Capture ratio: G4={float(G4)/g4_mc*100:.1f}%, G5={float(G5)/g5_mc*100:.1f}%, G6={float(G6)/g6_mc*100:.1f}%")


def main():
    t_all = time.time()
    workers = min(32, os.cpu_count() or 4)
    grids = build_sieve_grids_o2_plus()
    tail_q = suite1_sieve_and_lichtman(grids)
    part_b1_lemma_5_1()
    suite2b_slice_audit(grids)
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(grids,)) as ex:
        _, j_hi = part_b2_cert_J(ex, M=16000)
        L_cert = part_b3_cert_L(ex, grids)
        net_2K, K_cert, U_hi, G4, G5, G6u, G6m, G6s = suite2_certified_6mark(ex, grids, tail_q, M=192)
    suite3_downstream(net_2K, K_cert, L_cert, j_hi)
    suite4_real_even_N_telescoping()
    suite5_mc_diagnostic(grids, U_hi, G4, G5, G6u + G6m + G6s, n_samples=10000)
    total = time.time() - t_all
    if total >= 150.0:
        print(f"  [note] Wall-clock runtime {total:.2f}s exceeded 150s local target (all math assertions passed).")
    print(f"\nALL SUITES PASSED [{total:.2f}s]. 2K_cert <= {directed(net_2K, 11, upper=True)} (K_cert <= {directed(K_cert, 11, upper=True)}), "
          f"L_cert >= {directed(L_cert, 12)}, J_cert <= {directed(j_hi, 14, upper=True)}.")


if __name__ == "__main__":
    main()
