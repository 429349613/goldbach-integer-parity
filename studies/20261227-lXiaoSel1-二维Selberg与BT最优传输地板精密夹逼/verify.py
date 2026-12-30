#!/usr/bin/env python3
"""
Offline Verification Suite for W14-1 v4 (Batch-11, Batch-15 & Batch-19 Closure):
  Part I:  Unconditional K=3 Four-Positive / Multi-Element Fiber Lower Bounds,
           Sharp M=5 Pairwise-Independent Witness (Pi_4 Alone), and the Sharp
           K=2 -> K=3 Upper-Sieve Metamathematical Wall (Finite Marginal Relaxation)
  Part II: Exact Pure-Fraction Primal-Dual Closure for the K=1 2D-Selberg (+ BT)
           Discontinuous Floor (Both Claim-4 Taylor UB and Exact Row-Balance Log
           Cancellation UB) & C-Sensitivity Curve (C in {8, 4, 2, 1})

Pure Python 3.12 stdlib only (collections, fractions, math, time).
Zero file writes, zero third-party imports, deterministic execution.

Evidence & precision separation:
  - Analytic proofs (in REPORT.md) establish all continuum identities/inequalities.
  - Pure-Fraction / exact-integer certifications (zero float dependence in
    theorem-certifying assertions; Suite 3A's 298 non-certifying float sanity
    checks of Claims 1-4 also call check() and are explicitly labeled float sanity only):
    * Suite 1: Finite rational spot-checks of the analytic T(S-1) identity and
               closed-threshold corner inequality; exact rational bounds for
               K=2,3,4 multi-positive thresholds; exact construction and moment
               verification of the M=5 pairwise-independent law with P(S=5)=0;
               exact K=3 CRT-simplex corner mass c0_lo >= 1.3397415651014733e-5;
               exact Pi_4 Bathtub pairwise bound >= 0.425525; B19-T4-1 exact-rational
               log-helper input/terms guards and 5 regression cases.
    * Suite 2: Admissible 5-orbit interval [c_min, c_max] with analytic-derivative
               spot-checks; exact pure-Fraction certification of pi_wall^(3)(c) at
               c in {14/25, 5/8, 273/500} (orbit positivity, interval consistency
               checks for sum=1 and Pi_4 atom, exact 5-coordinate shift-consistency
               obstruction 3*B*m2/4 = 3*q2/4 > q2/2, exact 2D/BT/4/(xy)/3D caps,
               mixed K>=4 triple witness 24775674325/21934065978 > 1 at c=14/25,
               xy*rho=25/3 > 4 at c=14/25, S_3 minus I_2^3 point (0.55, 0.9, 0.9),
               quantile-sum 4D-corner separation 4c < 3, separate S_K-null witness
               on 4 predictors for K>=4, B19-T4-2 K=4 standard-order coordinate
               placement check, t1=1 slice threshold C_slice < 1, and
               finite rational grid spot-checks of product-extension monotonicity
               for both d=4 and d=5).
    * Suite 3: K=1 C=8 (M=400) exact pure-Fraction primal-dual closure:
               - Dual LB (W_8 alone): exhaustive scan of all 160,000 cells,
                 exact G2 == tri_xsec integer check on all 9,926 active cells,
                 J_LB >= 0.076734724608 > 7673472/10^8.
               - Primal feasibility (both W_8 and W_BT pointwise on all 9,427
                 nonzero cells, exact row/col sums == 1/2, p00 >= 0.1127402195896939):
                 * Claim-4 Taylor UB: J_UB_tay <= 0.076735462126 (gap <= 7.37517e-7).
                 * Upgraded Row-Balance Log Cancellation UB (8-term atanh + explicit
                   tail on 10^-27 outward grid): J_UB_rb <= 0.076735409325008062
                   (gap <= 6.84717e-7, closing >= 96.916% of excess gain, HL share
                   in (0.21671%, 0.22361%)).
    * Suite 4: Pure-Fraction C-sensitivity enclosures (both Taylor and Row-Balance
               UB) for C in {8, 4, 2, 1}; rational coefficient check for 1/(960 C^2);
               row-constraint failure 8*ln(32/31) < 1/2 of the frozen bulk strip;
               necessity counterexample W(t, u) = 1/(t*u) achieving HL benchmark;
               strict elevation above bulk at the 4 certified C and strict separation.
  - Float routines (explicitly labeled): used solely to propose primal/dual witnesses
    prior to independent exact pure-Fraction certification, and for one non-certifying
    sanity check of Claims 1-4 in Suite 3.
"""

from collections import deque
from fractions import Fraction
import math
import time

ASSERTS = 0


def check(cond, msg=""):
    global ASSERTS
    ASSERTS += 1
    if not cond:
        raise AssertionError(f"Check #{ASSERTS} failed: {msg}")


def sum_fracs(items):
    """Exact binary-tree pairwise summation of Fractions (mathematically identical to sum)."""
    arr = list(items)
    if not arr:
        return Fraction(0)
    while len(arr) > 1:
        nxt = []
        n = len(arr)
        for i in range(0, n - 1, 2):
            nxt.append(arr[i] + arr[i + 1])
        if n & 1:
            nxt.append(arr[-1])
        arr = nxt
    return arr[0]


def frac_str_lo(q, digits=10):
    """Exact floor (outward lower) decimal string of nonnegative Fraction q."""
    check(q >= 0, "frac_str_lo expects q >= 0")
    scale = 10**digits
    val = (q.numerator * scale) // q.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def frac_str_hi(q, digits=10):
    """Exact ceil (outward upper) decimal string of nonnegative Fraction q."""
    check(q >= 0, "frac_str_hi expects q >= 0")
    scale = 10**digits
    val = (q.numerator * scale + q.denominator - 1) // q.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def _as_exact_rational(r, fn_name):
    """Accept strictly exact int (excluding bool) or Fraction and convert to Fraction (B19-T4-1)."""
    check(
        isinstance(r, Fraction) or (isinstance(r, int) and not isinstance(r, bool)),
        f"{fn_name} requires exact int or Fraction, got {type(r).__name__}",
    )
    return r if isinstance(r, Fraction) else Fraction(r)


def _check_nonneg_int_terms(terms, fn_name):
    """Reject bool, non-int, or negative term counts before early returns or loops (B19-T4-1)."""
    check(
        isinstance(terms, int) and not isinstance(terms, bool) and terms >= 0,
        f"{fn_name} requires nonnegative int terms, got {terms!r}",
    )


def ln_lo_frac(r, terms=12):
    """Exact pure-Fraction lower bound on ln(r) for exact int/Fraction r > 1 and nonnegative int terms."""
    r = _as_exact_rational(r, "ln_lo_frac")
    _check_nonneg_int_terms(terms, "ln_lo_frac")
    check(r > 1, "ln_lo_frac requires r > 1")
    y = (r - 1) / (r + 1)
    y2 = y * y
    acc = Fraction(0)
    yp = y
    for k in range(terms):
        acc += 2 * yp / (2 * k + 1)
        yp *= y2
    return acc


def ln_hi_frac(r, terms=12):
    """Exact pure-Fraction upper bound on ln(r) for exact int/Fraction r >= 1 and nonnegative int terms."""
    r = _as_exact_rational(r, "ln_hi_frac")
    _check_nonneg_int_terms(terms, "ln_hi_frac")
    check(r >= 1, "ln_hi_frac requires r >= 1")
    if r == 1:
        return Fraction(0)
    k = 0
    rr = r
    while rr > 2:
        rr /= 2
        k += 1
    y = (rr - 1) / (rr + 1)
    y2 = y * y
    acc = Fraction(0)
    yp = y
    for j in range(terms):
        acc += 2 * yp / (2 * j + 1)
        yp *= y2
    acc += 2 * yp / ((2 * terms + 1) * (1 - y2))
    if k > 0:
        acc += k * ln_hi_frac(Fraction(2), terms=max(terms, 15))
    return acc


def atanh_ln_bracket_8(r):
    """
    Exact pure-Fraction 8-term atanh bracket (lo, hi) for ln(r), exact int/Fraction r > 1:
      z = (r - 1)/(r + 1),
      lo = sum_{k=0}^7 2 z^(2k+1) / (2k+1) < ln(r),
      hi = lo + 2 z^17 / (17 (1 - z^2)) > ln(r).
    """
    r = _as_exact_rational(r, "atanh_ln_bracket_8")
    check(r > 1, "atanh_ln_bracket_8 requires r > 1")
    z = (r - 1) / (r + 1)
    z2 = z * z
    acc = Fraction(0)
    zp = z
    for k in range(8):
        acc += Fraction(2, 2 * k + 1) * zp
        zp *= z2
    rem = (2 * zp) / (17 * (1 - z2))
    return acc, acc + rem


def g2_int_num(xn, rn):
    """Exact integer numerator of 12 * D^4 * G2(xn/D; rn/D) for (r^2 - s^2)_+."""
    if xn <= -rn:
        return 0
    if xn >= rn:
        return 16 * rn * rn * rn * xn
    r2 = rn * rn
    x2 = xn * xn
    return 3 * r2 * r2 + 8 * r2 * rn * xn + 6 * r2 * x2 - x2 * x2


def tri_xsec_int_num(mid_n, h_n, rn):
    """Independent exact integer numerator of 12 * D^4 * int (h - |x - mid|)_+ (r^2 - x^2)_+ dx."""
    r2 = rn * rn
    tot = 0
    for l_end, r_end, slope, const in (
        (mid_n - h_n, mid_n, 1, h_n - mid_n),
        (mid_n, mid_n + h_n, -1, mid_n + h_n),
    ):
        lo = -rn if -rn > l_end else l_end
        hi = rn if rn < r_end else r_end
        if hi <= lo:
            continue
        lo2, hi2 = lo * lo, hi * hi
        lo3, hi3 = lo2 * lo, hi2 * hi
        lo4, hi4 = lo2 * lo2, hi2 * hi2
        tot += (
            12 * const * r2 * (hi - lo)
            + 6 * slope * r2 * (hi2 - lo2)
            - 4 * const * (hi3 - lo3)
            - 3 * slope * (hi4 - lo4)
        )
    return tot


# ============================================================================
# SUITE 1: Part I(A) - Unconditional Pi_4, Sharp M=5 Witness & K=3 Corner
# ============================================================================
def suite_1():
    print("[Suite 1] Part I(A): Unconditional Pi_4 Bounds, M=5 Witness & K=3 CRT Corner")

    ln2_lo = ln_lo_frac(Fraction(2), terms=15)
    ln2_hi = ln_hi_frac(Fraction(2), terms=15)

    # 1A. [FINITE GRID SPOT-CHECK] Analytic identity sum_{i!=j} X_j 1_{X_i>0} = T(S-1) on {0,1/2,3/4,1}^M
    vals = (Fraction(0), Fraction(1, 2), Fraction(3, 4), Fraction(1))
    id_checks = 0
    for m_dim in (2, 3, 4):
        for idx in range(4**m_dim):
            vec = []
            tmp = idx
            for _ in range(m_dim):
                vec.append(vals[tmp & 3])
                tmp >>= 2
            lhs = sum(
                vec[j] for i in range(m_dim) for j in range(m_dim) if i != j and vec[i] > 0
            )
            t_sum = sum(vec, Fraction(0))
            s_cnt = sum(1 for x in vec if x > 0)
            check(lhs == t_sum * (s_cnt - 1), f"T(S-1) spot-check failed for {vec}")
            if s_cnt <= m_dim - 1:
                check(t_sum * (s_cnt - (m_dim - 1)) <= 0)
            else:
                check(t_sum * (s_cnt - (m_dim - 1)) == t_sum <= m_dim)
            id_checks += 1

    # 1B. [EXACT FRACTION] Sign flip of (M-1)*ln(2) - (M-2) at M=4 (K=3) vs M=5 (K=4)
    check(2 * ln2_lo - 1 > 1 - ln2_lo, "2ln2 - 1 > 1 - ln2 failed")
    p3_lb = (2 * ln2_lo - 1) / 2
    check(p3_lb > Fraction(19314718, 10**8), "M=3 P(S=3) threshold")

    et4_lo = 6 * ln2_lo - 4
    p4_lo = (3 * ln2_lo - 2) / 2
    check(et4_lo > Fraction(15888308, 10**8), "6ln2 - 4 lower bound failed")
    check(p4_lo > Fraction(3972077, 10**8), "(3ln2 - 2)/2 lower bound failed")
    check(3 * ln2_hi - 2 < 1 - ln2_hi, "naive union bound comparison")

    m5_hi = 4 * ln2_hi - 3
    check(m5_hi < Fraction(-227411, 10**6) < 0, "4ln2 - 3 < 0 sign flip failed")

    # 1C. [EXACT FRACTION] Constructive M=5 pairwise-independent law for Pi_4 alone (M3):
    #     P(S=4) = (20 l^2 - 5 l)/8, P(S=2) = (15 l - 20 l^2)/4, P(S=0) = (8 + 20 l^2 - 25 l)/8, P(S=5)=0
    #     Exact degree-2 polynomial identities verified at 3 distinct rationals (uniquely determines all reals)
    for ell_q in (Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)):
        p4_q = (20 * ell_q * ell_q - 5 * ell_q) / 8
        p2_q = (15 * ell_q - 20 * ell_q * ell_q) / 4
        p0_q = (8 + 20 * ell_q * ell_q - 25 * ell_q) / 8
        check(p4_q + p2_q + p0_q == 1, "M=5 sum != 1")
        check(4 * p4_q + 2 * p2_q == 5 * ell_q, "M=5 E[S] != 5*ell")
        check(12 * p4_q + 2 * p2_q == 20 * ell_q * ell_q, "M=5 E[S(S-1)] != 20*ell^2")
    # Strict positivity of p0 for all real ell via negative discriminant: (-25)^2 - 4*20*8 = -15 < 0
    check((-25) ** 2 - 4 * 20 * 8 == -15 < 0, "M=5 p0 discriminant")
    # Monotonicity regions at ell = ln 2 in (5/8, 3/4): p4 inc, p2 dec, p0 inc
    check(Fraction(5, 8) < ln2_lo < ln2_hi < Fraction(3, 4), "ln2 outside (5/8, 3/4)")
    m5_p4_lo = (20 * ln2_lo * ln2_lo - 5 * ln2_lo) / 8
    m5_p4_hi = (20 * ln2_hi * ln2_hi - 5 * ln2_hi) / 8
    m5_p2_lo = (15 * ln2_hi - 20 * ln2_hi * ln2_hi) / 4
    m5_p2_hi = (15 * ln2_lo - 20 * ln2_lo * ln2_lo) / 4
    m5_p0_lo = (8 + 20 * ln2_lo * ln2_lo - 25 * ln2_lo) / 8
    m5_p0_hi = (8 + 20 * ln2_hi * ln2_hi - 25 * ln2_hi) / 8
    check(m5_p4_lo > Fraction(767915, 10**6) and m5_p4_hi < Fraction(767916, 10**6))
    check(m5_p2_lo > Fraction(197036, 10**6) and m5_p2_hi < Fraction(197037, 10**6))
    check(m5_p0_lo > Fraction(35047, 10**6) and m5_p0_hi < Fraction(35048, 10**6))
    check(m5_p4_lo + m5_p2_lo + m5_p0_lo <= 1 <= m5_p4_hi + m5_p2_hi + m5_p0_hi)

    # 1D. [FINITE GRID SPOT-CHECK + EXACT FRACTION] Theorem I.1(b): K=3 CRT corner mass c0_lo
    lam = Fraction(16, 17)
    eps = Fraction(3, 2000)
    gam = Fraction(1, 125)
    pts_q = [Fraction(0)] + [Fraction(1, 2) + Fraction(i, 40) for i in range(21)]
    for t2 in pts_q:
        for t3 in pts_q:
            in_lo = 1 if (Fraction(1, 2) <= t2 <= Fraction(1, 2) + eps + gam) else 0
            in_om = 1 if (t2 >= Fraction(1, 2) and t3 >= Fraction(1, 2) and t2 + t3 > 1 + eps + gam) else 0
            rhs = (
                lam
                + (t2 - lam if t2 > lam else Fraction(0))
                + (t3 - lam if t3 > lam else Fraction(0))
                + (1 + eps + gam - lam) * in_lo
                + (2 - lam) * in_om
            )
            check(t2 + t3 <= rhs, f"closed corner spot-check failed at ({t2},{t3})")

    val_16ln_hi = 16 * ln_hi_frac(Fraction(17, 16), terms=12)
    check(val_16ln_hi < Fraction(9699940, 10**7) < 1)
    a_val = 1 - eps
    eta = eps + gam
    lhs_lo = ln_lo_frac(1 / a_val, terms=15)
    f_a_hi = ln_hi_frac(a_val / (a_val + lam - 1), terms=15) - (1 - lam) / a_val
    col_lo_hi = 8 * eps * (1 / (a_val - Fraction(1, 2)) - 1 / (a_val - Fraction(1, 2) + eta))
    c0_lo = ((1 - lam) * lhs_lo - 16 * eps * f_a_hi - (1 + eta - lam) * col_lo_hi) / (2 - lam)
    check(c0_lo > Fraction(13397415651014733, 10**21), "c0_lo tightened gate failed")

    # Exact Bathtub lower bound under Pi_4 alone: P(a>0, b>0) >= ln(2 / (2 - ln 2)) > 0.425525
    r_bt_lo = Fraction(2) / (2 - ln2_lo)
    p2_bt_lo = ln_lo_frac(r_bt_lo, terms=12)
    check(p2_bt_lo > Fraction(425525, 10**6))

    # 1E. [EXACT FRACTION] B19-T4-1 log helper guards & 5 regression cases (exact int/Fraction & nonneg int terms)
    ln5_hi_int = ln_hi_frac(5)
    check(
        isinstance(ln5_hi_int, Fraction)
        and ln5_hi_int == ln_hi_frac(Fraction(5))
        and ln5_hi_int > Fraction(1609437912434100374, 10**18)
        and ln5_hi_int > ln_lo_frac(5, terms=30),
        "B19-T4-1 ln_hi_frac(5) integer regression failed",
    )
    ln2_hi_int15 = ln_hi_frac(2, terms=15)
    check(
        isinstance(ln2_hi_int15, Fraction)
        and ln2_hi_int15 == ln2_hi
        and ln2_hi_int15 > Fraction(693147180559945309, 10**18)
        and ln2_hi_int15 > ln_lo_frac(2, terms=15),
        "B19-T4-1 ln_hi_frac(2, terms=15) integer regression failed",
    )
    ln4_lo_int32 = ln_lo_frac(4, terms=32)
    check(
        isinstance(ln4_lo_int32, Fraction)
        and ln4_lo_int32 == ln_lo_frac(Fraction(4), terms=32)
        and ln4_lo_int32 < 2 * ln2_hi
        and ln4_lo_int32 < Fraction(1386294361119890619, 10**18),
        "B19-T4-1 ln_lo_frac(4, terms=32) integer regression failed",
    )
    b56_lo, b56_hi = atanh_ln_bracket_8(2**56)
    check(
        isinstance(b56_lo, Fraction)
        and isinstance(b56_hi, Fraction)
        and (b56_lo, b56_hi) == atanh_ln_bracket_8(Fraction(2**56))
        and b56_lo < 56 * ln2_lo < 56 * ln2_hi < b56_hi,
        "B19-T4-1 atanh_ln_bracket_8(2**56) integer regression failed",
    )
    check(
        ln_lo_frac(2, terms=0) == Fraction(0)
        and ln_hi_frac(2, terms=0) == Fraction(3, 4)
        and ln_hi_frac(1, terms=0) == Fraction(0),
        "B19-T4-1 terms=0 boundary check failed",
    )
    for bad_call, bad_label in (
        (lambda: ln_hi_frac(Fraction(2), terms=-1), "ln_hi_frac(2, terms=-1)"),
        (lambda: ln_hi_frac(Fraction(1), terms=-1), "ln_hi_frac(1, terms=-1)"),
        (lambda: ln_lo_frac(Fraction(2), terms=-1), "ln_lo_frac(2, terms=-1)"),
        (lambda: ln_hi_frac(Fraction(2), terms=1.5), "ln_hi_frac(2, terms=1.5)"),
        (lambda: ln_hi_frac(2.0), "ln_hi_frac(2.0)"),
        (lambda: ln_lo_frac(True), "ln_lo_frac(True)"),
        (lambda: atanh_ln_bracket_8(2.0), "atanh_ln_bracket_8(2.0)"),
    ):
        rejected = False
        try:
            bad_call()
        except AssertionError:
            rejected = True
        check(rejected, f"B19-T4-1 failed to reject {bad_label}")

    print(
        f"  [EXACT FRACTION] {id_checks} T(S-1) spot-checks; K=3: E[T*1_(S=4)]>={frac_str_lo(et4_lo, 8)}, "
        f"P(S=4)>={frac_str_lo(p4_lo, 8)}; K=4: 4ln2-3<=-{frac_str_lo(-m5_hi, 6)}"
    )
    print(
        f"  [EXACT FRACTION] M=5 pairwise-indep law (P(S=5)=0): "
        f"P4 in [{frac_str_lo(m5_p4_lo, 4)},{frac_str_hi(m5_p4_hi, 4)}], "
        f"P2 in [{frac_str_lo(m5_p2_lo, 4)},{frac_str_hi(m5_p2_hi, 4)}], "
        f"P0 in [{frac_str_lo(m5_p0_lo, 4)},{frac_str_hi(m5_p0_hi, 4)}]"
    )
    print(
        f"  [EXACT FRACTION] K=3 corner c0_lo>={frac_str_lo(c0_lo * 10**5, 16)}e-5; "
        f"Pi_4 pairwise P(a,b>0)>={frac_str_lo(p2_bt_lo, 6)}"
    )
    print("  Suite 1 PASS")


# ============================================================================
# SUITE 2: Part I(B) - 5-Orbit Wall, Mixed Triples, Shift Obstruction & K>=4
# ============================================================================
def certify_wall_law(c_frac, name, expect_4xy=False):
    """Certify pi_wall^(3)(c), indexed pi_wall^(K)(c), and S_K-null witness in pure Fraction."""
    check(Fraction(1, 2) < c_frac < Fraction(2, 3), f"{name}: c must lie in (1/2, 2/3)")
    q1_lo = ln_lo_frac(2 * c_frac, terms=15)
    q1_hi = ln_hi_frac(2 * c_frac, terms=15)
    q2_lo = ln_lo_frac(1 / c_frac, terms=15)
    q2_hi = ln_hi_frac(1 / c_frac, terms=15)
    ln2_lo = ln_lo_frac(Fraction(2), terms=15)
    ln2_hi = ln_hi_frac(Fraction(2), terms=15)
    # Interval consistency check for q1 + q2 == ln 2
    check(q1_lo + q2_lo <= ln2_hi and ln2_lo <= q1_hi + q2_hi)

    # Exact rational brackets for orbit weights A, B, C, D, E
    a_lo = (q1_lo * q1_lo) / (2 * c_frac - 1)
    a_hi = (q1_hi * q1_hi) / (2 * c_frac - 1)
    b_lo = (q2_lo * q2_lo) / (1 - c_frac)
    b_hi = (q2_hi * q2_hi) / (1 - c_frac)
    c_lo = 4 * (q1_lo - a_hi)
    c_hi = 4 * (q1_hi - a_lo)
    d_lo = 4 * q2_lo - 3 * b_hi
    d_hi = 4 * q2_hi - 3 * b_lo
    e_lo = 1 - 4 * ln2_hi + 3 * a_lo + 2 * b_lo
    e_hi = 1 - 4 * ln2_lo + 3 * a_hi + 2 * b_hi

    check(a_lo > 0 and b_lo > 0 and c_lo > 0 and d_lo > 0 and e_lo > 0, f"{name}: weight <= 0")
    # Interval consistency checks confirming the analytic normalization & Pi_4 atom identities
    sum_lo = a_lo + b_lo + c_lo + d_lo + e_lo
    sum_hi = a_hi + b_hi + c_hi + d_hi + e_hi
    check(sum_lo <= 1 <= sum_hi and sum_hi - sum_lo < Fraction(1, 10**12), f"{name}: sum consistency")

    m1_lo, m1_hi = (c_frac - Fraction(1, 2)) / q1_hi, (c_frac - Fraction(1, 2)) / q1_lo
    m2_lo, m2_hi = (1 - c_frac) / q2_hi, (1 - c_frac) / q2_lo
    atom_lo = (b_lo / 4) * m2_lo + (c_lo / 4) * m1_lo + (d_lo / 4) * m2_lo
    atom_hi = (b_hi / 4) * m2_hi + (c_hi / 4) * m1_hi + (d_hi / 4) * m2_hi
    check(atom_lo <= (1 - ln2_lo) / 2 and (1 - ln2_hi) / 2 <= atom_hi and atom_hi - atom_lo < Fraction(1, 10**11))

    # M1: 5-coordinate shift-consistency obstruction: E[X_4 1_{X_0 in H}] >= 3 B m_2 / 4 = 3 q_2 / 4 > q_2 / 2
    shift_lb = (3 * b_lo * m2_lo) / 4
    shift_ub = (3 * b_hi * m2_hi) / 4
    check(shift_lb <= (3 * q2_hi) / 4 and (3 * q2_lo) / 4 <= shift_ub, f"{name}: 3Bm2/4 != 3q2/4")
    check(shift_lb > q2_hi / 2 and shift_lb - q2_hi / 2 > q2_lo / 5, f"{name}: shift obstruction failed")

    # Exact rational 2D Selberg, 1D BT, and xy*rho constants
    c2_i1 = (2 * c_frac - 1) / (c_frac * c_frac)
    c2_i2 = Fraction(1) / (2 * (1 - c_frac))
    c2_max = c2_i1 if c2_i1 >= c2_i2 else c2_i2
    bt_max = Fraction(1) / (2 * c_frac)
    xy_i1 = Fraction(1) / (2 * c_frac - 1)
    xy_i2 = c2_i2
    check(c2_max < Fraction(8), f"{name}: 2D Selberg cap >= 8")
    check(bt_max < Fraction(1) < Fraction(2), f"{name}: 1D BT cap >= 1")
    if expect_4xy:
        check(xy_i1 <= Fraction(4) and xy_i2 <= Fraction(4), f"{name}: 4/(xy) violated")
    else:
        # For c < 5/8, 1/(2c-1) > 4 on I1^2 (M2)
        check(xy_i1 > Fraction(4), f"{name}: expected xy*rho > 4 on I1^2 for c < 5/8")

    # Core 3D Selberg cap on {x + y + z > 2} (strictly 3 core coordinates) and uniform all-dimension cap
    check(3 * c_frac < Fraction(2), f"{name}: 3c >= 2")
    check(4 * c_frac < Fraction(3), f"{name}: 4c >= 3")
    c3_core_lo = Fraction(1) / (4 * (1 - c_frac) * q2_hi)
    c3_core_hi = Fraction(1) / (4 * (1 - c_frac) * q2_lo)
    c_all_hi = c2_max if c2_max >= c3_core_hi else c3_core_hi
    check(c3_core_hi < Fraction(48) < Fraction(96), f"{name}: core C3 >= 48")
    check(c_all_hi < Fraction(145, 100), f"{name}: C_all >= 1.45")

    # [FINITE RATIONAL GRID SPOT-CHECKS] 2D, core-3D, and BOTH low-block & high-block mixed triples
    # Use open-endpoint grid inside (1/2, 1) when checking 4/((1-x)(1-y)) so (1-x)(1-y) > 0 (M2)
    grid_i1 = [Fraction(1, 2) + (c_frac - Fraction(1, 2)) * Fraction(k, 8) for k in range(1, 9)]
    grid_i2_open = [c_frac + (1 - c_frac) * Fraction(k, 9) for k in range(1, 9)]
    grid_i2 = grid_i2_open + [Fraction(1)]
    for x in grid_i1:
        for y in grid_i1:
            rho2 = Fraction(1) / ((2 * c_frac - 1) * x * y)
            check(rho2 * (x + y - 1) ** 2 <= c2_i1 < 8)
            if x != y:
                check(rho2 * min(x, y) * abs(x - y) <= bt_max < 2)
            if expect_4xy:
                check(rho2 * x * y <= 4 and rho2 * (1 - x) * (1 - y) < 4)
    for x in grid_i2_open:
        for y in grid_i2_open:
            rho2 = Fraction(1) / (2 * (1 - c_frac) * x * y)
            check(rho2 * (x + y - 1) ** 2 <= c2_i2 < 8)
            if x != y:
                check(rho2 * min(x, y) * abs(x - y) <= Fraction(1, 2) < 2)
            if expect_4xy:
                check(rho2 * x * y <= 4 and rho2 * (1 - x) * (1 - y) < 4)
    # Core 3D on I2^3
    for x in grid_i2:
        for y in grid_i2:
            for z in grid_i2:
                s3 = x + y + z - 2
                if s3 > 0:
                    check(c3_core_hi * (s3**3) / (x * y * z) <= c3_core_hi < 48)
    # Mixed K>=4 low-block triple I1^2 x (1/2, 1]: bounded by (2c-1)^2 / c^2 < 1
    mixed_lo_3d = ((2 * c_frac - 1) ** 2) / (c_frac * c_frac)
    check(mixed_lo_3d < Fraction(1))
    for x in grid_i1[::2]:
        for y in grid_i1[::2]:
            for z in grid_i2[::2]:
                s3 = x + y + z - 2
                if s3 > 0:
                    val = (Fraction(1) / ((2 * c_frac - 1) * x * y * z)) * (s3**3)
                    check(val <= mixed_lo_3d < 1)
    # Mixed K>=4 high-block triple I2^2 x (1/2, 1]: supremum is C_2 = 1/(2(1-c)) (M2!)
    for x in grid_i2[::2]:
        for y in grid_i2[::2]:
            for z in (grid_i1[3], grid_i2[3], Fraction(1)):
                s3 = x + y + z - 2
                if s3 > 0:
                    val = (Fraction(1) / (2 * (1 - c_frac) * x * y * z)) * (s3**3)
                    check(val <= c2_i2 <= c_all_hi < 48)

    # Product-orbit positive conditional variances on I1^3 and {t1=0, t2,t3 in I2} (M5)
    var1_lo = (c_frac * c_frac - Fraction(1, 4)) / (2 * q1_hi) - m1_hi * m1_hi
    var2_lo = (1 - c_frac * c_frac) / (2 * q2_hi) - m2_hi * m2_hi
    check(var1_lo > 0 and var2_lo > 0, f"{name}: product-orbit conditional variance <= 0")

    return {
        "A": (a_lo, a_hi),
        "B": (b_lo, b_hi),
        "C": (c_lo, c_hi),
        "D": (d_lo, d_hi),
        "E": (e_lo, e_hi),
        "C2": c2_max,
        "BT": bt_max,
        "XY": max(xy_i1, xy_i2),
        "C3_core": (c3_core_lo, c3_core_hi),
        "C_all_hi": c_all_hi,
        "margin_3": 2 - 3 * c_frac,
        "margin_4": 3 - 4 * c_frac,
        "shift_lb": shift_lb,
        "var1_lo": var1_lo,
        "var2_lo": var2_lo,
    }


def suite_2():
    print("[Suite 2] Part I(B): 5-Orbit Wall, Mixed Triples, Shift Obstruction & K>=4")

    # 2A. [EXACT FRACTION] Admissible interval [c_min, c_max] + analytic E'(c) < 0 spot-checks (N2)
    c_lo_1 = Fraction(545605, 10**6)
    c_hi_1 = Fraction(545606, 10**6)
    check(4 * (1 - c_lo_1) < 3 * ln_lo_frac(1 / c_lo_1, terms=15))
    check(4 * (1 - c_hi_1) > 3 * ln_hi_frac(1 / c_hi_1, terms=15))

    ln2_lo = ln_lo_frac(Fraction(2), terms=15)
    ln2_hi = ln_hi_frac(Fraction(2), terms=15)
    c_lo_2 = Fraction(627826, 10**6)
    c_hi_2 = Fraction(627827, 10**6)
    e_at_lo2 = (
        1
        - 4 * ln2_hi
        + 3 * (ln_lo_frac(2 * c_lo_2, terms=15) ** 2) / (2 * c_lo_2 - 1)
        + 2 * (ln_lo_frac(1 / c_lo_2, terms=15) ** 2) / (1 - c_lo_2)
    )
    e_at_hi2 = (
        1
        - 4 * ln2_lo
        + 3 * (ln_hi_frac(2 * c_hi_2, terms=15) ** 2) / (2 * c_hi_2 - 1)
        + 2 * (ln_hi_frac(1 / c_hi_2, terms=15) ** 2) / (1 - c_hi_2)
    )
    check(e_at_lo2 > 0 and e_at_hi2 < 0, "c_max enclosure failed")

    # Analytic derivative spot-check: c^2 E'(c) = 6 z(1-z) - 2 + 2(1-w)^2 < 3/2 - 2 + 2(1-c)^2 < 0
    for c_test in (Fraction(11, 20), Fraction(14, 25), Fraction(3, 5), Fraction(5, 8)):
        w_lo = c_test * ln_lo_frac(1 / c_test, terms=12) / (1 - c_test)
        w_hi = c_test * ln_hi_frac(1 / c_test, terms=12) / (1 - c_test)
        check(c_test < w_lo and w_hi < 1, "c < w < 1 check")
        check(Fraction(3, 2) - 2 + 2 * (1 - c_test) ** 2 < 0, "c^2 E'(c) analytic upper bound < 0")

    # 2B. [EXACT FRACTION] Canonical witnesses c = 14/25, c = 5/8, plus tighter c = 273/500 (N2)
    r1 = certify_wall_law(Fraction(14, 25), "c=14/25", expect_4xy=False)
    r2 = certify_wall_law(Fraction(5, 8), "c=5/8", expect_4xy=True)
    r3 = certify_wall_law(Fraction(273, 500), "c=273/500", expect_4xy=False)

    # Tight regression gates matching every advertised digit
    check(Fraction(107028, 10**6) < r1["A"][0] and r1["A"][1] < Fraction(107029, 10**6))
    check(Fraction(764067, 10**6) < r1["B"][0] and r1["B"][1] < Fraction(764068, 10**6))
    check(Fraction(25201, 10**6) < r1["C"][0] and r1["C"][1] < Fraction(25202, 10**6))
    check(Fraction(27072, 10**6) < r1["D"][0] and r1["D"][1] < Fraction(27073, 10**6))
    check(Fraction(76630, 10**6) < r1["E"][0] and r1["E"][1] < Fraction(76631, 10**6))
    check(r1["C2"] == Fraction(25, 22) and r1["BT"] == Fraction(25, 28))
    check(r1["XY"] == Fraction(25, 3) > Fraction(4))
    check(Fraction(97993048, 10**8) < r1["C3_core"][0] and r1["C3_core"][1] < Fraction(97993049, 10**8))
    check(r1["C_all_hi"] == Fraction(25, 22))
    check(Fraction(199172, 10**6) < r2["A"][0] and r2["A"][1] < Fraction(199173, 10**6))
    check(Fraction(589075, 10**6) < r2["B"][0] and r2["B"][1] < Fraction(589076, 10**6))
    check(Fraction(95885, 10**6) < r2["C"][0] and r2["C"][1] < Fraction(95886, 10**6))
    check(Fraction(112787, 10**6) < r2["D"][0] and r2["D"][1] < Fraction(112788, 10**6))
    check(Fraction(3079, 10**6) < r2["E"][0] and r2["E"][1] < Fraction(3080, 10**6))
    check(r2["C2"] == Fraction(4, 3) and r2["BT"] == Fraction(4, 5) and r2["XY"] == Fraction(4))
    check(Fraction(141842876, 10**8) < r2["C3_core"][0] and r2["C3_core"][1] < Fraction(141842877, 10**8))
    check(Fraction(84194, 10**6) < r3["A"][0] and r3["A"][1] < Fraction(84195, 10**6))
    check(Fraction(806585, 10**6) < r3["B"][0] and r3["B"][1] < Fraction(806586, 10**6))
    check(Fraction(15264, 10**6) < r3["C"][0] and r3["C"][1] < Fraction(15265, 10**6))
    check(Fraction(787, 10**6) < r3["D"][0] and r3["D"][1] < Fraction(788, 10**6))
    check(Fraction(93167, 10**6) < r3["E"][0] and r3["E"][1] < Fraction(93168, 10**6))
    check(r3["C2"] == Fraction(250, 227) < r1["C2"] and r3["BT"] == Fraction(250, 273) and r3["XY"] == Fraction(250, 23))
    check(Fraction(90997811, 10**8) < r3["C3_core"][0] and r3["C3_core"][1] < Fraction(90997812, 10**8))

    # M2 / B15-T4-4: Codex's exact mixed high-block triple witness at c = 14/25, x = 999/1000 < 1 (ratio > 1)
    x_wit = Fraction(999, 1000)
    check(Fraction(14, 25) < x_wit < 1)
    mix_wit = Fraction(25, 22) * ((3 * x_wit - 2) ** 3) / (x_wit**3)
    check(mix_wit == Fraction(24775674325, 21934065978) and mix_wit > 1, "M2 mixed triple witness")

    # M5: Deterministic counterexample to S_3 subset I_2^3 at c = 14/25
    pt_s3 = (Fraction(55, 100), Fraction(9, 10), Fraction(9, 10))
    check(all(v > Fraction(1, 2) for v in pt_s3) and sum(pt_s3) >= 2 and pt_s3[0] < Fraction(14, 25))

    # M3: Separate witnesses check for K >= 4:
    #  (i) Indexed pi_wall^(K)(c) on (t1,t2,t3,u) x (t4..tK): positive all-pos mass A * l^(K-3) > 0,
    #      positive S_K mass from orbit B (u=0, t1,t2,t3 in I2, t4..tK near 1), u=0 on F_delta (0<delta<2-3c)
    for k_dim in (3, 4, 5):
        all_pos_lo = r1["A"][0] * (ln2_lo ** (k_dim - 3))
        check(all_pos_lo > 0, f"pi_wall^(K={k_dim}) all-positive mass <= 0")
        # B19-T4-2: On all-positive topological support, core (t1,t2,t3,u) in [1/2, c]^4 and
        # independent (t4..tK) in [1/2, 1]^(K-3) (in standard order (t1..tK, u)), giving
        # sum_{i=1}^K t_i <= 3c + (K-3) = (K-1) - (2 - 3c)
        check(3 * Fraction(14, 25) + (k_dim - 3) == (k_dim - 1) - Fraction(8, 25) < k_dim - 1)
    # B19-T4-2 regression at K=4, c=14/25 in standard order (t1, t2, t3, t4, u):
    pt_std_k4 = (Fraction(11, 20), Fraction(11, 20), Fraction(11, 20), Fraction(9, 10), Fraction(11, 20))
    t_core_u = (pt_std_k4[0], pt_std_k4[1], pt_std_k4[2], pt_std_k4[4])
    t4_indep = pt_std_k4[3]
    check(
        all(Fraction(1, 2) < v < Fraction(14, 25) for v in t_core_u)
        and Fraction(14, 25) < t4_indep < Fraction(1)
        and sum(pt_std_k4[:4]) == Fraction(51, 20) < Fraction(3),
        "B19-T4-2 K=4 standard-order coordinate placement check failed",
    )
    # (ii) Separate S_K-null witness on (t1,t2,t3,t4) x (t5..tK, u) for K >= 4:
    #      On all-positive core topological support, core (t1,t2,t3,t4) in [1/2, c]^4 and
    #      independent (t5..tK) in [1/2, 1]^(K-4) (with u in [1/2, 1]), giving
    #      sum_{i=1}^K t_i <= 4c + (K-4) = (K-1) - (3 - 4c) < K-1
    for k_dim in (4, 5, 6):
        check(4 * Fraction(14, 25) + (k_dim - 4) == (k_dim - 1) - Fraction(19, 25) < k_dim - 1)
        check(4 * Fraction(5, 8) + (k_dim - 4) == (k_dim - 1) - Fraction(1, 2) < k_dim - 1)

    # 2C. [EXACT FRACTION] t1=1 2-of-3 slice threshold C_slice in (0.908759, 0.908760) < 1
    cs_lo = Fraction(908759, 10**6)
    cs_hi = Fraction(908760, 10**6)
    check(cs_lo * ln_hi_frac(1 + Fraction(2, 3) / cs_lo, terms=15) < Fraction(1, 2))
    check(cs_hi * ln_lo_frac(1 + Fraction(2, 3) / cs_hi, terms=15) > Fraction(1, 2))
    check(ln_lo_frac(Fraction(5, 3), terms=15) > Fraction(1, 2))

    # 2D. [FINITE RATIONAL GRID SPOT-CHECK] Product-extension monotonicity for BOTH d=4 AND d=5 (N4)
    g_pts = (Fraction(55, 100), Fraction(7, 10), Fraction(85, 100), Fraction(1))
    ext4_checks = 0
    for x1 in g_pts:
        for x2 in g_pts:
            for x3 in g_pts:
                for x4 in g_pts:
                    b4 = x1 + x2 + x3 + x4 - 3
                    if b4 > 0:
                        a3 = x1 + x2 + x3 - 2
                        a2 = x1 + x2 - 1
                        check(a3 > 0 and a2 > 0)
                        check((b4**4) / (x1 * x2 * x3 * x4) <= (a3**3) / (x1 * x2 * x3))
                        check((b4**4) / (x1 * x2 * x3 * x4) <= (a2**2) / (x1 * x2))
                        ext4_checks += 1
    ext5_checks = 0
    for x1 in g_pts:
        for x2 in g_pts:
            for x3 in g_pts:
                for x4 in g_pts:
                    for x5 in g_pts:
                        b5 = x1 + x2 + x3 + x4 + x5 - 4
                        if b5 > 0:
                            a3 = x1 + x2 + x3 - 2
                            a2 = x1 + x2 - 1
                            check(a3 > 0 and a2 > 0)
                            check((b5**5) / (x1 * x2 * x3 * x4 * x5) <= (a3**3) / (x1 * x2 * x3))
                            check((b5**5) / (x1 * x2 * x3 * x4 * x5) <= (a2**2) / (x1 * x2))
                            ext5_checks += 1
    check(ext4_checks > 0 and ext5_checks > 0)

    print(
        f"  [EXACT FRACTION] c in (0.545605, 0.627827); C_slice in (0.908759, 0.908760) < 1; "
        f"ext spot-checks: d=4 ({ext4_checks}), d=5 ({ext5_checks})"
    )
    print(
        f"  [EXACT FRACTION] c=14/25: C2=25/22, BT=25/28, XY=25/3(>4), "
        f"C3_core in [{frac_str_lo(r1['C3_core'][0], 8)}, {frac_str_hi(r1['C3_core'][1], 8)}], "
        f"C_all=25/22; mix_wit={mix_wit.numerator}/{mix_wit.denominator}>1"
    )
    print(
        f"  [EXACT FRACTION] c=5/8: C2=4/3, BT=4/5, XY=4, "
        f"C3_core in [{frac_str_lo(r2['C3_core'][0], 8)}, {frac_str_hi(r2['C3_core'][1], 8)}]; "
        f"c=273/500: C2=250/227, C3_core<={frac_str_hi(r3['C3_core'][1], 6)}"
    )
    print("  Suite 2 PASS")


# ============================================================================
# SHARED ENGINE FOR SUITES 3 & 4: Pure-Fraction Primal-Dual Closure at Any C
# ============================================================================
def certify_k1_primal_dual(
    c_cap,
    m_bins,
    use_bt,
    shrink,
    k0,
    iters_p=16,
    iters_d=10,
    band_mult=1.8,
    r_scale=10**5,
    check_tri=False,
):
    """
    1. [FLOAT + INTEGER DINIC PROPOSAL] Proposes integer flow f_ij and rational duals (alpha, beta).
    2. [EXACT FRACTION CERTIFICATION] Independently certifies EVERY primal constraint
       (exact row/col sums == 1/2, exact pointwise W_C & optional W_BT caps, exact p00 > 0),
       BOTH primal objective upper bounds (Claim-4 Taylor UB AND exact Row-Balance Log
       Cancellation UB via 8-term atanh on 10^-27 outward grid), AND EVERY dual cell
       across all m_bins^2 cells in pure Fraction / exact integer arithmetic.
    """
    dx = Fraction(1, 2 * m_bins)
    dx_f = float(dx)
    xs_f = [0.5 + i * dx_f for i in range(m_bins + 1)]
    ts_f = [0.5 * (xs_f[i] + xs_f[i + 1]) for i in range(m_bins)]

    if c_cap <= 1:
        b_row = [m_bins] * m_bins
    else:
        b_row = [
            min(
                m_bins,
                int(
                    math.ceil(
                        band_mult
                        * ((2.0 * xs_f[i + 1] - 1.0) ** 2)
                        / (c_cap * xs_f[i + 1] * xs_f[i + 1] * dx_f)
                    )
                )
                + 6,
            )
            for i in range(m_bins)
        ]

    edges_by_i = [[] for _ in range(m_bins)]
    edges_by_j = [[] for _ in range(m_bins)]
    for i in range(m_bins):
        for j in range(max(0, i - b_row[i]), min(m_bins, i + b_row[i] + 1)):
            if abs(i - j) <= max(b_row[i], b_row[j]):
                edges_by_i[i].append(j)
                edges_by_j[j].append(i)

    # --- STEP 1: [FLOAT + INTEGER DINIC] Propose feasible primal flow ---
    scale = 10**9
    target_i = scale // 2
    cap_int = {}
    cost_f = {}
    for i in range(m_bins):
        ai_n, bi_n = m_bins + i, m_bins + i + 1
        ai_f, bi_f = xs_f[i], xs_f[i + 1]
        for j in edges_by_i[i]:
            aj_n, bj_n = m_bins + j, m_bins + j + 1
            aj_f, bj_f = xs_f[j], xs_f[j + 1]
            c_sel = (c_cap * bi_n * bj_n * scale) // (2 * m_bins * (i + j + 2) * (i + j + 2))
            if use_bt:
                m_lo = ai_n if ai_n >= aj_n else aj_n
                c_bt = (m_lo * scale) // (m_bins * (abs(i - j) + 1))
                c_val = c_sel if c_sel <= c_bt else c_bt
            else:
                c_val = c_sel
            cap_int[(i, j)] = c_val
            if j > i:
                xmin = (aj_f - bi_f) / bi_f
                xmax = (bj_f - ai_f) / ai_f
                q1 = 1.0 - (2.0 / 3.0) * xmin + 0.5 * xmin * xmin
                q2 = 1.0 - (2.0 / 3.0) * xmax + 0.5 * xmax * xmax
                fac = (q1 if q1 >= q2 else q2) / (2.0 * ai_f * ai_f)
            elif j == i:
                fac = (1.0 + (2.0 / 3.0) / ai_n) / (2.0 * ai_f * ai_f)
            else:
                ymax = (bi_f - aj_f) / bi_f
                fac = (1.0 + (2.0 / 3.0) * ymax + 0.5 * ymax * ymax / (1.0 - ymax)) / (2.0 * ai_f * ai_f)
            md = (j - i) * dx_f
            cost_f[(i, j)] = fac * (md * md + dx_f * dx_f / 6.0)

    alpha_p = [0.0] * m_bins
    beta_p = [0.0] * m_bins
    for i in range(m_bins):
        pairs = sorted((cost_f[(i, j)], cap_int[(i, j)]) for j in edges_by_i[i])
        cum = 0
        for rv, wv in pairs:
            if cum + wv >= target_i:
                alpha_p[i] = 0.5 * rv
                beta_p[i] = 0.5 * rv
                break
            cum += wv
    for _ in range(iters_p):
        for j in range(m_bins):
            pairs = sorted((cost_f[(i, j)] - alpha_p[i], cap_int[(i, j)]) for i in edges_by_j[j])
            cum = 0
            for rv, wv in pairs:
                if cum + wv >= target_i:
                    beta_p[j] = rv
                    break
                cum += wv
        for i in range(m_bins):
            pairs = sorted((cost_f[(i, j)] - beta_p[j], cap_int[(i, j)]) for j in edges_by_i[i])
            cum = 0
            for rv, wv in pairs:
                if cum + wv >= target_i:
                    alpha_p[i] = rv
                    break
                cum += wv

    n_nodes = 2 * m_bins + 2
    src, snk = 2 * m_bins, 2 * m_bins + 1
    adj = [[] for _ in range(n_nodes)]

    def add_e(u, v, cp):
        iu, iv = len(adj[u]), len(adj[v])
        adj[u].append([v, iv, cp])
        adj[v].append([u, iu, 0])
        return u, iu

    for i in range(m_bins):
        add_e(src, i, target_i)
    for j in range(m_bins):
        add_e(m_bins + j, snk, target_i)

    def run_dinic():
        pushed = 0
        while True:
            level = [-1] * n_nodes
            level[src] = 0
            q = deque([src])
            while q:
                u = q.popleft()
                lu = level[u] + 1
                for v, _, cp in adj[u]:
                    if cp > 0 and level[v] == -1:
                        level[v] = lu
                        if v == snk:
                            break
                        q.append(v)
            if level[snk] == -1:
                break
            it = [0] * n_nodes

            def dfs(u, f):
                if u == snk:
                    return f
                au = adj[u]
                while it[u] < len(au):
                    e = au[it[u]]
                    v, rev, cp = e[0], e[1], e[2]
                    if cp > 0 and level[v] == level[u] + 1:
                        d = dfs(v, f if f < cp else cp)
                        if d > 0:
                            e[2] -= d
                            adj[v][rev][2] += d
                            return d
                    it[u] += 1
                return 0

            while True:
                d = dfs(src, 10**18)
                if d == 0:
                    break
                pushed += d
        return pushed

    all_e = sorted(
        (
            (cost_f[(i, j)] - (alpha_p[i] + beta_p[j]))
            / max(1e-12, abs(alpha_p[i] + beta_p[j])),
            i,
            j,
        )
        for (i, j) in cap_int
    )
    edge_refs = {}
    tot_flow = 0
    goal = m_bins * target_i
    idx = 0
    for thresh in (-0.5, -0.25, -0.1, -0.04, -0.015, -0.004, 0.0, 0.002, 0.008, 0.025, 0.08, 0.3, 1e100):
        added = 0
        while idx < len(all_e) and all_e[idx][0] <= thresh:
            _, i, j = all_e[idx]
            idx += 1
            cp = cap_int[(i, j)]
            u, iu = add_e(i, m_bins + j, cp)
            edge_refs[(i, j)] = (u, iu, cp)
            added += 1
        if added:
            tot_flow += run_dinic()
            if tot_flow == goal:
                break
    check(tot_flow == goal, f"C={c_cap} primal flow incomplete: {tot_flow} != {goal}")

    # --- STEP 2: [EXACT FRACTION] Independent Primal Feasibility, Taylor UB & Row-Balance Log UB ---
    row_s = [0] * m_bins
    col_s = [0] * m_bins
    row_u_sum = [0] * m_bins
    delta_terms = []
    rho_terms = []
    nz_primal = 0
    for (i, j), (u, iu, cp) in edge_refs.items():
        fl = cp - adj[u][iu][2]
        check(0 <= fl <= cp, f"flow out of bounds at ({i},{j})")
        if fl > 0:
            nz_primal += 1
            row_s[i] += fl
            col_s[j] += fl
            row_u_sum[i] += fl * (2 * m_bins + 2 * j + 1)
            ai_n, bi_n = m_bins + i, m_bins + i + 1
            aj_n, bj_n = m_bins + j, m_bins + j + 1
            check(
                fl * (2 * m_bins * (i + j + 2) * (i + j + 2)) <= c_cap * bi_n * bj_n * scale,
                f"C={c_cap} W_C cap violated at ({i},{j})",
            )
            # B15-T4-2: extended-real K_BT(t, t) = +inf, K_8(1/2, 1/2) = +inf on closed cells; positive denominators
            if use_bt:
                m_lo = ai_n if ai_n >= aj_n else aj_n
                check(
                    fl * (m_bins * (abs(i - j) + 1)) <= m_lo * scale,
                    f"C={c_cap} W_BT cap violated at ({i},{j})",
                )
            # Claim 4(a)-(c) proves h(t, u) <= U_ij * (u - t)^2 directly (no 0/0 quotient at u = t)
            if j > i:
                xmin = Fraction(j - i - 1, bi_n)
                xmax = Fraction(j - i + 1, ai_n)
                q1 = 1 - Fraction(2, 3) * xmin + Fraction(1, 2) * xmin * xmin
                q2 = 1 - Fraction(2, 3) * xmax + Fraction(1, 2) * xmax * xmax
                u_fac = q1 if q1 >= q2 else q2
            elif j == i:
                u_fac = 1 + Fraction(2, 3) * Fraction(1, ai_n)
            else:
                ymax = Fraction(i - j + 1, bi_n)
                u_fac = 1 + Fraction(2, 3) * ymax + ymax * ymax / (2 * (1 - ymax))
            delta_terms.append(
                Fraction(fl * (6 * (j - i) * (j - i) + 1), 24 * m_bins * ai_n * ai_n * scale)
                * u_fac
            )
            rho_terms.append(Fraction(fl * 2 * m_bins, scale * bi_n * bj_n))

    check(all(r == target_i for r in row_s), f"C={c_cap} primal row sum != 1/2")
    check(all(c == target_i for c in col_s), f"C={c_cap} primal col sum != 1/2")
    delta_ub_taylor = sum_fracs(delta_terms)
    rho_lo = sum_fracs(rho_terms)
    ln2_hi = ln_hi_frac(Fraction(2), terms=18)
    p00_lo = 1 - 2 * ln2_hi + rho_lo
    check(p00_lo > Fraction(1, 10), f"C={c_cap} p00_lo <= 0.1")

    # Exact Row-Balance Log Cancellation Certificate (8-term atanh + explicit tail on 10^-27 grid)
    rb_grid = 10**27
    rb_num_lo = 0
    rb_num_hi = 0
    for i in range(m_bins):
        ln_i_lo, ln_i_hi = atanh_ln_bracket_8(Fraction(m_bins + i + 1, m_bins + i))
        l_lo_int = (ln_i_lo.numerator * rb_grid) // ln_i_lo.denominator
        l_hi_int = (ln_i_hi.numerator * rb_grid + ln_i_hi.denominator - 1) // ln_i_hi.denominator
        check(
            l_lo_int * ln_i_lo.denominator <= ln_i_lo.numerator * rb_grid
            and l_hi_int * ln_i_hi.denominator >= ln_i_hi.numerator * rb_grid,
            f"row-balance outward grid rounding failed at row {i}",
        )
        rb_num_lo += row_u_sum[i] * l_lo_int
        rb_num_hi += row_u_sum[i] * l_hi_int
    rb_den = 4 * m_bins * scale * rb_grid
    delta_rb_lo = Fraction(rb_num_lo, rb_den) - Fraction(1, 4)
    delta_rb_hi = Fraction(rb_num_hi, rb_den) - Fraction(1, 4)
    check(Fraction(0) < delta_rb_lo <= delta_rb_hi <= delta_ub_taylor, f"C={c_cap}: row-balance ordering failed")

    # --- STEP 3: [FLOAT WITNESS SEARCH] Propose Dual Witness (using W_C ALONE) ---
    alpha_d = [0.0 if i < k0 else alpha_p[i] for i in range(m_bins)]
    beta_d = [0.0 if j < k0 else beta_p[j] for j in range(m_bins)]
    h_mid = {}
    k_mid = {}
    for i in range(m_bins):
        ti = ts_f[i]
        for j in edges_by_i[i]:
            uj = ts_f[j]
            h_mid[(i, j)] = uj / ti - 1.0 - math.log(uj / ti)
            k_mid[(i, j)] = c_cap * ti * uj / ((ti + uj - 1.0) ** 2) * dx_f
    for _ in range(iters_d):
        for j in range(k0, m_bins):
            pairs = sorted((h_mid[(i, j)] - alpha_d[i], k_mid[(i, j)]) for i in edges_by_j[j])
            cum = 0.0
            for rv, wv in pairs:
                if cum + wv >= 0.5:
                    beta_d[j] = rv
                    break
                cum += wv
        for i in range(k0, m_bins):
            pairs = sorted((h_mid[(i, j)] - beta_d[j], k_mid[(i, j)]) for j in edges_by_i[i])
            cum = 0.0
            for rv, wv in pairs:
                if cum + wv >= 0.5:
                    alpha_d[i] = rv
                    break
                cum += wv

    # --- STEP 4: [EXACT FRACTION] Exhaustive Dual LB Certification over ALL m_bins^2 cells ---
    scale_q = 10**7
    a_int = [round(shrink * v * scale_q) if i >= k0 else 0 for i, v in enumerate(alpha_d)]
    b_int = [round(shrink * v * scale_q) if j >= k0 else 0 for j, v in enumerate(beta_d)]
    for i in range(k0):
        check(a_int[i] == 0 and b_int[i] == 0, "support must vanish on i < k0")
    lin_gain = Fraction(sum(a_int) + sum(b_int), 4 * m_bins * scale_q)

    d_cm = math.lcm(2 * m_bins, r_scale)
    step_x = d_cm // (2 * m_bins)
    step_r = d_cm // r_scale
    d4_12 = 12 * (d_cm**4)

    row_pen_totals = []
    act_cells = 0
    for i in range(m_bins):
        ai = a_int[i]
        ai_n, bi_n = m_bins + i, m_bins + i + 1
        row_terms = []
        for j in range(m_bins):
            gam_i = ai + b_int[j]
            if gam_i <= 0:
                continue
            check(i + j >= k0 >= 1, "active cell touches singularity (1/2, 1/2)")
            aj_n, bj_n = m_bins + j, m_bins + j + 1
            if bj_n > ai_n:
                xn, xd = bj_n - ai_n, ai_n
                xd2 = xd * xd
                xd3 = xd2 * xd
                xn2 = xn * xn
                xn3 = xn2 * xn
                fn = 30 * xd3 - 20 * xn * xd2 + 15 * xn2 * xd - 12 * xn3
                fd = 30 * xd3
                if fn <= 0:
                    fn, fd = 3 * xd - 2 * xn, 3 * xd
            else:
                yn = ai_n - bj_n
                fn, fd = 3 * bi_n + 2 * yn, 3 * bi_n
            check(fn > 0, "C_ij must be strictly positive")
            dc = abs(i - j) - 1
            if dc > 0 and fn * dc * dc * scale_q >= 2 * gam_i * bi_n * bi_n * fd:
                continue
            act_cells += 1
            qn = gam_i * bi_n * bi_n * fd
            qd = scale_q * 2 * m_bins * m_bins * fn
            cv = (qn * r_scale * r_scale + qd - 1) // qd
            rk = math.isqrt(cv)
            if rk * rk < cv:
                rk += 1
            check(rk * rk * qd >= qn * r_scale * r_scale, "isqrt radius bound failed")
            rn = rk * step_r
            ji = j - i
            i_num = (
                g2_int_num((ji + 1) * step_x, rn)
                - 2 * g2_int_num(ji * step_x, rn)
                + g2_int_num((ji - 1) * step_x, rn)
            )
            check(i_num >= 0, "negative g2 cell integral")
            if check_tri:
                i_tri = tri_xsec_int_num(ji * step_x, step_x, rn)
                check(i_num == i_tri, f"G2 != tri_xsec at ({i},{j})")
            row_terms.append(Fraction(aj_n * fn * i_num, (i + j) * (i + j) * fd))
        if row_terms:
            row_pen_totals.append(sum_fracs(row_terms) * Fraction(ai_n, bi_n * bi_n))

    pen_hi = sum_fracs(row_pen_totals) * Fraction(c_cap * 2 * m_bins * m_bins, d4_12)
    delta_lb = lin_gain - pen_hi
    check(Fraction(0) < delta_lb <= delta_rb_lo <= delta_rb_hi <= delta_ub_taylor, f"C={c_cap}: invalid bracket")
    max_ab = Fraction(max(a_int) + max(b_int), scale_q)
    return {
        "delta_lb": delta_lb,
        "delta_rb_lo": delta_rb_lo,
        "delta_rb_hi": delta_rb_hi,
        "delta_ub": delta_ub_taylor,
        "lin": lin_gain,
        "pen": pen_hi,
        "act": act_cells,
        "nz_primal": nz_primal,
        "p00_lo": p00_lo,
        "max_ab": max_ab,
    }


# ============================================================================
# SUITE 3: Part II(A) - K=1 C=8 (M=400) Exact Primal-Dual Closure
# ============================================================================
def suite_3():
    print("[Suite 3] Part II(A): K=1 C=8 (M=400) Pure-Fraction Primal-Dual Closure (+ BT)")

    # 3A. [FLOAT SANITY ONLY - NON-CERTIFYING] Independent check of Claims 1-4 bounds on psi(r)
    for k in range(1, 200):
        x = k / 200.0
        psi_p = x - math.log(1.0 + x)
        lb_p = 0.5 * x * x * (1.0 - (2.0 / 3.0) * x + 0.5 * x * x - 0.4 * x * x * x)
        ub_p = 0.5 * x * x * (1.0 - (2.0 / 3.0) * x + 0.5 * x * x)
        check(lb_p <= psi_p + 1e-15 and psi_p <= ub_p + 1e-15, f"Claim 1/4 sanity at x={x}")
    for k in range(1, 100):
        y = k / 200.0
        psi_m = -y - math.log(1.0 - y)
        lb_m = 0.5 * y * y * (1.0 + (2.0 / 3.0) * y)
        ub_m = 0.5 * y * y * (1.0 + (2.0 / 3.0) * y + 0.5 * y * y / (1.0 - y))
        check(lb_m <= psi_m + 1e-15 and psi_m <= ub_m + 1e-15, f"Claim 3/4 sanity at y={y}")

    # 3B. [EXACT FRACTION] M=400 primal (W_8 + W_BT) & dual (W_8 alone) + Row-Balance Log UB
    res8 = certify_k1_primal_dual(
        c_cap=8,
        m_bins=400,
        use_bt=True,
        shrink=0.994,
        k0=8,
        iters_p=18,
        iters_d=12,
        band_mult=1.8,
        r_scale=10**5,
        check_tri=True,
    )

    ln2_lo = ln_lo_frac(Fraction(2), terms=18)
    ln2_hi = ln_hi_frac(Fraction(2), terms=18)
    base_lo = (1 - ln2_hi) / 4
    base_hi = (1 - ln2_lo) / 4
    j_lb = base_lo + res8["delta_lb"]
    j_ub_tay = base_hi + res8["delta_ub"]
    j_ub_rb = base_hi + res8["delta_rb_hi"]
    gap_tay = j_ub_tay - j_lb
    gap_rb = j_ub_rb - j_lb

    # Tight last-digit regression gates so PASS strictly implies every advertised digit (N4)
    check(res8["act"] == 9926 and res8["nz_primal"] == 9427)
    check(res8["lin"] == Fraction(34509, 500000000) and res8["max_ab"] == Fraction(7023, 2000000))
    check(res8["p00_lo"] > Fraction(1127402195896939, 10**16), "C=8 p00_lo gate")
    check(res8["pen"] < Fraction(4749825156, 10**14), "C=8 pen_hi gate")
    check(res8["delta_lb"] > Fraction(215197484486, 10**16), "C=8 delta_lb gate")
    check(res8["delta_ub"] < Fraction(2225726538, 10**14), "C=8 delta_ub_taylor gate")
    check(res8["delta_rb_hi"] < Fraction(22204464994389, 10**18), "C=8 delta_rb_hi gate")
    check(j_lb > Fraction(767347246084623, 10**16) > Fraction(7673472, 10**8), "C=8 J_LB gate")
    check(j_lb > Fraction(76734365041, 10**12), "C=8 did not beat prior baseline")
    check(j_ub_tay < Fraction(76735462126, 10**12) < Fraction(7673547, 10**8), "C=8 J_UB_tay gate")
    check(
        j_ub_rb <= Fraction(76735409325008062, 10**18)
        and j_ub_rb < Fraction(76735409325009, 10**15)
        and j_ub_rb < Fraction(7673541, 10**8),
        "C=8 J_UB_rb gate",
    )
    check(gap_tay < Fraction(737517, 10**12), "C=8 Taylor gap gate")
    check(gap_rb < Fraction(684717, 10**12), "C=8 Row-Balance gap gate")

    # Gain closure ratios & HL gap = (3 ln 2 - 2)/8
    gain_ratio_tay = (res8["delta_lb"] / res8["delta_ub"]) * 100
    gain_ratio_rb = (res8["delta_lb"] / res8["delta_rb_hi"]) * 100
    check(gain_ratio_tay > Fraction(96686, 1000), "Taylor gain ratio gate")
    check(gain_ratio_rb > Fraction(96916, 1000), "Row-Balance gain ratio gate")

    hl_gap_lo = (3 * ln2_lo - 2) / 8
    hl_gap_hi = (3 * ln2_hi - 2) / 8
    frac_closed_lo = (res8["delta_lb"] / hl_gap_hi) * 100
    frac_closed_hi_rb = (res8["delta_rb_hi"] / hl_gap_lo) * 100
    frac_closed_hi_tay = (res8["delta_ub"] / hl_gap_lo) * 100
    check(
        Fraction(21671, 100000) < frac_closed_lo
        and frac_closed_hi_rb < Fraction(22361, 100000)
        and frac_closed_hi_tay < Fraction(22414, 100000)
    )

    print(
        f"  [EXACT FRACTION] M=400, active_dual={res8['act']}/160000 (G2==tri_xsec all), "
        f"max(a+b)={frac_str_lo(res8['max_ab'], 7)}, nz_primal={res8['nz_primal']}, "
        f"p00>={frac_str_lo(res8['p00_lo'], 12)}"
    )
    print(
        f"  [EXACT FRACTION] lin={frac_str_lo(res8['lin'], 12)}, pen<={frac_str_hi(res8['pen'], 14)}; "
        f"Delta*(8) in [{frac_str_lo(res8['delta_lb'], 14)}, {frac_str_hi(res8['delta_rb_hi'], 18)}] (RB) "
        f"<= {frac_str_hi(res8['delta_ub'], 14)} (Taylor)"
    )
    print(
        f"  [EXACT FRACTION] J*(8) in [{frac_str_lo(j_lb, 12)}, {frac_str_hi(j_ub_rb, 18)}] (RB) "
        f"<= {frac_str_hi(j_ub_tay, 12)} (Taylor); "
        f"Gap_RB<={frac_str_hi(gap_rb * 10**7, 5)}e-7 (gain>={frac_str_lo(gain_ratio_rb, 3)}%), "
        f"HL% in ({frac_str_lo(frac_closed_lo, 5)}%, {frac_str_hi(frac_closed_hi_rb, 5)}%)"
    )
    print("  Suite 3 PASS")
    return res8


# ============================================================================
# SUITE 4: Part II(B) - C-Sensitivity, Bulk Breakdown & W=1/(tu) Counterexample
# ============================================================================
def suite_4(res8):
    print("[Suite 4] Part II(B): C-Sensitivity (C in {8,4,2,1}), Bulk Check & W=1/(tu)")

    ln2_lo = ln_lo_frac(Fraction(2), terms=18)
    ln2_hi = ln_hi_frac(Fraction(2), terms=18)
    base_lo = (1 - ln2_hi) / 4
    base_hi = (1 - ln2_lo) / 4
    hl_gap_lo = (3 * ln2_lo - 2) / 8
    hl_gap_hi = (3 * ln2_hi - 2) / 8

    # 4A. [EXACT FRACTION] Rational checks for bulk heuristic, M6 strip failure & W=1/(tu) counterexample
    # Antiderivative F(v) = -(2-v)^5 / 5 at v=1, 2 -> int_1^2 (2-v)^4 dv = 1/5; 1/192 * 1/5 = 1/960
    antideriv_diff = -((2 - Fraction(2)) ** 5) / 5 - (-((2 - Fraction(1)) ** 5) / 5)
    check(antideriv_diff == Fraction(1, 5) and Fraction(1, 192) * antideriv_diff == Fraction(1, 960))
    # M6: Frozen strip row-constraint failure at t=1, C=8: int_{31/32}^1 (8/u) du = 8*ln(32/31) < 1/2
    row_t1_hi = 8 * ln_hi_frac(Fraction(32, 31), terms=12)
    check(row_t1_hi < Fraction(1, 2), "M6 frozen strip row mass at t=1 >= 1/2")
    # M6: Shaped upper cap W(t,u) = 1/(t*u) forces q=1 a.e. (product law), achieving HL benchmark (ln 2)/8:
    #     p00 = (1 - ln 2)^2 > 0, Delta = (3 ln 2 - 2)/8, (1-ln 2)/4 + (3 ln 2 - 2)/8 = (ln 2)/8
    for ell_q in (Fraction(1, 2), Fraction(7, 10)):
        check((1 - ell_q) / 4 + (3 * ell_q - 2) / 8 == ell_q / 8, "HL benchmark identity")
    check((1 - ln2_hi) ** 2 > 0, "product law p00 <= 0")

    configs = [
        (4, 120, 0.988, 3, 14, 10, 2.2),
        (2, 90, 0.982, 2, 12, 8, 2.5),
        (1, 65, 0.975, 2, 12, 8, 3.0),
    ]
    results = {8: res8}
    for c_cap, m_b, sh, k0, ip, id_, bm in configs:
        results[c_cap] = certify_k1_primal_dual(
            c_cap=c_cap,
            m_bins=m_b,
            use_bt=False,
            shrink=sh,
            k0=k0,
            iters_p=ip,
            iters_d=id_,
            band_mult=bm,
            r_scale=10**5,
            check_tri=False,
        )

    # Tight per-C regression gates (p00, Delta, J, HL%, bulk elevation) matching every table digit
    p00_gates = {
        8: Fraction(112740219589, 10**12),
        4: Fraction(11044850, 10**8),
        2: Fraction(10877401, 10**8),
        1: Fraction(10279760, 10**8),
    }
    delta_lo_gates = {
        8: Fraction(21519748, 10**12),
        4: Fraction(1043252, 10**10),
        2: Fraction(556107, 10**9),
        1: Fraction(306024, 10**8),
    }
    delta_rb_hi_gates = {
        8: Fraction(22204465, 10**12),
        4: Fraction(1116932, 10**10),
        2: Fraction(594773, 10**9),
        1: Fraction(341664, 10**8),
    }
    delta_tay_hi_gates = {
        8: Fraction(22257266, 10**12),
        4: Fraction(1125875, 10**10),
        2: Fraction(601898, 10**9),
        1: Fraction(352061, 10**8),
    }
    j_lo_gates = {
        8: Fraction(76734724608, 10**12),
        4: Fraction(7681753, 10**8),
        2: Fraction(7726931, 10**8),
        1: Fraction(7977344, 10**8),
    }
    j_hi_rb_gates = {
        8: Fraction(76735409326, 10**12),
        4: Fraction(7682490, 10**8),
        2: Fraction(7730798, 10**8),
        1: Fraction(8012985, 10**8),
    }
    j_hi_tay_gates = {
        8: Fraction(76735462126, 10**12),
        4: Fraction(7682580, 10**8),
        2: Fraction(7731511, 10**8),
        1: Fraction(8023381, 10**8),
    }
    hl_lo_gates = {
        8: Fraction(21671, 10**5),
        4: Fraction(105, 100),
        2: Fraction(560, 100),
        1: Fraction(3081, 100),
    }
    hl_rb_hi_gates = {
        8: Fraction(22361, 10**5),
        4: Fraction(113, 100),
        2: Fraction(599, 100),
        1: Fraction(3441, 100),
    }
    hl_tay_hi_gates = {
        8: Fraction(22414, 10**5),
        4: Fraction(114, 100),
        2: Fraction(607, 100),
        1: Fraction(3546, 100),
    }

    for c_cap in (8, 4, 2, 1):
        r = results[c_cap]
        bulk = Fraction(1, 960 * c_cap * c_cap)
        check(r["p00_lo"] > p00_gates[c_cap], f"C={c_cap}: p00_lo gate")
        check(r["delta_lb"] > bulk, f"C={c_cap}: Delta_LB <= 1/(960 C^2)")
        check(
            r["delta_lb"] > delta_lo_gates[c_cap]
            and r["delta_rb_hi"] < delta_rb_hi_gates[c_cap]
            and r["delta_ub"] < delta_tay_hi_gates[c_cap],
            f"C={c_cap}: Delta gate",
        )
        j_lo = base_lo + r["delta_lb"]
        j_hi_rb = base_hi + r["delta_rb_hi"]
        j_hi_tay = base_hi + r["delta_ub"]
        check(
            j_lo > j_lo_gates[c_cap]
            and j_hi_rb < j_hi_rb_gates[c_cap]
            and j_hi_tay < j_hi_tay_gates[c_cap],
            f"C={c_cap}: J gate",
        )
        pct_lo = (r["delta_lb"] / hl_gap_hi) * 100
        pct_hi_rb = (r["delta_rb_hi"] / hl_gap_lo) * 100
        pct_hi_tay = (r["delta_ub"] / hl_gap_lo) * 100
        check(
            pct_lo > hl_lo_gates[c_cap]
            and pct_hi_rb < hl_rb_hi_gates[c_cap]
            and pct_hi_tay < hl_tay_hi_gates[c_cap],
            f"C={c_cap}: HL% gate",
        )
        print(
            f"  [EXACT FRACTION] C={c_cap}: bulk={bulk} (>={frac_str_lo(bulk, 8)}) < "
            f"Delta* in [{frac_str_lo(r['delta_lb'], 8)}, {frac_str_hi(r['delta_rb_hi'], 8)}] (RB) | "
            f"J* in [{frac_str_lo(j_lo, 7)}, {frac_str_hi(j_hi_rb, 7)}] (RB <= {frac_str_hi(j_hi_tay, 7)} Tay) | "
            f"HL% in [{frac_str_lo(pct_lo, 2)}%, {frac_str_hi(pct_hi_rb, 2)}%]"
        )

    # Strict monotonicity across the 4 certified values
    check(results[8]["delta_ub"] < results[4]["delta_lb"])
    check(results[4]["delta_ub"] < results[2]["delta_lb"])
    check(results[2]["delta_ub"] < results[1]["delta_lb"])
    print(f"  [EXACT FRACTION] M6 frozen strip t=1 row mass <= {frac_str_hi(row_t1_hi, 6)} < 0.5; W=1/(tu) -> HL")
    print("  Suite 4 PASS")


def main():
    t0 = time.perf_counter()
    suite_1()
    suite_2()
    res8 = suite_3()
    suite_4(res8)
    dt = time.perf_counter() - t0
    print(f"ALL 4/4 SUITES PASS | dynamic_assertions={ASSERTS} | wall={dt:.3f}s")


if __name__ == "__main__":
    main()
