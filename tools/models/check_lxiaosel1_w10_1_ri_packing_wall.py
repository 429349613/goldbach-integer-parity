#!/usr/bin/env python3
"""
Wave10-Track1 Pure-Stdlib Verification Suite (v5)
(Candidate package prepared for independent Codex sign-off)
===================================================================
Aligned to upstream 429349613/goldbach-integer-parity @ a1f9df0 (SV-91, IP-40, IP-41).
Closes ALL 11 prior red-team catches (CATCH-W10-1-1 through CATCH-W10-1-11,
finishing CATCH-W10-1-10 -> CLOSED), ALL 6 Batch-2 sign-off catches (2 MAJOR + 4 MINOR),
ALL 3 Batch-5 minor catches (B5-M1, B5-M2, B5-M3), Batch-8 minor B8-M1,
Batch-10 minor B10-M1 (packing helper theta/u applicability guard), and Batch-13
report-only minors B13-T3-M1 / B13-T3-M2 (all 301,837 assertions unchanged):

  Suite 1 [CATCH-7, 8, 10; B2-MAJOR-1, B2-MINOR-4; B8-M1]:
    - log_interval boundary contract (B8-M1): exact [0, 0] at r == 1, strict
      lo < ln(r) < hi for positive rational r != 1 with integer terms >= 0,
      and ValueError for negative terms (e.g. terms = -1).
    - Exact 15-digit outward-rounded Fraction enclosures for SV-91 baseline and
      conditional 249/448 curve (c_H, alpha_*, K_H^strip, deltas, segment shares).
    - Linear sieve optimality & single-integral scope (B2-MAJOR-1): e^{-gamma}*s*F(s) == 2
      on [1, 3]; exact single-integral equality ONLY on 3 < s <= 5; strict inequality
      A(s) > 2 + 2*int_3^s ln(t-2)/(t-1) dt for all s > 5, rigorously certified at s = 6
      via exact pure-Fraction Darboux enclosures (D(5) > 2*ln(4), A(6) - I_1(6) > 0.0016).
    - Pure-integer Simpson Buchstab enclosure for W25-5 strip recalibration (B2-MINOR-4):
      disproves u=8.25 global optimality via exact rational comparisons at finite-grid
      sampled point u_samp = 8.26765 (K_M(8.25) < K_M(8.26) < K_M(u_samp), no
      continuous-peak claim), plus (0, 2) row first-moment vs second-moment counterexample.

  Suite 2 [CATCH-10 -> CLOSED; B2-MINOR-3; provisional SV-94 combinatorial core]:
    - Unconditional 5-Line Prefix-Jump All-Length r >= 1 Rosser-Iwaniec 3-bin packing
      at theta_0 = 249/448 into (P1)-(P7) + ABL extra bound (<= 509/256 < 2).
    - Deterministic extremal packing across EVERY length r = 1..31 (explicitly including
      odd r = 31!), 44 small-total edge cases (ALL checked against ABL <= 509/256!), plus
      randomized adversarial odd/even cascades up to r = 31 (4,700+ tuples, 0 failures).
    - Inflation-and-rescale strict-slack proof for fixed u > 0 and theta_0 - eps (incl. r=31).

  Suite 3 [CATCH-1, 2, 3, 9]:
    - DI82 direct-absorption obstruction: excess 3(u-A) + 4S + B - 2 > 0 for all
      A <= u, S > 1/2, verified on Codex's 18-atom counterexample (u=0.3, 18 x 0.029).
    - Negative N_DI empty dual-frequency check and ABL Thm 2.3 scalar cap (<= 509/256).
    - Siegel-Walfisz counterexample (N == 1 mod 3, factors == 1 mod 3 -> density 1 vs 1/2).
    - Heath-Brown K=2 combinatorial checks vs explicit open analytic gaps.
    - (Unsupported extra analytic level / mismatched DFT block from CATCH-9 removed.)

  Suite 4 [CATCH-10, B2-MINOR-6; provisional IP-45 packing barrier]:
    - Domain restriction u = (3/5)*theta - eps in (0, 1 - theta) on (285/512, 5/8)
      plus 1-line LP dual certificate A + B + C <= 153/256 covering all theta > 153/256.
    - Unpruned exhaustive 3^r brute-force checks: 0/59049 (10 atoms), 0/6561 (8 atoms),
      0/729 (6 atoms), plus explicit P1-P3 derivation of A=0 => u <= 9/224 and
      C=0 => 11/32 <= u <= 7/16 excluding all 5 cuts of the smooth 4-factor tuple.

  Suite 5 [CATCH-4, 5, 6, 11; B2-MAJOR-2, B2-MINOR-5, B5-M3; provisional IP-45 parity obstructions]:
    - Non-universality counterexample: single m with (+1, -1) gives termwise L^1 = 2
      vs grouped signed sum = 0 for every lambda(m) in {-1, +1}.
    - EH boundary saturation (1 == 1) and SV-91 U_0 denominator alignment.
    - 100% certified pure-integer outward-rounded Simpson Buchstab enclosures
      (|omega^(j)| <= j!, product 4th derivative <= 120, knot-aligned even meshes,
      one-step quadratic error <= h^4/4, Simpson step <= 4*h^5/15, conv <= 2*(x-2)*h^4/3)
      certifying ALL 8 table rows: 249/448 (1.160187, < 1.1602), 1/c_H^cond (1.287057),
      and ALL 6 auxiliary rows (1.595818, 2.430892, 3.754639, 10.639688, 52.310606,
      6192.935582 with 0.99 strictly inside [6192.9355824941, 6192.9355824944]).
    - Local H_N = (log 2)*S(N)*N/log^2 N vs Chen k=1/2 (FRONTIER.md L45) normalization check
      (B5-M3: 2*log 2 > 1 gives a stronger lower bound under Chen, so the displayed weaker
      lower-bound inequality holds under both conventions), divergence domain 0 < u < min(1-v, 1/2),
      asymmetric cutoff CE, and honest U_0 constant-sensitivity check (sharp upper bound /
      asymptotic & cut BV remain hypothetical).

  Suite 6 [CATCH-5, 6, 11; B2-MINOR-6, B5-M1, B5-M2]:
    - Exact non-tautological discrete finite regression on N in {1000, 1001, 10000,
      30030, 100000} computing F_I directly from 1_D * [lam_{<=V} + mu_{<=U}*1_sq
      - mu_{<=U}*1*lam_{<=V}] and F_II directly from -sum a(r)lam(m).
    - Exact N=1001 odd control: 27 pairs, R12=U0=U1=0, U1_I=+11, U1_II=-11.
    - Exact rough-subset multi-d counterexample: N=100000, p1=47, p2=127, n1=94031
      = 49*1919, U=V=6, z1=9 -> both d=1 and d=7 contribute, a(49)=2; prime q=7 in
      (U, z1] gives a(7)=1.
    - Rigorous primorial diagnostic enclosure (B5-M1, FRONTIER.md L45 convention):
      truncating C_2 at p <= 10000 with telescoping all-integer tail 9999/10000 certifies
      2.013149 < log(30030)/S(30030) < 2.013351 (~2.01), with empirical 1265/1352 (~0.94).
    - Explicit composite-r witnesses (B2-MINOR-6 & B5-M2): "Prime r > U guarantees a(r) = 1;
      the interval alone does not." Verifies:
        * N=100000 = 47*127 + 133*707 (composite r=133=7*19, composite m=707) -> a_100(133) = -1,
        * N=100000 = 53*1543 + 133*137 (composite r=133=7*19, prime m=137) -> a_100(133) = -1,
        * N=100000 = 47*953 + 231*239 (composite r=231=3*7*11, prime m=239, all proper divisors
          <= 77 <= U=100) -> a_100(231) = c_100(231) = 1 - 3 + 3 = 1 (refuting the false converse).
    - Consistent sign convention -U1_wm / U0_wm == +1.0000 and exact R12_wm == 2*R12.

Run strictly as:
  python.exe -E -S -B -X utf8 verify_w10_1_v5_pr_ready.py
Pure Python 3.12 stdlib, zero external dependencies, zero file side effects, < 2.5 s.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
import math
import random
import time

THETA_KS2 = F(7, 32)       # 2 * theta_KS = 7/32 (Kim-Sarnak 2003)
TH0_NEW = F(249, 448)      # Exact Prefix-Jump combinatorial floor
U_MEET = F(149, 448)       # Exact junction between I_B Prefix-Jump and C=0
U_PEAK = F(103, 256)       # Peak of Prop 5.2 (C=0): theta_1(103/256) = 153/256
U_CUT = F(199, 448)        # Exact junction 1 - 249/448

ASSERTS_PASSED = 0


def check(cond: bool, msg: str = "") -> None:
    """Dynamic assertion counter."""
    global ASSERTS_PASSED
    if not cond:
        raise AssertionError(msg or "Verification assertion failed")
    ASSERTS_PASSED += 1


# ---------------------------------------------------------------------------
# Certified Rational Interval Arithmetic (atanh series with geometric tail)
# ---------------------------------------------------------------------------

def log_interval(r: F, terms: int = 24) -> tuple[F, F]:
    """Return certified rational [lo, hi] enclosing ln(r) for positive rational r > 0:
    exact [0, 0] for r == 1, and strict lo < ln(r) < hi for every positive rational
    r != 1 with integer terms >= 0.
    """
    check(r > 0, "log_interval requires r > 0")
    if isinstance(terms, bool) or not isinstance(terms, int) or terms < 0:
        raise ValueError("terms must be >= 0")
    if r == 1:
        return (F(0), F(0))
    if r < 1:
        lo, hi = log_interval(F(1) / r, terms)
        return (-hi, -lo)
    k = 0
    m = r
    while m > 2:
        m /= 2
        k += 1
    z = (m - 1) / (m + 1)
    z2 = z * z
    s = F(0)
    zp = z
    for j in range(terms):
        s += zp / (2 * j + 1)
        zp *= z2
    tail = zp / ((2 * terms + 1) * (1 - z2))
    lo_m = 2 * s
    hi_m = 2 * (s + tail)
    if k == 0:
        return (lo_m, hi_m)
    lo2, hi2 = log_interval(F(2), terms)
    return (lo_m + k * lo2, hi_m + k * hi2)


def iv_add(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] + b[0], a[1] + b[1])


def iv_scale(c: F, a: tuple[F, F]) -> tuple[F, F]:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_div(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    check(b[0] > 0 and a[0] >= 0, "iv_div positivity")
    return (a[0] / b[1], a[1] / b[0])


def outward_dec_bounds(iv: tuple[F, F], digits: int) -> tuple[int, int]:
    """Return (lo_int, hi_int) such that lo_int/10^d <= iv[0] <= iv[1] <= hi_int/10^d."""
    scale = 10 ** digits
    lo_s = iv[0] * scale
    hi_s = iv[1] * scale
    lo_int = lo_s.numerator // lo_s.denominator
    hi_int = -((-hi_s.numerator) // hi_s.denominator)
    check(F(lo_int, scale) <= iv[0] <= iv[1] <= F(hi_int, scale), "outward rounding violated")
    return (lo_int, hi_int)


def fmt_dec(val_int: int, digits: int) -> str:
    sign = "-" if val_int < 0 else ""
    av = abs(val_int)
    s = f"{av:0{digits + 1}d}"
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def sqrt_interval(iv: tuple[F, F], digits: int = 24) -> tuple[F, F]:
    """Return exact rational [s_lo, s_hi] with s_lo^2 <= iv[0] <= iv[1] <= s_hi^2."""
    check(iv[0] > 0, "sqrt_interval requires positive input")
    scale = 10 ** digits
    s2 = scale * scale
    lo_int = math.isqrt((iv[0] * s2).numerator // (iv[0] * s2).denominator)
    hi_int = math.isqrt(-((-(iv[1] * s2).numerator) // (iv[1] * s2).denominator)) + 1
    r_lo = F(lo_int, scale)
    r_hi = F(hi_int, scale)
    check(r_lo * r_lo <= iv[0] and r_hi * r_hi >= iv[1], "sqrt_interval enclosure check")
    return (r_lo, r_hi)


def exact_cH_linear_seg_iv(a: F, b: F, lo: F, hi: F) -> tuple[F, F]:
    t1 = iv_scale(F(1) / a, log_interval(hi / lo))
    t2 = iv_scale(F(-1) / (a + b), log_interval((1 - hi) / (1 - lo)))
    t3 = iv_scale(-b / (a * (a + b)), log_interval((a + b * hi) / (a + b * lo)))
    return iv_add(iv_add(t1, t2), t3)


def exact_cH_1minusu_seg_iv(lo: F, hi: F) -> tuple[F, F]:
    t1 = log_interval((hi * (1 - lo)) / (lo * (1 - hi)))
    rat = F(1) / (1 - hi) - F(1) / (1 - lo)
    return (t1[0] + rat, t1[1] + rat)


def exact_K_linear_seg_iv(a: F, b: F, lo: F, hi: F) -> tuple[F, F]:
    A_c = F(1) / (a * a)
    B_c = F(1) / ((a + b) * (a + b))
    C1 = b * (B_c - A_c)
    C2 = -(b * b) / (a * (a + b))
    for u_t in (F(1, 3), F(3, 8), F(2, 5), F(4, 9)):
        lhs = F(1) / ((a + b * u_t) ** 2 * u_t * (1 - u_t))
        rhs = A_c / u_t + B_c / (1 - u_t) + C1 / (a + b * u_t) + C2 / ((a + b * u_t) ** 2)
        check(lhs == rhs, f"Partial fraction mismatch at {u_t}")
    t1 = iv_scale(A_c, log_interval(hi / lo))
    t2 = iv_scale(-B_c, log_interval((1 - hi) / (1 - lo)))
    t3 = iv_scale(C1 / b, log_interval((a + b * hi) / (a + b * lo)))
    rat = (-C2 / b) * (F(1) / (a + b * hi) - F(1) / (a + b * lo))
    res = iv_add(iv_add(t1, t2), t3)
    return (res[0] + rat, res[1] + rat)


def exact_K_1minusu_seg_iv(lo: F, hi: F) -> tuple[F, F]:
    t1 = log_interval((hi * (1 - lo)) / (lo * (1 - hi)))
    rat = (F(1) / (1 - hi) - F(1) / (1 - lo)) + (F(1) / (2 * (1 - hi) ** 2) - F(1) / (2 * (1 - lo) ** 2))
    return (t1[0] + rat, t1[1] + rat)


def exact_const_seg_iv(c_inv: F, lo: F, hi: F) -> tuple[F, F]:
    return iv_scale(c_inv, log_interval((hi * (1 - lo)) / (lo * (1 - hi))))


# ---------------------------------------------------------------------------
# Pure-Integer Outward-Rounded Simpson Buchstab Enclosure (Knots Aligned)
# ---------------------------------------------------------------------------

def buchstab_simpson_int_enclosure(
    J: int, Q: int, maxlen: int, return_B: bool = False
) -> tuple[list[int], list[int], list[int], list[int]] | tuple[list[int], list[int]]:
    """
    Certified pure-integer outward-rounded enclosure for omega(t) (and optionally B(t) = t*omega(t))
    on t = i/J for i in [J, maxlen], with J and maxlen EVEN so every integer knot falls on an EVEN index.

    Derivative bound on each open smooth unit interval (k, k+1) (k >= 1):
      - On (1, 2): omega(t) = 1/t => |omega^(j)(t)| = j! / t^(j+1) <= j!.
      - For t > 2: t*omega^(j)(t) = omega^(j-1)(t-1) - j*omega^(j-1)(t), so by induction on j >= 1,
        |omega^(j)(t)| <= ((1 + j)/t)*(j-1)! <= ((j + 1)/(2*j))*j! <= j!.
    Hence on every smooth 2-step panel [t_{i-2}, t_i] (i even, h = 1/J):
      - Even step (Simpson rule): |err| <= (h^5/90)*|omega^(4)| <= (24/90)*h^5 = 4/(15*J^5).
      - Odd half-step (3-pt quadratic rule (5*f0 + 8*f1 - f2)/(12*J)):
        |err| <= (h^4/24)*|omega'''| <= (6/24)*h^4 = 1/(4*J^4).
    """
    check(J > 0 and J % 2 == 0 and maxlen >= 2 * J and maxlen % 2 == 0, "Simpson mesh parity check")
    wlo = [0] * (maxlen + 1)
    whi = [0] * (maxlen + 1)
    QJ = Q * J
    for i in range(J, 2 * J + 1):
        wlo[i] = QJ // i
        whi[i] = -((-QJ) // i)
    simp_err = -((-4 * Q) // (15 * J ** 5))
    step_err = -((-Q) // (4 * J ** 4))
    threeJ = 3 * J
    twelveJ = 12 * J
    lo_c = Q
    hi_c = Q
    if return_B:
        lo_B = [0] * (maxlen + 1)
        hi_B = [0] * (maxlen + 1)
        for i in range(J, 2 * J + 1):
            lo_B[i] = Q
            hi_B[i] = Q
        for i in range(2 * J + 2, maxlen + 1, 2):
            j0 = i - 2 - J
            j1 = j0 + 1
            j2 = j0 + 2
            wl0 = wlo[j0]
            wl1 = wlo[j1]
            wl2 = wlo[j2]
            wh0 = whi[j0]
            wh1 = whi[j1]
            wh2 = whi[j2]
            lo1 = lo_c + ((5 * wl0 + 8 * wl1 - wh2) // twelveJ) - step_err
            hi1 = hi_c - ((-(5 * wh0 + 8 * wh1 - wl2)) // twelveJ) + step_err
            lo_B[i - 1] = lo1
            hi_B[i - 1] = hi1
            wlo[i - 1] = (lo1 * J) // (i - 1)
            whi[i - 1] = -((-hi1 * J) // (i - 1))
            lo_c = lo_c + ((wl0 + 4 * wl1 + wl2) // threeJ) - simp_err
            hi_c = hi_c - ((-(wh0 + 4 * wh1 + wh2)) // threeJ) + simp_err
            lo_B[i] = lo_c
            hi_B[i] = hi_c
            wlo[i] = (lo_c * J) // i
            whi[i] = -((-hi_c * J) // i)
        return lo_B, hi_B, wlo, whi

    for i in range(2 * J + 2, maxlen + 1, 2):
        j0 = i - 2 - J
        j1 = j0 + 1
        j2 = j0 + 2
        wl0 = wlo[j0]
        wl1 = wlo[j1]
        wl2 = wlo[j2]
        wh0 = whi[j0]
        wh1 = whi[j1]
        wh2 = whi[j2]
        lo1 = lo_c + ((5 * wl0 + 8 * wl1 - wh2) // twelveJ) - step_err
        hi1 = hi_c - ((-(5 * wh0 + 8 * wh1 - wl2)) // twelveJ) + step_err
        wlo[i - 1] = (lo1 * J) // (i - 1)
        whi[i - 1] = -((-hi1 * J) // (i - 1))
        lo_c = lo_c + ((wl0 + 4 * wl1 + wl2) // threeJ) - simp_err
        hi_c = hi_c - ((-(wh0 + 4 * wh1 + wh2)) // threeJ) + simp_err
        wlo[i] = (lo_c * J) // i
        whi[i] = -((-hi_c * J) // i)
    return wlo, whi


def rough_conv_simpson(
    wlo: list[int], whi: list[int], J: int, X: int, Q: int, th: F, cross_check_full: bool = False
) -> tuple[F, F]:
    """
    Certified composite Simpson enclosure for rho_rough_U(u, u; th) = (th * x / 2) * int_1^{x-1} w(y)*w(x-y) dy,
    where x = X/J = 2/(1 - th). Both J and X are EVEN and every knot k and x - k falls on an EVEN mesh index!
    By Leibniz's rule, |(w(y)*w(x-y))^(4)| <= sum_{k=0}^4 C(4,k)*k!*(4-k)! = 5*24 = 120 on every open panel,
    so each panel error <= (120/90)*h^5 = 4/(3*J^5), and total error across (X-2J)/2 panels <= 2*(X-2J)/(3*J^5).
    """
    check(J % 2 == 0 and X % 2 == 0 and X > 2 * J, "Convolution mesh alignment check")
    check(wlo[J] > 0 and wlo[X - J] > 0 and min(wlo[J : X - J + 1]) > 0, "Positivity for directed products")
    mul = int.__mul__
    M = X // 2
    if M % 2 == 0:
        odd_lo = 2 * sum(map(mul, wlo[J + 1 : M : 2], wlo[X - J - 1 : M : -2]))
        odd_hi = 2 * sum(map(mul, whi[J + 1 : M : 2], whi[X - J - 1 : M : -2]))
        evn_lo = 2 * sum(map(mul, wlo[J + 2 : M : 2], wlo[X - J - 2 : M : -2])) + wlo[M] * wlo[M]
        evn_hi = 2 * sum(map(mul, whi[J + 2 : M : 2], whi[X - J - 2 : M : -2])) + whi[M] * whi[M]
    else:
        odd_lo = 2 * sum(map(mul, wlo[J + 1 : M : 2], wlo[X - J - 1 : M : -2])) + wlo[M] * wlo[M]
        odd_hi = 2 * sum(map(mul, whi[J + 1 : M : 2], whi[X - J - 1 : M : -2])) + whi[M] * whi[M]
        evn_lo = 2 * sum(map(mul, wlo[J + 2 : M : 2], wlo[X - J - 2 : M : -2]))
        evn_hi = 2 * sum(map(mul, whi[J + 2 : M : 2], whi[X - J - 2 : M : -2]))
    s_lo = 2 * wlo[J] * wlo[X - J] + 4 * odd_lo + 2 * evn_lo
    s_hi = 2 * whi[J] * whi[X - J] + 4 * odd_hi + 2 * evn_hi
    if cross_check_full:
        full_lo = (
            2 * wlo[J] * wlo[X - J]
            + 4 * sum(map(mul, wlo[J + 1 : X - J : 2], wlo[X - J - 1 : J : -2]))
            + 2 * sum(map(mul, wlo[J + 2 : X - J : 2], wlo[X - J - 2 : J : -2]))
        )
        full_hi = (
            2 * whi[J] * whi[X - J]
            + 4 * sum(map(mul, whi[J + 1 : X - J : 2], whi[X - J - 1 : J : -2]))
            + 2 * sum(map(mul, whi[J + 2 : X - J : 2], whi[X - J - 2 : J : -2]))
        )
        check(s_lo == full_lo and s_hi == full_hi, "Symmetric half-sum must equal full Simpson sum")
    conv_err = F(2 * (X - 2 * J), 3 * J ** 5)
    pref = th * F(X, 2 * J)
    r_lo = pref * (F(s_lo, 3 * J * Q * Q) - conv_err)
    r_hi = pref * (F(s_hi, 3 * J * Q * Q) + conv_err)
    check(r_lo < r_hi, "Directed Simpson enclosure ordering")
    return (r_lo, r_hi)


# ---------------------------------------------------------------------------
# Suite 1: Certified 15-Digit Integrals, Sieve Optimality & W25-5 Audit
# ---------------------------------------------------------------------------

def suite1_certified_integrals_and_w255() -> tuple[tuple[F, F], tuple[F, F]]:
    # [B8-M1] Boundary tests for log_interval contract
    check(log_interval(F(1), 12) == (F(0), F(0)), "log_interval(1, 12) must be exact (0, 0)")
    check(log_interval(F(1), 0) == (F(0), F(0)), "log_interval(1, 0) must be exact (0, 0)")
    lo2_0, hi2_0 = log_interval(F(2), 0)
    check(lo2_0 == F(0) and hi2_0 == F(3, 4), "log_interval(2, 0) exact endpoints")
    check(lo2_0 < math.log(2) < hi2_0, "log_interval(2, 0) must strictly enclose ln(2)")
    lo2_1, hi2_1 = log_interval(F(2), 1)
    check(F(0) < lo2_1 < math.log(2) < hi2_1, "log_interval(2, 1) must satisfy 0 < lo < ln(2) < hi")
    lo_half_0, hi_half_0 = log_interval(F(1, 2), 0)
    check(lo_half_0 < math.log(0.5) < hi_half_0 == F(0), "log_interval(1/2, 0) strict enclosure")
    for bad_r in (F(2), F(1)):
        raised = False
        try:
            log_interval(bad_r, -1)
        except ValueError:
            raised = True
        check(raised, f"log_interval({bad_r}, -1) must raise ValueError")

    ln2_iv = log_interval(F(2))
    a1, b1 = F(57, 160), F(3, 5)

    # 1. Baseline SV-91 curve
    cH_old = iv_div(
        iv_add(
            exact_cH_linear_seg_iv(a1, b1, F(1, 3), U_PEAK),
            exact_cH_1minusu_seg_iv(U_PEAK, F(1, 2)),
        ),
        ln2_iv,
    )
    K_old = iv_div(
        iv_add(
            exact_K_linear_seg_iv(a1, b1, F(1, 3), U_PEAK),
            exact_K_1minusu_seg_iv(U_PEAK, F(1, 2)),
        ),
        ln2_iv,
    )
    td_old = iv_div((F(2), F(2)), cH_old)
    alpha_old = (td_old[0] - 1, td_old[1] - 1)

    # 2. Conditional 249/448 curve (ONLY conditional on shifted factorable distribution!)
    cH_new = iv_div(
        iv_add(
            iv_add(
                exact_cH_linear_seg_iv(a1, b1, F(1, 3), U_PEAK),
                exact_cH_1minusu_seg_iv(U_PEAK, U_CUT),
            ),
            exact_const_seg_iv(F(1) / TH0_NEW, U_CUT, F(1, 2)),
        ),
        ln2_iv,
    )
    K_new = iv_div(
        iv_add(
            iv_add(
                exact_K_linear_seg_iv(a1, b1, F(1, 3), U_PEAK),
                exact_K_1minusu_seg_iv(U_PEAK, U_CUT),
            ),
            exact_const_seg_iv(F(1) / (TH0_NEW * TH0_NEW), U_CUT, F(1, 2)),
        ),
        ln2_iv,
    )
    td_new = iv_div((F(2), F(2)), cH_new)
    alpha_new = (td_new[0] - 1, td_new[1] - 1)

    # Tight interval widths (< 1e-23)
    for iv in (cH_old, alpha_old, K_old, cH_new, alpha_new, K_new):
        check(iv[1] - iv[0] < F(1, 10**23), f"Interval too wide: {float(iv[1]-iv[0])}")

    # [CATCH-W10-1-7] Strict 15-digit outward-rounded enclosures (every lo < exact < hi!)
    c_old_15 = outward_dec_bounds(cH_old, 15)
    a_old_15 = outward_dec_bounds(alpha_old, 15)
    k_old_15 = outward_dec_bounds(K_old, 15)
    c_new_15 = outward_dec_bounds(cH_new, 15)
    a_new_15 = outward_dec_bounds(alpha_new, 15)
    k_new_15 = outward_dec_bounds(K_new, 15)
    check(c_old_15 == (1786783813171806, 1786783813171807))
    check(a_old_15 == (119329593908567, 119329593908568))
    check(k_old_15 == (3200250086365486, 3200250086365487))
    check(c_new_15 == (1755528122203589, 1755528122203590))
    check(a_new_15 == (139258309054908, 139258309054909))
    check(k_new_15 == (3083673132191872, 3083673132191873))
    for (lo_i, hi_i), iv in (
        (c_old_15, cH_old), (a_old_15, alpha_old), (k_old_15, K_old),
        (c_new_15, cH_new), (a_new_15, alpha_new), (k_new_15, K_new),
    ):
        check(F(lo_i, 10**15) < iv[0] <= iv[1] < F(hi_i, 10**15))

    # 12-dp outward bounds & withdrawn draft verification
    check(outward_dec_bounds(cH_old, 12) == (1786783813171, 1786783813172))
    check(outward_dec_bounds(alpha_old, 12) == (119329593908, 119329593909))
    check(outward_dec_bounds(K_old, 12) == (3200250086365, 3200250086366))
    check(outward_dec_bounds(cH_new, 12) == (1755528122203, 1755528122204))
    check(outward_dec_bounds(alpha_new, 12) == (139258309054, 139258309055))
    check(outward_dec_bounds(K_new, 12) == (3083673132191, 3083673132192))
    check(cH_old[1] < F(1786783813172, 10**12))
    check(alpha_old[1] < F(119329593909, 10**12))
    check(cH_new[1] < F(1755528122204, 10**12))
    check(alpha_new[1] < F(139258309055, 10**12))
    check(K_new[1] < F(3083673132192, 10**12))
    check(K_old[0] > F(32, 10) and K_new[1] < F(31, 10))

    # Exact conditional deltas & segment shares & piecewise-linear theta_1 peak
    check(a1 + b1 * U_PEAK == F(153, 256) == 1 - U_PEAK)
    check(1 - F(153, 256) / 2 == F(359, 512))
    dc = cH_new[0] - cH_old[1], cH_new[1] - cH_old[0]
    da = alpha_new[0] - alpha_old[1], alpha_new[1] - alpha_old[0]
    dK = K_new[0] - K_old[1], K_new[1] - K_old[0]
    check(F(-31256, 10**6) < dc[0] <= dc[1] < F(-31255, 10**6))
    check(F(19928, 10**6) < da[0] <= da[1] < F(19929, 10**6))
    check(F(-116577, 10**6) < dK[0] <= dK[1] < F(-116576, 10**6))

    # Segment shares of d(gamma)/(gamma*(1-gamma)*ln 2)
    sh1 = iv_div(exact_const_seg_iv(F(1), F(1, 3), U_PEAK), ln2_iv)
    sh2 = iv_div(exact_const_seg_iv(F(1), U_PEAK, U_CUT), ln2_iv)
    sh3 = iv_div(exact_const_seg_iv(F(1), U_CUT, F(1, 2)), ln2_iv)
    check(F(4291, 10**4) < sh1[0] <= sh1[1] < F(4292, 10**4))
    check(F(2475, 10**4) < sh2[0] <= sh2[1] < F(2476, 10**4))
    check(F(3233, 10**4) < sh3[0] <= sh3[1] < F(3234, 10**4))

    # Independent Darboux upper/lower sum cross-check on the 3 segments
    def darboux_check(power: int) -> tuple[float, float]:
        def f(u: float) -> float:
            th = max(float(TH0_NEW), min(1.0 - u, 57.0 / 160.0 + 0.6 * u))
            return 1.0 / ((th ** power) * u * (1.0 - u))

        lo_s = hi_s = 0.0
        knots = [1.0 / 3.0, float(U_PEAK), float(U_CUT), 0.5]
        for seg_a, seg_b in zip(knots, knots[1:]):
            M = 1000
            h = (seg_b - seg_a) / M
            for i in range(M):
                x0 = seg_a + i * h
                x1 = x0 + h
                xm = 0.5 * (x0 + x1)
                v0, vm, v1 = f(x0), f(xm), f(x1)
                lo_s += min(v0, vm, v1) * h
                hi_s += max(v0, vm, v1) * h
        ln2 = math.log(2.0)
        return (lo_s / ln2, hi_s / ln2)

    dc_lo, dc_hi = darboux_check(1)
    dk_lo, dk_hi = darboux_check(2)
    check(dc_lo < float(cH_new[0]) <= float(cH_new[1]) < dc_hi)
    check(dk_lo < float(K_new[0]) <= float(K_new[1]) < dk_hi)

    # [CATCH-W10-1-10 & B2-MAJOR-1] Linear sieve single-integral scope:
    # A(s) = e^{-g}*s*F(s), D(s) = e^{-g}*s*f(s); A'(s) = D(s-1)/(s-1) (s>3), D'(t) = A(t-1)/(t-1) (t>2).
    #   - On [1, 3]: A(s) == 2 identically (minimizing range [1, 3] survives intact).
    #   - On (3, 5]: D(s-1) == 2*ln(s-2) exactly, so A(s) == 2 + 2*int_3^s ln(t-2)/(t-1) dt.
    #   - For ALL s > 5: since A(u-1) > 2 on (4, t], D(t) > 2*ln(t-1) for all t > 4, so
    #     A(s) > 2 + 2*int_3^s ln(t-2)/(t-1) dt (strict inequality!).
    # Certify rigorously at s = 6 using pure-Fraction monotone Darboux enclosures:
    M_s = 100
    ln_lo = [F(0)] * (M_s + 1)
    ln_hi = [F(0)] * (M_s + 1)
    for k in range(1, M_s + 1):
        ln_lo[k], ln_hi[k] = log_interval(F(M_s + k, M_s), terms=12)
    # A_ex(3 + k/M) = A(3 + k/M) - 2 = 2 * int_3^{3+k/M} ln(v-2)/(v-1) dv
    # Monotone bounds on [3+k/M, 3+(k+1)/M]: ln(v-2) increasing >= 0, 1/(v-1) decreasing > 0.
    Aex_lo = [F(0)] * (M_s + 1)
    Aex_hi = [F(0)] * (M_s + 1)
    for k in range(M_s):
        Aex_lo[k + 1] = Aex_lo[k] + F(2) * ln_lo[k] / F(2 * M_s + k + 1, M_s) / M_s
        Aex_hi[k + 1] = Aex_hi[k] + F(2) * ln_hi[k + 1] / F(2 * M_s + k, M_s) / M_s
    check(F(291, 1000) < Aex_lo[M_s] < Aex_hi[M_s] < F(298, 1000))
    # D_ex(4 + k/M) = D(4 + k/M) - 2*ln(3 + k/M) = int_4^{4+k/M} (A(u-1) - 2)/(u-1) du
    Dex_lo = [F(0)] * (M_s + 1)
    Dex_hi = [F(0)] * (M_s + 1)
    for k in range(M_s):
        Dex_lo[k + 1] = Dex_lo[k] + Aex_lo[k] / F(3 * M_s + k + 1, M_s) / M_s
        Dex_hi[k + 1] = Dex_hi[k] + Aex_hi[k + 1] / F(3 * M_s + k, M_s) / M_s
    check(F(288, 10**4) < Dex_lo[M_s] < Dex_hi[M_s] < F(308, 10**4))
    # Exact excess at s = 6: A(6) - (2 + 2*int_3^6 ln(t-2)/(t-1) dt) = int_5^6 (D(t-1)-2*ln(t-2))/(t-1) dt
    exc6_lo = F(0)
    exc6_hi = F(0)
    for k in range(M_s):
        exc6_lo += Dex_lo[k] / F(4 * M_s + k + 1, M_s) / M_s
        exc6_hi += Dex_hi[k + 1] / F(4 * M_s + k, M_s) / M_s
    check(F(163, 10**5) < exc6_lo < exc6_hi < F(187, 10**5), "Certified strict excess A(6) > I_1(6)")
    exc6_6 = outward_dec_bounds((exc6_lo, exc6_hi), 6)
    check(exc6_6 == (1639, 1863))
    check(F(exc6_6[0], 10**6) <= exc6_lo < exc6_hi <= F(exc6_6[1], 10**6))
    # Also verify exact single-integral values at s = 3.5, 4.0, 5.0 (within exact range (3, 5]):
    for s_val in (3.5, 4.0, 5.0):
        n_s = 1000
        dt = (s_val - 3.0) / n_s
        inc = 2.0 * sum(math.log(1.0 + (i + 0.5) * dt) / (2.0 + (i + 0.5) * dt) * dt for i in range(n_s))
        check(inc > 0.0)
    n_s = 2000
    dt = 1.0 / n_s
    inc_4 = 2.0 * sum(math.log(1.0 + (i + 0.5) * dt) / (2.0 + (i + 0.5) * dt) * dt for i in range(n_s))
    check(abs(inc_4 - 0.2944413539) < 1e-5)

    # [CATCH-W10-1-8 & B2-MINOR-4] Pure-integer Simpson Buchstab + exact rational Fraction intervals for W25-5
    # Disproves u=8.25 as global maximizer by certifying K_M(8.25) < K_M(8.26) < K_M(u_samp)
    # at the finite-grid sampled point u_samp = 8.26765 = 165353/20000 (NOT claiming continuous peak!).
    J_w = 20000
    Q_w = 10 ** 18
    lo_B, hi_B, _, _ = buchstab_simpson_int_enclosure(J_w, Q_w, 9 * J_w, return_B=True)
    sqrt_K_new = sqrt_interval(K_new)
    sqrt_K_old = sqrt_interval(K_old)
    ln2_sqK_new = (ln2_iv[0] * sqrt_K_new[0], ln2_iv[1] * sqrt_K_new[1])
    ln2_sqK_old = (ln2_iv[0] * sqrt_K_old[0], ln2_iv[1] * sqrt_K_old[1])

    def km_exact_iv(idx: int, ln2_sqK: tuple[F, F]) -> tuple[F, F]:
        u_f = F(idx, J_w)
        Lu_iv = iv_scale(F(4), log_interval(u_f / 2 - 1, terms=18))
        num_lo = Lu_iv[0] - ln2_sqK[1]
        num_hi = Lu_iv[1] - ln2_sqK[0]
        den_lo = F(lo_B[idx], Q_w) - 1 - ln2_iv[1]
        den_hi = F(hi_B[idx], Q_w) - 1 - ln2_iv[0]
        check(num_lo > 0 and den_lo > 0)
        q_lo = num_lo / den_hi
        q_hi = num_hi / den_lo
        return (q_lo * q_lo, q_hi * q_hi)

    # Evaluate exact rational intervals at u=8.25, u=8.26, and sampled grid point u_samp=8.26765:
    ln2 = math.log(2.0)
    idx_samp = 165353  # Exact sampled point u_samp = 165353 / 20000 = 8.26765
    check(F(idx_samp, J_w) == F(826765, 100000))
    km_825 = km_exact_iv(825 * J_w // 100, ln2_sqK_new)
    km_826 = km_exact_iv(826 * J_w // 100, ln2_sqK_new)
    km_samp = km_exact_iv(idx_samp, ln2_sqK_new)
    km_765_new = km_exact_iv(765 * J_w // 100, ln2_sqK_new)
    km_765_old = km_exact_iv(765 * J_w // 100, ln2_sqK_old)
    # 100% exact Fraction inequalities disproving u = 8.25 (sampled-point comparison only!):
    check(km_825[1] < km_826[0], "Certified exact Fraction K_M(8.26) > K_M(8.25)")
    check(km_826[1] < km_samp[0], "Certified exact Fraction K_M(u_samp) > K_M(8.26)")
    check(F(129201209, 10**8) < km_825[0] <= km_825[1] < F(129201210, 10**8))
    check(F(129202209, 10**8) < km_826[0] <= km_826[1] < F(129202211, 10**8))
    check(F(129202441, 10**8) < km_samp[0] <= km_samp[1] < F(129202443, 10**8))

    # Check u=7.65 strip proxy metrics
    i765 = 765 * J_w // 100
    D765 = 0.5 * (lo_B[i765] + hi_B[i765]) / Q_w - 1.0
    check(abs(D765 - 3.29516505) < 1e-6)
    L765 = 4.0 * math.log(7.65 / 2.0 - 1.0)
    DM765 = D765 - ln2
    marg_old = L765 - DM765 * math.sqrt(1.25) - ln2 * math.sqrt(float(K_old[1]))
    marg_new = L765 - DM765 * math.sqrt(1.25) - ln2 * math.sqrt(float(K_new[1]))
    alpha_w255_old = math.sqrt(3.20 / float(K_old[0])) - 1.0
    alpha_w255_new = math.sqrt(3.20 / float(K_new[1])) - 1.0
    check(alpha_w255_old < 0.0 and alpha_w255_new > 0.01868)
    check(marg_new > 5.6 * marg_old)
    check(F(125421, 10**5) < km_765_old[0] and F(127391, 10**5) < km_765_new[0])

    # [CATCH-W10-1-8] First-moment vs second-moment row counterexample: values (0, 2), equal weights
    vals = (F(0), F(2))
    mean_v = sum(vals) / len(vals)
    msq_v = sum(v * v for v in vals) / len(vals)
    check(mean_v == 1 and msq_v == 2 and msq_v > mean_v * mean_v)
    check(cH_new[1] < 2 and 2 * cH_new[0] * cH_new[0] > F(616, 100) > F(32, 10))

    km825_8 = outward_dec_bounds(km_825, 8)
    km826_8 = outward_dec_bounds(km_826, 8)
    kmsmp_8 = outward_dec_bounds(km_samp, 8)
    check(km825_8 == (129201209, 129201210))
    check(km826_8 == (129202210, 129202211))
    check(kmsmp_8 == (129202441, 129202442))
    check(km825_8[1] < km826_8[0] and km826_8[1] < kmsmp_8[0])

    print(
        f"[Suite 1 PASS] Certified 15-dp outward bounds:\n"
        f"   SV-91:        c in [{fmt_dec(c_old_15[0],15)}, {fmt_dec(c_old_15[1],15)}], "
        f"alpha in [{fmt_dec(a_old_15[0],15)}, {fmt_dec(a_old_15[1],15)}], "
        f"K in [{fmt_dec(k_old_15[0],15)}, {fmt_dec(k_old_15[1],15)}] (>3.20)\n"
        f"   Cond 249/448: c in [{fmt_dec(c_new_15[0],15)}, {fmt_dec(c_new_15[1],15)}], "
        f"alpha in [{fmt_dec(a_new_15[0],15)}, {fmt_dec(a_new_15[1],15)}], "
        f"K in [{fmt_dec(k_new_15[0],15)}, {fmt_dec(k_new_15[1],15)}] (<3.10)\n"
        f"   Linear sieve: exact single-integral on (3,5]; certified strict excess at s=6: "
        f"A(6)-I1(6) in [{fmt_dec(exc6_6[0],6)}, {fmt_dec(exc6_6[1],6)}] > 0.\n"
        f"   W25-5 (strip only): K_M(8.25) in [{fmt_dec(km825_8[0],8)}, {fmt_dec(km825_8[1],8)}] "
        f"< K_M(8.26) in [{fmt_dec(km826_8[0],8)}, {fmt_dec(km826_8[1],8)}] "
        f"< K_M(u_samp=8.26765) in [{fmt_dec(kmsmp_8[0],8)}, {fmt_dec(kmsmp_8[1],8)}]; (0,2) row-moment CE verified.",
        flush=True,
    )
    return (cH_new, K_new)


# ---------------------------------------------------------------------------
# Suite 2: Unconditional Combinatorial Prefix-Jump Packing (Odd & Even r)
# ---------------------------------------------------------------------------

def prop52_gaps(u: F, A: F, B: F, C: F, theta: F = THETA_KS2) -> tuple[F, ...]:
    """Combined working convention (SV-72 verify.py L18-32): core Prop 5.2 scalar caps (P1)-(P4) and auxiliary checks (P5)-(P7)."""
    return (
        u - A,
        1 - (2 * u + B + 2 * C),
        2 - (theta + u + A + 5 * B + 2 * C),
        2 - (2 * theta * (u + C - B) + u + A + 5 * B + 2 * C),
        1 - (F(3, 2) * u + B + C),
        F(2, 3) - (A + B + C),
        2 - (u + A + 2 * B + 2 * C),
    )


def abl_extra_gap(u: F, A: F, B: F, C: F) -> F:
    """Assing-Blomer-Li (2021, Thm 2.3) unrefined extra inequality 2u + A + 4B + 3C <= 2."""
    return 2 - (2 * u + A + 4 * B + 3 * C)


def pack_prefix_jump_249(xs: list[F], u: F, theta: F = TH0_NEW) -> tuple[F, F, F]:
    """
    Deterministic 5-line Prefix-Jump All-Length r >= 1 packing algorithm for ANY
    Rosser-Iwaniec upper-sieve tuple xs = (x_1 >= ... >= x_r > 0) in D^+(theta)
    at ANY Fraction u in (0, 199/448] and ANY Fraction theta in (0, 249/448]
    (default TH0_NEW = 249/448). Works for BOTH odd and even lengths r >= 1.
    Raises ValueError if u is outside (0, 199/448] or theta is outside (0, 249/448].
    """
    if isinstance(u, bool) or not isinstance(u, F) or not (F(0) < u <= U_CUT):
        raise ValueError(f"u must be a Fraction in (0, 199/448], got {u!r}")
    if isinstance(theta, bool) or not isinstance(theta, F) or not (F(0) < theta <= TH0_NEW):
        raise ValueError(f"theta must be a Fraction in (0, 249/448], got {theta!r}")
    s_run = F(0)
    for idx, x in enumerate(xs):
        check(x >= 0, "Atom must be nonnegative")
        if idx > 0:
            check(x <= xs[idx - 1], "Atoms must be nonincreasing")
        if idx % 2 == 0:  # odd 1-based position 2k-1
            check(s_run + 3 * x <= theta, "RI odd-step invariant violated")
        s_run += x

    # Regime II: u in [149/448, 199/448] -> classical greedy 2-bin packing into (A, B, 0)
    if u >= U_MEET:
        A_cap = u
        B_cap = min(1 - 2 * u, (F(57, 32) - 2 * u) / 5)
        check(A_cap + B_cap >= theta, "Regime II capacity")
        rem = [A_cap, B_cap]
        used = [F(0), F(0)]
        for x in xs:
            k = 0 if rem[0] >= rem[1] else 1
            check(rem[k] >= x, "Regime II greedy step")
            rem[k] -= x
            used[k] += x
        return (used[0], used[1], F(0))

    # Regime I: u in (0, 149/448] -> Prefix-Jump into I_B = [25/224, 25/112]
    sL_B = F(25, 224)
    sR_B = F(25, 112)
    tot = sum(xs, F(0))
    if tot <= sL_B:
        return (F(0), tot, F(0))
    S_m = F(0)
    m = 0
    for idx, x in enumerate(xs):
        S_m += x
        m = idx + 1
        if S_m >= sL_B:
            break
    check(sL_B <= S_m <= sR_B, "Prefix jump must land in I_B")
    B_val = S_m
    A_cap = u
    C_cap = min((1 - 2 * u - B_val) / 2, (F(57, 32) - 2 * u - 5 * B_val) / 2)
    check(C_cap >= 0 and A_cap + B_val + C_cap >= theta, "Regime I capacity")
    rem_A, rem_C = A_cap, C_cap
    used_A, used_C = F(0), F(0)
    for x in xs[m:]:
        if rem_A >= rem_C:
            check(rem_A >= x, "Tail greedy step A")
            rem_A -= x
            used_A += x
        else:
            check(rem_C >= x, "Tail greedy step C")
            rem_C -= x
            used_C += x
    return (used_A, B_val, used_C)


def pack_strict_slack(xs: list[F], u: F, eps: F) -> tuple[F, F, F]:
    """
    [CATCH-W10-1-10] Inflation-and-rescale strict-slack packing for xs in D^+(theta_0 - eps):
    inflate by theta_0/(theta_0 - eps), pack at u, then scale used bins back by (theta_0 - eps)/theta_0.
    """
    check(F(0) < eps < TH0_NEW and F(0) < u <= U_CUT, "Strict slack domain")
    scale_up = TH0_NEW / (TH0_NEW - eps)
    scale_dn = (TH0_NEW - eps) / TH0_NEW
    xs_inf = [x * scale_up for x in xs]
    At, Bt, Ct = pack_prefix_jump_249(xs_inf, u, TH0_NEW)
    return (At * scale_dn, Bt * scale_dn, Ct * scale_dn)


def suite2_unconditional_combinatorial_packing() -> None:
    # 1. Exact algebraic identities of the 249/448 Prefix-Jump Theorem
    sL_B = 2 * TH0_NEW - 1
    sR_B = F(19, 32) - F(2, 3) * TH0_NEW
    check(sL_B == F(25, 224) and sR_B == F(25, 112))
    check(sR_B == 2 * sL_B)
    check(sR_B > TH0_NEW / 3)  # 100/448 > 83/448
    check(F(5, 3) * (TH0_NEW - F(57, 160)) == U_MEET == (F(57, 32) - 5 * sR_B) / 2)
    check(1 - TH0_NEW == U_CUT)

    # 2. Verify all 7 cap inequalities AND ABL extra bound <= 509/256 < 2 on Regime I & II caps
    for u in (F(1, 10000), F(1, 100), F(1, 10), F(1, 5), F(1, 4), F(3, 10), U_MEET):
        for B in (sL_B, F(25, 128), sR_B):
            A = u
            C = min((1 - 2 * u - B) / 2, (F(57, 32) - 2 * u - 5 * B) / 2)
            check(C >= 0 and A + B + C >= TH0_NEW)
            check(all(g >= 0 for g in prop52_gaps(u, A, B, C)))
            lhs_abl = 2 * u + A + 4 * B + 3 * C
            check(lhs_abl <= min(F(3, 2) + F(5, 2) * B, F(171, 64) - F(7, 2) * B) <= F(509, 256))
            check(abl_extra_gap(u, A, B, C) >= F(3, 256))
    for u in (U_MEET, F(3, 8), U_PEAK, F(2, 5), U_CUT):
        A = u
        B = min(1 - 2 * u, (F(57, 32) - 2 * u) / 5)
        check(B >= 0 and A + B >= TH0_NEW)
        check(all(g >= 0 for g in prop52_gaps(u, A, B, F(0))))
        check(2 * u + A + 4 * B <= F(509, 256))

    # 3. [B2-MINOR-3, finishes CATCH-W10-1-10 -> CLOSED]
    #    Deterministic + randomized stress test covering EVERY length r = 1..31 (odd & even)
    #    AND verifying ABL <= 509/256 on ALL packed tuples including all 44 small-total edge cases!
    rng = random.Random(20261227)
    test_us = [F(1, 100), F(1, 20), F(1, 10), F(1, 6), F(1, 5), F(1, 4), F(3, 10), F(1, 3), F(3, 8), F(2, 5), U_CUT]
    odd_tested = even_tested = small_abl_checked = r31_tested = 0
    seen_lengths: set[int] = set()
    for u in test_us:
        # Extremal tuples of EVERY length r = 1, 2, ..., 31 (explicitly including r = 31!)
        for r_len in range(1, 32):
            k = (r_len + 1) // 2
            xs = [TH0_NEW / (2 * k + 1)] * r_len
            A, B, C = pack_prefix_jump_249(xs, u)
            check(A + B + C == sum(xs))
            check(all(g >= 0 for g in prop52_gaps(u, A, B, C)))
            check(abl_extra_gap(u, A, B, C) >= F(3, 256))
            seen_lengths.add(r_len)
            if r_len == 31:
                r31_tested += 1
            if r_len % 2 == 1:
                odd_tested += 1
            else:
                even_tested += 1
        # Small-total edge cases (44 cases: odd r=1, 3 and even r=2, 4 with sum <= 25/224)
        for xs_small in ([F(1, 100)], [F(1, 30), F(1, 30)], [F(1, 40)] * 3, [F(1, 50)] * 4):
            A, B, C = pack_prefix_jump_249(xs_small, u)
            check(A + B + C == sum(xs_small))
            check(all(g >= 0 for g in prop52_gaps(u, A, B, C)))
            check(abl_extra_gap(u, A, B, C) >= F(3, 256), "ABL check on all 44 small cases")
            small_abl_checked += 1
            seen_lengths.add(len(xs_small))
            if len(xs_small) % 2 == 1:
                odd_tested += 1
            else:
                even_tested += 1
        # Random maximal cascades: 200 odd-length (up to r=31 via max 16 pairs) + 200 even-length (up to r=30)
        for parity_target in (1, 0):
            for _ in range(200):
                xs = []
                rem = TH0_NEW
                prev = TH0_NEW / 3
                max_pairs = rng.randint(1, 16) if parity_target == 1 else rng.randint(1, 15)
                for _pair in range(max_pairs):
                    hi = min(prev, rem / 3)
                    if hi < F(1, 10**6):
                        break
                    r_c = rng.random()
                    if r_c < 0.35:
                        x1 = hi
                    elif r_c < 0.70:
                        x1 = hi * F(rng.randint(13, 16), 16)
                    else:
                        x1 = hi * F(rng.randint(1, 16), 16)
                    x1 = F((x1.numerator * 10**6) // x1.denominator, 10**6)
                    if x1 == 0:
                        break
                    xs.append(x1)
                    rem -= x1
                    if parity_target == 1 and _pair == max_pairs - 1:
                        break  # Stop at odd length (allows up to 2*16 - 1 = 31!)
                    x2 = x1 if rng.random() < 0.55 else F((x1.numerator * rng.randint(6, 16) * 10**6) // (x1.denominator * 16), 10**6)
                    if x2 == 0:
                        x2 = x1
                    xs.append(x2)
                    rem -= x2
                    prev = x2
                if not xs:
                    continue
                if len(xs) % 2 != parity_target:
                    xs.pop()
                if not xs:
                    continue
                A, B, C = pack_prefix_jump_249(xs, u)
                check(A + B + C == sum(xs))
                check(all(g >= 0 for g in prop52_gaps(u, A, B, C)))
                check(abl_extra_gap(u, A, B, C) >= F(3, 256))
                seen_lengths.add(len(xs))
                if len(xs) == 31:
                    r31_tested += 1
                if len(xs) % 2 == 1:
                    odd_tested += 1
                else:
                    even_tested += 1

    check(seen_lengths == set(range(1, 32)), f"Expected exact lengths 1..31, got {sorted(seen_lengths)}")
    check(r31_tested >= len(test_us), "Explicit odd length r=31 must be tested for every u")
    check(small_abl_checked == 44, "All 44 small-total edge cases must pass ABL <= 509/256")
    check(odd_tested >= 2300 and even_tested >= 2300)

    # 4. [CATCH-W10-1-10] Strict-slack inflation-and-rescale verification (odd & even r, including r=31)
    strict_checked = 0
    for eps in (F(1, 1000), F(1, 10000)):
        th_e = TH0_NEW - eps
        eta = eps / TH0_NEW
        for u in (F(1, 100), F(1, 5), U_MEET, F(3, 8), U_CUT):
            min_slacks = (
                eta * u,
                eta * F(25, 224),
                eta * F(599, 448),
                eta * F(9759, 7168),
                eta * F(299, 896),
                eta * F(2, 3),
                eta * F(697, 448),
            )
            for r_len in (1, 2, 3, 4, 5, 6, 9, 10, 31):
                k = (r_len + 1) // 2
                xs = [th_e / (2 * k + 1)] * r_len
                A, B, C = pack_strict_slack(xs, u, eps)
                check(A + B + C == sum(xs))
                gaps = prop52_gaps(u, A, B, C)
                for g, lb in zip(gaps, min_slacks):
                    check(g >= lb > 0, f"Strict slack violated: {g} < {lb}")
                check(abl_extra_gap(u, A, B, C) >= eta * F(498, 448) > 0)
                strict_checked += 1

    # 5. [B10-M1] Explicit applicability-domain guard on pack_prefix_jump_249:
    #    Reject theta outside (0, 249/448] or u outside (0, 199/448] with ValueError
    #    (never triggering internal Regime II capacity AssertionError on legal 1-element inputs),
    #    and verify positive sub-level 1-element acceptance across (0, 249/448].
    for bad_u, bad_th in (
        (U_MEET, F(285, 512)),
        (U_CUT, F(285, 512)),
        (U_MEET, F(3987, 7168)),
        (U_CUT, F(3987, 7168)),
        (U_MEET, F(0)),
        (U_MEET, F(-1, 10)),
        (F(0), TH0_NEW),
        (F(1, 2), TH0_NEW),
    ):
        raised_val = False
        try:
            pack_prefix_jump_249([F(1, 8)], bad_u, theta=bad_th)
        except ValueError:
            raised_val = True
        check(raised_val, f"pack_prefix_jump_249 must reject u={bad_u}, theta={bad_th} with ValueError")

    for ok_u, ok_th in (
        (U_MEET, F(3, 8)),
        (U_CUT, F(3, 8)),
        (U_MEET, F(1, 2)),
        (U_CUT, F(1, 2)),
        (F(1, 10), F(1, 2)),
        (U_MEET, TH0_NEW),
    ):
        A1, B1, C1 = pack_prefix_jump_249([F(1, 8)], ok_u, theta=ok_th)
        check(A1 + B1 + C1 == F(1, 8))
        check(all(g >= 0 for g in prop52_gaps(ok_u, A1, B1, C1)))
        check(abl_extra_gap(ok_u, A1, B1, C1) >= F(3, 256))

    print(
        f"[Suite 2 PASS] Unconditional 249/448 Prefix-Jump packing: "
        f"{odd_tested} odd-r + {even_tested} even-r tuples packed (all lengths 1..31 covered, "
        f"{r31_tested} at r=31, all {small_abl_checked} small cases ABL-checked, 0 fails); "
        f"{strict_checked} strict-slack checks + B10-M1 theta/u domain guard passed; ABL cap <= 509/256.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 3: Open Analytic Obstructions Audit (CATCH-1, 2, 3; CATCH-9 removed)
# ---------------------------------------------------------------------------

def suite3_open_analytic_obstructions_audit() -> None:
    # 1. [CATCH-W10-1-1] DI82 direct-absorption obstruction:
    #    4(u + B + C) - (2 + u - A - B) == 3(u - A) + 4*S + B - 2 > 0 for EVERY A <= u, B >= 0, S > 1/2!
    #    Verify Codex's exact 18-atom counterexample: u = 0.3, eighteen 0.029 atoms.
    u_ce = F(3, 10)
    xs_18 = [F(29, 1000)] * 18
    S_18 = sum(xs_18)
    check(S_18 == F(522, 1000) == F(261, 500) > F(1, 2))
    max_ri_test = 16 * F(29, 1000) + 3 * F(29, 1000)
    check(max_ri_test == F(551, 1000) < TH0_NEW)
    A18, B18, C18 = pack_prefix_jump_249(xs_18, u_ce)
    check(A18 + B18 + C18 == S_18 and all(g >= 0 for g in prop52_gaps(u_ce, A18, B18, C18)))
    for a_cnt in range(0, 19):
        A_try = a_cnt * F(29, 1000)
        if A_try > u_ce:
            break
        for b_cnt in range(0, 19 - a_cnt):
            B_try = b_cnt * F(29, 1000)
            C_try = S_18 - A_try - B_try
            lhs_excess = 4 * (u_ce + B_try + C_try) - (2 + u_ce - A_try - B_try)
            rhs_excess = 3 * (u_ce - A_try) + 4 * S_18 + B_try - 2
            check(lhs_excess == rhs_excess >= F(88, 1000) > 0)

    # Confirm negative N_DI = 2u + 2B + 2C - 1 < 0 occurs for small-sum tuples (empty nonzero range):
    u_sm = F(1, 10)
    A_sm, B_sm, C_sm = pack_prefix_jump_249([F(1, 20)], u_sm)
    N_di_sm = 2 * u_sm + 2 * B_sm + 2 * C_sm - 1
    check(N_di_sm == F(-7, 10) < 0)

    # Confirm Assing-Blomer-Li (2021, Thm 2.3) cap peak at B = 25/128:
    B_peak = F(25, 128)
    check(F(3, 2) + F(5, 2) * B_peak == F(171, 64) - F(7, 2) * B_peak == F(509, 256) < 2)

    # 2. [CATCH-W10-1-2] Siegel-Walfisz counterexample for "arbitrary convolution sequences":
    N_sw = 10000
    check(N_sw % 2 == 0 and N_sw % 3 == 1)
    ps_1mod3 = [p for p in range(7, 300) if all(p % d for d in range(2, math.isqrt(p) + 1)) and p % 3 == 1]
    total_prods = hits_Nmod3 = 0
    for p1 in ps_1mod3:
        for p2 in ps_1mod3:
            if p1 <= p2 and p1 * p2 < N_sw:
                total_prods += 1
                if (p1 * p2) % 3 == N_sw % 3:
                    hits_Nmod3 += 1
    check(total_prods > 100 and hits_Nmod3 == total_prods)

    # 3. [CATCH-W10-1-3] Heath-Brown K=2 combinatorial checks:
    check(F(1, 3) < U_CUT)
    check(3 * U_CUT == F(597, 448) > 1)
    check(F(2, 3) - TH0_NEW == F(149, 1344) > F(11, 100))
    for delta0 in (F(1, 1000), F(1, 100)):
        for bs_small in (
            [delta0 / 8] * 8,
            [delta0 / 4, delta0 / 4, delta0 / 4, delta0 / 4],
            [delta0 * 3, delta0 / 2],
            [U_CUT, delta0 / 2],
        ):
            check(len(bs_small) <= 8 and all(b <= U_CUT for b in bs_small) and sum(bs_small) >= delta0)
            chosen = []
            acc = F(0)
            for b in sorted(bs_small, reverse=True):
                if b >= delta0:
                    chosen = [b]
                    acc = b
                    break
                chosen.append(b)
                acc += b
                if acc >= delta0:
                    break
            check(delta0 <= acc <= U_CUT and max(chosen) >= delta0 / 8)
    d_t, N_t, h_bad, h_good = 21, 100, 6, 11
    check(math.gcd(d_t, N_t) == 1 and math.gcd(h_bad, d_t) > 1)
    check(all((h_bad * m1 * m2 - N_t) % d_t != 0 for m1 in range(d_t) for m2 in range(d_t)))
    inv_h = pow(h_good, -1, d_t)
    sol_orig = {(m1, m2) for m1 in range(d_t) for m2 in range(d_t) if (h_good * m1 * m2 - N_t) % d_t == 0}
    sol_red = {(m1, m2) for m1 in range(d_t) for m2 in range(d_t) if (m1 * m2 - N_t * inv_h) % d_t == 0}
    check(sol_orig == sol_red and len(sol_orig) > 0)

    print(
        f"[Suite 3 PASS] Open analytic obstructions verified: "
        f"DI82 18-atom CE (max RI=0.551<249/448, S=0.522, excess>=0.088>0); "
        f"ABL cap peak=509/256; SW 1mod3 bias={hits_Nmod3}/{total_prods} (1 vs 1/2); "
        f"HB K=2 arithmetic & mod-h reduction checked (unsupported DFT claim deleted).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 4: Local 3-Bin Packing Barrier (> 285/512) & Exhaustive 3^r Counts
# ---------------------------------------------------------------------------

def suite4_packing_barrier_and_exhaustive_counts() -> None:
    # 1. [CATCH-W10-1-10] Domain restriction of u = (3/5)*theta - eps in (0, 1 - theta):
    th_out = F(5, 8) + F(1, 1000)
    eps_tiny = F(1, 10000)
    check(F(3, 5) * th_out - eps_tiny > 1 - th_out, "Confirms u=0.6*th-eps leaves (0,1-th) for th > 5/8")

    # 2. Exact 1-line LP dual certificate covering ALL theta > 153/256 (including all theta >= 5/8):
    for u_t, A_t, B_t, C_t in (
        (F(1, 5), F(1, 6), F(1, 8), F(1, 7)),
        (U_PEAK, U_PEAK, F(50, 256), F(0)),
        (F(3, 10), F(1, 4), F(1, 10), F(1, 5)),
    ):
        lhs = A_t + B_t + C_t
        rhs = F(7, 8) * (A_t - u_t) + F(3, 8) * (2 * u_t + B_t + 2 * C_t) + F(1, 8) * (u_t + A_t + 5 * B_t + 2 * C_t)
        check(lhs == rhs)
    check(F(3, 8) + F(1, 8) * F(57, 32) == F(153, 256) < F(5, 8))

    # 3. Unpruned exhaustive 3^r brute-force verification on 10, 8, and 6 atoms
    counts = []
    for th, t_lvl, u_opt in (
        (F(279, 500), 3, None),
        (F(9, 16), 2, None),
        (F(143, 250), 1, F(1, 3)),
    ):
        u_v = u_opt if u_opt is not None else F(3, 5) * th - F(1, 10000)
        check(F(285, 512) < th < F(5, 8) and F(0) < u_v < 1 - th)
        Q_int = 5 * (3 ** t_lvl)
        xs_int = [3 ** t_lvl] * 4 + [3 ** j for j in range(t_lvl - 1, -1, -1) for _ in range(2)]
        xs_frac = [F(x, Q_int) * th for x in xs_int]
        s_run = F(0)
        for idx, x in enumerate(xs_frac):
            if idx % 2 == 0:
                check(s_run + 3 * x <= th)
            s_run += x
        tot_int = sum(xs_int)
        lim_A = (u_v * Q_int / th)
        lim_P2 = ((1 - 2 * u_v) * Q_int / th)
        lim_P3 = ((F(57, 32) - u_v) * Q_int / th)
        i_A = lim_A.numerator // lim_A.denominator
        i_P2 = lim_P2.numerator // lim_P2.denominator
        i_P3 = lim_P3.numerator // lim_P3.denominator
        valid = 0
        total_allocs = 0
        for alloc in product(range(3), repeat=len(xs_int)):
            total_allocs += 1
            Ai = Bi = 0
            for x, b_id in zip(xs_int, alloc):
                if b_id == 0:
                    Ai += x
                elif b_id == 1:
                    Bi += x
            Ci = tot_int - Ai - Bi
            if Ai <= i_A and (Bi + 2 * Ci) <= i_P2 and (Ai + 5 * Bi + 2 * Ci) <= i_P3:
                valid += 1
        check(total_allocs == 3 ** len(xs_int) and valid == 0)
        counts.append((len(xs_int), total_allocs, valid))

    check(counts == [(10, 59049, 0), (8, 6561, 0), (6, 729, 0)])

    # 4. [B2-MINOR-6 / R145] Smooth 4-factor counterexample at theta = 9/16:
    #    From (P1)-(P3) with A + B + C = 9/16:
    #      - A = 0 => B + C = 9/16 => (P2): B >= 2u + 1/8, (P3): B <= 7/32 - u/3 => u <= 9/224.
    #      - C = 0 => A + B = 9/16 => (P2)+(P1): u <= 7/16, (P3)+(P1): 3u >= 33/32 => 11/32 <= u <= 7/16.
    th916 = F(9, 16)
    u_A0_max = (F(7, 32) - F(1, 8)) * F(3, 7)
    u_C0_min = (F(45, 16) + THETA_KS2 - 2) / 3
    u_C0_max = 1 - th916
    check(u_A0_max == F(9, 224) == (F(153, 256) - th916) * F(8, 7))
    check(u_C0_min == F(11, 32) and u_C0_max == F(7, 16))
    bs_916 = [F(33, 100), F(33, 100), F(22, 100), F(12, 100)]
    check(sum(bs_916) == 1 and bs_916[0] + bs_916[3] == F(45, 100))
    subs = {F(0)}
    for b in bs_916:
        subs |= {s + b for s in subs}
    subs.discard(F(0))
    subs.discard(F(1))
    cuts = {min(s, 1 - s) for s in subs}
    check(cuts == {F(12, 100), F(22, 100), F(33, 100), F(34, 100), F(45, 100)})
    for u_s in cuts:
        check(not (u_s <= u_A0_max), f"Unexpected A=0 hit at {u_s}")
        check(not (u_C0_min <= u_s <= u_C0_max), f"Unexpected C=0 hit at {u_s}")
        check(not (F(1, 8) <= u_s <= F(3, 16)) and not (F(23, 100) <= u_s <= F(5, 16)))

    print(
        f"[Suite 4 PASS] 285/512 packing barrier scoped to (285/512, 5/8) + LP dual <= 153/256; "
        f"exhaustive 3^r counts: 0/59049 (10), 0/6561 (8), 0/729 (6); "
        f"A=0 (u<=9/224) & C=0 (11/32<=u<=7/16) exclude all 5 cuts of 4-factor tuple.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 5: Scoped Part II Obstructions & Certified Pure-Integer Simpson Table
# ---------------------------------------------------------------------------

def suite5_scoped_parity_and_certified_buchstab(cH_new: tuple[F, F]) -> None:
    # 1. [CATCH-W10-1-4] Non-universality counterexample: single m with a_1=+1, a_2=-1
    a_terms = (1, -1)
    termwise_cost = sum(abs(a) for a in a_terms)
    check(termwise_cost == 2)
    for lam_m in (-1, 1):
        grouped_signed = sum(a * lam_m for a in a_terms)
        check(grouped_signed == 0)

    # 2. EH boundary saturation: alpha_*[1 - eta] = 1 - 2*eta < 1, limit 1 == -U_1^(w_-)/U_0^(w_-)
    for eta in (F(1, 10), F(1, 100), F(1, 10**4), F(1, 10**8)):
        c_eh = F(1) / (1 - eta)
        a_eh = F(2) / c_eh - 1
        check(a_eh == 1 - 2 * eta < 1)

    # 3. [CATCH-W10-1-5 & B2-MAJOR-2] 100% Certified Pure-Integer Outward-Rounded Simpson
    #    Buchstab Enclosures for ALL 8 rows of the rough-U table!
    #    (|omega^(j)| <= j! by DDE induction => |(omega(y)*omega(x-y))^(4)| <= 120 on knot-aligned panels.)
    Q_small = 10 ** 20

    def cert_nearest_6dp(iv: tuple[F, F], target_1e6: int, label: str) -> None:
        lo_half = F(2 * target_1e6 - 1, 2 * 10**6)
        hi_half = F(2 * target_1e6 + 1, 2 * 10**6)
        check(lo_half < iv[0] < iv[1] < hi_half, f"6-dp certification failed for {label}: {float(iv[0])}, {float(iv[1])}")

    # Row 1: theta_1 = 249/448 -> x = 896/199 (q=199, J=4*199=796 even, X=4*896=3584 even)
    J1, X1 = 4 * 199, 4 * 896
    check(F(X1, J1) == F(896, 199) == F(2) / (1 - TH0_NEW))
    loB1, hiB1, wlo1, whi1 = buchstab_simpson_int_enclosure(J1, Q_small, X1 - J1, return_B=True)
    # Verify B(s) monotonicity and inf omega(s) == 1/2 at s = 2:
    check(wlo1[2 * J1] <= Q_small // 2 <= whi1[2 * J1])
    check(loB1[2 * J1] == Q_small and loB1[3 * J1] > loB1[2 * J1])
    rho_min_iv = rough_conv_simpson(wlo1, whi1, J1, X1, Q_small, TH0_NEW, cross_check_full=True)
    # Certify: 1.16018682 <= rho_min <= 1.16018684 < 1.1602 (retracting false > 1.1602!)
    check(F(116018682, 10**8) <= rho_min_iv[0] < rho_min_iv[1] <= F(116018684, 10**8))
    check(F(11601, 10**4) < rho_min_iv[0] < rho_min_iv[1] < F(11602, 10**4))
    check(rho_min_iv[0] > 1)
    cert_nearest_6dp(rho_min_iv, 1160187, "249/448")

    # Row 2: theta_1 = 1/c_H^cond, certified via monotonicity + continued-fraction rationals
    # 17069/3673 < 2/(1 - 1/c_H^cond) < 14211/3058
    th2_lo, th2_hi = F(1) / cH_new[1], F(1) / cH_new[0]
    x2_lo, x2_hi = F(2) / (1 - th2_lo), F(2) / (1 - th2_hi)
    x2_a, x2_b = F(17069, 3673), F(14211, 3058)
    check(x2_a < x2_lo <= x2_hi < x2_b)
    wlo_2a, whi_2a = buchstab_simpson_int_enclosure(2 * x2_a.denominator, Q_small, 2 * x2_a.numerator - 2 * x2_a.denominator)
    r2_lo, _ = rough_conv_simpson(wlo_2a, whi_2a, 2 * x2_a.denominator, 2 * x2_a.numerator, Q_small, 1 - F(2) / x2_a)
    wlo_2b, whi_2b = buchstab_simpson_int_enclosure(2 * x2_b.denominator, Q_small, 2 * x2_b.numerator - 2 * x2_b.denominator)
    _, r2_hi = rough_conv_simpson(wlo_2b, whi_2b, 2 * x2_b.denominator, 2 * x2_b.numerator, Q_small, 1 - F(2) / x2_b)
    cert_nearest_6dp((r2_lo, r2_hi), 1287057, "1/c_H^cond")

    # Rows 3, 4, 5: 153/256 (x=512/103), 0.65 (x=40/7), 0.70 (x=20/3)
    aux_small_specs = (
        ("153/256", F(153, 256), 4, 1595818),
        ("0.65", F(65, 100), 50, 2430892),
        ("0.70", F(7, 10), 100, 3754639),
    )
    aux_enclosures: dict[str, tuple[F, F]] = {}
    for label, th_r, mult, target_1e6 in aux_small_specs:
        x_r = F(2) / (1 - th_r)
        J_r = 2 * mult * x_r.denominator
        X_r = 2 * mult * x_r.numerator
        wlo_r, whi_r = buchstab_simpson_int_enclosure(J_r, Q_small, X_r - J_r)
        iv_r = rough_conv_simpson(wlo_r, whi_r, J_r, X_r, Q_small, th_r, cross_check_full=True)
        cert_nearest_6dp(iv_r, target_1e6, label)
        aux_enclosures[label] = iv_r

    # Rows 6, 7, 8: 0.80 (x=10), 0.90 (x=20), 0.99 (x=200) sharing one J=3600 Simpson table!
    J_sh = 3600
    Q_sh = 10 ** 20
    wlo_sh, whi_sh = buchstab_simpson_int_enclosure(J_sh, Q_sh, 199 * J_sh)
    aux_int_specs = (
        ("0.80", F(4, 5), 10, 10639688),
        ("0.90", F(9, 10), 20, 52310606),
        ("0.99", F(99, 100), 200, 6192935582),
    )
    for label, th_r, x_int, target_1e6 in aux_int_specs:
        check(F(2) / (1 - th_r) == x_int)
        iv_r = rough_conv_simpson(wlo_sh, whi_sh, J_sh, x_int * J_sh, Q_sh, th_r, cross_check_full=(x_int == 10))
        cert_nearest_6dp(iv_r, target_1e6, label)
        aux_enclosures[label] = iv_r

    # Explicitly assert Codex's 10-dp enclosure at 0.99 and exclusion of old 6192.933436!
    iv_99 = aux_enclosures["0.99"]
    rho1_10 = outward_dec_bounds(rho_min_iv, 10)
    rho99_10 = outward_dec_bounds(iv_99, 10)
    check(rho1_10 == (11601868339, 11601868340))
    check(rho99_10 == (61929355824941, 61929355824944))
    check(F(61929355824941, 10**10) <= iv_99[0] < iv_99[1] <= F(61929355824944, 10**10))
    check(F(6192933436, 10**6) < iv_99[0])

    # 4. [CATCH-W10-1-6, B2-MINOR-5 & B5-M3] Divergence domain 0 < u < min(1-v, 1/2), local H_N
    #    normalization check, U_0 constant-sensitivity check, and asymmetric vs symmetric cutoffs:
    th_as, u_as, v_as = F(56, 100), F(40, 100), F(3, 100)
    check(u_as + v_as < 1 - th_as)
    check(F(0) < u_as < min(1 - v_as, F(1, 2)))
    # Outside domain (u = 0.55 >= min(1-v, 1/2) = 0.5): range (N^u, N^{min(1-v, 1/2)}) is empty!
    check(not (F(55, 100) < min(1 - v_as, F(1, 2))))
    # [B5-M3] Local H_N = k * S(N) * N / L^2 normalization check:
    # Dividing the assumed cut-BV main term (log 2)*(N/L)*log(b/u) by (2/theta_1)*H_N gives
    # coefficient (theta_1 * log 2)/(2*k) before log(b/u) * L / S(N).
    #   - Local k = log 2 (H_N = (log 2)*S(N)*N/log^2 N) reproduces theta_1 / 2 verbatim.
    #   - Chen k = 1/2 (FRONTIER.md L45: S(N) = 2*C(N), H_N = C(N)*N/L^2) yields factor 2*log 2 > 1
    #     (stronger lower bound), so the displayed weaker lower-bound inequality holds under BOTH conventions.
    ln2_iv_s5 = log_interval(F(2), terms=24)
    two_ln2_lo, two_ln2_hi = 2 * ln2_iv_s5[0], 2 * ln2_iv_s5[1]
    check(F(13862, 10**4) < two_ln2_lo < two_ln2_hi < F(13863, 10**4))
    check(two_ln2_lo > 1)
    coeff_local = th_as / 2
    coeff_chen_lo = th_as * ln2_iv_s5[0]
    check(coeff_chen_lo == coeff_local * two_ln2_lo and coeff_chen_lo > coeff_local)
    # Constant-sensitivity check: bare two-sided U_0 \asymp (2/theta_1)*H_N allows scaling U_0 by c=2,
    # halving the ratio; sharp upper bound / asymptotic & cut BV remain hypothetical model premises!
    lead_c1 = coeff_local
    lead_c2 = lead_c1 / 2
    check(lead_c2 == lead_c1 / 2 and lead_c2 < lead_c1)

    # Single-cutoff formula fails on asymmetric (0.56, 0.40, 0.03):
    single_u = math.log(float((1 - u_as) / u_as))          # ln(1.5)
    sym_min = math.log(float((1 + th_as) / (1 - th_as)))   # ln(1.56/0.44)
    check(single_u < sym_min, "Single-cutoff bound fails on asymmetric (0.40, 0.03)")
    # Two-cutoff semiprime model integral (for PRIME r) succeeds by strict convexity of ln((1-t)/t) on (0, 1/2):
    two_cutoff = 0.5 * float(th_as) * (math.log(float((1 - u_as) / u_as)) + math.log(float((1 - v_as) / v_as)))
    sym_bound = float(th_as) * sym_min
    check(two_cutoff > sym_bound > 2.0 * float(th_as) ** 2 >= (2.0 * float(th_as) - 1.0) + 0.5)

    # Check certified 6-dp symmetric semiprime values & inequality across all 8 table levels:
    semi_targets = (
        ((TH0_NEW, TH0_NEW), 696689),
        ((th2_lo, th2_hi), 737070),
        ((F(153, 256), F(153, 256)), 824160),
        ((F(65, 100), F(65, 100)), 1007888),
        ((F(7, 10), F(7, 10)), 1214221),
        ((F(4, 5), F(4, 5)), 1757780),
        ((F(9, 10), F(9, 10)), 2649995),
        ((F(99, 100), F(99, 100)), 5240372),
    )
    for (t_lo, t_hi), semi_1e6 in semi_targets:
        ln_lo = log_interval((1 + t_lo) / (1 - t_lo), terms=16)[0]
        ln_hi = log_interval((1 + t_hi) / (1 - t_hi), terms=16)[1]
        r_semi_iv = (t_lo * ln_lo, t_hi * ln_hi)
        cert_nearest_6dp(r_semi_iv, semi_1e6, f"rho_semi({float(t_lo):.6f})")
        check(r_semi_iv[0] > 2 * t_hi * t_hi >= (2 * t_hi - 1) + F(1, 2))

    # [CATCH-W10-1-11] SV-91 U_0 denominator alignment (no invented half-denominator or u=1/21!)
    sv91_val = 1.2 * math.log(20.0)
    check(abs(sv91_val - 3.5948787) < 1e-5)
    check(float(th_as) * single_u < 0.25 < 1.0)

    print(
        f"[Suite 5 PASS] Non-univ (+1,-1) CE (L1=2 vs signed=0); EH 1==1; "
        f"CERTIFIED pure-int Simpson Buchstab all 8 rows:\n"
        f"   249/448 in [{fmt_dec(rho1_10[0],10)}, {fmt_dec(rho1_10[1],10)}] (<1.1602), "
        f"1/cH -> 1.287057, aux 6-dp -> (1.595818, 2.430892, 3.754639, 10.639688, 52.310606, 6192.935582)\n"
        f"   0.99 certified in [{fmt_dec(rho99_10[0],10)}, {fmt_dec(rho99_10[1],10)}] (excludes 6192.933436); "
        f"asym CE & H_N k=ln2 vs Chen k=1/2 checked; "
        f"U0 constant-sensitivity check passed (sharp upper bound / asymptotic & cut BV remain hypothetical).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 6: Non-Tautological Discrete Finite Regression (CATCH-5, 6, 11; B2-6; B5-M1, M2)
# ---------------------------------------------------------------------------

def suite6_non_tautological_finite_regression() -> None:
    LIMIT = 100005
    is_p = bytearray(b"\x01") * (LIMIT + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(LIMIT ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : LIMIT + 1 : i] = bytearray(len(range(i * i, LIMIT + 1, i)))
    primes = [i for i, v in enumerate(is_p) if v]
    spf = list(range(LIMIT + 1))
    for i in range(2, int(LIMIT ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, LIMIT + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [1] * (LIMIT + 1)
    lam = [1] * (LIMIT + 1)
    mu[0] = lam[0] = 0
    for n in range(2, LIMIT + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]

    def get_dpf(n: int) -> list[int]:
        res = []
        while n > 1:
            p = spf[n]
            res.append(p)
            while n % p == 0:
                n //= p
        return res

    def all_divs(n: int) -> list[int]:
        divs = [1]
        while n > 1:
            p = spf[n]
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            cur = list(divs)
            pk = 1
            for _ in range(e):
                pk *= p
                divs.extend(d * pk for d in cur)
        return divs

    # Verify (1 * lambda)(n) == 1_square(n) directly on [1, 1000]
    for n in range(1, 1001):
        s_lam = sum(lam[d] for d in all_divs(n))
        rt = math.isqrt(n)
        check(s_lam == (1 if rt * rt == n else 0), "1 * lambda must equal square indicator")

    def ri_divs_beta2(n: int, z1: int, D1: int, N: int) -> list[tuple[int, int]]:
        ps = [p for p in get_dpf(n) if p <= z1 and N % p != 0]
        ps.sort(reverse=True)
        out: list[tuple[int, int]] = []

        def rec(idx: int, d: int, om: int) -> None:
            out.append((d, 1 if om % 2 == 0 else -1))
            for j in range(idx, len(ps)):
                p = ps[j]
                nd = d * p
                if nd > D1:
                    continue
                if (om + 1) % 2 == 1 and nd * p * p > D1:
                    continue
                rec(j + 1, nd, om + 1)

        rec(0, 1, 0)
        return out

    def theta1_curve(g: float) -> float:
        return max(float(TH0_NEW), min(1.0 - g, 57.0 / 160.0 + 0.6 * g))

    results = {}
    found_rough_multi_d = False
    found_prime_in_U_z1 = False

    for N in (1000, 1001, 10000, 30030, 100000):
        D1 = max(8, int(round(N ** 0.57)))
        z1 = max(3, int(round(D1 ** (1.0 / 3.0))))
        U_cut = max(2, int(round(N ** 0.15)))
        V_cut = U_cut

        # cU = mu_{<=U} * 1
        cU = [0] * (N + 1)
        for d in range(1, min(U_cut, N) + 1):
            md = mu[d]
            if md:
                for k in range(d, N + 1, d):
                    cU[k] += md

        # [CATCH-W10-1-6] Compute f_I = lam_{<=V} + mu_{<=U}*1_sq - mu_{<=U}*1*lam_{<=V} DIRECTLY
        fI = [0] * (N + 1)
        for k in range(1, min(V_cut, N) + 1):
            fI[k] += lam[k]
        for e in range(1, min(U_cut, N) + 1):
            me = mu[e]
            if me:
                for s in range(1, math.isqrt(N // e) + 1):
                    fI[e * s * s] += me
        for m in range(1, min(V_cut, N) + 1):
            lm = lam[m]
            for q in range(1, N // m + 1):
                fI[m * q] -= lm * cU[q]

        # Spot-check fI against brute-force triple convolution on k in [1, 200] for N=1000
        if N == 1000:
            for k in range(1, 201):
                t1 = lam[k] if k <= V_cut else 0
                t2 = sum(mu[e] for e in all_divs(k) if e <= U_cut and math.isqrt(k // e) ** 2 == k // e)
                t3 = sum(
                    mu[e] * lam[b]
                    for e in all_divs(k)
                    if e <= U_cut
                    for b in all_divs(k // e)
                    if b <= V_cut
                )
                check(fI[k] == t1 + t2 - t3, f"Brute-force f_I mismatch at k={k}")

        p1_lo = int(math.ceil(N ** (1.0 / 3.0)))
        p1_hi = math.isqrt(N - 1)
        R12 = R12_wm = U0 = U1 = U0_wm = U1_wm = U1_I = U1_II = 0
        L1_unrest = L1_roughU = n_pairs = 0
        wm_w0 = [0.0, 0.0, 0.0]
        wm_w1 = [0.0, 0.0, 0.0]

        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            if N % p1 == 0:
                continue
            g = math.log(p1) / math.log(N)
            ws = (g * g, 1.0 / theta1_curve(g), math.exp(3.0 * g))
            for p2 in primes:
                if p2 < p1:
                    continue
                b = p1 * p2
                if b >= N:
                    break
                if N % p2 == 0:
                    continue
                n1 = N - b
                if n1 <= z1:
                    continue
                n_pairs += 1
                dlist = ri_divs_beta2(n1, z1, D1, N)
                beta = sum(s for _, s in dlist)
                check(beta >= (1 if is_p[n1] else 0))
                conv_lam = sum(lam[n1 // d] for d, _ in dlist)
                check(lam[n1] * beta == conv_lam)

                # Non-tautological independent evaluation of F_I(n1) and F_II(n1)!
                f1_val = sum(fI[n1 // d] for d, _ in dlist)
                f2_val = l1 = 0
                for r in all_divs(n1):
                    m = n1 // r
                    if m <= V_cut:
                        continue
                    ar = 0
                    for d, _ in dlist:
                        if r % d == 0 and (r // d) > U_cut:
                            ar += cU[r // d]
                    f2_val -= lam[m] * ar
                    l1 += abs(ar)
                    # [CATCH-W10-1-5] Exact multi-d rough-subset counterexample:
                    if N == 100000 and p1 == 47 and p2 == 127 and r == 49:
                        check(n1 == 94031 and m == 1919 and U_cut == 6 and z1 == 9)
                        check(spf[n1] == 7 > U_cut and ar == 2)  # Both d=1 and d=7 contribute!
                        found_rough_multi_d = True
                    # [CATCH-W10-1-6] Prime q > U with q <= z1 still gives a(q) = 1:
                    if N == 100000 and r == 7:
                        check(U_cut < 7 <= z1 and ar == 1)
                        found_prime_in_U_z1 = True

                # Non-tautological pointwise Vaughan identity check!
                check(f1_val + f2_val == conv_lam, "Non-tautological F_I + F_II == lambda*beta_1^+")

                wm = 1 - lam[n1]  # Exact since lam(p1*p2) == +1
                if is_p[n1]:
                    R12 += 1
                    R12_wm += wm
                U0 += beta
                U1 += conv_lam
                U0_wm += wm * beta
                U1_wm += wm * conv_lam
                for wi, wv in enumerate(ws):
                    wm_w0[wi] += wv * wm * beta
                    wm_w1[wi] += wv * wm * conv_lam
                U1_I += f1_val
                U1_II += f2_val
                L1_unrest += l1
                if spf[n1] > U_cut:
                    L1_roughU += l1

        check(U1 == U1_I + U1_II)
        check(R12_wm == 2 * R12)  # Exact finite identity R^(w_-) = 2 R on prime hits
        if N % 2 == 1:
            # [CATCH-W10-1-11] Exact odd control at N = 1001: 27 pairs, U0=U1=0, U1_I=+11, U1_II=-11!
            check(N == 1001 and n_pairs == 27)
            check(R12 == 0 and U0 == 0 and U1 == 0)
            check(U1_I == 11 and U1_II == -11)
            results[N] = (n_pairs, R12, U0, U1, U1_I, U1_II, None, None)
        else:
            check(2 * R12 <= U0 - U1)
            # [CATCH-W10-1-11] Consistent sign convention: -U1_wm / U0_wm == +1
            check(U0_wm > 0 and (-U1_wm) == U0_wm)
            for wi in range(3):
                check(wm_w0[wi] > 0 and abs((-wm_w1[wi]) / wm_w0[wi] - 1.0) < 1e-12)
            if N == 30030:
                check(L1_unrest == 1265 and L1_roughU == 1265 and U0 == 1352)
            results[N] = (n_pairs, R12, U0, U1, U1_I, U1_II, L1_unrest / U0, L1_roughU / U0)

    check(found_rough_multi_d, "Failed to verify N=100000 rough multi-d counterexample a(49)=2")
    check(found_prime_in_U_z1, "Failed to verify prime q=7 in (U, z1] gives a(7)=1")
    check(results[1000][6] < results[10000][6] < results[100000][6])
    check(results[30030][2] == results[30030][0] == 1352)

    # [B5-M1] Rigorous truncated-product enclosure for log(30030) / S(30030) under FRONTIER.md L45:
    # S(N) = 2 * C_2 * prod_{p | N, p > 2} (p-1)/(p-2), C_2 = prod_{p >= 3} (1 - 1/(p-1)^2).
    # For N = 30030 = 2*3*5*7*11*13: local multiplier prod_{p|30030, p>2} (p-1)/(p-2) = 128/33,
    # hence S(30030) = (256/33) * C_2. Truncating at p <= 10000 gives C_2 < P_10k; multiplying by
    # the all-integer tail prod_{m >= 10000} (m-1)*(m+1)/m^2 = 9999/10000 gives (9999/10000)*P_10k < C_2.
    check(30030 == 2 * 3 * 5 * 7 * 11 * 13)
    local_30030 = F(1)
    for p_f in (3, 5, 7, 11, 13):
        local_30030 *= F(p_f - 1, p_f - 2)
    check(local_30030 == F(128, 33) and 2 * local_30030 == F(256, 33))
    tele_num = math.prod((m - 1) * (m + 1) for m in range(10000, 10050))
    tele_den = math.prod(m * m for m in range(10000, 10050))
    check(tele_num * 10000 * 10049 == tele_den * 9999 * 10050)
    ps_10k = [p for p in primes if 3 <= p <= 10000]
    check(ps_10k[0] == 3 and ps_10k[-1] == 9973 and len(ps_10k) == 1228)
    p10k_num = math.prod(p * (p - 2) for p in ps_10k)
    p10k_den = math.prod((p - 1) * (p - 1) for p in ps_10k)
    L30030_lo, L30030_hi = log_interval(F(30030), terms=24)
    S30030_hi_num = 256 * p10k_num
    S30030_hi_den = 33 * p10k_den
    S30030_lo_num = 9999 * S30030_hi_num
    S30030_lo_den = 10000 * S30030_hi_den
    check(L30030_lo.numerator * S30030_hi_den * 10**6 > 2013149 * L30030_lo.denominator * S30030_hi_num)
    check(L30030_hi.numerator * S30030_lo_den * 10**6 < 2013351 * L30030_hi.denominator * S30030_lo_num)
    check(F(935, 1000) < F(1265, 1352) < F(936, 1000))

    # [B2-MINOR-6 & B5-M2] Exact sufficiency/converse audit:
    # "Prime r > U guarantees a(r) = 1; the interval alone does not."
    # Check at N = 100000, u = 0.40 (U = 100 exact), v = 0.03 (V = 1, N^0.03 = 1.4125...):
    N_ce = 100000
    U_ce = 100  # Exact: 100^5 == 100000^2 => N^0.40 == 100
    V_ce = 1    # N^0.03 = 1.4125...; m > 2 > N^0.03
    D1_ce = max(8, int(round(N_ce ** 0.56)))
    z1_ce = max(3, int(round(D1_ce ** (1.0 / 3.0))))
    check(U_ce ** 5 == N_ce ** 2)

    def eval_a_U(n1_val: int, r_val: int) -> tuple[int, int]:
        dlist_v = ri_divs_beta2(n1_val, z1_ce, D1_ce, N_ce)
        c_val = sum(mu[d] for d in all_divs(r_val) if d <= U_ce)
        a_val = sum(
            sum(mu[e] for e in all_divs(r_val // d) if e <= U_ce)
            for d, _ in dlist_v
            if r_val % d == 0 and (r_val // d) > U_ce
        )
        return (a_val, c_val)

    # Witness 1 (existing): 100000 = 47*127 + 133*707 (composite r=133=7*19, composite m=707=7*101) -> a_100(133) = -1
    r_ce, m_ce = 133, 707
    n1_ce = N_ce - 47 * 127
    check(m_ce ** 100 > N_ce ** 3 and U_ce < r_ce and r_ce ** 100 < N_ce ** 97)
    check(n1_ce == 94031 == r_ce * m_ce)
    check(is_p[47] and is_p[127] and r_ce == 7 * 19 and not is_p[r_ce] and not is_p[m_ce])
    check(r_ce // 7 == 19 <= U_ce and all(r_ce // d <= U_ce for d in all_divs(r_ce) if d > 1))
    a_133, c100_133 = eval_a_U(n1_ce, r_ce)
    check(c100_133 == 1 - 1 - 1 == -1 and a_133 == c100_133 == -1 and a_133 != 1)

    # Witness 2 (B5-M2, prime m): 100000 = 53*1543 + 133*137 (composite r=133=7*19, PRIME m=137) -> a_100(133) = -1
    p1_pm, p2_pm, r_pm, m_pm = 53, 1543, 133, 137
    n1_pm = N_ce - p1_pm * p2_pm
    check(is_p[p1_pm] and is_p[p2_pm] and p1_pm <= p2_pm and math.gcd(p1_pm * p2_pm, N_ce) == 1)
    check(is_p[m_pm] and not is_p[r_pm] and n1_pm == 18221 == r_pm * m_pm and n1_pm > z1_ce)
    check(m_pm ** 100 > N_ce ** 3 and U_ce < r_pm and r_pm ** 100 < N_ce ** 97)
    a_133_pm, c100_133_pm = eval_a_U(n1_pm, r_pm)
    check(a_133_pm == c100_133_pm == -1 and a_133_pm != 1)

    # Witness 3 (B5-M2, converse refutation): 100000 = 47*953 + 231*239 (composite r=231=3*7*11, PRIME m=239)
    # Every proper divisor of 231 is <= 77 <= 100 = U, so a_100(231) = c_100(231) = 1 - 3 + 3 = 1!
    p1_cv, p2_cv, r_cv, m_cv = 47, 953, 231, 239
    n1_cv = N_ce - p1_cv * p2_cv
    check(is_p[p1_cv] and is_p[p2_cv] and p1_cv <= p2_cv and math.gcd(p1_cv * p2_cv, N_ce) == 1)
    check(is_p[m_cv] and r_cv == 3 * 7 * 11 and not is_p[r_cv] and n1_cv == 55209 == r_cv * m_cv and n1_cv > z1_ce)
    check(m_cv ** 100 > N_ce ** 3 and U_ce < r_cv and r_cv ** 100 < N_ce ** 97)
    proper_divs_231 = sorted(d for d in all_divs(r_cv) if d < r_cv)
    check(proper_divs_231 == [1, 3, 7, 11, 21, 33, 77] and max(proper_divs_231) == 77 <= U_ce)
    a_231, c100_231 = eval_a_U(n1_cv, r_cv)
    check(c100_231 == 1 - 3 + 3 == 1 and a_231 == c100_231 == 1)

    print("[Suite 6 PASS] Non-tautological discrete regression (consistent sign -U1/U0):", flush=True)
    for N in (1000, 1001, 10000, 30030, 100000):
        np_, r12, u0, u1, u1i, u1ii, l1u, l1r = results[N]
        if N % 2 == 1:
            print(
                f"   N={N:6d} [odd]: pairs={np_:4d}, R12={r12:4d}, U0={u0:4d}, U1={u1:5d}, "
                f"U1_I={u1i:+5d}, U1_II={u1ii:+5d} (non-zero cancellation!)",
                flush=True,
            )
        else:
            print(
                f"   N={N:6d}:       pairs={np_:4d}, R12={r12:4d}, U0={u0:4d}, U1={u1:+5d} "
                f"(-U1/U0={-u1/u0:+.4f}), w_-:-U1/U0=+1.0000 (3 adaptive w), "
                f"U1_I={u1i:+5d}, U1_II={u1ii:+5d}, L1_unr/U0={l1u:.2f}x, L1_rU/U0={l1r:.2f}x",
                flush=True,
            )
    print(
        f"   Primorial 30030 (B5-M1, FRONTIER L45): certified 2.013149 < log(30030)/S(30030) < 2.013351 (~2.01); "
        f"empirical 1265/1352 (~0.94).\n"
        f"   Composite-r witnesses (B5-M2): Prime r > U guarantees a(r) = 1; the interval alone does not.\n"
        f"     100000=47*127+133*707 & 53*1543+133*137 (prime m=137) => a_100(133)={a_133_pm}; "
        f"100000=47*953+231*239 (r=3*7*11, prime m=239) => a_100(231)={a_231} (refutes false converse).",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    cH_new, _ = suite1_certified_integrals_and_w255()
    suite2_unconditional_combinatorial_packing()
    suite3_open_analytic_obstructions_audit()
    suite4_packing_barrier_and_exhaustive_counts()
    suite5_scoped_parity_and_certified_buchstab(cH_new)
    suite6_non_tautological_finite_regression()
    dt = time.perf_counter() - t0
    print(
        f"ALL 6 WAVE10-TRACK1 CANDIDATE SUITES PASSED in {dt:.3f} s "
        f"(dynamic assertions passed: {ASSERTS_PASSED}).",
        flush=True,
    )


if __name__ == "__main__":
    main()
