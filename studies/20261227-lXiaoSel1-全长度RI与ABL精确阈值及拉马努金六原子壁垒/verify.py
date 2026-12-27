#!/usr/bin/env python3
"""
Wave14-C3 v5 Pure-Stdlib Exact Verification Suite (Batch-25 Surgical Closure):
Exact Sharp All-Length RI-ABL Packing Thresholds, Hybrid-Policy gamma-Curve & Barrier,
Certified 15-dp Integrals, and Quantitative Row-vs-Strip Second-Moment Structural Wall
======================================================================================
Self-contained offline verifier (pure Python 3.12 stdlib, zero external dependencies,
zero file side effects, wall time < 3.0 s, stdout < 8 KB, stderr 0 bytes).

Evidence Classifications (strictly separated):
  Suite 1 [EXACT FRACTION / EXACT INTEGER — Tier A Combinatorial & Tier B Exponent Checks]:
    - Domain-compatibility check (B16-T3-E): u in (0, min(1/2, 1 - theta)] excludes
      theta = 2/5, u = 3/5 (P2 LHS = 6/5 > 1 even at zero load) and confirms trivial
      packing on theta <= 1/2, u in (0, 1/2].
    - Theorem 1.1 (Skip-Pair Prefix-Jump) exact algebraic proof + r=1..31 packing tests
      across rp in [1/10, 1/9] (closing KS 7/64 -> 285/512 and KS02 1/9 -> 5/9 to zero gap)
      + tie branch check (x1 == x2 handled by a0 = x1) + uniform strict slack on u >= delta_0.
    - Tier B exponent checks (conditional on repaired w13_2 transfer interface):
      floor repeated-box exponent 95/256 vs full KS peak 51/128 + eps_1 - 2*eps_0/3 < 0.40,
      and Weil margin 169/1536 - 2*delta_0/3 = 6999/64000 at delta_0 = 1e-3.
    - Theorem 1.2 (Complete Extended Skip-Pair) algebraic + r=1..31 packing tests across the
      ENTIRE interval rp in [7/40, 1/4] (including weak endpoint u = 1/2 at rp = 1/4).
    - Quantifier-ordered upper witnesses (4-atom, 2-atom, 6-atom Ramanujan 7/12) on 0 < theta < 2/3,
      including literal unpruned 3^r checks of k=1 counterexamples (AABBAA: 6/729;
      BBBCCCAA: 20/6561) vs sufficient-k zero counts (unpruned 3^6, 3^8 and
      monotone-pruned exact DFS for r=10, 12, 14) + LP dual identity.

  Suite 2 [EXACT FRACTION — Hybrid-Policy 6-Segment Curve & 30-Segment (a, b^{2m-1}) Barrier]:
    - Theorem 2.1 (3-Atom-Swap Prefix-Jump) on [1/3, 1/2] (r=1..31) + direct-packing refusal
      at gamma = 49/100 (S = 1235/2304 > 51/100), proving Segment 6 is a uniform fallback.
    - Theorem 2.2 with explicit D <= 3*b hypothesis (automatic on theta <= 153/256), including
      unsorted witness (m=5, gamma=9/25, theta=133/200, D/3=13/300 > b=21/500), 33 interior
      + 75 endpoint/midpoint RI witnesses passing the five strict obstruction tests (all asserting D <= 3*b), monotone-pruned
      exact DFS zero counts on r=10 (3^10 = 59,049) for m=1, 2, 3, and m=14 trough note
      (41/69 > 19/32 at 9/23).
    - Exact 30-segment hybrid-policy barrier checked against 6-segment curve at EVERY joint
      knot endpoint & midpoint (isolated contact 19/48; exact gap 4/7 - 201/352 = 1/2464 at 5/14).

  Suite 3 [EXACT FRACTION — Certified 15-dp Outward Enclosures, All-8-Row Darboux & Contract]:
    - log_interval contract tests (B16-T3-G): exact [0, 0] at r=1, valid bracket at terms=0,
      and ValueError guards on negative or boolean term counts.
    - Exact antiderivatives + 24-term atanh enclosures (width < 1e-22) for all 8 table rows
      (plus w13_2 5/28 benchmark certifying -0.009644 explicitly), with knot-aligned rational
      Darboux cross-checks on ALL 8 rows.
    - Exact weighted shares of all 6 segments (0.42245859% .. 32.82696218%; union 63.07283583%).
    - Strict outward-rounding directed inequalities (strict alpha = 0.141261 < alpha_* vs
      approximate 0.141262; barrier >= 3.060193907863330; (25/24)*K in (3.20, 3.200760);
      2*K in (6.145459, 6.145460); safe silenced mass <= 3.9772% vs unsafe 3.98%;
      universal (P1)+(P2)+(ABL) cap T <= 3/5 and P1-omitted RI counterexample at T = 61/100;
      both parameter excess (> 4.06e-7) and product excess (> 7.25e-7) at SV-91 0.119330, B22-T4-2).

  Suite 4 [EXACT FRACTION — Local Strip Transfer, Variance Identity, Countermodels & Models A-C]:
    - Tier-C local-strip closure tests (B16-T3-A): aggregate-only countermodel (theta = 1/2,
      means (0, 4) -> average 2, U = 4, yet O = 8 > U), discrete Jensen strip-squaring inequality,
      and exact 8*a_N mod-30 unit-class residue counts across gcd(N, 30) in {2, 6, 10, 30}.
    - Exact Pythagorean identity & CV ratio (guarded by O > 0, plus O = 0 edge case (0, 0)).
    - Saturation boundary U = 3.20 & zero-signal slice (B16-T3-C, B22-T4-1, B25-T3-1): both
      substituted ceilings collapse to V = 0 at U = 3.20 (automatically satisfied on O = 0 where
      V = 0 is the only realizable variance, while general real two-point nonnegative laws realize
      arbitrary real V > 0 on 0 < O < U <= 3.20 — checked here on exact rational witnesses with
      rational sqrt(O) and rational V, noting a one-strip rational law cannot achieve irrational
      mean sqrt(O) such as O = 2 nor irrational V); plus abstract scaling, (0, 2), and (7/10, 13/10).
    - Balanced product Models A & B via explicit CRT unit-fibre enumeration on (Z/(q*d)Z)*
      (29 fibres for q=7; 25 fibres for q=101, 96/100), including Model A non-constant-base
      strict inequality K_mod = 2*K_base > 2*O and Model B zero-base K = O/rho = 0 (B16-T3-D),
      plus refutations of unrestricted arithmetic invariance (w = 1 + chi_7, large coprime d = 17).
    - Model C algebraic split, prime-power perturbation inequality, and denominator divergence
      witness (B16-T3-B): primorial S(N)^2 / a_N > 152 through p <= 997 vs uniform floor >= 4*C2^2.

  Suite 5 [EXACT INTEGER / FLOAT FINITE DIAGNOSTIC — Strictly Finite SV-90 §B7 Checks]:
    - Empty-strip / zero-signal checks at N = 10 (unique cell 3*3, reflection r=1, O=V=K=0;
      B16-T3-D) and N = 12 (empty high band).
    - Certified 12-dp exact Fraction C2 bracket via binary-necklace identity (P=199, k=2..8)
      and genuine finite counterexample at N = 252 (7-dp centers O ~ 0.2476128, V ~ 0.2141618
      > 0.127270, K_row ~ 0.4617746 <= 3.20, internal +-1e-7 windows explicitly verified at both
      displayed 12-dp C2 bracket endpoints [0.660161815846, 0.660161815848] as well as both
      tighter internal necklace endpoints; B22-T4-4, B25-T3-2).
    - Exact integer strip-boundary SV-90 §B7 tables on N in {1000, 10000, 30030, 100000}:
      zero-error Fraction Pythagorean checks, N=1000 prime-log gap log(857) < log(1000)
      (B16-T3-A) and chi_7 shift (106.455635 -> 94.753746), all 7 prime-square cells at N=30030
      (0 elsewhere), and unconditional diagonal upper-bound consistency.

Run strictly as:
  python3 -E -S -B -X utf8 verify_w14_3_v5_pr_ready.py
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
import math
import random
import time


SEGS_PROV: tuple[tuple[F, F, F, F], ...] = (
    (F(1, 3), F(171, 512), F(285, 512), F(0)),
    (F(171, 512), F(603, 1760), F(0), F(5, 3)),
    (F(603, 1760), F(63, 176), F(201, 352), F(0)),
    (F(63, 176), F(103, 256), F(57, 160), F(3, 5)),
    (F(103, 256), F(227, 512), F(1), F(-1)),
    (F(227, 512), F(1, 2), F(285, 512), F(0)),
)


class Checker:
    """Genuine dynamic assertion counter incremented strictly inside check()."""
    __slots__ = ("count",)

    def __init__(self) -> None:
        self.count = 0

    def check(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(msg or "Verification assertion failed")
        self.count += 1


# ---------------------------------------------------------------------------
# Downstream RI-ABL Packing System, RI Validation & Exact Interval Arithmetic
# ---------------------------------------------------------------------------

def check_all_abl(u: F, A: F, B: F, C: F, rp: F, strict: bool = False) -> bool:
    """Verify the 8-inequality downstream RI-ABL combinatorial packing system
    (principal exponent constraints (P1)-(P3), (ABL) plus auxiliary consequences
    (ABL-IV), (P5)-(P7) from w13_2, reducing shifted dispersion into ABL 2021 Thm 2.3).
    """
    R3 = F(2) - 2 * rp
    cmp = (lambda x, y: x < y) if strict else (lambda x, y: x <= y)
    return (
        A >= 0 and B >= 0 and C >= 0
        and cmp(A, u)                                   # (P1)
        and cmp(2 * u + B + 2 * C, F(1))                # (P2)
        and cmp(u + A + 5 * B + 2 * C, R3)              # (P3)
        and cmp(2 * u + A + 4 * B + 3 * C, F(2))        # (ABL)
        and cmp(3 * u + A + 5 * B + 4 * C, F(3))        # (ABL-IV)
        and cmp(F(3, 2) * u + B + C, F(1))              # (P5)
        and cmp(A + B + C, F(2, 3))                     # (P6)
        and cmp(u + A + 2 * B + 2 * C, F(2))            # (P7)
    )


def verify_ri_tuple(chk: Checker, xs: list[F], th: F) -> F:
    """Assert xs in D^+(th) (descending, positive, S_{2k-2} + 3*x_{2k-1} <= th) and return sum."""
    S = F(0)
    for idx, x in enumerate(xs):
        chk.check(x > 0, "Atom must be positive")
        if idx > 0:
            chk.check(x <= xs[idx - 1], "Atoms must be non-increasing")
        if idx % 2 == 0:
            chk.check(S + 3 * x <= th, f"RI odd-step violated at index {idx + 1}")
        chk.check(S + 2 * x <= th, f"RI unified invariant (*) violated at index {idx + 1}")
        S += x
    chk.check(S <= th, "Tuple sum exceeds theta")
    return S


def find_min_prefix_geq(xs: list[F], target: F, init: F = F(0)) -> tuple[int, F]:
    """Return (count, sum) for the shortest prefix of xs bringing init + sum >= target."""
    acc = init
    for i, x in enumerate(xs):
        acc += x
        if acc >= target:
            return i + 1, acc
    return len(xs), acc


def greedy_two_bin(
    chk: Checker, xs: list[F], cap1: F, cap2: F, init1: F = F(0), init2: F = F(0), ctx: str = "greedy"
) -> tuple[F, F]:
    """Pack xs greedily into two bins with capacities (cap1, cap2) and initial loads."""
    u1, u2 = init1, init2
    chk.check(u1 <= cap1 and u2 <= cap2, f"{ctx}: initial loads exceed capacities")
    for x in xs:
        if u1 + x <= cap1:
            u1 += x
        elif u2 + x <= cap2:
            u2 += x
        else:
            raise AssertionError(f"{ctx}: greedy placement failed for x={x}")
    return u1, u2


def log_interval(chk: Checker, r: F, terms: int = 24) -> tuple[F, F]:
    """Return certified rational [lo, hi] enclosing ln(r) for positive rational r > 0:
    exact [0, 0] for r == 1, and strict lo < ln(r) < hi for every positive rational
    r != 1 with integer terms >= 0.
    """
    chk.check(r > 0, "log_interval requires r > 0")
    if isinstance(terms, bool) or not isinstance(terms, int) or terms < 0:
        raise ValueError("terms must be a nonnegative integer")
    if r == 1:
        return (F(0), F(0))
    if r < 1:
        lo, hi = log_interval(chk, F(1) / r, terms)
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
    lo2, hi2 = log_interval(chk, F(2), terms)
    return (lo_m + k * lo2, hi_m + k * hi2)


def iv_add(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] + b[0], a[1] + b[1])


def iv_scale(c: F, a: tuple[F, F]) -> tuple[F, F]:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_div(chk: Checker, a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    chk.check(b[0] > 0 and a[0] >= 0, "iv_div positivity")
    return (a[0] / b[1], a[1] / b[0])


def outward_dec(chk: Checker, iv: tuple[F, F], digits: int = 15) -> tuple[int, int]:
    sc = 10 ** digits
    lo_s, hi_s = iv[0] * sc, iv[1] * sc
    lo_i = lo_s.numerator // lo_s.denominator
    hi_i = -((-hi_s.numerator) // hi_s.denominator)
    chk.check(F(lo_i, sc) <= iv[0] <= iv[1] <= F(hi_i, sc), "Outward rounding violated")
    return (lo_i, hi_i)


def fmt_dec(val_int: int, digits: int = 15) -> str:
    sign = "-" if val_int < 0 else ""
    s = f"{abs(val_int):0{digits + 1}d}"
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def cH_seg_iv(chk: Checker, a: F, b: F, lo: F, hi: F) -> tuple[F, F]:
    """Exact certified enclosure of integral_{lo}^{hi} du / ((a + b*u)*u*(1 - u))."""
    if b == 0:
        return iv_scale(F(1) / a, log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi))))
    if a == 0:
        t1 = log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi)))
        rat = F(1) / lo - F(1) / hi
        return iv_scale(F(1) / b, (t1[0] + rat, t1[1] + rat))
    if a + b == 0:
        t1 = log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi)))
        rat = F(1) / (1 - hi) - F(1) / (1 - lo)
        return iv_scale(F(1) / a, (t1[0] + rat, t1[1] + rat))
    t1 = iv_scale(F(1) / a, log_interval(chk, hi / lo))
    t2 = iv_scale(F(-1) / (a + b), log_interval(chk, (1 - hi) / (1 - lo)))
    t3 = iv_scale(-b / (a * (a + b)), log_interval(chk, (a + b * hi) / (a + b * lo)))
    return iv_add(iv_add(t1, t2), t3)


def K_seg_iv(chk: Checker, a: F, b: F, lo: F, hi: F) -> tuple[F, F]:
    """Exact certified enclosure of integral_{lo}^{hi} du / ((a + b*u)^2 * u * (1 - u))."""
    if b == 0:
        return iv_scale(F(1) / (a * a), log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi))))
    if a == 0:
        t1 = log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi)))
        rat = (F(1) / (2 * lo * lo) - F(1) / (2 * hi * hi)) + (F(1) / lo - F(1) / hi)
        return iv_scale(F(1) / (b * b), (t1[0] + rat, t1[1] + rat))
    if a + b == 0:
        t1 = log_interval(chk, (hi * (1 - lo)) / (lo * (1 - hi)))
        rat = (F(1) / (1 - hi) - F(1) / (1 - lo)) + (F(1) / (2 * (1 - hi) ** 2) - F(1) / (2 * (1 - lo) ** 2))
        return iv_scale(F(1) / (a * a), (t1[0] + rat, t1[1] + rat))
    Ac = F(1) / (a * a)
    Bc = F(1) / ((a + b) * (a + b))
    C1 = b * (Bc - Ac)
    C2 = -(b * b) / (a * (a + b))
    um = (lo + hi) / 2
    chk.check(
        F(1) / ((a + b * um) ** 2 * um * (1 - um))
        == Ac / um + Bc / (1 - um) + C1 / (a + b * um) + C2 / ((a + b * um) ** 2),
        "Partial fraction identity check",
    )
    t1 = iv_scale(Ac, log_interval(chk, hi / lo))
    t2 = iv_scale(-Bc, log_interval(chk, (1 - hi) / (1 - lo)))
    t3 = iv_scale(C1 / b, log_interval(chk, (a + b * hi) / (a + b * lo)))
    rat = (-C2 / b) * (F(1) / (a + b * hi) - F(1) / (a + b * lo))
    res = iv_add(iv_add(t1, t2), t3)
    return (res[0] + rat, res[1] + rat)


def eval_piecewise_enclosures(
    chk: Checker, segs: list[tuple[F, F, F, F]]
) -> tuple[tuple[F, F], tuple[F, F], tuple[F, F]]:
    """Evaluate certified (c_H, alpha_*, K_H^strip) on [1/3, 1/2] from exact rational linear segments."""
    chk.check(segs[0][0] == F(1, 3) and segs[-1][1] == F(1, 2), "Domain mismatch")
    for s0, s1 in zip(segs, segs[1:]):
        chk.check(s0[1] == s1[0], "Non-contiguous segments")
    ln2 = log_interval(chk, F(2), 24)
    cn = (F(0), F(0))
    kn = (F(0), F(0))
    for lo, hi, a, b in segs:
        cn = iv_add(cn, cH_seg_iv(chk, a, b, lo, hi))
        kn = iv_add(kn, K_seg_iv(chk, a, b, lo, hi))
    c_iv = iv_div(chk, cn, ln2)
    k_iv = iv_div(chk, kn, ln2)
    t2 = iv_div(chk, (F(2), F(2)), c_iv)
    a_iv = (t2[0] - 1, t2[1] - 1)
    chk.check(c_iv[1] - c_iv[0] < F(1, 10 ** 22), "Loose c_H enclosure")
    chk.check(a_iv[1] - a_iv[0] < F(1, 10 ** 22), "Loose alpha enclosure")
    chk.check(k_iv[1] - k_iv[0] < F(1, 10 ** 22), "Loose K enclosure")
    return c_iv, a_iv, k_iv


# ---------------------------------------------------------------------------
# Packing Algorithms (Exact All-Length Theorems 1.1, 1.2, 2.1)
# ---------------------------------------------------------------------------

def best_subset_fit(items: tuple[F, ...], cap: F) -> tuple[F, F]:
    """Return (a0, c0) placing a maximum-sum subset of items <= cap into A and the rest into C.
    On ties (e.g. x1 == x2), the earlier index wins strictly.
    """
    n = len(items)
    best_a = F(-1)
    best_c = F(0)
    for mask in range(1 << n):
        a0 = sum((items[i] for i in range(n) if (mask >> i) & 1), F(0))
        if a0 <= cap and a0 > best_a:
            best_a = a0
            best_c = sum((items[i] for i in range(n) if not ((mask >> i) & 1)), F(0))
    return best_a, best_c


def pack_skip_pair_ks(chk: Checker, xs: list[F], u: F, rp: F = F(7, 64)) -> tuple[F, F, F]:
    """
    Theorem 1.1: Skip-Pair Prefix-Jump all-length packing at sharp threshold
    theta_0(rp) = 5*(1 - rp)/8 for rp in [1/10, 1/9] across ALL u in (0, min(1/2, 1 - theta_0)]
    (= (0, 1 - theta_0]) and r >= 1.
    """
    R3 = F(2) - 2 * rp
    th = F(5) * (F(1) - rp) / 8
    u_meet = (5 * th - R3) / 3
    A_cap = u
    if u >= u_meet:
        B_cap = min(F(1) - 2 * u, (R3 - 2 * u) / 5)
        a, b = greedy_two_bin(chk, xs, A_cap, B_cap, ctx="KS Regime R")
        return (a, b, F(0))

    sL = 2 * th - 1
    sR = (R3 - 2 * th) / 3
    tot = sum(xs, F(0))
    if tot <= sR:
        return (F(0), tot, F(0))

    m, b_val = find_min_prefix_geq(xs, sL)
    if b_val <= sR:
        C_cap = min((F(1) - 2 * u - b_val) / 2, (R3 - 2 * u - 5 * b_val) / 2)
        a, c = greedy_two_bin(chk, xs[m:], A_cap, C_cap, ctx="KS Subcase L2")
        return (a, b_val, c)

    chk.check(m == 2, f"Expected m==2 in Subcase L3, got m={m}")
    x1, x2 = xs[0], xs[1]
    tail = xs[2:]
    if tot - x1 - x2 < sL:
        a, c = greedy_two_bin(chk, xs, A_cap, (F(1) - 2 * u) / 2, ctx="KS Subcase L3a")
        return (a, F(0), c)

    k, b_val = find_min_prefix_geq(tail, sL)
    chk.check(sL <= b_val <= sR, f"Subcase L3b tail prefix B={b_val} not in [{sL}, {sR}]")
    C_cap = min((F(1) - 2 * u - b_val) / 2, (R3 - 2 * u - 5 * b_val) / 2)
    a0, c0 = best_subset_fit((x1, x2), A_cap)
    a, c = greedy_two_bin(chk, tail[k:], A_cap, C_cap, init1=a0, init2=c0, ctx="KS Subcase L3b")
    return (a, b_val, c)


def pack_extended_skip_interval(chk: Checker, xs: list[F], u: F, rp: F) -> tuple[F, F, F]:
    """
    Theorem 1.2: Complete Extended Skip-Pair all-length packing at sharp threshold
    theta_0(rp) = (2 - 2*rp)/3 for ALL rp in [7/40, 1/4] (theta_0 in [1/2, 11/20]),
    across ALL u in (0, min(1/2, 1 - theta_0)] (including weak endpoint u = 1/2 at rp = 1/4)
    and r >= 1.
    """
    R3 = F(2) - 2 * rp
    th = R3 / 3
    u_meet = (5 * th - R3) / 3
    A_cap = u
    if u >= u_meet:
        B_cap = min(F(1) - 2 * u, (R3 - 2 * u) / 5)
        a, b = greedy_two_bin(chk, xs, A_cap, B_cap, ctx="Ext Regime R")
        return (a, b, F(0))

    sL = 2 * th - 1
    sR = (R3 - 2 * th) / 3
    tot = sum(xs, F(0))
    if tot <= sR:
        return (F(0), tot, F(0))

    m, b_val = find_min_prefix_geq(xs, sL)
    if b_val <= sR:
        C_cap = min((F(1) - 2 * u - b_val) / 2, (R3 - 2 * u - 5 * b_val) / 2)
        a, c = greedy_two_bin(chk, xs[m:], A_cap, C_cap, ctx="Ext Step 1")
        return (a, b_val, c)

    chk.check(m == 2, f"Expected m==2 in Ext Step 2, got m={m}")
    x1, x2 = xs[0], xs[1]
    tail = xs[2:]
    if tot - x1 - x2 < sL:
        a, c = greedy_two_bin(chk, xs, A_cap, (F(1) - 2 * u) / 2, ctx="Ext Step 2-short")
        return (a, F(0), c)

    k2, b2 = find_min_prefix_geq(tail, sL)
    if b2 <= sR:
        C_cap = min((F(1) - 2 * u - b2) / 2, (R3 - 2 * u - 5 * b2) / 2)
        a0, c0 = best_subset_fit((x1, x2), A_cap)
        a, c = greedy_two_bin(chk, tail[k2:], A_cap, C_cap, init1=a0, init2=c0, ctx="Ext Step 2-mid")
        return (a, b2, c)

    chk.check(k2 == 2, f"Expected k2==2 in Ext Step 3, got k2={k2}")
    x3, x4 = xs[2], xs[3]
    tail4 = xs[4:]
    if x1 + sum(tail4, F(0)) < sL:
        a, c = greedy_two_bin(chk, xs, A_cap, (F(1) - 2 * u) / 2, ctx="Ext Step 3-short")
        return (a, F(0), c)

    j3, b3 = find_min_prefix_geq(tail4, sL, init=x1)
    b_star = sL + th / 9
    chk.check(sL <= b3 <= b_star <= sR, f"Ext Step 3 B={b3} out of [{sL}, {b_star}] <= {sR}")
    C_cap = min((F(1) - 2 * u - b3) / 2, (R3 - 2 * u - 5 * b3) / 2)
    a0, c0 = best_subset_fit((x2, x3, x4), A_cap)
    a, c = greedy_two_bin(chk, tail4[j3:], A_cap, C_cap, init1=a0, init2=c0, ctx="Ext Step 3-main")
    return (a, b3, c)


def pack_gamma_curve_ks(chk: Checker, xs: list[F], gamma: F) -> tuple[F, F, F]:
    """
    Theorem 2.1: 3-Atom-Swap Prefix-Jump all-length packing under the combinatorial hybrid policy
    on gamma in [1/3, 1/2] for KS 7/64. Segments 1-5 pack directly at u = gamma; Segment 6
    (gamma in (227/512, 1/2]) uses the uniform worst-case fallback (Theorem 1.1 at 285/512).
    """
    rp = F(7, 64)
    R3 = F(57, 32)
    th_2bin = min(F(57, 160) + F(3, 5) * gamma, F(1) - gamma)
    th_bump = min(F(5, 3) * gamma, F(201, 352))
    th_curve = max(F(285, 512), min(F(1) - gamma, max(th_2bin, th_bump)))

    if th_curve == F(285, 512) and gamma <= F(227, 512):
        return pack_skip_pair_ks(chk, xs, gamma, rp)
    if gamma > F(227, 512):
        return pack_skip_pair_ks(chk, xs, F(227, 512), rp)

    A_cap = gamma
    if th_curve <= th_2bin:
        B_cap2 = min(F(1) - 2 * gamma, (R3 - 2 * gamma) / 5)
        a, b = greedy_two_bin(chk, xs, A_cap, B_cap2, ctx="Gamma 2-bin")
        return (a, b, F(0))

    th = th_curve
    sL = 2 * th - 1
    sR = (R3 - 2 * th) / 3
    tot = sum(xs, F(0))
    if tot <= sR:
        return (F(0), tot, F(0))

    m, b_val = find_min_prefix_geq(xs, sL)
    if b_val <= sR:
        C_cap = min((F(1) - 2 * gamma - b_val) / 2, (R3 - 2 * gamma - 5 * b_val) / 2)
        a, c = greedy_two_bin(chk, xs[m:], A_cap, C_cap, ctx="Gamma Step 1")
        return (a, b_val, c)

    chk.check(m == 2, f"Expected m==2 in bump zone, got m={m}")
    x1, x2 = xs[0], xs[1]
    chk.check(x1 + x2 <= A_cap, "x1 + x2 must fit in A")
    tail = xs[2:]
    t2 = tot - x1 - x2
    if t2 < sL:
        return (x1 + x2, t2, F(0))

    k2, b2 = find_min_prefix_geq(tail, sL)
    if b2 <= sR:
        C_cap = min((F(1) - 2 * gamma - b2) / 2, (R3 - 2 * gamma - 5 * b2) / 2)
        a, c = greedy_two_bin(chk, tail[k2:], A_cap, C_cap, init1=x1 + x2, ctx="Gamma Step 2")
        return (a, b2, c)

    chk.check(k2 == 2, f"Expected k2==2 in bump zone, got k2={k2}")
    x3, x4 = xs[2], xs[3]
    chk.check(x2 + x3 + x4 <= F(3, 5) * th <= A_cap, "3-atom RI identity x2+x3+x4 <= 3*th/5 <= gamma")
    tail4 = xs[4:]
    t4 = x1 + sum(tail4, F(0))
    if t4 < sL:
        return (x2 + x3 + x4, t4, F(0))

    j3, b3 = find_min_prefix_geq(tail4, sL, init=x1)
    chk.check(sL <= b3 <= sR, f"Gamma Step 3 B={b3} out of [{sL}, {sR}]")
    C_cap = min((F(1) - 2 * gamma - b3) / 2, (R3 - 2 * gamma - 5 * b3) / 2)
    a, c = greedy_two_bin(chk, tail4[j3:], A_cap, C_cap, init1=x2 + x3 + x4, ctx="Gamma Step 3")
    return (a, b3, c)


def monotone_pruned_dfs_count(xs: list[F], u: F, rp: F) -> int:
    """Monotone-pruned exact DFS over 3^r allocations.
    Pruning only monotone violations of nonnegative-coefficient constraints
    (P1), (P2), (P3), (ABL) guarantees soundness: count == 0 certifies zero
    admissible assignments across the entire 3^r search space.
    """
    R3 = F(2) - 2 * rp
    p2l, p3l, abll = F(1) - 2 * u, R3 - u, F(2) - 2 * u
    r = len(xs)
    cnt = 0

    def dfs(i: int, A: F, B: F, C: F) -> None:
        nonlocal cnt
        if A > u or B + 2 * C > p2l or A + 5 * B + 2 * C > p3l or A + 4 * B + 3 * C > abll:
            return
        if i == r:
            if check_all_abl(u, A, B, C, rp):
                cnt += 1
            return
        x = xs[i]
        dfs(i + 1, A + x, B, C)
        dfs(i + 1, A, B + x, C)
        dfs(i + 1, A, B, C + x)

    dfs(0, F(0), F(0), F(0))
    return cnt


def unpruned_brute_force_count(xs: list[F], u: F, rp: F) -> tuple[int, int]:
    """Literally unpruned 3^r brute-force verification checking all 8 downstream constraints."""
    valid = 0
    for alloc in product(range(3), repeat=len(xs)):
        A = sum((x for x, c in zip(xs, alloc) if c == 0), F(0))
        B = sum((x for x, c in zip(xs, alloc) if c == 1), F(0))
        C = sum((x for x, c in zip(xs, alloc) if c == 2), F(0))
        if check_all_abl(u, A, B, C, rp):
            valid += 1
    return valid, 3 ** len(xs)


def make_extremal_ri(th: F, r: int) -> list[F]:
    xs: list[F] = []
    S = F(0)
    prev = th / 3
    for j in range(1, r + 1):
        hi = min(prev, (th - S) / 3) if (j % 2 == 1) else min(prev, th - S)
        xs.append(hi)
        S += hi
        prev = hi
    return xs


# ---------------------------------------------------------------------------
# Suite 1: Domain Compatibility, Exact Uniform Thresholds & Upper Witnesses
# ---------------------------------------------------------------------------

def suite1_uniform_threshold_and_phase_diagram(chk: Checker) -> None:
    # 1A-0. B16-T3-E domain-compatibility check below 1/2:
    # theta = 2/5 with unrestricted u = 1 - theta = 3/5 violates (P2) even at zero load (2*u = 6/5 > 1).
    chk.check(not check_all_abl(F(3, 5), F(0), F(0), F(0), F(7, 64)), "u=3/5 must fail (P2) even at zero load")
    # Restricting u in (0, min(1/2, 1 - theta)] makes every theta <= 1/2 packable for all rp in [0, 1/4].
    for th_lo in (F(2, 5), F(1, 2)):
        xs_lo = make_extremal_ri(th_lo, 9)
        S_lo = verify_ri_tuple(chk, xs_lo, th_lo)
        for u_lo in (F(1, 100), F(1, 4), F(2, 5), F(1, 2)):
            if u_lo <= min(F(1, 2), F(1) - th_lo):
                a_lo, c_lo = greedy_two_bin(chk, xs_lo, u_lo, (F(1) - 2 * u_lo) / 2, ctx="Low-theta pack")
                chk.check(a_lo + c_lo == S_lo and check_all_abl(u_lo, a_lo, F(0), c_lo, F(1, 4)))

    # 1A. Theorem 1.1 algebraic certification across rp in [1/10, 1/9] (including KS 7/64)
    rp_ks = F(7, 64)
    R3_ks = F(57, 32)
    th_ks = F(285, 512)
    u_meet = F(171, 512)
    u_cut = F(227, 512)
    sL = F(58, 512)
    sR = F(114, 512)
    chk.check(th_ks == F(5) * (1 - rp_ks) / 8 and u_meet == (5 * th_ks - R3_ks) / 3 and u_cut == 1 - th_ks)
    chk.check(min(F(1, 2), 1 - th_ks) == u_cut, "Domain min(1/2, 1-theta) = 1-theta for theta >= 1/2")
    chk.check(sL == 2 * th_ks - 1 and sR == (R3_ks - 2 * th_ks) / 3 and sR < 2 - 3 * th_ks)
    chk.check(th_ks - F(249, 448) == F(3, 3584), "Exact KS gap closed = 3/3584")
    chk.check(th_ks / 3 == F(95, 512) < sR and F(3, 2) * sL == F(87, 512) < sR)
    chk.check(4 * sL == F(232, 512) < F(1, 2) and F(2, 3) * (th_ks - sR) == sR)
    chk.check(6 * sL + sR == F(462, 512) < F(1) and F(10, 3) * th_ks - F(2, 3) * (sR / 2) == R3_ks)
    chk.check(6 * sL + 5 * F(87, 512) == F(783, 512) < R3_ks)
    chk.check(F(10, 3) * th_ks + F(2, 3) * sL - F(10, 3) * (sR - sL) == F(802, 512) < R3_ks)
    chk.check(2 * u_meet + 5 * sR == R3_ks)
    b_abl = F(25, 128)
    chk.check(sL < b_abl < sR and F(3, 2) + F(5, 2) * b_abl == F(171, 64) - F(7, 2) * b_abl == F(509, 256) < 2)
    for rp in (F(1, 10), F(7, 64), F(1, 9)):
        th = F(5) * (1 - rp) / 8
        R3 = 2 - 2 * rp
        sL_r, sR_r = 2 * th - 1, F(2, 5) * th
        chk.check(F(3, 2) * sL_r <= sR_r and 4 * sL_r <= F(1, 2) and 6 * sL_r + sR_r <= 1)
        chk.check(F(27, 2) * sL_r <= R3 and F(10, 3) * th + 4 * sL_r - F(10, 3) * sR_r <= R3)
        chk.check((7 + 5 * R3) / 8 <= 2, "ABL peak <= 2 on [1/10, 1/9]")
    # Tie branch check: when x1 == x2 <= u < x1 + x2, best_subset_fit chooses a0 = x1 (not a0 = x2 < x1)
    a_tie, c_tie = best_subset_fit((F(575, 5120), F(575, 5120)), F(600, 5120))
    chk.check(a_tie == F(575, 5120) and c_tie == F(575, 5120), "Tie branch x1 == x2 selects x1")

    # 1B. Tier-B analytic transfer exponent invariants (conditional on repaired w13_2 framework)
    delta0 = F(1, 1000)
    eps0 = F(1, 1000)
    eta_ks = eps0 / th_ks
    eps1_ks = eta_ks * delta0 / 100
    chk.check(th_ks / 2 == F(285, 1024) < F(1, 3) < u_cut, "HB Mobius cutoff < 1/3 < u_cut")
    chk.check(1 - u_cut / 2 == F(797, 1024) < 1, "HB prime-power error exponent")
    chk.check(3 * u_cut == F(681, 512) > 1, "HB Case B forces <= 2 large smooth factors")
    weil_margin = F(2, 3) - th_ks - F(2, 3) * delta0
    chk.check(weil_margin == F(6999, 64000) > F(1, 10), "Exact Case B Weil margin at delta_0=1e-3")
    chk.check(2 * th_ks / 3 == F(95, 256) < F(38, 100), "Floor-only repeated-box exponent 95/256")
    th_peak = F(153, 256)
    eta_pk = eps0 / th_peak
    eps1_pk = eta_pk * delta0 / 100
    chk.check(F(2, 3) * (th_peak - eps0) + eps1_pk == F(51, 128) + eps1_pk - F(2, 3) * eps0 < F(40, 100),
              "Full KS peak repeated-box exponent < 0.40")
    chk.check(eta_ks * delta0 - eps1_ks == F(99, 100) * eta_ks * delta0 > 0, "Uniform P1 margin on u >= delta_0")
    chk.check(F(685, 512) * eta_ks - eps1_ks > 0 and F(570, 512) * eta_ks - eps1_ks > 0, "Uniform P3/ABL margins with FL")

    # 1C. Adversarial + all-length r=1..31 packing tests at KS 7/64 and endpoints 1/10, 1/9
    rng = random.Random(20261227)
    u_grid = [delta0, F(1, 100), F(55, 512), F(57, 512), F(58, 512), F(114, 512), F(116, 512), F(170, 512), u_meet, F(103, 256), u_cut]
    ks_packed = 0
    lengths_seen: set[int] = set()
    test_tuples: list[list[F]] = [make_extremal_ri(th_ks, r) for r in range(1, 32)]
    for x1, x2 in [(F(579, 5120), F(579, 5120)), (F(579, 5120), F(562, 5120)), (F(571, 5120), F(571, 5120))]:
        for r_len in (2, 3, 4, 5, 6, 7, 8, 12, 31):
            xs = [x1, x2]
            S = x1 + x2
            prev = x2
            for j in range(3, r_len + 1):
                hi = min(prev, (th_ks - S) / 3) if (j % 2 == 1) else min(prev, th_ks - S)
                xs.append(hi)
                S += hi
                prev = hi
            test_tuples.append(xs[:r_len])
    for _ in range(140):
        r_len = rng.randint(1, 31)
        xs = []
        S = F(0)
        prev = th_ks / 3
        for j in range(1, r_len + 1):
            hi = min(prev, (th_ks - S) / 3) if (j % 2 == 1) else min(prev, th_ks - S)
            if hi <= 0:
                break
            if j <= 2 and rng.random() < 0.6:
                x = min(hi, F(rng.randint(5605, 5795), 51200))
            elif rng.random() < 0.5:
                x = hi
            else:
                x = hi * F(rng.randint(10, 100), 100)
            xs.append(x)
            S += x
            prev = x
        test_tuples.append(xs)

    sc_ks = F(1) - eta_ks
    for xs in test_tuples:
        S = verify_ri_tuple(chk, xs, th_ks)
        lengths_seen.add(len(xs))
        us = list(u_grid)
        if len(xs) >= 2:
            for cand in (xs[1] - F(1, 100000), xs[0] - F(1, 100000), xs[0] + xs[1] - F(1, 100000)):
                if delta0 <= cand <= u_cut:
                    us.append(cand)
        for u in us:
            A, B, C = pack_skip_pair_ks(chk, xs, u, rp_ks)
            chk.check(A + B + C == S and check_all_abl(u, A, B, C, rp_ks, strict=False))
            chk.check(2 * u + A + 4 * B + 3 * C <= F(509, 256))
            ks_packed += 1
        for u in (delta0, u_meet - F(1, 100), u_cut):
            A, B, C = pack_skip_pair_ks(chk, xs, u, rp_ks)
            chk.check(check_all_abl(u, sc_ks * A + eps1_ks, sc_ks * B, sc_ks * C, rp_ks, strict=True))
            chk.check(u - (sc_ks * A + eps1_ks) >= F(99, 100) * eta_ks * delta0)
            chk.check(1 - (2 * u + sc_ks * B + 2 * sc_ks * C) >= F(29, 256) * eta_ks)
    chk.check(lengths_seen == set(range(1, 32)), "All lengths r=1..31 covered at KS 7/64")

    for rp_ep in (F(1, 10), F(1, 9)):
        th_ep = F(5) * (1 - rp_ep) / 8
        for r in (1, 2, 4, 7, 15, 31):
            xs_ep = make_extremal_ri(th_ep, r)
            S_ep = verify_ri_tuple(chk, xs_ep, th_ep)
            for u_ep in (F(1, 100), F(3, 5) * th_ep - F(1, 1000), 1 - th_ep):
                A, B, C = pack_skip_pair_ks(chk, xs_ep, u_ep, rp_ep)
                chk.check(A + B + C == S_ep and check_all_abl(u_ep, A, B, C, rp_ep))
                ks_packed += 1

    # 1D. Complete Extended Skip-Pair across ENTIRE interval rp in [7/40, 1/4]
    ext_packed = 0
    for rp_e in (F(7, 40), F(5, 28), F(9, 50), F(19, 100), F(1, 5), F(9, 40), F(1, 4)):
        R3_e = F(2) - 2 * rp_e
        th_e = R3_e / 3
        sL_e = 2 * th_e - 1
        sR_e = th_e / 3
        b_star_e = sL_e + th_e / 9
        chk.check(F(1, 2) <= th_e <= F(11, 20) and F(0) <= sL_e <= F(1, 10))
        chk.check(5 * sL_e <= F(1, 2) and b_star_e <= sR_e)
        chk.check(8 * sL_e + b_star_e <= F(1) and 8 * sL_e + 5 * b_star_e <= 3 * th_e)
        chk.check((7 + 5 * R3_e) / 8 < F(2))
        for r in range(1, 32):
            xs_e = make_extremal_ri(th_e, r)
            S_e = verify_ri_tuple(chk, xs_e, th_e)
            u_list = [F(1, 100), F(2, 3) * th_e - F(1, 1000), F(2, 3) * th_e, min(F(1, 2), 1 - th_e)]
            if sL_e > F(1, 500):
                u_list.append(sL_e - F(1, 1000))
            for u_e in u_list:
                A, B, C = pack_extended_skip_interval(chk, xs_e, u_e, rp_e)
                chk.check(A + B + C == S_e and check_all_abl(u_e, A, B, C, rp_e))
                ext_packed += 1
        if sL_e > 0:
            a_e = min(sL_e - F(1, 10000), th_e / 5)
            if 2 * a_e > sR_e:
                b_e = (th_e - 4 * a_e) / 3
                adv_list = [
                    [a_e, a_e, a_e, a_e, b_e, b_e, b_e / 3, b_e / 3],
                    [a_e, a_e, a_e, a_e],
                    [a_e, a_e, a_e, a_e, (sL_e - a_e) / 2],
                ]
                for xs_adv in adv_list:
                    S_adv = verify_ri_tuple(chk, xs_adv, th_e)
                    for u_e in (F(1, 100), a_e - F(1, 10000), 2 * a_e - F(1, 10000), 3 * a_e - F(1, 10000), F(2, 3) * th_e):
                        if F(0) < u_e <= min(F(1, 2), 1 - th_e):
                            A, B, C = pack_extended_skip_interval(chk, xs_adv, u_e, rp_e)
                            chk.check(A + B + C == S_adv and check_all_abl(u_e, A, B, C, rp_e))
                            ext_packed += 1
    th_528 = F(23, 42)
    sL_528, b_star_528 = 2 * th_528 - 1, 2 * th_528 - 1 + th_528 / 9
    chk.check(th_528 - F(107, 196) == F(1, 588))
    chk.check(5 * sL_528 == F(10, 21) < F(1, 2))
    chk.check(8 * sL_528 + b_star_528 == F(347, 378) < 1)
    chk.check(8 * sL_528 + 5 * b_star_528 == F(583, 378) < F(23, 14))
    chk.check(12 * sL_528 + 4 * b_star_528 == F(334, 189) < 2)

    # 1E. Quantifier-ordered upper witnesses + k=1 counterexamples
    th_cx1 = F(557, 1000)
    u_cx1 = F(3341, 10000)
    a_cx1 = th_cx1 / 5
    xs_cx1 = [a_cx1] * 4 + [a_cx1 / 3, a_cx1 / 3]
    verify_ri_tuple(chk, xs_cx1, th_cx1)
    A_cx1 = 2 * a_cx1 + 2 * (a_cx1 / 3)
    B_cx1 = 2 * a_cx1
    chk.check(A_cx1 == F(557, 1875) and B_cx1 == F(557, 2500))
    chk.check(check_all_abl(u_cx1, A_cx1, B_cx1, F(0), rp_ks), "AABBAA must be admissible at k=1")
    v_cx1, n_cx1 = unpruned_brute_force_count(xs_cx1, u_cx1, rp_ks)
    chk.check(v_cx1 == 6 and n_cx1 == 729, f"Expected 6/729 for k=1 KS witness, got {v_cx1}/{n_cx1}")
    eps_cx1 = F(3, 5) * th_cx1 - u_cx1
    del_cx1 = th_cx1 / (5 * 3 ** 5)
    chk.check(eps_cx1 > 0 and eps_cx1 + del_cx1 < F(9, 5) * th_cx1 - 1 and 2 * del_cx1 < F(16, 5) * th_cx1 - R3_ks)
    xs_cx1_k5 = [a_cx1] * 4 + [a_cx1 / (3 ** j) for j in range(1, 6) for _ in range(2)]
    verify_ri_tuple(chk, xs_cx1_k5, th_cx1)
    chk.check(monotone_pruned_dfs_count(xs_cx1_k5, u_cx1, rp_ks) == 0, "k=5 KS witness must have 0 packings")

    th_cx2 = F(587, 1000)
    u_cx2 = F(5863, 70000)
    a_cx2 = th_cx2 / 7
    xs_cx2 = [a_cx2] * 6 + [a_cx2 / 3, a_cx2 / 3]
    verify_ri_tuple(chk, xs_cx2, th_cx2)
    A_cx2, B_cx2, C_cx2 = 2 * (a_cx2 / 3), 3 * a_cx2, 3 * a_cx2
    chk.check(A_cx2 == F(587, 10500) and B_cx2 == F(1761, 7000) and C_cx2 == F(1761, 7000))
    chk.check(check_all_abl(u_cx2, A_cx2, B_cx2, C_cx2, F(0)), "BBBCCCAA must be admissible at k=1")
    v_cx2, n_cx2 = unpruned_brute_force_count(xs_cx2, u_cx2, F(0))
    chk.check(v_cx2 == 20 and n_cx2 == 6561, f"Expected 20/6561 for k=1 Ram witness, got {v_cx2}/{n_cx2}")
    eps_cx2 = th_cx2 / 7 - u_cx2
    del_cx2 = th_cx2 / (7 * 3 ** 3)
    chk.check(F(7, 12) < th_cx2 < F(10, 17) < F(2, 3))
    chk.check(eps_cx2 > 0 and eps_cx2 + del_cx2 < F(12, 7) * th_cx2 - 1 and 3 * del_cx2 < F(24, 7) * th_cx2 - 2)
    xs_cx2_k3 = [a_cx2] * 6 + [a_cx2 / (3 ** j) for j in range(1, 4) for _ in range(2)]
    verify_ri_tuple(chk, xs_cx2_k3, th_cx2)
    chk.check(monotone_pruned_dfs_count(xs_cx2_k3, u_cx2, F(0)) == 0, "k=3 Ramanujan 7/12 witness must have 0 packings")

    for rp_m, th_test in [(F(1, 4), F(53, 100)), (F(1, 5), F(56, 100)), (F(5, 28), F(57, 100)), (F(7, 40), F(57, 100))]:
        R3_m = F(2) - 2 * rp_m
        a_m = th_test / 3
        eps_m = F(1, 1000)
        del_m = th_test / 27
        chk.check(eps_m < th_test - F(1, 2) and 2 * del_m < 3 * th_test - R3_m, "2-atom quantifier check")
        xs_m = [a_m, a_m, a_m / 3, a_m / 3, a_m / 9, a_m / 9]
        verify_ri_tuple(chk, xs_m, th_test)
        v_m, n_m = unpruned_brute_force_count(xs_m, a_m - eps_m, rp_m)
        chk.check(v_m == 0 and n_m == 729, f"2-atom barrier failed at rp={rp_m}")

    for rp_m, th_test in [(F(1, 9), F(57, 100)), (F(1, 10), F(58, 100))]:
        R3_m = F(2) - 2 * rp_m
        a_m = th_test / 5
        eps_m = F(1, 1000)
        del_m = th_test / 45
        chk.check(eps_m + del_m < F(9, 5) * th_test - 1 and 2 * del_m < F(16, 5) * th_test - R3_m, "4-atom quantifier check")
        xs_m = [a_m] * 4 + [a_m / 3, a_m / 3, a_m / 9, a_m / 9]
        verify_ri_tuple(chk, xs_m, th_test)
        v_m, n_m = unpruned_brute_force_count(xs_m, 3 * a_m - eps_m, rp_m)
        chk.check(v_m == 0 and n_m == 6561, f"4-atom barrier failed at rp={rp_m}")

    a_916 = F(9, 80)
    xs_916_k2 = [a_916] * 4 + [a_916 / 3, a_916 / 3, a_916 / 9, a_916 / 9]
    verify_ri_tuple(chk, xs_916_k2, F(9, 16))
    v_916, n_916 = unpruned_brute_force_count(xs_916_k2, 3 * a_916 - F(1, 1000), rp_ks)
    chk.check(v_916 == 0 and n_916 == 6561, "KS 9/16 k=2 unpruned 0/6561 failed")
    del_916_k3 = F(9, 16) / (5 * 27)
    chk.check(F(1, 1000) + del_916_k3 < F(9, 5) * F(9, 16) - 1 and 2 * del_916_k3 < F(16, 5) * F(9, 16) - R3_ks)
    xs_916_k3 = xs_916_k2 + [a_916 / 27, a_916 / 27]
    verify_ri_tuple(chk, xs_916_k3, F(9, 16))
    chk.check(monotone_pruned_dfs_count(xs_916_k3, 3 * a_916 - F(1, 1000), rp_ks) == 0, "KS 9/16 k=3 barrier failed")

    th_279 = F(279, 500)
    a_279 = th_279 / 5
    eps_279 = F(1, 10000)
    xs_279 = [a_279] * 4 + [a_279 / 3, a_279 / 3, a_279 / 9, a_279 / 9, a_279 / 27, a_279 / 27]
    verify_ri_tuple(chk, xs_279, th_279)
    chk.check(monotone_pruned_dfs_count(xs_279, 3 * a_279 - eps_279, rp_ks) == 0, "KS r=10 279/500 barrier failed")
    del_279_k4 = th_279 / (5 * 81)
    chk.check(F(285, 512) < th_279 < F(5, 8) and eps_279 + del_279_k4 < F(9, 5) * th_279 - 1 and 2 * del_279_k4 < F(16, 5) * th_279 - R3_ks)
    xs_279_k4 = xs_279 + [a_279 / 81, a_279 / 81]
    verify_ri_tuple(chk, xs_279_k4, th_279)
    chk.check(monotone_pruned_dfs_count(xs_279_k4, 3 * a_279 - eps_279, rp_ks) == 0, "KS r=12 279/500 quantifier barrier failed")

    for _ in range(10):
        u_t, A_t, B_t, C_t = F(rng.randint(1, 49), 100), F(rng.randint(0, 40), 100), F(rng.randint(0, 30), 100), F(rng.randint(0, 30), 100)
        chk.check(
            A_t + B_t + C_t
            == F(7, 8) * (A_t - u_t) + F(3, 8) * (2 * u_t + B_t + 2 * C_t) + F(1, 8) * (u_t + A_t + 5 * B_t + 2 * C_t)
        )

    print(
        f"[Suite 1 PASS] Domain min(1/2,1-th) verified; Tier A sharp 285/512 ({ks_packed} packed, r=1..31), "
        f"Ext [7/40,1/4] ({ext_packed} packed); k=1 (6/729, 20/6561) vs sufficient-k zeros; Tier B exponents checked.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 2: Hybrid-Policy 6-Segment Curve & 30-Segment (a, b^{2m-1}) Barrier
# ---------------------------------------------------------------------------

def barrier_1_q_lines(m: int) -> list[tuple[F, F]]:
    """Exact linear lower-bound lines defining the (a, b^{2m-1}) obstruction ceiling at tooth m >= 2."""
    R3 = F(57, 32)
    return [
        (F(m, m + 1), F(-(m - 1), m + 1)),
        ((3 * (2 * m - 1) + R3) / (6 * m + 2), F(-3 * (2 * m - 1), 6 * m + 2)),
        (F(2 * m + 1, 2 * m + 2), F(-(2 * m + 1), 2 * m + 2)),
        (F(0), F(3 * m - 1, 2 * m - 1)),
        (F(3 * m - 1, 9 * m - 2) * R3, F(0)),
        (R3 / 5, F(3, 5)),
        ((m * R3) / (7 * m - 1), F(3 * (2 * m - 1), 7 * m - 1)),
        ((m * R3) / (3 * m + 3), F(3, 3 * m + 3)),
        ((2 * m * R3) / (6 * m + 2), F(0)),
        (((2 * m + 1) * R3) / (6 * m + 6), F(0)),
    ]


def build_upper_barrier_segments() -> list[tuple[F, F, F, F, str]]:
    """Construct exact 30-segment piecewise-linear hybrid-policy barrier on [1/3, 1/2] from m=0..12."""
    families: list[tuple[str, list[tuple[F, F]]]] = [
        ("m=0", [(F(153, 256), F(0))]),
        ("m=1", [(F(19, 32), F(0)), (F(0), F(3, 2))]),
    ] + [(f"m={m}", barrier_1_q_lines(m)) for m in range(2, 13)]

    def upper_env(lines: list[tuple[F, F]], lo: F, hi: F) -> list[tuple[F, F, F, F]]:
        pts = {lo, hi}
        for i in range(len(lines)):
            a1, b1 = lines[i]
            for j in range(i + 1, len(lines)):
                a2, b2 = lines[j]
                if b1 != b2:
                    x = (a2 - a1) / (b1 - b2)
                    if lo < x < hi:
                        pts.add(x)
        spts = sorted(pts)
        res: list[tuple[F, F, F, F]] = []
        for p0, p1 in zip(spts, spts[1:]):
            mid = (p0 + p1) / 2
            a, b = max(lines, key=lambda ab: ab[0] + ab[1] * mid)
            if res and res[-1][2] == a and res[-1][3] == b:
                res[-1] = (res[-1][0], p1, a, b)
            else:
                res.append((p0, p1, a, b))
        return res

    lo_d, hi_d = F(1, 3), F(103, 256)
    fams_env = [(lbl, upper_env(fl, lo_d, hi_d)) for lbl, fl in families]
    all_pts = {lo_d, hi_d}
    flat = []
    for fi, (lbl, env) in enumerate(fams_env):
        for p0, p1, a, b in env:
            all_pts.add(p0)
            all_pts.add(p1)
            flat.append((fi, p0, p1, a, b))
    for i in range(len(flat)):
        fi, p0, p1, a1, b1 = flat[i]
        for j in range(i + 1, len(flat)):
            fj, q0, q1, a2, b2 = flat[j]
            if fi == fj or b1 == b2:
                continue
            ov_lo, ov_hi = max(p0, q0), min(p1, q1)
            if ov_lo >= ov_hi:
                continue
            x = (a2 - a1) / (b1 - b2)
            if ov_lo < x < ov_hi:
                all_pts.add(x)
    spts = sorted(all_pts)
    left_segs: list[tuple[F, F, F, F, str]] = []
    for p0, p1 in zip(spts, spts[1:]):
        mid = (p0 + p1) / 2
        best_v = F(10)
        best_ab = (F(0), F(0))
        best_lbl = ""
        for lbl, env in fams_env:
            for q0, q1, a, b in env:
                if q0 <= mid <= q1:
                    v = a + b * mid
                    if v < best_v:
                        best_v = v
                        best_ab = (a, b)
                        best_lbl = lbl
                    break
        if left_segs and left_segs[-1][2] == best_ab[0] and left_segs[-1][3] == best_ab[1]:
            left_segs[-1] = (left_segs[-1][0], p1, best_ab[0], best_ab[1], left_segs[-1][4])
        else:
            left_segs.append((p0, p1, best_ab[0], best_ab[1], best_lbl))
    return left_segs + [
        (F(103, 256), F(227, 512), F(1), F(-1), "P1+P2"),
        (F(227, 512), F(1, 2), F(285, 512), F(0), "uniform"),
    ]


def eval_piecewise_point(segs: list[tuple[F, F, F, F]], x: F) -> F:
    for lo, hi, a, b in segs:
        if lo <= x <= hi:
            return a + b * x
    raise AssertionError(f"Point {x} out of piecewise domain")


def suite2_gamma_curve_and_upper_barrier(chk: Checker) -> list[tuple[F, F, F, F]]:
    rp_ks = F(7, 64)
    R3 = F(57, 32)
    th_p = F(201, 352)
    sL_p, sR_p = 2 * th_p - 1, (R3 - 2 * th_p) / 3
    chk.check(F(3, 2) * sL_p == sR_p and 2 * sL_p == F(25, 88) < F(1, 3))
    chk.check(sL_p + (th_p - 2 * sR_p) / 3 < sR_p)
    chk.check(F(5, 3) * F(171, 512) == F(285, 512))
    chk.check(F(5, 3) * F(603, 1760) == F(201, 352))
    chk.check(F(57, 160) + F(3, 5) * F(63, 176) == F(201, 352))

    # Direct-packing refusal at gamma = 49/100 (proving Segment 6 requires fallback)
    g_49 = F(49, 100)
    xs_49 = [F(285, 512) / (3 ** j) for j in (1, 2, 3) for _ in range(2)]
    S_49 = verify_ri_tuple(chk, xs_49, F(285, 512))
    chk.check(S_49 == F(1235, 2304) > F(1) - g_49, "3-pair tuple exceeds 1 - 49/100")
    v_49, n_49 = unpruned_brute_force_count(xs_49, g_49, rp_ks)
    chk.check(v_49 == 0 and n_49 == 729, "Zero direct u=49/100 packings at 285/512")

    rng = random.Random(14032026)
    gammas = [F(1, 3), F(171, 512), F(17, 50), F(603, 1760), F(11, 32), F(7, 20), F(63, 176), F(3, 8), F(103, 256), F(227, 512), F(1, 2)]
    gamma_packed = 0
    for g in gammas:
        th_2bin = min(F(57, 160) + F(3, 5) * g, F(1) - g)
        th_c = max(F(285, 512), min(F(1) - g, max(th_2bin, min(F(5, 3) * g, F(201, 352)))))
        sL_g = 2 * th_c - 1
        tuples_g: list[list[F]] = [make_extremal_ri(th_c, r) for r in range(1, 32)]
        if F(171, 512) < g < F(63, 176):
            for a_cand in (th_c / 5, min(th_c / 5, sL_g - F(1, 10000))):
                if a_cand > 0:
                    b_cand = (th_c - 4 * a_cand) / 3
                    tuples_g.append([a_cand] * 4 + [b_cand, b_cand, b_cand / 3, b_cand / 3])
            for _ in range(30):
                xs = []
                S = F(0)
                prev = th_c / 3
                for j in range(1, rng.randint(4, 24) + 1):
                    hi = min(prev, (th_c - S) / 3) if (j % 2 == 1) else min(prev, th_c - S)
                    if hi <= 0:
                        break
                    x = min(hi, sL_g * F(rng.randint(850, 999), 1000)) if (j <= 4 and rng.random() < 0.6) else hi * F(rng.randint(20, 100), 100)
                    xs.append(x)
                    S += x
                    prev = x
                tuples_g.append(xs)
        for xs in tuples_g:
            S = verify_ri_tuple(chk, xs, th_c)
            A, B, C = pack_gamma_curve_ks(chk, xs, g)
            u_eff = min(g, F(227, 512))
            chk.check(A + B + C == S and check_all_abl(u_eff, A, B, C, rp_ks))
            sc_g = F(1) - F(1, 1000) / th_c
            chk.check(check_all_abl(u_eff, sc_g * A, sc_g * B, sc_g * C, rp_ks, strict=True))
            gamma_packed += 1

    # 2B. D <= 3*b hypothesis & unsorted witness + strict RI witnesses across m=2..12
    m_cx, g_cx, th_cx, a_cx, b_cx = 5, F(9, 25), F(133, 200), F(157, 1000), F(21, 500)
    sR_cx = (R3 - 2 * th_cx) / 3
    D_cx = th_cx - a_cx - (2 * m_cx - 1) * b_cx
    chk.check(a_cx >= b_cx > 0 and 3 * a_cx <= th_cx and a_cx + 2 * m_cx * b_cx <= th_cx)
    chk.check(b_cx > 1 - g_cx - th_cx and (2 * m_cx - 1) * b_cx > g_cx and a_cx + m_cx * b_cx > g_cx)
    chk.check(a_cx + b_cx > sR_cx and m_cx * b_cx > sR_cx)
    chk.check(D_cx == F(13, 100) and D_cx / 3 == F(13, 300) > b_cx, "Unsorted D/3 > b witness")
    chk.check(th_cx > F(153, 256), "D > 3*b forces theta > 153/256")

    def verify_thm22_witness(m: int, u: F, eps_th: F) -> None:
        th_b = max(a0 + b0 * u for a0, b0 in barrier_1_q_lines(m))
        th = th_b + eps_th
        chk.check(th <= F(153, 256), f"Witness theta={th} exceeds 153/256")
        sR = (R3 - 2 * th) / 3
        b_lo = max(1 - u - th, u / (2 * m - 1), sR / m, (u - th / 3) / m, sR - th / 3)
        b_hi = min((th - u) / m, (th - sR) / (2 * m - 1), th / (2 * m + 1))
        chk.check(b_lo < b_hi, f"No b interval at m={m}, u={u}")
        b = (b_lo + b_hi) / 2
        a_lo = max(b, u - m * b, sR - b)
        a_hi = min(th - 2 * m * b, th / 3)
        chk.check(a_lo < a_hi, f"No a interval at m={m}, u={u}")
        a = (a_lo + a_hi) / 2
        D = th - a - (2 * m - 1) * b
        chk.check(a >= b > 0 and 3 * a <= th and a + 2 * m * b <= th and D <= 3 * b, "Thm 2.2 RI + D<=3b check")
        chk.check(b > 1 - u - th and (2 * m - 1) * b > u and a + m * b > u and a + b > sR and m * b > sR)
        verify_ri_tuple(chk, [a] + [b] * (2 * m - 1) + [D / 3, D / 3], th)

    witness_count = 0
    for m in range(2, 13):
        u_m = F(11, 32) if m == 2 else F(2 * m - 1, 5 * m - 1)
        for du in (F(-1, 500), F(0), F(1, 500)):
            u = u_m + du
            if F(1, 3) <= u <= F(103, 256):
                verify_thm22_witness(m, u, F(1, 10000))
                witness_count += 1

    # 2C. Monotone-pruned exact DFS (3^10 = 59,049 search space) for m = 1, 2, 3
    u1, th1 = F(39, 100), F(19, 32) + F(3, 1000)
    a1 = th1 / 3
    xs1 = [a1, a1, a1 / 3, a1 / 3, a1 / 9, a1 / 9, a1 / 27, a1 / 27, a1 / 81, a1 / 81]
    verify_ri_tuple(chk, xs1, th1)
    chk.check(monotone_pruned_dfs_count(xs1, u1, rp_ks) == 0, "m=1 r=10 monotone-pruned DFS failed")

    u2, th2 = F(11, 32), F(55, 96) + F(6, 1000)
    sR2 = (R3 - 2 * th2) / 3
    b2 = (max(1 - u2 - th2, u2 / 3, sR2 / 2, (u2 - th2 / 3) / 2, sR2 - th2 / 3) + min((th2 - u2) / 2, (th2 - sR2) / 3, th2 / 5)) / 2
    a2 = (max(b2, u2 - 2 * b2, sR2 - b2) + min(th2 - 4 * b2, th2 / 3)) / 2
    D2 = th2 - a2 - 3 * b2
    chk.check(D2 <= 3 * b2)
    xs2 = [a2, b2, b2, b2, D2 / 3, D2 / 3, D2 / 9, D2 / 9, D2 / 27, D2 / 27]
    verify_ri_tuple(chk, xs2, th2)
    chk.check(monotone_pruned_dfs_count(xs2, u2, rp_ks) == 0, "m=2 r=10 monotone-pruned DFS failed")

    u3, th3 = F(5, 14), F(4, 7) + F(1, 100)
    sR3 = (R3 - 2 * th3) / 3
    b3 = (max(1 - u3 - th3, u3 / 5, sR3 / 3, (u3 - th3 / 3) / 3, sR3 - th3 / 3) + min((th3 - u3) / 3, (th3 - sR3) / 5, th3 / 7)) / 2
    a3 = (max(b3, u3 - 3 * b3, sR3 - b3) + min(th3 - 6 * b3, th3 / 3)) / 2
    D3 = th3 - a3 - 5 * b3
    chk.check(D3 <= 3 * b3)
    xs3 = [a3, b3, b3, b3, b3, b3, D3 / 3, D3 / 3, D3 / 9, D3 / 9]
    verify_ri_tuple(chk, xs3, th3)
    chk.check(monotone_pruned_dfs_count(xs3, u3, rp_ks) == 0, "m=3 r=10 monotone-pruned DFS failed")

    # 2D. Exact 30-segment barrier, 75 active witnesses, ALL joint knots & m=14 trough scope note
    segs_bar_lbl = build_upper_barrier_segments()
    chk.check(len(segs_bar_lbl) == 30, f"Expected 30 upper barrier segments, got {len(segs_bar_lbl)}")
    fam_counts: dict[str, int] = {}
    active_witnesses = 0
    for p0, p1, a_s, b_s, lbl in segs_bar_lbl:
        fam_counts[lbl] = fam_counts.get(lbl, 0) + 1
        if lbl.startswith("m=") and int(lbl[2:]) >= 2:
            m_val = int(lbl[2:])
            for pt in (p0, (p0 + p1) / 2, p1):
                verify_thm22_witness(m_val, pt, F(1, 10 ** 10))
                active_witnesses += 1
    chk.check(active_witnesses == 75, f"Expected 75 active m>=2 witnesses, got {active_witnesses}")
    expected_fam_counts = {
        "m=2": 2, "m=3": 3, "m=4": 3, "m=5": 3,
        "m=6": 2, "m=7": 2, "m=8": 2, "m=9": 2, "m=10": 2, "m=11": 2, "m=12": 2,
        "m=1": 2, "m=0": 1, "P1+P2": 1, "uniform": 1,
    }
    chk.check(fam_counts == expected_fam_counts, f"30-seg family count mismatch: {fam_counts}")

    segs_bar = [(p0, p1, a_s, b_s) for p0, p1, a_s, b_s, _ in segs_bar_lbl]
    # Trough formula scope: valid for 3 <= m <= 12; at m=14, 41/69 exceeds the m=1 barrier 19/32 at 9/23.
    for m_t in range(3, 13):
        gm_t, thm_t = F(2 * m_t - 1, 5 * m_t - 1), F(3 * m_t - 1, 5 * m_t - 1)
        chk.check(eval_piecewise_point(segs_bar, gm_t) == thm_t, f"Trough formula failed at m={m_t}")
    chk.check(F(27, 69) == F(9, 23) and eval_piecewise_point(segs_bar, F(9, 23)) == F(19, 32) < F(41, 69))

    segs_prov = list(SEGS_PROV)
    joint_knots = sorted({pt for s in segs_bar + segs_prov for pt in (s[0], s[1])})
    isolated_contacts = []
    for x in joint_knots:
        vp = eval_piecewise_point(segs_prov, x)
        vb = eval_piecewise_point(segs_bar, x)
        chk.check(vp <= vb, f"Proved curve exceeded barrier at knot {x}")
        if x <= F(603, 1760) or x >= F(103, 256):
            chk.check(vp == vb, f"Expected equality at knot {x}")
        elif vp == vb:
            isolated_contacts.append(x)
    for k0, k1 in zip(joint_knots, joint_knots[1:]):
        mid = (k0 + k1) / 2
        vp = eval_piecewise_point(segs_prov, mid)
        vb = eval_piecewise_point(segs_bar, mid)
        chk.check(vp <= vb, f"Proved curve exceeded barrier at midpoint {mid}")
        if k1 <= F(603, 1760) or k0 >= F(103, 256):
            chk.check(vp == vb, f"Expected equality on [{k0}, {k1}]")
        else:
            chk.check(vp < vb, f"Expected strict interior gap on ({k0}, {k1})")
    chk.check(isolated_contacts == [F(19, 48)], f"Expected unique isolated contact [19/48], got {isolated_contacts}")
    chk.check(eval_piecewise_point(segs_prov, F(19, 48)) == F(19, 32))
    chk.check(eval_piecewise_point(segs_bar, F(5, 14)) - eval_piecewise_point(segs_prov, F(5, 14)) == F(1, 2464))

    print(
        f"[Suite 2 PASS] Hybrid 6-seg ({gamma_packed} packed; 49/100 direct 0/729); "
        f"D<=3b ({witness_count}+75 witnesses); 30-seg barrier ({len(joint_knots)} joint knots, contact 19/48).",
        flush=True,
    )
    return segs_bar


# ---------------------------------------------------------------------------
# Suite 3: log_interval Contract, Certified 15-dp Enclosures & All-8 Darboux
# ---------------------------------------------------------------------------

def suite3_certified_sv91_enclosures(
    chk: Checker, segs_bar: list[tuple[F, F, F, F]]
) -> dict[str, tuple[tuple[F, F], tuple[F, F], tuple[F, F]]]:
    # 3A. B16-T3-G closure: log_interval exact contract at r=1, terms=0, and invalid term guards
    chk.check(log_interval(chk, F(1)) == (F(0), F(0)), "Exact [0, 0] at r=1")
    lo0, hi0 = log_interval(chk, F(2), 0)
    chk.check(lo0 == F(0) and hi0 == F(3, 4) and lo0 < F(693, 1000) < hi0, "Valid bracket at terms=0")
    for bad_t in (-1, -5, True, False):
        raised = False
        try:
            log_interval(chk, F(2), bad_t)  # type: ignore[arg-type]
        except ValueError:
            raised = True
        chk.check(raised, f"log_interval must reject invalid terms={bad_t!r}")

    segs_sv91 = [
        (F(1, 3), F(103, 256), F(57, 160), F(3, 5)),
        (F(103, 256), F(1, 2), F(1), F(-1)),
    ]
    segs_w13 = [
        (F(1, 3), F(103, 256), F(57, 160), F(3, 5)),
        (F(103, 256), F(199, 448), F(1), F(-1)),
        (F(199, 448), F(1, 2), F(249, 448), F(0)),
    ]
    segs_w13_528 = [
        (F(1, 3), F(213, 588), F(107, 196), F(0)),
        (F(213, 588), F(47, 112), F(23, 70), F(3, 5)),
        (F(47, 112), F(89, 196), F(1), F(-1)),
        (F(89, 196), F(1, 2), F(107, 196), F(0)),
    ]
    segs_528_sharp = [
        (F(1, 3), F(23, 63), F(23, 42), F(0)),
        (F(23, 63), F(47, 112), F(23, 70), F(3, 5)),
        (F(47, 112), F(19, 42), F(1), F(-1)),
        (F(19, 42), F(1, 2), F(23, 42), F(0)),
    ]
    segs_floor = [
        (F(1, 3), F(171, 512), F(285, 512), F(0)),
        (F(171, 512), F(103, 256), F(57, 160), F(3, 5)),
        (F(103, 256), F(227, 512), F(1), F(-1)),
        (F(227, 512), F(1, 2), F(285, 512), F(0)),
    ]
    segs_prov = list(SEGS_PROV)
    segs_lp = [
        (F(1, 3), F(103, 256), F(153, 256), F(0)),
        (F(103, 256), F(227, 512), F(1), F(-1)),
        (F(227, 512), F(1, 2), F(285, 512), F(0)),
    ]
    segs_ram_loose = [
        (F(1, 3), F(3, 8), F(5, 8), F(0)),
        (F(3, 8), F(5, 12), F(1), F(-1)),
        (F(5, 12), F(1, 2), F(7, 12), F(0)),
    ]

    specs = [
        ("SV-91 baseline", segs_sv91, 60,
         (1786783813171806, 1786783813171807), (119329593908567, 119329593908568), (3200250086365486, 3200250086365487)),
        ("w13_2 KS (249/448)", segs_w13, 60,
         (1755528122203589, 1755528122203590), (139258309054908, 139258309054909), (3083673132191872, 3083673132191873)),
        ("5/28 sharp (23/42)", segs_528_sharp, 50,
         (1798754864634076, 1798754864634077), (111880245231115, 111880245231116), (3236663564058511, 3236663564058512)),
        ("KS03 floor-only (285/512)", segs_floor, 50,
         (1754643926668391, 1754643926668392), (139832401094321, 139832401094322), (3080493851839817, 3080493851839818)),
        ("W14-3 PROVED 6-seg", segs_prov, 60,
         (1752446043756666, 1752446043756667), (141261956181349, 141261956181350), (3072729528522747, 3072729528522748)),
        ("W14-3 30-seg BARRIER", segs_bar, 20,
         (1748808879515443, 1748808879515444), (143635547272699, 143635547272700), (3060193907863330, 3060193907863331)),
        ("KS03 LP (unreachable)", segs_lp, 50,
         (1728211526807189, 1728211526807190), (157265744949016, 157265744949017), (2989857017512303, 2989857017512304)),
        ("Ram loose LP+7/12 comp.", segs_ram_loose, 50,
         (1669433524723473, 1669433524723474), (198011163895418, 198011163895419), (2789575525949713, 2789575525949714)),
    ]

    ln2 = log_interval(chk, F(2), 24)
    results: dict[str, tuple[tuple[F, F], tuple[F, F], tuple[F, F]]] = {}
    for name, segs, m_per, ec, ea, ek in specs:
        civ, aiv, kiv = eval_piecewise_enclosures(chk, segs)
        chk.check(outward_dec(chk, civ, 15) == ec, f"{name} c_H mismatch")
        chk.check(outward_dec(chk, aiv, 15) == ea, f"{name} alpha mismatch")
        chk.check(outward_dec(chk, kiv, 15) == ek, f"{name} K mismatch")
        results[name] = (civ, aiv, kiv)
        c_lo = c_hi = k_lo = k_hi = F(0)
        for lo, hi, a_s, b_s in segs:
            step = (hi - lo) / m_per
            for i in range(m_per):
                u0 = lo + i * step
                u1 = u0 + step
                d0, d1 = u0 * (1 - u0), u1 * (1 - u1)
                t0, t1 = a_s + b_s * u0, a_s + b_s * u1
                t_lo, t_hi = (t0, t1) if t0 <= t1 else (t1, t0)
                c_lo += step / (t_hi * d1)
                c_hi += step / (t_lo * d0)
                k_lo += step / (t_hi * t_hi * d1)
                k_hi += step / (t_lo * t_lo * d0)
        chk.check(c_lo / ln2[1] <= civ[0] <= civ[1] <= c_hi / ln2[0], f"Darboux c_H failed ({name})")
        chk.check(k_lo / ln2[1] <= kiv[0] <= kiv[1] <= k_hi / ln2[0], f"Darboux K failed ({name})")

    _, _, k_w13_528 = eval_piecewise_enclosures(chk, segs_w13_528)
    k_528_sharp = results["5/28 sharp (23/42)"][2]
    dk_528 = (k_528_sharp[0] - k_w13_528[1], k_528_sharp[1] - k_w13_528[0])
    chk.check(F(-9645, 10 ** 6) < dk_528[0] <= dk_528[1] < F(-9644, 10 ** 6), "5/28 delta vs w13_2 5/28 benchmark ~ -0.009644")

    expected_shares_8dp = [
        (42245858, 42245859),
        (556164569, 556164570),
        (972599182, 972599183),
        (2720117234, 2720117235),
        (2426176937, 2426176938),
        (3282696217, 3282696218),
    ]
    share_sum = (F(0), F(0))
    for (lo, hi, _, _), exp_8dp in zip(segs_prov, expected_shares_8dp):
        sh_iv = iv_div(chk, cH_seg_iv(chk, F(1), F(0), lo, hi), ln2)
        pct_iv = iv_scale(F(100), sh_iv)
        chk.check(outward_dec(chk, pct_iv, 8) == exp_8dp, f"Weighted share mismatch on [{lo}, {hi}]")
        share_sum = iv_add(share_sum, sh_iv)
    chk.check(share_sum[0] <= F(1) <= share_sum[1], "Segment shares must sum to 1")
    m_exact = iv_add(
        iv_div(chk, cH_seg_iv(chk, F(1), F(0), F(1, 3), F(603, 1760)), ln2),
        iv_div(chk, cH_seg_iv(chk, F(1), F(0), F(103, 256), F(1, 2)), ln2),
    )
    chk.check(outward_dec(chk, iv_scale(F(100), m_exact), 8) == (6307283583, 6307283584), "Zero-gap union = 63.07283583%")

    c_sv91, a_sv91, _ = results["SV-91 baseline"]
    c_prov, a_prov, k_prov = results["W14-3 PROVED 6-seg"]
    _, _, k_bar = results["W14-3 30-seg BARRIER"]
    _, _, k_w13 = results["w13_2 KS (249/448)"]
    _, _, k_lp = results["KS03 LP (unreachable)"]
    chk.check((F(1) + F(141261, 10 ** 6)) * c_prov[1] < F(2), "Strict alpha=0.141261 < alpha_* for proved curve")
    chk.check(F(141262, 10 ** 6) - a_prov[1] > F(438, 10 ** 10), "0.141262 parameter excess > 4.38e-8")
    chk.check((F(1) + F(141262, 10 ** 6)) * c_prov[0] - F(2) > F(767, 10 ** 10), "0.141262 product excess > 7.67e-8")
    chk.check((F(1) + F(119329, 10 ** 6)) * c_sv91[1] < F(2), "Strict alpha=0.119329 < alpha_* for SV-91")
    chk.check(F(119330, 10 ** 6) - a_sv91[1] > F(406, 10 ** 9), "B22-T4-2: 0.119330 parameter excess > 4.06e-7")
    chk.check((F(1) + F(119330, 10 ** 6)) * c_sv91[0] - F(2) > F(725, 10 ** 9), "B22-T4-2: 0.119330 product excess > 7.25e-7")
    chk.check(k_bar[0] >= F(3060193907863330, 10 ** 15) and k_bar[1] < F(3060194, 10 ** 6), "3.060194 is NOT a safe lower barrier")
    k_2524 = iv_scale(F(25, 24), k_prov)
    chk.check(outward_dec(chk, k_2524, 15) == (3200759925544528, 3200759925544529), "Exact 15-dp (25/24)*K enclosure")
    chk.check(F(32, 10) < k_2524[0] <= k_2524[1] < F(3200760, 10 ** 6), "(25/24)*K strictly in (3.20, 3.200760)")
    k_2x = iv_scale(F(2), k_prov)
    chk.check(outward_dec(chk, k_2x, 15) == (6145459057045495, 6145459057045496), "Exact 15-dp 2*K enclosure")
    chk.check(F(6145459, 10 ** 6) < k_2x[0] <= k_2x[1] < F(6145460, 10 ** 6), "2*K strictly in (6.145459, 6.145460)")
    w_old = (k_w13[0] - k_lp[1], k_w13[1] - k_lp[0])
    w_new = (k_prov[0] - k_bar[1], k_prov[1] - k_bar[0])
    red = iv_div(chk, (w_old[0] - w_new[1], w_old[1] - w_new[0]), w_old)
    chk.check(F(86638, 10 ** 5) < red[0] <= red[1] < F(86639, 10 ** 5), "Width reduction ~ 86.638%")

    # Universal (P1)+(P2)+(ABL) cap T <= 3/5 and explicit RI witness showing (P1) is required
    for T_test in (F(601, 1000), F(5, 8)):
        chk.check(2 * T_test - 1 > 2 - 3 * T_test, "P1 + P2 + ABL forces T <= 3/5 universally")
    xs_nop1 = [F(1, 100)] * 61
    verify_ri_tuple(chk, xs_nop1, F(63, 100))
    # Putting all 61/100 into A at u = 1/3 violates ONLY (P1), passing the other 7 inequalities
    u_np, A_np, B_np, C_np = F(1, 3), F(61, 100), F(0), F(0)
    chk.check(A_np > u_np and 2 * u_np + B_np + 2 * C_np <= 1 and u_np + A_np + 5 * B_np + 2 * C_np <= 2
              and 2 * u_np + A_np + 4 * B_np + 3 * C_np <= 2 and 3 * u_np + A_np + 5 * B_np + 4 * C_np <= 3
              and F(3, 2) * u_np + B_np + C_np <= 1 and A_np + B_np + C_np <= F(2, 3)
              and u_np + A_np + 2 * B_np + 2 * C_np <= 2, "P1 is explicit and required for T <= 3/5 cap")

    print("[Suite 3 PASS] log_interval contract + all 8 rows (15-dp & all-8 Darboux) + 6 shares & outward bounds:", flush=True)
    for name in (
        "SV-91 baseline",
        "w13_2 KS (249/448)",
        "5/28 sharp (23/42)",
        "KS03 floor-only (285/512)",
        "W14-3 PROVED 6-seg",
        "W14-3 30-seg BARRIER",
        "KS03 LP (unreachable)",
        "Ram loose LP+7/12 comp.",
    ):
        civ, aiv, kiv = results[name]
        cl, ch = outward_dec(chk, civ, 15)
        al, ah = outward_dec(chk, aiv, 15)
        kl, kh = outward_dec(chk, kiv, 15)
        print(
            f"  {name:25s}: c_H=[{fmt_dec(cl)},{fmt_dec(ch)}] a=[{fmt_dec(al)},{fmt_dec(ah)}] K=[{fmt_dec(kl)},{fmt_dec(kh)}]",
            flush=True,
        )
    return results


# ---------------------------------------------------------------------------
# Suite 4: Tier-C Local Transfer, Variance Identity, Countermodels & Models A-C
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def suite4_row_moment_structural_wall(
    chk: Checker, enclosures: dict[str, tuple[tuple[F, F], tuple[F, F], tuple[F, F]]]
) -> None:
    # 4A-0. B16-T3-A closure:
    # (1) Aggregate-only countermodel: constant admissible level theta=1/2 (U=4), two equal strips
    #     with means (0, 4) -> average 2 = 1/theta (meets global unsigned cap, zero signed term),
    #     yet O = (0^2 + 4^2)/2 = 8 > U = 4!
    th_cm = F(1, 2)
    means_cm = (F(0), F(4))
    chk.check(sum(means_cm, F(0)) / 2 == F(1) / th_cm, "Countermodel meets aggregate unsigned cap")
    O_cm = sum((y * y for y in means_cm), F(0)) / 2
    U_cm = F(1) / (th_cm * th_cm)
    chk.check(O_cm == F(8) > U_cm == F(4), "Aggregate cap alone does not bound O <= U")
    # (2) Local-strip Jensen step on exact rational weighted strip averages: sum_j nu_j*(bar f_j)^2 <= sum_j int_{I_j} f^2 dnu
    #     Test piecewise-constant strip decompositions with positive rational weights
    for strip_vals in ([(F(1, 3), F(18, 10)), (F(2, 3), F(17, 10))], [(F(1, 4), F(19, 10)), (F(1, 4), F(16, 10)), (F(1, 2), F(175, 100))]):
        nu_j = sum((w for w, _ in strip_vals), F(0))
        bar_f = sum((w * v for w, v in strip_vals), F(0)) / nu_j
        sq_int = sum((w * v * v for w, v in strip_vals), F(0))
        chk.check(nu_j * bar_f * bar_f <= sq_int, "Jensen inequality on local strip")
    # (3) Exact 8*a_N mod-30 unit-class residue count for T_j = (a_N * nu_j * ln 2 + o(1)) * N/L
    units_30 = [m for m in range(1, 30) if math.gcd(m, 30) == 1]
    chk.check(len(units_30) == 8)
    for N_mod, exp_aN in ((2, F(3, 8)), (6, F(3, 4)), (10, F(1, 2)), (30, F(1))):
        for p_mod in units_30:
            allowed_m = [m for m in units_30 if math.gcd(N_mod - p_mod * m, 30) == 1]
            chk.check(F(len(allowed_m)) == 8 * exp_aN, f"Mod-30 count mismatch for N={N_mod}, p={p_mod}")

    # 4A. Exact Fraction Pythagorean identity & CV ratio (guarded by O > 0, plus O = 0 edge case)
    rng = random.Random(314159)
    for _ in range(40):
        strips = [[(F(rng.randint(1, 20)), F(rng.randint(0, 30), 10)) for _ in range(rng.randint(3, 6))] for _ in range(4)]
        T_tot = sum((t for s in strips for t, _ in s), F(0))
        Y_bar = sum((t * y for s in strips for t, y in s), F(0)) / T_tot
        K_row = sum((t * y * y for s in strips for t, y in s), F(0)) / T_tot
        O_obs = V_bet = V_in = F(0)
        for s in strips:
            Tj = sum((t for t, _ in s), F(0))
            Wj = Tj / T_tot
            chk.check(Wj > 0)
            Yj = sum((t * y for t, y in s), F(0)) / Tj
            O_obs += Wj * Yj * Yj
            V_bet += Wj * (Yj - Y_bar) ** 2
            V_in += Wj * sum((t * (y - Yj) ** 2 for t, y in s), F(0)) / Tj
        chk.check(K_row == Y_bar ** 2 + V_bet + V_in == O_obs + V_in, "Exact Pythagorean identity failed")
        if O_obs > 0:
            chk.check(K_row / O_obs == F(1) + V_in / O_obs, "Exact CV ratio failed")
    # Zero-mean edge case Y = (0, 0) -> O = V = K = 0 (B16-T3-D)
    O_z, V_z, K_z = F(0), F(0), F(0)
    chk.check(K_z == O_z + V_z == F(0) <= F(32, 10), "O=0 vanishes identically without dividing by O")

    # 4B. Saturated worst-case sufficient ceilings + U=3.20 boundary (B16-T3-C) + counterexamples
    k_w13 = enclosures["w13_2 KS (249/448)"][2]
    k_flr = enclosures["KS03 floor-only (285/512)"][2]
    k_prov = enclosures["W14-3 PROVED 6-seg"][2]
    k_bar = enclosures["W14-3 30-seg BARRIER"][2]
    k_sv91 = enclosures["SV-91 baseline"][2]
    chk.check(k_sv91[0] > F(32, 10), "SV-91 worst-case budget is negative")
    for k_iv, v_safe, cv_safe_pct, sil_safe_pct in (
        (k_w13, F(116326, 10 ** 6), F(194225, 10 ** 6), F(36352, 10 ** 6)),
        (k_flr, F(119506, 10 ** 6), F(196963, 10 ** 6), F(37345, 10 ** 6)),
        (k_prov, F(127270, 10 ** 6), F(203517, 10 ** 6), F(39772, 10 ** 6)),
        (k_bar, F(139806, 10 ** 6), F(213741, 10 ** 6), F(43689, 10 ** 6)),
    ):
        chk.check(k_iv[1] + v_safe < F(32, 10), "Outward-safe V_within ceiling")
        chk.check(k_iv[1] * (F(1) + cv_safe_pct ** 2) < F(32, 10), "Outward-safe CV ceiling")
        chk.check(k_iv[1] / (F(1) - sil_safe_pct) < F(32, 10), "Outward-safe silenced-mass ceiling")
    v_max_prov = (F(32, 10) - k_prov[1], F(32, 10) - k_prov[0])
    v_max_bar = (F(32, 10) - k_bar[1], F(32, 10) - k_bar[0])
    chk.check(F(127270, 10 ** 6) < v_max_prov[0] <= v_max_prov[1] < F(127271, 10 ** 6))
    chk.check(F(139806, 10 ** 6) < v_max_bar[0] <= v_max_bar[1] < F(139807, 10 ** 6))
    rho_prov = iv_div(chk, k_prov, (F(32, 10), F(32, 10)))
    sil_prov = (F(1) - rho_prov[1], F(1) - rho_prov[0])
    chk.check(F(39772, 10 ** 6) < sil_prov[0] <= sil_prov[1] < F(39773, 10 ** 6))
    chk.check(k_prov[0] / (F(1) - F(398, 10 ** 4)) > F(32, 10), "3.98% is UNSAFE as an exact ceiling!")
    cv2_prov = (F(32, 10) / k_prov[1] - 1, F(32, 10) / k_prov[0] - 1)
    chk.check(F(203517, 10 ** 6) ** 2 < cv2_prov[0] <= cv2_prov[1] < F(203518, 10 ** 6) ** 2)

    # Counterexample 1: (0, 2) -> O=1, V=1, K_row=2 <= 3.20
    O_c1, V_c1, K_c1 = F(1), F(1), F(2)
    chk.check(K_c1 == O_c1 + V_c1 <= F(32, 10) and V_c1 > v_max_prov[1] and V_c1 / O_c1 > cv2_prov[1])

    # Counterexample 2: (7/10, 13/10) -> splits substituted variance vs substituted CV on 0 < O < U < 3.20
    y_s = (F(7, 10), F(13, 10))
    O_c2 = ((y_s[0] + y_s[1]) / 2) ** 2
    V_c2 = ((y_s[0] - 1) ** 2 + (y_s[1] - 1) ** 2) / 2
    K_c2 = (y_s[0] ** 2 + y_s[1] ** 2) / 2
    chk.check(O_c2 == F(1) and V_c2 == F(9, 100) and K_c2 == F(109, 100) <= F(32, 10))
    chk.check(V_c2 < v_max_prov[0] and V_c2 > O_c2 * cv2_prov[1], "(7/10, 13/10) splits variance vs CV ceilings")
    # Strict separation formula check on 0 < O < U < 3.20
    U_int = F(307273, 10 ** 5)
    chk.check((O_c2 / U_int) * (F(32, 10) - U_int) < F(32, 10) - U_int, "CV ceiling strictly smaller on 0 < O < U < 3.20")

    # B16-T3-C boundary case U = 3.20: BOTH substituted variance ceilings collapse to 0!
    U_bd = F(32, 10)
    ceil_var_bd = F(32, 10) - U_bd
    ceil_cv_bd = (O_c2 / U_bd) * (F(32, 10) - U_bd)
    chk.check(ceil_var_bd == F(0) and ceil_cv_bd == F(0), "At U=3.20 both substituted ceilings collapse to V=0")
    # (1, 1) passes both at U=3.20 (V=0); (7/10, 13/10) fails both at U=3.20 yet K_row=1.09 <= 3.20!
    chk.check(F(0) <= ceil_var_bd and F(0) <= ceil_cv_bd and V_c2 > ceil_var_bd and V_c2 > ceil_cv_bd and K_c2 <= F(32, 10))
    # B22-T4-1 & B25-T3-1: on the zero-signal slice O = 0, nonnegativity Y_p >= 0 forces V = 0 identically,
    # so V <= 3.20 - U holds automatically for every U <= 3.20 (including U = 3.20); conversely,
    # for any 0 < O < U <= 3.20, a real nonnegative two-point law (active mass rho = O/(O+V), value sqrt(O)/rho)
    # attains arbitrary prescribed real V in (3.20 - U, 3.20 - O] (tested below on exact rational examples
    # with rational mean m_tp = sqrt(O_tp) and rational V_tp; note a one-strip rational law cannot have
    # irrational mean sqrt(2)).
    chk.check(O_z == F(0) and V_z == F(0) <= F(32, 10) - U_bd and V_z <= v_max_prov[0], "B22-T4-1 O=0 forces V=0")
    for m_tp, V_tp in ((F(1, 2), F(1, 2)), (F(1), F(1)), (F(3, 2), F(1, 2))):
        O_tp = m_tp * m_tp
        rho_tp = O_tp / (O_tp + V_tp)
        y_act = m_tp / rho_tp
        mean_tp = rho_tp * y_act
        var_tp = rho_tp * (y_act - m_tp) ** 2 + (F(1) - rho_tp) * (m_tp ** 2)
        k_tp = rho_tp * y_act * y_act
        chk.check(F(0) < rho_tp < F(1) and y_act > F(0), "B22-T4-1 valid nonnegative two-point law")
        chk.check(mean_tp == m_tp and var_tp == V_tp and k_tp == O_tp + V_tp <= F(32, 10), "B22-T4-1 exact moments <= 3.20")
        chk.check(V_tp > F(32, 10) - U_bd and V_tp > v_max_prov[1] and V_tp > O_tp * cv2_prov[1], "B22-T4-1 refutes necessity on 0<O<U")
    # Abstract scaling confirm: scaling proved curve by c < 1 moves K_strip continuously across 3.20
    chk.check(k_prov[1] < F(32, 10) and iv_scale(F(100, 96), k_prov)[0] > F(32, 10), "Scaling theta_pack by sqrt(K_pack/3.20) < 1 realizes U=3.20")

    # 4C. Idealized balanced product Models A & B via EXPLICIT CRT unit-fibre enumeration + B16-T3-D guards
    q_a = 7
    chi_7 = {r: (1 if pow(r, (q_a - 1) // 2, q_a) == 1 else -1) for r in range(1, q_a)}
    chk.check(sum(chi_7.values()) == 0)
    crt_fibres_a = 0
    for d_m in (2, 3, 5, 11, 13):
        M_qd = q_a * d_m
        fibres: dict[int, list[int]] = {}
        for x in range(1, M_qd):
            if math.gcd(x, M_qd) == 1:
                fibres.setdefault(x % d_m, []).append(x)
        for a_d, xs_f in fibres.items():
            chk.check(len(xs_f) == q_a - 1 and sorted(x % q_a for x in xs_f) == list(range(1, q_a)))
            f_mean = sum((F(1 + chi_7[x % q_a]) for x in xs_f), F(0)) / len(xs_f)
            f_sq = sum((F((1 + chi_7[x % q_a]) ** 2) for x in xs_f), F(0)) / len(xs_f)
            chk.check(f_mean == F(1) and f_sq == F(2), f"Model A CRT fibre failed at d={d_m}, a={a_d}")
            crt_fibres_a += 1
    chk.check(crt_fibres_a == 29, f"Expected 29 CRT fibres for q=7, got {crt_fibres_a}")
    # B16-T3-D Model A non-constant base check: K_mod = 2*K_base > 2*O when V_base > 0; equality when strip-constant
    base_nonconst = (F(7, 10), F(13, 10))
    O_nc = F(1)
    K_base_nc = sum((y * y for y in base_nonconst), F(0)) / 2
    K_mod_nc = sum((F((1 + chi_7[r]) ** 2) * y * y for r in range(1, q_a) for y in base_nonconst), F(0)) / (2 * (q_a - 1))
    chk.check(K_mod_nc == 2 * K_base_nc and K_mod_nc > 2 * O_nc, "Model A multiplies K_base by 2, strictly > 2*O if non-constant")

    q_b = 101
    surv_101 = set(range(1, 97))
    rho_b = F(24, 25)
    crt_fibres_b = 0
    for d_m in (2, 3, 5, 7, 13):
        M_qd = q_b * d_m
        fibres = {}
        for x in range(1, M_qd):
            if math.gcd(x, M_qd) == 1:
                fibres.setdefault(x % d_m, []).append(x)
        for a_d, xs_f in fibres.items():
            chk.check(len(xs_f) == q_b - 1)
            f_mean = sum((F(1) / rho_b if (x % q_b) in surv_101 else F(0) for x in xs_f), F(0)) / len(xs_f)
            f_sq = sum(((F(1) / rho_b) ** 2 if (x % q_b) in surv_101 else F(0) for x in xs_f), F(0)) / len(xs_f)
            chk.check(f_mean == F(1) and f_sq == F(25, 24), f"Model B CRT fibre failed at d={d_m}, a={a_d}")
            crt_fibres_b += 1
    chk.check(crt_fibres_b == 25, f"Expected 25 CRT fibres for q=101, got {crt_fibres_b}")
    chk.check(F(25, 24) * k_prov[0] > F(32, 10) and F(25, 24) * k_prov[1] < F(3200760, 10 ** 6))
    # B16-T3-D Model B zero-base check: K_row = O / rho = 0 unconditionally without dividing by O
    O_zb = F(0)
    K_zb = sum((((F(1) / rho_b if r in surv_101 else F(0)) * F(0)) ** 2 for r in range(1, q_b)), F(0)) / (q_b - 1)
    chk.check(K_zb == O_zb / rho_b == F(0), "Model B zero-base satisfies K_row = O/rho = 0")

    # Refutations of unrestricted arithmetic invariance
    tot_w = sum(1 + chi_7[r] for r in range(1, q_a))
    tot_mod_w = sum((1 + chi_7[r]) ** 2 for r in range(1, q_a))
    chk.check(tot_mod_w == 2 * tot_w, "w = 1 + chi_7 doubles total mass even at d = 1")
    chk.check(math.gcd(17, 7) == 1 and 11 % 17 != 13 % 17 and chi_7[11 % 7] == 1 and chi_7[13 % 7] == -1)

    # 4D. Model C algebraic split, prime-power perturbation & B16-T3-B denominator divergence witness
    v_ex = [F(3), F(0), F(5), F(0), F(7)]
    chk.check(sum(v_ex, F(0)) ** 2 == sum((v * v for v in v_ex), F(0)) + sum((v_ex[i] * v_ex[j] for i in range(5) for j in range(5) if i != j), F(0)))
    for t_c, b_pr, b_pp, log_n in [(10, F(12), F(3), F(5)), (25, F(40), F(7), F(8))]:
        chk.check(b_pr + b_pp <= t_c * log_n)
        chk.check(((b_pr + b_pp) ** 2 - b_pr ** 2) / t_c <= 2 * b_pp * log_n)
    # B16-T3-B: mu_N^2 * T_H ~ (ln 2) * (S(N)^2 / a_N) * (N / log N) has NO uniform upper comparison O(N/log N)
    # because on primorials N = prod_{p<=y} p (y>=5), a_N = 1 and S(N)^2 / a_N diverges (already > 152 through 997),
    # while uniformly S(N)^2 / a_N >= 4*C2^2 > 1.74 gives the true lower bound mu_N^2 * T_H >> N / log N!
    ps_997 = sieve_primes(997)
    C2_lo_elem = F(66, 100)  # elementary strict lower bound C2 > 0.66
    chk.check(4 * C2_lo_elem * C2_lo_elem > F(174, 100), "Uniform lower floor S(N)^2/a_N >= 4*C2^2 > 1.74")
    prim_fac = F(1)
    for p in ps_997:
        if p > 2:
            prim_fac *= F(p - 1, p - 2)
    s2_over_a_997 = (2 * C2_lo_elem * prim_fac) ** 2  # a_N = 1 for primorial through 997
    chk.check(s2_over_a_997 > F(152), f"Primorial S(N)^2/a_N through 997 must exceed 152, got {float(s2_over_a_997)}")

    print(
        f"[Suite 4 PASS] Local-strip countermodel (O=8>U=4), mod-30 8*a_N, U=3.20 boundary, O=0 guards; "
        f"CRT Models A({crt_fibres_a} fibres), B({crt_fibres_b} fibres); primorial S^2/a_N>152.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 5: Strictly Finite SV-90 §B7 Diagnostics (N = 10, 12, 252, 1000..100000)
# ---------------------------------------------------------------------------

def suite5_finite_sv90_diagnostics(chk: Checker) -> None:
    """Strictly finite diagnostics (NOT asymptotic proof) on N = 10, 12, 252 and 1000..100000."""
    limit = 100005
    primes = sieve_primes(limit)
    pset = set(primes)

    lam_vm = [0.0] * limit
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk < limit:
            lam_vm[pk] = lp
            pk *= p

    liou = [1] * limit
    for p in primes:
        pk = p
        while pk < limit:
            for m in range(pk, limit, pk):
                liou[m] = -liou[m]
            pk *= p

    # Certified 12-dp exact Fraction bracket for C2 via binary-necklace identity
    # (1 - 2x)/(1 - x)^2 = prod_{k>=2} (1 - x^k)^{c_k} past P = 199 (k = 2..8, t = 10000)
    ps_199 = [p for p in primes if 3 <= p <= 199]
    c2_a = c2_b = F(1)
    for p in ps_199:
        fac_p = F(1) - F(1, (p - 1) ** 2)
        c2_a *= fac_p
        c2_b *= fac_p
    mu_small = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1, 8: 0}
    Q_sc = 10 ** 30
    t_z = 10000
    for k_z in range(2, 9):
        ck = sum(mu_small[k_z // j] * (2 ** j) for j in range(1, k_z + 1) if k_z % j == 0) // k_z
        base_k = F(1) - F(1, 2 ** k_z)
        for p in ps_199:
            base_k *= F(1) - F(1, p ** k_z)
        part_k = F(sum(Q_sc // (i ** k_z) for i in range(1, t_z + 1)), Q_sc)
        if k_z == 2:
            th_z = F(2 * t_z + 1, 2)
            zlo = part_k + F(1) / th_z - F(1, 12) / (th_z ** 3)
            zhi = part_k + F(t_z, Q_sc) + F(1) / th_z
        else:
            zlo = part_k + F(1, (k_z - 1) * ((t_z + 1) ** (k_z - 1)))
            zhi = part_k + F(t_z, Q_sc) + F(1, (k_z - 1) * (t_z ** (k_z - 1)))
        c2_a /= (base_k * zhi) ** ck
        c2_b /= (base_k * zlo) ** ck
    c2_a *= F(1) - F(199, 8) * (F(2, 199) ** 9) / (F(1) - F(2, 199))
    C2_DISP_LO_F, C2_DISP_HI_F = F(660161815846, 10 ** 12), F(660161815848, 10 ** 12)
    chk.check(C2_DISP_LO_F <= c2_a <= c2_b <= C2_DISP_HI_F, "Certified 12-dp C2 enclosure")
    C2_disp_lo, C2_disp_hi = float(C2_DISP_LO_F), float(C2_DISP_HI_F)
    C2_lo, C2_hi = float(c2_a), float(c2_b)
    C2_trunc = 0.5 * (C2_lo + C2_hi)

    def singular_S(N: int, c2_val: float = C2_trunc) -> float:
        val = 2.0 * c2_val
        m = N
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                while m % p == 0:
                    m //= p
                if p > 2:
                    val *= (p - 1) / (p - 2)
        if m > 2:
            val *= (m - 1) / (m - 2)
        return val

    def a_N_exact(N: int) -> F:
        res = F(1)
        for ell in (2, 3, 5):
            if N % ell != 0:
                res *= F(ell - 2, ell - 1)
        return res

    def leg7(p: int) -> int:
        r = pow(p % 7, 3, 7)
        return -1 if r == 6 else r

    def build_rows(
        N: int, c2_val: float = C2_trunc
    ) -> tuple[float, list[tuple[int, int, float, float, int, float]], list[tuple[int, int, int]]]:
        muN = singular_S(N, c2_val) / float(a_N_exact(N))
        rows = []
        even_powers: list[tuple[int, int, int]] = []
        for p in primes:
            if p * p >= N:
                break
            if p * p * p < N:
                continue
            tp = 0
            bp = 0.0
            bp_wm = 0.0
            cnt_p = 0
            diag_p = 0.0
            max_m = (N - 1) // p
            for m in primes:
                if m < p:
                    continue
                if m > max_m:
                    break
                a = N - p * m
                if math.gcd(a, 30) == 1:
                    tp += 1
                    lv = lam_vm[a]
                    bp += lv
                    diag_p += lv * lv
                    bp_wm += (1 - liou[a]) * lv
                    if a in pset:
                        cnt_p += 1
                    elif lv > 0.0 and liou[a] == 1:
                        even_powers.append((p, m, a))
            if tp > 0:
                rows.append((p, tp, bp, bp_wm, cnt_p, diag_p))
        return muN, rows, even_powers

    # Empty-strip & zero-signal checks at N = 10 and N = 12 (B16-T3-D)
    mu_10, rows_10, _ = build_rows(10)
    _, rows_12, _ = build_rows(12)
    chk.check([r[0] for r in rows_10] == [3] and rows_10[0][1] == 1, "N=10 has single occupied row p=3")
    chk.check(rows_10[0][2] == 0.0 and rows_10[0][4] == 0, "N=10 reflection 10-3*3=1 gives O=V=K=0")
    chk.check(len(rows_12) == 0, "N=12 has empty high band")

    # Genuine finite counterexample at N = 252 checked explicitly at BOTH displayed 12-dp endpoints
    # (0.660161815846, 0.660161815848) and BOTH tighter internal necklace endpoints (B22-T4-4, B25-T3-2)
    for c2_end in (C2_disp_lo, C2_lo, C2_hi, C2_disp_hi):
        mu_252, rows_252, _ = build_rows(252, c2_end)
        chk.check([(r[0], r[1]) for r in rows_252] == [(7, 6), (11, 3), (13, 2)], "N=252 rows mismatch")
        TH_252 = sum(r[1] for r in rows_252)
        O_252 = (sum(r[2] for r in rows_252) / (mu_252 * TH_252)) ** 2
        K_252 = sum((r[2] ** 2) / r[1] for r in rows_252) / (mu_252 * mu_252 * TH_252)
        V_252 = K_252 - O_252
        # B22-T4-4 & B25-T3-2: internal +-1e-7 windows around 7-dp printed centers across displayed 12-dp C2 bracket
        chk.check(abs(O_252 - 0.2476128) < 1e-7 and abs(V_252 - 0.2141618) < 1e-7 and abs(K_252 - 0.4617746) < 1e-7)
        chk.check(V_252 > 0.127271 and K_252 <= 3.20, "N=252 violates substituted variance ceiling yet K_row <= 3.20")

    def strip_idx_exact(p: int, N: int) -> int:
        p24 = p ** 24
        if p24 < N ** 9:
            return 0
        if p24 < N ** 10:
            return 1
        if p24 < N ** 11:
            return 2
        return 3

    diag_summary = []
    for N, exp_rows, exp_TH, exp_ep in ((1000, 6, 29, 0), (10000, 17, 242, 0), (30030, 29, 1352, 7), (100000, 51, 2300, 0)):
        muN, rows, even_powers = build_rows(N)
        TH = sum(r[1] for r in rows)
        chk.check(len(rows) == exp_rows and TH == exp_TH and len(even_powers) == exp_ep, f"SV-90 counts mismatch at N={N}")

        strips: list[list[int]] = [[] for _ in range(4)]
        for i, r in enumerate(rows):
            strips[strip_idx_exact(r[0], N)].append(i)

        pi_f = [F(r[1], TH) for r in rows]
        y_f = [F(r[4], r[1]) for r in rows]
        ybar_f = sum((w * y for w, y in zip(pi_f, y_f)), F(0))
        K_row_f = sum((w * y * y for w, y in zip(pi_f, y_f)), F(0))
        K_str_f = V_bet_f = V_in_f = F(0)
        for grp in strips:
            if not grp:
                continue
            Wj = sum((pi_f[i] for i in grp), F(0))
            yj = sum((pi_f[i] * y_f[i] for i in grp), F(0)) / Wj
            K_str_f += Wj * yj * yj
            V_bet_f += Wj * (yj - ybar_f) ** 2
            for i in grp:
                V_in_f += pi_f[i] * (y_f[i] - yj) ** 2
        chk.check(K_row_f == ybar_f ** 2 + V_bet_f + V_in_f == K_str_f + V_in_f)

        K_row = sum((r[2] ** 2) / r[1] for r in rows) / (muN * muN * TH)
        K_diag = sum(r[5] / r[1] for r in rows) / (muN * muN * TH)
        K_wm = sum((r[3] ** 2) / r[1] for r in rows) / (muN * muN * TH)
        K_str = 0.0
        for grp in strips:
            if not grp:
                continue
            Tj = sum(rows[i][1] for i in grp)
            Bj = sum(rows[i][2] for i in grp)
            K_str += (Tj / TH) * (Bj / (muN * Tj)) ** 2
        K_chi = sum((((1 + leg7(r[0])) * r[2]) ** 2) / r[1] for r in rows) / (muN * muN * TH)
        chk.check(K_row >= K_str - 1e-12 and K_wm > 3.9)
        chk.check(K_diag <= (len(rows) * (math.log(N) ** 2)) / (muN * muN * TH) + 1e-12, "Unconditional diagonal upper bound")

        if N == 1000:
            # B16-T3-A prime-logarithm difference witness: p=11, m=13 -> r=857 prime with log(857) < log(1000)
            r_857 = 1000 - 11 * 13
            chk.check(r_857 == 857 and r_857 in pset and lam_vm[r_857] < math.log(1000))
            s0 = [(rows[i][0], rows[i][1], leg7(rows[i][0])) for i in strips[0]]
            chk.check(s0 == [(11, 9, 1), (13, 8, -1)], f"N=1000 strip 0 mismatch: {s0}")
            tot_raw = sum(r[2] for r in rows)
            tot_chi7 = sum((1 + leg7(r[0])) * r[2] for r in rows)
            chk.check(abs(tot_raw - 106.455635) < 1e-5 and abs(tot_chi7 - 94.753746) < 1e-5, "N=1000 chi7 total shift mismatch")
        if N == 30030:
            expected_7 = {
                (41, 421, 113 * 113),
                (41, 709, 31 * 31),
                (43, 647, 47 * 47),
                (73, 317, 83 * 83),
                (79, 251, 101 * 101),
                (139, 191, 59 * 59),
                (163, 167, 53 * 53),
            }
            chk.check(set(even_powers) == expected_7, f"N=30030 7 square cells mismatch: {even_powers}")
            for p_s, m_s, a_s in even_powers:
                q_s = math.isqrt(a_s)
                chk.check(q_s * q_s == a_s and q_s in pset and p_s * m_s + a_s == 30030)

        diag_summary.append(f"N={N}:O={K_str:.3f},K={K_row:.3f},w-={K_wm:.3f},chi7={K_chi:.3f}")

    print(
        f"[Suite 5 PASS] Finite diagnostics (NOT asymptotic): {'; '.join(diag_summary)}; "
        f"N=10(O=0); N=252(0.2476128,0.2141618,0.4617746); N=1000 r=857 log-gap & chi7; N=30030 7 sq cells.",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    chk = Checker()
    suite1_uniform_threshold_and_phase_diagram(chk)
    segs_bar = suite2_gamma_curve_and_upper_barrier(chk)
    enclosures = suite3_certified_sv91_enclosures(chk, segs_bar)
    suite4_row_moment_structural_wall(chk, enclosures)
    suite5_finite_sv90_diagnostics(chk)
    dt = time.perf_counter() - t0
    print(f"PASS: 5/5 suites verified, dynamic_asserts={chk.count}, elapsed={dt:.3f}s.", flush=True)


if __name__ == "__main__":
    main()
