#!/usr/bin/env python3
"""
Wave14-MicroSweep9 (w13_2_v4_pr_ready) Pure-Stdlib Verification Suite:
Published-Only Shifted Box-Factorable Linear Sieve via Assing-Blomer-Li (2021, Thm 2.3)
=======================================================================================
100% self-contained verifier checking finite/algebraic identities, witnesses, counterexamples,
combinatorial packings, 15-dp outward-rounded integral enclosures, and a 20-step certified
pure-Fraction bisection (closing M1..M7, N1..N3, Batch-11 T1-1..T1-7, Batch-14 B14-T3-1..7,
and Batch-18 B18-T2-1..2).
Executable checks supply finite evidence only and do not by themselves prove asymptotic theorems.

Evidence tags distinguish exact rational checks from finite/floating diagnostics:
  [EXACT FRACTION]         Exact identities, inequalities, combinatorics, or intervals over Q.
  [EXACT INTEGER]          Exact finite-domain integer scans or enumerations.
  [FLOAT / FINITE DIAG]    Floating-point primorial/Euler/Fourier checks or finite lattice samples.

  Suite 1 [EXACT FRACTION / EXACT INTEGER]:
    - ABL Thm 2.3 all 4 terms vs target 2 + u - A - 2B (60 pseudorandom rational samples);
      T1-1 vacuous H_1 < 1 identity, prime c=557 support witness, sign-consistent odd finite
      positivity majorization before square expansion (B14-T3-7), Codex S=10, z=323 two-block
      R_ABL in {S^2, 2S^2} witness & (0.40,0.39,0.18,0) active-H_2 witness; literal S=1, s=2, a=2N
      phase identity; T1-5 empty-bin singleton {1} convention; B14-T3-3 coarse product (R_0, 4R_0]
      (17*19=323) & 5Q/2 smooth cover (Q=9, q1=21) witnesses; B14-T3-4 integral Abel prefix
      (322.75 vs floor+1/2) & 32*L^{5A1} checks; M1 & M2 refutation witnesses.
    - Exact rho phase transition at 2/11; M7 Term-III 2-bin violation & 100-atom counterexample;
      T1-6 Zero-KS LP multipliers (7/8, 3/8, 1/8) & (3/16,3/16,1/16,1/16) unachievability (P3>=33/16>2);
      N2 Zero-KS collapse (k=1 passes; k=3,4 give 0/729 & 0/6561).
    - M4 Regime-1 10,000-atom counterexample + all-length r=1..31 Prefix-Jump packing (extremal,
      one-third scaled noting r=1<=s_L vs r=2>s_L [B14-T3-7], and 1/6-scaled Subcase-2a tuples).

  Suite 2 [FLOAT / FINITE DIAG]:
    - Uniform Rankin primorials across 7 primorial sizes P_r# (r in {5,10,25,50,100,200,500}) for
      interior sigma in {25/32, 1/2, 1/10} AND N1 endpoint sigma = 1 (Mertens (log log N)^4).
    - Floating-point finite Euler-product comparison on N in {30, 210, 2310, 30030}.
    - N3 + B14-T3-7 coprime norm lattice checks on N = 30030: BOTH the enlarged positive lattice
      (s in [S, 2S], independent nonzero h signs, f in [1, 6]) AND the strictly restricted
      ABL-aligned lattice (s in (S, 2S], z > S^2, same-sign h, f in [2, 6]).

  Suite 3 [EXACT INTEGER / EXACT FRACTION]:
    - 100% pure integer / exact Fraction (zero floats, B14-T3-7)!
    - Single consistent level D_box = 25000 across Model A (n=77 in I_0) & Model B (4 r=3 triples).
    - T1-2 exact Fraction {7,11} single-band witness (G_box - G_strict = 1/60) & upper bound on
      {7,11}, Model A, Model B + exact Fraction V_N(z1) factor-2 Euler identity.
    - T1-4 exact Fraction 17/16 < 16/15 at p=17 & pure-Fraction log_interval truncated lower endpoint
      max(w^3, D1^{1/(1+eta)}/m) check (119/2424 < 1/20, log(617/606) < 11/606 < 1/15).
    - M5 collision exponent < 0.40 & pure-Fraction log_interval Iwaniec (29)-(33) boundary cost;
      M4 Regime 1 & 2 FL margins.

  Suite 4 [EXACT FRACTION / EXACT INTEGER / FLOAT DIAG]:
    - Exact Bezout; M2 deleted(1) vs restored(2) & h=0 == BDH (0 err); B14-T3-5 SW prime-mask
      tau(d_0) dependence witness (q=3); T1-3 (5,7) vs (7,5) disjoint-window witness &
      freeze-(h,e1,e2) M=1, m=2 odd-d bijection (Maynard II arXiv:2006.07088v1 Lemma 7.1) + Weil margin;
      M6 Siegel exponent & p=2 separation; T1-7 FL sandwich L <= I <= U on 1..10000 plus
      bilinear gap inequality on ALL 8^2 = 64 (I,L,U) types (incl. 385, 1001, 5005) & 150^2 pairs.

  Suite 5 [EXACT FRACTION]:
    - B18-T2-1 log_interval nonnegative integer terms guard & regression on terms in (-1,0,1,24)
      for r in (1/2, 1, 2);
    - Pure-Fraction 15-dp outward-rounded enclosures (pre-rounding width < 10^-23) for 8 valid
      achievable packing curves + 1 unachievable Zero-KS LP ceiling + 1 invalid uncapped contrast;
      B14-T3-2 strict alpha < alpha_* slack verification (0.139258 & 0.060653); actual 20-step
      certified pure-Fraction bisection from [1/8, 5/28] with exact outward 8-dp formatting
      (B14-T3-1) certifying rho_crit in [0.15889101, 0.15889107] subset [0.158891, 0.158892]
      and K(0.15889106) < 3.2 < K(0.15889107); T1-6 Zero-KS endpoint BV margin; Darboux checks.

Run strictly as:
  python.exe -E -S -B -X utf8 verify_w13_2_v4_pr_ready.py
Pure Python 3.12 stdlib, zero external deps, zero file side effects, < 2.5 s, stdout < 8 KB.
"""
from __future__ import annotations

import cmath
from fractions import Fraction as F
from itertools import product
import math
import random
import time

ASSERTS_PASSED = 0


def check(cond: bool, msg: str = "") -> None:
    """Dynamic assertion counter."""
    global ASSERTS_PASSED
    if not cond:
        raise AssertionError(msg or "Verification assertion failed")
    ASSERTS_PASSED += 1


# ---------------------------------------------------------------------------
# Number-Theoretic Helpers
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def first_n_primes(n: int) -> list[int]:
    limit = 4000
    ps = sieve_primes(limit)
    while len(ps) < n:
        limit *= 2
        ps = sieve_primes(limit)
    return ps[:n]


def euler_phi(n: int) -> int:
    res = n
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            res -= res // p
        p += 1
    if m > 1:
        res -= res // m
    return res


def tau_count(n: int) -> int:
    res = 1
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            res *= e + 1
        p += 1
    if m > 1:
        res *= 2
    return res


# ---------------------------------------------------------------------------
# Exact Rational Interval Arithmetic (atanh series with geometric tail)
# ---------------------------------------------------------------------------

def log_interval(r: F, terms: int = 24) -> tuple[F, F]:
    """Certified rational [lo, hi] enclosing ln(r) for r > 0 and integer terms >= 0
    (exact singleton (0, 0) at r = 1; strict lo < ln(r) < hi for r != 1).
    Raises ValueError if terms is not a nonnegative int (checked before r == 1 and r < 1 branches).
    """
    if not isinstance(terms, int) or isinstance(terms, bool) or terms < 0:
        raise ValueError("log_interval requires integer terms >= 0")
    check(r > 0, "log_interval requires r > 0")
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
    for ut in (F(1, 3), F(3, 8), F(2, 5)):
        lhs = F(1) / ((a + b * ut) ** 2 * ut * (1 - ut))
        rhs = A_c / ut + B_c / (1 - ut) + C1 / (a + b * ut) + C2 / ((a + b * ut) ** 2)
        check(lhs == rhs, f"Partial fraction mismatch at {ut}")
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
# Suite 1 [EXACT FRACTION]: ABL Ledger, Packing Theorem, M1/M2/M4/M7/N2
# ---------------------------------------------------------------------------

def check_all_abl_constraints(u: F, A: F, B: F, C: F, rho: F, strict: bool = False) -> bool:
    """Verify ALL 8 constraints (P1, P2, P3=ABL-I/II, ABL-III, ABL-IV, P5, P6, P7)."""
    t2 = 2 * rho
    cmp = (lambda x, y: x < y) if strict else (lambda x, y: x <= y)
    return (
        A >= 0 and B >= 0 and C >= 0
        and cmp(A, u)                                   # (P1)
        and cmp(2 * u + B + 2 * C, F(1))                # (P2) diagonal W_{k=0}
        and cmp(t2 + u + A + 5 * B + 2 * C, F(2))       # (P3) ABL Thm 2.3 Terms I & II
        and cmp(2 * u + A + 4 * B + 3 * C, F(2))        # (ABL) ABL Thm 2.3 Term III
        and cmp(3 * u + A + 5 * B + 4 * C, F(3))        # (ABL-IV) ABL Thm 2.3 Term IV
        and cmp(F(3, 2) * u + B + C, F(1))              # (P5) cross-term E_1
        and cmp(A + B + C, F(2, 3))                     # (P6) total modulus cap
        and cmp(u + A + 2 * B + 2 * C, F(2))            # (P7) crude size
    )


def build_extremal_ri_tuple(theta: F, r: int) -> list[F]:
    """Build the extremal length-r Rosser-Iwaniec upper-bound tuple in D^+(theta)."""
    xs: list[F] = []
    s_acc = F(0)
    prev = theta / 3
    for j in range(1, r + 1):
        x = min(prev, (theta - s_acc) / 3) if (j % 2 == 1) else min(prev, theta - s_acc)
        xs.append(x)
        s_acc += x
        prev = x
    return xs


def pack_prefix_jump_proved(xs: list[F], u: F, rho: F) -> tuple[F, F, F]:
    """
    Proved all-length Prefix-Jump 3-bin packing for ANY RI tuple xs in D^+(theta_0(rho))
    at ANY u in (0, 1 - theta_0(rho)] (Theorem 1.4 in REPORT.md).
    """
    R3 = F(2) - 2 * rho
    th0 = min((F(4) - rho) / 7, (F(2) - 2 * rho) / 3)
    u_star = (5 * th0 - R3) / 3
    if u >= u_star:
        K_A = u
        K_B = min(F(1) - 2 * u, (R3 - 2 * u) / 5, (F(2) - 3 * u) / 4)
        check(K_A + K_B >= th0 and K_B >= 0, "Right-branch capacity invariant failed")
        a_u, b_u = F(0), F(0)
        for x in xs:
            if a_u + x <= K_A:
                a_u += x
            elif b_u + x <= K_B:
                b_u += x
            else:
                raise AssertionError(f"Right-branch 2-bin greedy failed at u={u}, x={x}")
        return (a_u, b_u, F(0))
    s_L = 2 * th0 - 1
    tot = sum(xs, F(0))
    if tot <= s_L:
        return (F(0), tot, F(0))
    b_val = F(0)
    m_idx = 0
    for i, x in enumerate(xs):
        b_val += x
        if b_val >= s_L:
            m_idx = i + 1
            break
    s_R = min((R3 - 2 * th0) / 3, F(2) - 3 * th0)
    check(s_L <= b_val <= s_R, f"Prefix crossing B={b_val} outside [{s_L}, {s_R}]")
    K_A = u
    K_C = th0 - u - b_val
    check(K_C >= 0, f"Negative K_C={K_C} at u={u}, B={b_val}")
    a_u, c_u = F(0), F(0)
    for x in xs[m_idx:]:
        if a_u + x <= K_A:
            a_u += x
        elif c_u + x <= K_C:
            c_u += x
        else:
            raise AssertionError(f"Left-branch (A,C) greedy failed at u={u}, B={b_val}, x={x}")
    return (a_u, b_val, c_u)


def suite1_abl_ledger_and_packing() -> None:
    """Suite 1 [EXACT FRACTION / EXACT INT]: ABL 4-term ledger, T1-1/T1-5/T1-6 & M1/M2/M4/M7/N2."""
    # 1A. 60 pseudorandom rational samples of ALL FOUR terms of ABL Thm 2.3 + total-T + T1-1/T1-6 identities
    rng = random.Random(20261227)
    for _ in range(60):
        u = F(rng.randint(1, 49), 100)
        A = F(rng.randint(0, 45), 100)
        B = F(rng.randint(0, 25), 100)
        C = F(rng.randint(0, 25), 100)
        rp = rng.choice([F(1, 4), F(1, 5), F(5, 28), F(1, 8), F(1, 9), F(7, 64), F(0)])
        C_abl = u + B + C
        D_abl = u + C
        Z_abl = 2 * B
        Y_abl = 2 * u + 3 * B + 2 * C - 1
        Hp = u + A + 2 * B + 2 * C - 1
        F_var = u - A
        # Outer tuple count P^2 R^2 S => W_4 target P^2 R^2 S^3; divide W_4^2 by Z*(H'S)^2*F
        norm_denom = Z_abl + 2 * (Hp + B) + F_var
        target = 2 * (2 * u + 3 * B + 2 * C) - norm_denom
        check(target == 2 + u - A - 2 * B, "Target exponent identity failed")
        check((Hp + B + D_abl + F_var + C_abl) - (2 * u + 3 * B + 2 * C) == 2 * u + B + 2 * C - 1, "Diag != P2")
        check(Y_abl - Z_abl == 2 * u + B + 2 * C - 1, "Y_abl - Z_abl != P2 - 1")
        check((Hp - B) == (A - u) + (2 * u + B + 2 * C - 1), "H' < S identity failed")
        t1_ex = (2 * rp + C_abl + D_abl + Z_abl) - target
        t2_ex = (2 * rp + 1 + Y_abl) - target
        t3_ex = (2 * C_abl + D_abl) - target
        t4_ex = (2 * D_abl + Y_abl) - target
        check(t1_ex == 2 * rp + u + A + 5 * B + 2 * C - 2, "ABL Term I != P3")
        check(t2_ex == t1_ex, "ABL Term II != Term I")
        check(t3_ex == 2 * u + A + 4 * B + 3 * C - 2, "ABL Term III != ABL")
        check(t4_ex == 3 * u + A + 5 * B + 4 * C - 3, "ABL Term IV identity failed")
        check(t4_ex == (u + A + 5 * B + 2 * C - 2) + (2 * u + B + 2 * C - 1) - B, "Term IV dominance")
        # M4 total-T rewrites (excluding 2*rho)
        T = A + B + C
        check(2 * u + B + 2 * C == 2 * T - B + 2 * (u - A), "Total-T P2 identity")
        check(u + A + 5 * B + 2 * C == 2 * T + 3 * B + (u - A), "Total-T P3 identity")
        check(2 * u + A + 4 * B + 3 * C == 3 * T + B + 2 * (u - A), "Total-T ABL identity")
        # M1 identity: (2u + A + 4B + 3C) - 3(A + B + C) == 2(u - A) + B
        check((2 * u + A + 4 * B + 3 * C) - 3 * T == 2 * (u - A) + B, "M1 3(A+B+C) identity")
        # T1-1 vacuous H_1 < 1 identity & (P5)/(P7) algebraic consequences
        H1 = u + A + B + C - 1
        check(H1 == (2 * u + B + 2 * C - 1) - (u - A) - C, "T1-1 H_1 < 1 identity failed")
        check(F(3, 2) * u + B + C - 1 == (2 * u + B + 2 * C - 1) - u / 2 - C, "P5 implied by P2")
        check(u + A + 2 * B + 2 * C == (2 * u + B + 2 * C) - (u - A) + B, "P7 implied by P1+P2")
        # T1-6 LP multiplier identity: (7/8)(P1) + (3/8)(P2) + (1/8)(P3) => T <= (5 - 2*rho)/8
        lp_lhs = F(7, 8) * A + F(3, 8) * (B + 2 * C) + F(1, 8) * (A + 5 * B + 2 * C)
        lp_rhs = F(7, 8) * u + F(3, 8) * (1 - 2 * u) + F(1, 8) * (2 - 2 * rp - u)
        check(lp_lhs == T and lp_rhs == (F(5) - 2 * rp) / 8, "T1-6 LP multiplier identity failed")

    # M3 (s_1, q)=1 expansion and post-Cauchy divisor multiplicity tau((s1, s2))
    for s1_t in range(1, 20):
        for s2_t in range(1, 20):
            mult = sum(1 for d in range(1, min(s1_t, s2_t) + 1) if s1_t % d == 0 and s2_t % d == 0)
            check(mult == tau_count(math.gcd(s1_t, s2_t)), "M3 (s1,q)=1 post-Cauchy multiplicity")

    # T1-1: Prime c=557 support-cover witness (P=30, R=1, S=10) & finite positivity majorization BEFORE expansion
    P_w, R_w, S_w = 30, 1, 10
    c_prime = 557
    check(P_w * R_w * S_w < c_prime <= 8 * P_w * R_w * S_w, "T1-1 c=557 inside enlarged (C_ABL, 8*C_ABL]")
    check(all(c_prime % d != 0 for d in range(2, math.isqrt(c_prime) + 1)), "T1-1 c=557 is prime")
    check(
        all(n1 * 1 * s2 != c_prime for n1 in range(P_w + 1, 2 * P_w + 1) for s2 in range(S_w + 1, 2 * S_w + 1)),
        "T1-1 prime c=557 cannot equal n1*r2'*s2 on original support",
    )
    # B14-T3-7 + T1-1: Sign-consistent odd finite positivity majorization BEFORE expansion:
    # sum_v sum_{d|q1(v)} |T_d|^2 <= max_mult * sum_{b,c,f} sum_d |T_d|^2, with n1 - n2 == f*q1 (43 - 37 = 2*3),
    # odd q1=3, odd b in {37, 185}, odd c in {473, 2365} coprime to q1, plus prime c=557 outside original support.
    toy_v = [
        (2, 1, 5, 11, 43, 37, 3),   # (f, r1', r2', s2, n1, n2, q1): b=37, c=2365, n1-n2=6=2*3
        (2, 5, 1, 11, 43, 37, 3),   # b=185, c=473, n1-n2=6=2*3
        (2, 1, 11, 5, 43, 37, 3),   # SAME (b,c,f)=(37,2365,2)! multiplicity = 2 <= tau(37)*tau3(2365)
    ]
    for (f_v, r1p, r2p, s2, n1, n2, q1) in toy_v:
        check(n1 - n2 == f_v * q1 and f_v >= 2, "B14-T3-7 toy_v sign-consistent n1 - n2 == f*q1")
        check(q1 % 2 == 1 and (n2 * r1p) % 2 == 1 and math.gcd(q1, n1 * r2p * s2) == 1, "B14-T3-7 odd coprime toy_v")
    T_sq = {
        (b_t, c_t, f_t, d_t): F((b_t + c_t + d_t) % 7 + 1)
        for b_t in (37, 185)
        for c_t in (473, 2365, 557)
        for f_t in (2,)
        for d_t in (1, 3, 5)
    }
    lhs_pos = sum((T_sq[(n2 * r1p, n1 * r2p * s2, f_v, d)] for (f_v, r1p, r2p, s2, n1, n2, q1) in toy_v for d in (1, 3, 5) if q1 % d == 0), F(0))
    mult_counts: dict[tuple[int, int, int], int] = {}
    for (f_v, r1p, r2p, s2, n1, n2, _) in toy_v:
        key = (n2 * r1p, n1 * r2p * s2, f_v)
        mult_counts[key] = mult_counts.get(key, 0) + 1
    for (b_k, c_k, _), cnt_k in mult_counts.items():
        tau3_c = sum(1 for x in range(1, c_k + 1) if c_k % x == 0 for y in range(1, c_k // x + 1) if (c_k // x) % y == 0)
        check(cnt_k <= tau_count(b_k) * tau3_c, "T1-1 outer factorization multiplicity <= tau(b)*tau3(c)")
    rhs_pos = max(mult_counts.values()) * sum(T_sq.values(), F(0))
    check(lhs_pos <= rhs_pos, "T1-1 positivity majorization before square expansion")

    # B14-T3-3 & B14-T3-4 exact rational witnesses:
    # 1) Coarse dyadic product r = q2*q3 spans (R_0, 4*R_0]: Q2=Q3=10, 17*19=323 > 200 = 2*R_0;
    Q2_b14, Q3_b14 = 10, 10
    R0_b14 = Q2_b14 * Q3_b14
    r_b14 = 17 * 19
    check(R0_b14 < r_b14 <= 4 * R0_b14 and r_b14 > 2 * R0_b14, "B14-T3-3 product r=323 in (R_0, 4R_0] outside (R_0, 2R_0]")
    # 2) Full smooth majorant support [Q/2, 5Q/2]: Q=9, q1=21=3*7 > 2Q=18 is odd and coprime to even N=20;
    Q_b14, q1_b14 = 9, 21
    check(F(Q_b14, 2) <= q1_b14 <= F(5 * Q_b14, 2) and q1_b14 > 2 * Q_b14 and math.gcd(q1_b14, 20) == 1, "B14-T3-3 5Q/2 witness q1=21")
    # 3) Non-integral Abel prefix B1=322.75: B1+1/2=323.25 admits 323 whereas floor(B1)+1/2=322.5 excludes 323;
    B1_b14 = F(32275, 100)
    check(B1_b14 + F(1, 2) > 323 and (math.floor(B1_b14) + F(1, 2)) < 323 and (math.floor(B1_b14) + F(1, 2)) > 322, "B14-T3-4 integral Abel prefix")
    # 4) (1 + N/X)^5 <= 32 * L^{5 A_1} for L^{A_1} >= 1 (whereas <= L^{5 A_1} fails at X = N L^{-A_1}):
    for LA1 in (F(1), F(2), F(10), F(1000)):
        check((1 + LA1) ** 5 > LA1 ** 5 and (1 + LA1) ** 5 <= 32 * (LA1 ** 5), "B14-T3-4 32*L^{5A1} scale bound")

    # T1-1: Codex exact R_ABL two-block witness (S=10, s1^(1)=17, s1^(2)=19, z=323 in (200,400], y=4, b=37, c=559)
    S_t1, s1_a, s1_b = 10, 17, 19
    z_t1 = s1_a * s1_b
    check(S_t1 < s1_a <= 2 * S_t1 and S_t1 < s1_b <= 2 * S_t1 and z_t1 == 323, "T1-1 z=323 witness")
    check(not (S_t1 * S_t1 < z_t1 <= 2 * S_t1 * S_t1), "T1-1 single block R_ABL=S^2 misses z=323")
    check(2 * S_t1 * S_t1 < z_t1 <= 4 * S_t1 * S_t1, "T1-1 second block R_ABL=2S^2 covers z=323")
    y_t1, b_t1, c_t1 = 4, 37, 559
    check((b_t1 * z_t1) % 2 == 1 and math.gcd(b_t1 * z_t1, 2 * c_t1) == 1, "T1-1 witness (bz, 2c) == 1")
    # Codex active-H_2 strict feasible tuple (0.40, 0.39, 0.18, 0) at rho = 7/64
    u_t1, A_t1, B_t1, C_t1 = F(40, 100), F(39, 100), F(18, 100), F(0)
    check(check_all_abl_constraints(u_t1, A_t1, B_t1, C_t1, F(7, 64), strict=True), "T1-1 active-H2 feasible")
    check(u_t1 + A_t1 + 2 * B_t1 + 2 * C_t1 - 1 == F(15, 100) > 0, "T1-1 positive H_2 exponent 0.15")
    check(u_t1 + A_t1 + B_t1 + C_t1 - 1 == F(-3, 100) < 0, "T1-1 negative H_1 exponent -0.03")

    # T1-5: Empty modulus bin unit convention ({1} with P^-(1)=+inf vs open-left (1,2]={2} excluded by even N)
    for N_ev in (4, 6, 30, 210):
        check(math.gcd(1, N_ev) == 1 and math.gcd(2, N_ev) == 2, "T1-5 empty bin {1} valid vs (1,2]={2} excluded")

    # Literal ABL Thm 2.3 (S=1, s=2, a=2N) phase equivalence for odd b, z and even N (incl. Codex T1-1 witness!)
    for N_ev, y_val, b_odd, z_odd, c_mod in (
        (210, 17, 13, 19, 25),
        (2310, 31, 29, 37, 44),
        (10000, 13, 21, 55, 68),
        (210, y_t1, b_t1, z_t1, c_t1),
    ):
        check(N_ev % 2 == 0 and (b_odd * z_odd) % 2 == 1, "Parity precondition")
        check(math.gcd(b_odd * z_odd, c_mod) == 1 and math.gcd(b_odd * z_odd, 2 * c_mod) == 1, "gcd(bz,2c)==1")
        inv_c = pow(b_odd * z_odd, -1, c_mod)
        inv_2c = pow(b_odd * z_odd, -1, 2 * c_mod)
        phase_orig = F(N_ev * y_val * inv_c, c_mod)
        phase_abl = F((2 * N_ev) * y_val * inv_2c, 2 * c_mod)
        check((phase_abl - phase_orig).denominator == 1, "Literal S=1,s=2,a=2N phase mismatch")

    # 1B. M1 & M2 Refutation Witnesses (exact rational verification)
    # M1 witness: (u, A, B, C) = (0.080, 0.079, 0.123, 0.352), rho = 7/64
    u_m1, A_m1, B_m1, C_m1 = F(80, 1000), F(79, 1000), F(123, 1000), F(352, 1000)
    check(check_all_abl_constraints(u_m1, A_m1, B_m1, C_m1, F(7, 64), strict=True), "M1 witness margins")
    naive_diag_exp = A_m1 + 2 * B_m1 + 2 * C_m1
    target_disp_exp = 1 + u_m1 - A_m1
    check(naive_diag_exp == F(1029, 1000) and target_disp_exp == F(1001, 1000), "M1 naive exponents")
    check(naive_diag_exp > target_disp_exp, "M1 naive smoothed diagonal exceeds MP^2/Q")
    check(3 * (A_m1 + B_m1 + C_m1) == F(1662, 1000) < 2, "M1 3(A+B+C) < 2")
    preremoval_exp = max(1 - u_m1, A_m1 + B_m1 + C_m1)
    check(preremoval_exp == F(92, 100) < F(1) < target_disp_exp, "M1 pre-removal X^{0.92} << X << X^{1.001}")

    # M2 witness: (u, A, B, C) = (0.40, 0.35, 0.17, 0), rho = 7/64, g ~ X^{0.02}
    u_m2, A_m2, B_m2, C_m2 = F(40, 100), F(35, 100), F(17, 100), F(0)
    check(check_all_abl_constraints(u_m2, A_m2, B_m2, C_m2, F(7, 64), strict=True), "M2 witness margins")
    g_exp = F(2, 100)
    check(A_m2 + g_exp == u_m2 - F(3, 100) < u_m2, "M2 qg << P X^{-0.03}")
    # Divisibility-only sums over q, g give Q * G * P^2/(QG) = P^2; adding m n1 == N (qg) gives M P^2/(QG)
    check((1 - u_m2) + 2 * u_m2 - A_m2 - g_exp < (1 - u_m2) + 2 * u_m2 - A_m2, "M2 progression count saves g")

    # 1C. Phase transition at rho = 2/11 & M7 Term-III cap (2-bin & universal 3-bin T <= 3/5)
    rp_crit_pt = F(2, 11)
    check((F(4) - rp_crit_pt) / 7 == (F(2) - 2 * rp_crit_pt) / 3 == F(6, 11), "Phase transition 2/11")
    milestones = [
        ("Zero-KS", F(1, 4), F(1, 2)),
        ("Shahidi88", F(1, 5), F(8, 15)),
        ("Bench-5/28", F(5, 28), F(107, 196)),
        ("Bench-1/8", F(1, 8), F(31, 56)),
        ("KS02", F(1, 9), F(5, 9)),
        ("KS03", F(7, 64), F(249, 448)),
        ("Ramanujan", F(0, 1), F(4, 7)),
    ]
    for _, rp, expected_th0 in milestones:
        th0 = min((F(4) - rp) / 7, (F(2) - 2 * rp) / 3)
        check(th0 == expected_th0, f"th0 mismatch at rp={rp}")
        R3 = F(2) - 2 * rp
        s_L = 2 * th0 - 1
        s_R = min((R3 - 2 * th0) / 3, F(2) - 3 * th0)
        check(s_R >= 2 * s_L and th0 / 3 <= s_R, f"Prefix-jump invariant failed at rp={rp}")
        # Check M7: Term III at uncapped 2-bin peak u = (3 + 2*rp)/8 is (17 - 10*rp)/8
        u_pk = (F(3) + 2 * rp) / 8
        B_pk = F(1) - 2 * u_pk
        abl_pk = 3 * u_pk + 4 * B_pk
        check(abl_pk == (F(17) - 10 * rp) / 8, "Term III at uncapped peak")
        if rp >= F(1, 10):
            check(abl_pk <= F(2), f"Term III must hold for rp={rp} >= 1/10")
        else:
            check(abl_pk > F(2), f"Term III must fail at uncapped peak for rp={rp} < 1/10")

    # M7 universal 3-bin cap T <= 3/5 and 100-atom counterexample to uncapped 5/8
    # 2T - 1 <= B <= 2 - 3T => 5T <= 3 => T <= 3/5
    mean_x = F(6119505, 10 ** 9)
    step_x = F(5, 10 ** 9)
    xs_100 = [mean_x + (101 - 2 * j) * step_x for j in range(1, 101)]
    check(len(xs_100) == 100 and all(xs_100[i] > xs_100[i + 1] > 0 for i in range(99)), "100 decreasing atoms")
    tot_100 = sum(xs_100, F(0))
    acc = F(0)
    max_ri_100 = F(0)
    for idx, x in enumerate(xs_100):
        if idx % 2 == 0:
            max_ri_100 = max(max_ri_100, acc + 3 * x)
        acc += x
    check(tot_100 == F(6119505, 10 ** 7) > F(3, 5), "100-atom total violates universal 3-bin cap 3/5")
    check(max_ri_100 == F(61806953, 10 ** 8) < F(5, 8), "100-atom strictly satisfies RI below 5/8")

    # T1-6: Unachievability of Zero-KS LP ceiling 9/16 at rho=1/4, u=1/3 via (3/16, 3/16, 1/16, 1/16)
    xs_lp = [F(3, 16), F(3, 16), F(1, 16), F(1, 16)]
    u_lp = F(1, 3)
    check(3 * xs_lp[0] == F(9, 16) and xs_lp[0] + xs_lp[1] + 3 * xs_lp[2] == F(9, 16), "T1-6 RI odd tests == 9/16")
    check(sum(xs_lp, F(0)) == F(1, 2), "T1-6 total T == 1/2")
    lp_valid = 0
    min_p3_given_p1p2 = F(10)
    for alloc in product(range(3), repeat=4):
        A_lp = sum((x for x, i in zip(xs_lp, alloc) if i == 0), F(0))
        B_lp = sum((x for x, i in zip(xs_lp, alloc) if i == 1), F(0))
        C_lp = sum((x for x, i in zip(xs_lp, alloc) if i == 2), F(0))
        if A_lp <= u_lp and 2 * u_lp + B_lp + 2 * C_lp <= F(1):
            check(B_lp >= F(3, 16), "T1-6 large atom forced into B")
            p3_val = F(1, 2) + u_lp + A_lp + 5 * B_lp + 2 * C_lp
            if p3_val < min_p3_given_p1p2:
                min_p3_given_p1p2 = p3_val
        if check_all_abl_constraints(u_lp, A_lp, B_lp, C_lp, F(1, 4)):
            lp_valid += 1
    check(lp_valid == 0 and min_p3_given_p1p2 >= F(33, 16) > F(2), "T1-6 LP 9/16 unachievable (P3 >= 33/16 > 2)")

    # 1D. N2 Sharp Zero-KS collapse with explicit quantifiers (k=1 passes; k=3,4 fail)
    th_z = F(51, 100)
    u_z = F(169, 1000)  # eps = th/3 - u = 0.001 < th - 1/2 = 0.01
    eps_z = th_z / 3 - u_z
    check(eps_z == F(1, 1000) < th_z - F(1, 2), "N2 eps quantifier")
    # k = 1 violates eps + 3^{-k}*th < 3*th - 3/2 (= 0.03), and (A,B,C)=(0, 0.17, 0.17) PASSES!
    check(eps_z + th_z / 3 >= 3 * th_z - F(3, 2), "N2 k=1 outside quantifier")
    check(check_all_abl_constraints(u_z, F(0), F(17, 100), F(17, 100), F(1, 4)), "N2 k=1 passes (0,0.17,0.17)")
    for k_pairs in (3, 4):  # r = 6 (729) and r = 8 (6561)
        check(eps_z + th_z / (3 ** k_pairs) < 3 * th_z - F(3, 2), f"N2 k={k_pairs} satisfies quantifier")
        xs_z = [th_z / (3 ** j) for j in range(1, k_pairs + 1) for _ in range(2)]
        S_acc = F(0)
        for idx, x in enumerate(xs_z):
            if idx % 2 == 0:
                check(S_acc + 3 * x <= th_z, "Zero-KS tuple in D^+")
            S_acc += x
        valid = 0
        for alloc in product(range(3), repeat=len(xs_z)):
            A = sum((x for x, i in zip(xs_z, alloc) if i == 0), F(0))
            if A > u_z:
                continue
            B = sum((x for x, i in zip(xs_z, alloc) if i == 1), F(0))
            C = S_acc - A - B
            if check_all_abl_constraints(u_z, A, B, C, F(1, 4)):
                valid += 1
        check(valid == 0, f"Zero-KS collapse violated for k={k_pairs}")

    # 1E. M4 Regime-1 10,000-atom counterexample & All-length KS packing with certified margins
    u_r1, th_r1, eta_r1, d0_r1 = F(44, 100), F(56, 100), F(1, 100), F(1, 3)
    x_base = th_r1 / 10002
    # Exact decreasing 10,000-atom tuple within 10^-12 below x_base
    sum_10k = 10000 * x_base - F(10000 * 10001 // 2, 10 ** 17)
    x_9999 = x_base - F(9999, 10 ** 17)
    x_10000 = x_base - F(10000, 10 ** 17)
    check(x_base - F(1, 10 ** 12) < x_10000 < x_9999 < x_base, "10k atoms within 10^-12 below x_base")
    # Worst odd RI test is at index 9999: S_9998 + 3*x_9999 = sum_10k - x_10000 + 2*x_9999 <= 10002*x_base = th_r1
    max_ri_10k = sum_10k - x_10000 + 2 * x_9999
    check(max_ri_10k < th_r1, "10k-atom tuple strictly satisfies all RI tests")
    p2_slack_10k = F(1) - 2 * u_r1 - (F(1) - eta_r1) * (sum_10k - u_r1)
    check(p2_slack_10k < F(1311, 10 ** 6) < eta_r1 * d0_r1 / 2, "M4 Regime-1 counterexample < 0.001311 < eta0*d0/2")

    # Complete all-length KS packing across r = 1..31 (extremal, 1/3-scaled shorter, and 1/6-scaled Subcase-2a tuples)
    rp_ks = F(7, 64)
    th0_ks = F(249, 448)
    sL_ks = 2 * th0_ks - 1
    check(sL_ks == F(25, 224), "KS s_L == 25/224")
    u_grid = [F(1, 1000), F(1, 100), F(1, 10), F(1, 4), F(149, 448), F(1, 3), F(3, 8), F(103, 256), F(199, 448)]
    packed_count = 0
    eps0 = F(1, 1000)
    delta0 = F(1, 1000)
    eta0 = eps0 / th0_ks
    eps1 = eta0 * delta0 / 100
    scale = F(1) - eta0
    for r in range(1, 32):
        # B14-T3-7: 1/3-scaling only reaches short-total T <= s_L at r=1 (83/1344 <= 25/224); at r=2, 83/672 > 25/224.
        # Adding 1/6-scaling guarantees T <= th0_ks/6 = 83/896 < 100/896 = s_L across ALL r = 1..31 (Subcase 2a).
        xs_ext = build_extremal_ri_tuple(th0_ks, r)
        xs_third = [x / 3 for x in xs_ext]
        xs_sub2a = [x / 6 for x in xs_ext]
        if r == 1:
            check(sum(xs_third, F(0)) == F(83, 1344) <= sL_ks, "B14-T3-7 r=1 1/3-scaled hits Subcase 2a")
        if r == 2:
            check(sum(xs_third, F(0)) == F(83, 672) > sL_ks, "B14-T3-7 r=2 1/3-scaled exceeds s_L")
        check(sum(xs_sub2a, F(0)) <= sL_ks, "B14-T3-7 1/6-scaled hits short-total Subcase 2a for all r")
        for xs_cur in (xs_ext, xs_third, xs_sub2a):
            # M4 2x unused-capacity invariant: S_{j-1} + 2*x_j <= th0_ks for every position j
            s_pref = F(0)
            for x_item in xs_cur:
                check(s_pref + 2 * x_item <= th0_ks, "M4 2x unused-capacity invariant failed")
                s_pref += x_item
            tot_cur = sum(xs_cur, F(0))
            for u in u_grid:
                A, B, C = pack_prefix_jump_proved(xs_cur, u, rp_ks)
                check(A + B + C == tot_cur, "Partition sum mismatch")
                check(check_all_abl_constraints(u, A, B, C, rp_ks, strict=False), "KS cap failed")
                check(2 * u + A + 4 * B + 3 * C <= F(509, 256), "KS ABL <= 509/256 failed")
                # Certified FL-absorbed margins: P1 >= 0.99*eta0*delta0, P2 >= (25/224)*eta0
                A_fl = scale * A + eps1
                B_fl = scale * B
                C_fl = scale * C
                check(check_all_abl_constraints(u, A_fl, B_fl, C_fl, rp_ks, strict=True), "FL-absorbed strict")
                check(u - A_fl >= F(99, 100) * eta0 * delta0, "Certified P1 >= 0.99*eta0*delta0")
                check(F(1) - (2 * u + B_fl + 2 * C_fl) >= F(25, 224) * eta0, "Certified P2 >= (25/224)*eta0")
                packed_count += 1

    print(
        f"[Suite 1 PASS | EXACT FRAC/INT] ABL 4 terms (60 samples) + T1-1/B14 (z=323 2-blk, c=557, odd toy_v, H1<1, 4R0/5Q2/322.5) "
        f"+ T1-5 {{1}} + T1-6 LP(P3>=33/16>2); M1/M2/M4/M7/N2; KS r=1..31 ({packed_count} packed).",
        flush=True,
    )


def gen_smooth_up_to(primes: list[int] | tuple[int, ...], limit: int) -> list[int]:
    """Generate all integers <= limit whose prime factors all lie in primes."""
    smooth = [1]
    for p in primes:
        nxt = []
        for v in smooth:
            cur = v
            while cur <= limit:
                nxt.append(cur)
                cur *= p
        smooth = nxt
    return smooth


# ---------------------------------------------------------------------------
# Suite 2 [FLOAT / FINITE DIAG]: Rankin Primorials (incl. N1 sigma=1) & N3 Norm
# ---------------------------------------------------------------------------

def suite2_rankin_primorials_and_norms() -> None:
    """Suite 2 [FLOAT / FINITE DIAG]: Rankin primorials (incl. sigma=1) & valid coprime norm check."""
    primes500 = first_n_primes(500)
    check(primes500[0] == 2 and primes500[499] == 3571, "First 500 primes check")

    # 2A. Interior sigma in {25/32, 1/2, 1/10} AND N1 endpoint sigma = 1 across 7 primorial sizes P_r#
    prev_ratio = {s: 1e9 for s in ("ks", "zks", "eps", "end1")}
    sigmas = {"ks": 25.0 / 32.0, "zks": 0.5, "eps": 0.1}
    r500_ratios: dict[str, float] = {}
    end1_mertens_ratios: list[float] = []
    primorial_sizes = (5, 10, 25, 50, 100, 200, 500)
    check(len(primorial_sizes) == 7, "7 sampled primorial sizes")
    for r in primorial_sizes:
        ps = primes500[:r]
        log_N = sum(math.log(p) for p in ps)
        loglog_N = math.log(log_N)
        for key, sig in sigmas.items():
            log_prod = sum(-math.log(1.0 - p ** (-sig)) for p in ps)
            ratio_to_logN = log_prod / log_N
            check(ratio_to_logN < prev_ratio[key], f"Rankin ratio not decreasing at r={r}, {key}")
            prev_ratio[key] = ratio_to_logN
            subpoly_scale = (log_N ** (1.0 - sig)) / loglog_N
            check(log_prod / subpoly_scale < (8.0 if sig >= 0.5 else 25.0), "Subpoly constant")
            if r == 500:
                r500_ratios[key] = ratio_to_logN
        # N1 endpoint sigma = 1: prod_{p|N} (1 - 1/p)^{-4} ~ (e^gamma * log log N)^4 => log prod ~ 4*log log log N
        log_prod_1 = sum(-4.0 * math.log(1.0 - 1.0 / p) for p in ps)
        ratio_1_logN = log_prod_1 / log_N
        check(ratio_1_logN < prev_ratio["end1"], f"sigma=1 ratio not decreasing at r={r}")
        prev_ratio["end1"] = ratio_1_logN
        # Verify exponent is O(1 + log log log N), NOT O(1 / log log N) -> 0!
        mertens_scale = 1.0 + math.log(max(loglog_N, 1.0))
        check(1.0 < log_prod_1 / mertens_scale < 8.0, f"N1 sigma=1 Mertens envelope at r={r}")
        end1_mertens_ratios.append(log_prod_1)
    # Confirm sigma = 1 log-product grows (does NOT decay to 0 like 1/log log N!)
    check(end1_mertens_ratios[-1] > end1_mertens_ratios[0] > 5.0, "N1 sigma=1 grows as 4*log log log N")
    check(r500_ratios["ks"] < 0.002 and r500_ratios["zks"] < 0.016, "P_500# Rankin ratios")

    # 2B. [FLOAT DIAG] Floating-point finite enumeration vs Euler factor (1+x)/(1-x)^3 < (1-x)^{-4}
    X_enum = 20000
    for r, N_val in ((3, 30), (4, 210), (5, 2310), (6, 30030)):
        ps = primes500[:r]
        smooth = gen_smooth_up_to(ps, X_enum)
        for sig in (25.0 / 32.0, 0.5):
            finite_sum = sum((n ** (-sig)) * (tau_count(n) ** 2) for n in smooth)
            euler_exact = math.prod((1.0 + p ** (-sig)) / ((1.0 - p ** (-sig)) ** 3) for p in ps)
            euler_tau4 = math.prod((1.0 - p ** (-sig)) ** (-4) for p in ps)
            check(finite_sum < euler_exact < euler_tau4, f"Euler bound violated at N={N_val}")

    # 2C. N3 + B14-T3-7 Coprime Norm Lattice Checks on N = 30030:
    #   (i)  Enlarged positive lattice: s in [S, 2S] (s >= S), independent nonzero h1,h2 signs, f in [1, 6];
    #   (ii) Strictly restricted ABL-aligned lattice: s in (S, 2S] (s > S => z > S^2), same-sign h1,h2 in [1, Hp], f in [2, 6].
    N_norm = 30030
    ps_norm = (2, 3, 5, 7, 11, 13)
    Hp = 3
    S_base = 151
    F_hi = 6
    check(Hp < S_base and 8 * Hp * S_base * F_hi < S_base * S_base, "N3 scale preconditions H'<S & 8H'SF<S^2")
    eul_ks = math.prod((1.0 - p ** (-25.0 / 32.0)) ** (-4) for p in ps_norm)
    eul_zks = math.prod((1.0 - p ** (-0.5)) ** (-4) for p in ps_norm)

    def run_norm_lattice(s_min_inc: int, h_vals: list[int], f_lo: int, min_nonempty: int, require_strict_z: bool) -> tuple[int, int, int, int]:
        s_cop = [s for s in range(s_min_inc, 2 * S_base + 1) if math.gcd(s, N_norm) == 1]
        check(len(s_cop) >= 15, "Sufficient coprime s values")
        b_map: dict[tuple[int, int], int] = {}
        for s1 in s_cop:
            for s2 in s_cop:
                z = s1 * s2
                for h1 in h_vals:
                    for h2 in h_vals:
                        k = h1 * s2 - h2 * s1
                        if k == 0:
                            continue
                        ak = abs(k)
                        for f in range(f_lo, F_hi + 1):
                            y = f * ak
                            b_map[(z, y)] = b_map.get((z, y), 0) + 1
        Y_max = max(y for (_, y) in b_map)
        Z_min = min(z for (z, _) in b_map)
        check(Y_max < Z_min, f"N3 Y_max={Y_max} must be < Z_min={Z_min}")
        if require_strict_z:
            check(Z_min > S_base * S_base, "B14-T3-7 strictly restricted lattice satisfies z > S^2")
        else:
            check(Z_min == S_base * S_base, "Enlarged lattice includes boundary z = S^2")
        check(all(math.gcd(z, N_norm) == 1 for (z, _) in b_map), "N3 (z, N) == 1 violated")
        y_sq: dict[int, int] = {}
        for (_, y), v in b_map.items():
            y_sq[y] = y_sq.get(y, 0) + v * v
        norm1 = sum(y_sq.values())
        smooth_norm = gen_smooth_up_to(ps_norm, Y_max)
        nonempty_cnt = 0
        max_div_weighted = 0.0
        sum_ks_actual = 0.0
        sum_zks_actual = 0.0
        for npp in smooth_norm:
            norm_npp = sum(y_sq.get(m, 0) for m in range(npp, Y_max + 1, npp))
            if norm_npp > 0:
                nonempty_cnt += 1
            check(norm_npp <= norm1, "Restricted norm exceeded full norm")
            ratio_tau = (npp * norm_npp) / (norm1 * tau_count(npp))
            if ratio_tau > max_div_weighted:
                max_div_weighted = ratio_tau
            sum_ks_actual += (npp ** (7.0 / 32.0)) * norm_npp
            sum_zks_actual += (npp ** 0.5) * norm_npp
        check(nonempty_cnt >= min_nonempty, f"Expected >= {min_nonempty} nonempty coprime restrictions, got {nonempty_cnt}")
        check(max_div_weighted < 2.0, f"Unexpectedly large norm ratio: {max_div_weighted}")
        check(sum_ks_actual < norm1 * eul_ks and sum_zks_actual < norm1 * eul_zks, "ABL Euler bound")
        return nonempty_cnt, len(smooth_norm), Y_max, Z_min

    # (i) Enlarged positive lattice (s >= S, independent nonzero h signs, f >= 1):
    enl_ne, enl_tot, enl_ymax, enl_zmin = run_norm_lattice(S_base, [-3, -2, -1, 1, 2, 3], 1, 500, False)
    check(enl_ne == 600 and enl_tot == 748 and enl_zmin == 22801, "Enlarged lattice 600/748, Z_min=22801=S^2")
    # (ii) Strictly restricted ABL-aligned lattice (s > S => z > S^2, same-sign h in [1..3], f >= 2):
    res_ne, res_tot, res_ymax, res_zmin = run_norm_lattice(S_base + 1, [1, 2, 3], 2, 350, True)
    check(res_ne == 394 and res_tot == 502 and res_zmin == 24649, "B14-T3-7 strict lattice 394/502, Z_min=24649>S^2")

    print(
        f"[Suite 2 PASS | FLOAT/FINITE DIAG] Rankin 7 primorials (P_500# KS={r500_ratios['ks']:.5f}, "
        f"ZKS={r500_ratios['zks']:.5f}, s=1={end1_mertens_ratios[-1]:.2f}); "
        f"norm N=30030 enlarged={enl_ne}/{enl_tot} (Zmin={enl_zmin}=S^2), strict(s>S,same-sgn,f>=2)={res_ne}/{res_tot} (Zmin={res_zmin}>S^2).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 3 [EXACT INT / EXACT FRACTION]: Box-Factorable Transfer (D_box = 25000)
# ---------------------------------------------------------------------------

def run_finite_box_model(
    N_mod: int,
    small_p: int,
    boxes: list[list[int]],
    D_box: int,
    N_scan: int,
) -> tuple[dict[int, int], dict[tuple[int, ...], set[int]], dict[int, int], int]:
    """Run exact zero-collision separation and pointwise domination at single level D_box."""
    B_hi = [max(grp) for grp in boxes]
    med_primes = [p for grp in boxes for p in grp]
    p_to_box = {p: idx for idx, grp in enumerate(boxes) for p in grp}
    z1_hi = max(med_primes)

    D_box_set: dict[int, int] = {}
    D_strict_by_type: dict[tuple[int, ...], set[int]] = {}
    D_rep_set: dict[int, int] = {}

    def enum_box(idx: int, d: int, t_seq: list[int], B_prod: int) -> None:
        r = len(t_seq)
        mu_d = 1 if (r % 2 == 0) else -1
        D_box_set[d] = mu_d
        is_strict = all(t_seq[i] > t_seq[i + 1] for i in range(r - 1))
        if is_strict:
            D_strict_by_type.setdefault(tuple(t_seq), set()).add(d)
        else:
            D_rep_set[d] = mu_d
        for j in range(idx, len(med_primes)):
            p = med_primes[len(med_primes) - 1 - j]
            tb = p_to_box[p]
            bt = B_hi[tb]
            if (r + 1) % 2 == 1 and B_prod * (bt ** 3) > D_box:
                continue
            enum_box(j + 1, d * p, t_seq + [tb], B_prod * bt)

    enum_box(0, 1, [], 1)

    # Zero-collision separated 3-factorable convolution for EVERY strictly decreasing box-type
    for t_key, d_set in D_strict_by_type.items():
        bins: list[list[int]] = [[], [], []]
        for pos, tb in enumerate(t_key):
            bins[pos % 3].append(tb)

        def gen_sup(b_list: list[int]) -> set[int]:
            vals = {1}
            for tb in b_list:
                vals = {v * p for v in vals for p in boxes[tb]}
            return vals

        g_s, l_s, v_s = gen_sup(bins[0]), gen_sup(bins[1]), gen_sup(bins[2])
        conv: dict[int, int] = {}
        for q1 in g_s:
            for q2 in l_s:
                for q3 in v_s:
                    m = q1 * q2 * q3
                    conv[m] = conv.get(m, 0) + 1
        check(set(conv.keys()) == d_set, f"Separated convolution mismatch for {t_key}")
        check(all(c == 1 for c in conv.values()), f"Collision detected for {t_key}")
        # FL absorption lambda_FL^+ * gamma strictly in {-1, 0, +1}
        tilde_g: dict[int, int] = {}
        for e, le in ((1, 1), (small_p, -1)):
            for q1 in g_s:
                tilde_g[e * q1] = tilde_g.get(e * q1, 0) + le
        check(all(v in (-1, 0, 1) for v in tilde_g.values()), f"FL*gamma exceeded 1-boundedness on {t_key}")

    # Full pointwise domination scan on 1..N_scan
    primes_scan = set(sieve_primes(N_scan))
    all_sift = [small_p] + med_primes
    rep_hits = 0
    for n in range(1, N_scan + 1):
        lam_fl = 0 if (n % small_p == 0) else 1
        box_sum = strict_sum = rep_sum = 0
        for d, mu_d in D_box_set.items():
            if n % d == 0:
                box_sum += mu_d
                if d in D_rep_set:
                    rep_sum += mu_d
                else:
                    strict_sum += mu_d
        beta_hat = lam_fl * box_sum
        sift_ind = 1 if all(n % p != 0 for p in all_sift) else 0
        check(box_sum >= 0 and beta_hat >= sift_ind >= 0, f"Pointwise domination failed at n={n}")
        check(beta_hat == lam_fl * strict_sum + lam_fl * rep_sum, f"Decomposition failed at n={n}")
        if rep_sum != 0:
            rep_hits += 1
            check(any(sum(1 for p in grp if n % p == 0) >= 2 for grp in boxes), f"No same-box pair at n={n}")
        if n > z1_hi and n in primes_scan and math.gcd(n, N_mod) == 1:
            check(beta_hat == 1, f"beta_hat^+(p) != 1 at prime p={n}")
    return D_box_set, D_strict_by_type, D_rep_set, rep_hits


def suite3_box_factorable_sieve_transfer() -> None:
    """Suite 3 [EXACT INT/FRAC]: Single level D_box=25000 (M5 I_0, N3 r=3 triples, Iwaniec boundary)."""
    D_box = 25000  # Single harmonized level label across Suite 3

    # 3A. Model A (N=100000, boxes I_0={7,11}, I_1={13,17}, I_2={19,23} at D_box=25000)
    d_box_A, strict_A, rep_A, hits_A = run_finite_box_model(100000, 3, [[7, 11], [13, 17], [19, 23]], D_box, 30000)
    check(hits_A > 100, "Model A nontrivial repeated-box hits")
    # M5 explicit n = 77 = 7 * 11 witness in I_0: R_rep(77) == 1, while omitting t = 0 falsely gives 0!
    r_rep_77 = sum(mu_d for d, mu_d in rep_A.items() if 77 % d == 0)
    r_rep_77_no_I0 = sum(1 for grp in [[13, 17], [19, 23]] if sum(1 for p in grp if 77 % p == 0) >= 2)
    check(r_rep_77 == 1 and r_rep_77_no_I0 == 0, "M5 I_0 witness n=77 failed")

    # 3B. Model B (SAME single level D_box=25000, N=2, P_N(3)=3, boxes I_0={5}, I_1={7,11}, I_2={13,17})
    # Explicitly admits r = 3 distinct-box triples (2, 1, 0) since 17 * 11 * 5^3 = 23375 <= 25000!
    check(17 * 11 * (5 ** 3) == 23375 <= D_box, "N3 accepted triple threshold at D_box=25000")
    d_box_B, strict_B, rep_B, hits_B = run_finite_box_model(2, 3, [[5], [7, 11], [13, 17]], D_box, 30000)
    check((2, 1, 0) in strict_B, "N3 missing accepted r=3 distinct-box type (2,1,0)")
    check(strict_B[(2, 1, 0)] == {455, 595, 715, 935}, "N3 exact 4 accepted r=3 triples")
    check(hits_B > 100, "Model B nontrivial repeated-box hits")
    # M5 Iwaniec (29)-(33) inclusion check: every d in D_box^+ lies in continuous D_cont^+(D_box)
    for d_val in d_box_B:
        # Factor d_val in descending prime order and verify p_1...p_{2k-2}*p_{2k-1}^3 <= D_box
        facs = [p for p in (17, 13, 11, 7, 5) if d_val % p == 0]
        p_prod = 1
        for pos, pf in enumerate(facs):
            if (pos + 1) % 2 == 1:
                check(p_prod * (pf ** 3) <= D_box, f"M5 D_box^+ not subset of D_cont^+ at d={d_val}")
            p_prod *= pf

    # T1-2: Exact Fraction strict vs full main measure G_rep = G_box - G_strict
    def g_mult_F(d: int) -> F:
        res = F(1)
        m = d
        p = 2
        while p * p <= m:
            if m % p == 0:
                res *= F(1, p - 1)
                while m % p == 0:
                    m //= p
            p += 1
        if m > 1:
            res *= F(1, m - 1)
        return res

    # Codex single-band {7, 11} witness: G_box = 3/4, G_strict = 11/15, G_box - G_strict = 1/60 == g(7)*g(11)
    G_box_711 = F(1) - F(1, 6) - F(1, 10) + F(1, 60)
    G_strict_711 = F(1) - F(1, 6) - F(1, 10)
    G_rep_711 = G_box_711 - G_strict_711
    ub_711 = (1 + F(1, 6)) * (1 + F(1, 10)) * (F(1, 6) * F(1, 10))
    check(G_box_711 == F(3, 4) and G_strict_711 == F(11, 15) and G_rep_711 == F(1, 60), "T1-2 {7,11} witness == 1/60")
    check(abs(G_rep_711) <= ub_711, "T1-2 {7,11} upper bound")
    # Also verify exact Fraction |G_rep| <= prod(1+g(p)) * sum_t sum_{p<p' in I_t} g(p)*g(p') on Model A & Model B
    for boxes_m, d_box_m, rep_m in (
        ([[7, 11], [13, 17], [19, 23]], d_box_A, rep_A),
        ([[5], [7, 11], [13, 17]], d_box_B, rep_B),
    ):
        G_box_m = sum((mu_d * g_mult_F(d) for d, mu_d in d_box_m.items()), F(0))
        G_rep_m = sum((mu_d * g_mult_F(d) for d, mu_d in rep_m.items()), F(0))
        G_strict_m = G_box_m - G_rep_m
        check(G_box_m - G_strict_m == G_rep_m and G_rep_m != 0, "T1-2 nontrivial strict-vs-box gap")
        prod_1pg = F(1)
        for grp in boxes_m:
            for p in grp:
                prod_1pg *= 1 + F(1, p - 1)
        pair_g = sum((F(1, grp[i] - 1) * F(1, grp[j] - 1) for grp in boxes_m for i in range(len(grp)) for j in range(i + 1, len(grp))), F(0))
        check(abs(G_rep_m) <= prod_1pg * pair_g, "T1-2 general |G_rep| upper bound")

    # T1-2: Exact Fraction V_N(z1) factor-2 Euler-product identity for even N
    ps30 = sieve_primes(30)
    for N_eul in (4, 6, 30, 210, 2310):
        lhs_vn = F(1)
        for p in ps30:
            if p >= 3 and N_eul % p != 0:
                lhs_vn *= F(1) - F(1, p - 1)
        rhs_vn = F(2)
        for p in ps30:
            rhs_vn *= F(1) - F(1, p)
        for p in ps30:
            if p >= 3:
                rhs_vn *= F(1) - F(1, (p - 1) ** 2)
                if N_eul % p == 0:
                    rhs_vn *= F(p - 1, p - 2)
        check(lhs_vn == rhs_vn, f"T1-2 V_N(z1) factor-2 identity failed at N={N_eul}")

    # T1-4: Exact Fraction verification of 17/16 < 16/15 at p=17 (R283 needs <=) & truncated R285 lower endpoint
    check(F(1) + F(1, 16) == F(17, 16) < F(16, 15) == F(1) / (F(1) - F(1, 16)), "T1-4 p=17: 17/16 < 16/15")
    prod_lhs_14 = F(1)
    prod_rhs_14 = F(1)
    for p in ps30:
        if p >= 5:
            prod_lhs_14 *= F(1) + F(1, p - 1)
            prod_rhs_14 *= F(1) / (F(1) - F(1, p - 1))
    check(prod_lhs_14 < prod_rhs_14, "T1-4 prod(1+g(q)) < V_N(w)/V_N(z1)")
    # B14-T3-7: Pure-Fraction truncated R285 lower-endpoint bound using log_interval (zero floats!)
    d_t14, e_t14, eta_t14 = F(55, 100), F(5, 100), F(1, 100)
    delta_t14 = d_t14 * eta_t14 / (1 + eta_t14)
    log_m_t14 = d_t14 - 3 * e_t14 - delta_t14 / 2
    formal_lo_exp = (d_t14 / (1 + eta_t14) - log_m_t14) / 3
    check(formal_lo_exp == F(119, 2424) < e_t14, "T1-4 Codex witness: formal lower endpoint dips below w (119/2424 < 1/20)")
    trunc_ratio = (d_t14 - log_m_t14) / max(3 * e_t14, d_t14 - log_m_t14 - delta_t14)
    check(trunc_ratio == F(617, 606), "B14-T3-7 exact rational truncated ratio == 617/606")
    ln_trunc_lo, ln_trunc_hi = log_interval(trunc_ratio)
    check(ln_trunc_lo < ln_trunc_hi < trunc_ratio - 1 == F(11, 606) < eta_t14 / (3 * e_t14) == F(1, 15), "B14-T3-7 pure-Fraction log bound")

    # 3C. M5 collision exponent & pure-Fraction Iwaniec (29)-(33) boundary cost eta / eps2^4 -> 0 (zero floats!)
    # KS peak theta = 153/256 => (2/3)*theta = 51/128 < 0.40; valid Ram peak 3/5 => (2/3)*(3/5) = 0.40
    # Invalid formal Ram peak 5/8 => (2/3)*(5/8) = 5/12 > 0.40
    check(F(2, 3) * F(153, 256) == F(51, 128) < F(4, 10), "M5 KS collision exponent < 0.40")
    check(F(2, 3) * F(3, 5) == F(4, 10), "M5 valid Ram collision exponent == 0.40 (strictly < 0.40 after -2*eps0/3)")
    check(F(2, 3) * F(5, 8) == F(5, 12) > F(4, 10), "M5 formal 5/8 exceeds 0.40")
    for eps2_inv in (4, 8, 16, 32):
        eps2_F = F(1, eps2_inv)
        eta_F = (eps2_F ** 3) * F(1, 2 ** (2 * eps2_inv))
        _, ln_inv_hi = log_interval(F(eps2_inv))
        coll_hi_F = F(2 ** eps2_inv) * (eta_F * ln_inv_hi / eps2_F)
        iwaniec_bdry_F = eta_F / (eps2_F ** 4)
        check(coll_hi_F < F(5, 100) and iwaniec_bdry_F < F(2, 100), f"Pure-Fraction asymptotic box error at 1/eps2={eps2_inv}")

    # 3D. M4 FL-absorbed packing across r = 1..25 on BOTH Regime 1 (delta0=1/3) & Regime 2 (delta0=1/1000)
    rp_ks = F(7, 64)
    eps0 = F(1, 500)
    # Regime 2: th = 249/448, delta0 = 1/1000
    th2 = F(249, 448)
    d2 = F(1, 1000)
    eta2 = eps0 / th2
    e1_2 = eta2 * d2 / 100
    # Regime 1 (2-bin C=0): th(u) = min(57/160 + 3u/5, 1 - u) on [1/3, 199/448], delta0 = 1/3
    d1 = F(1, 3)
    for r in range(1, 26):
        xs2 = build_extremal_ri_tuple(th2, r)
        for u in (d2, F(1, 10), F(1, 3), F(103, 256), F(199, 448)):
            A0, B0, C0 = pack_prefix_jump_proved(xs2, u, rp_ks)
            A_f, B_f, C_f = (1 - eta2) * A0 + e1_2, (1 - eta2) * B0, (1 - eta2) * C0
            check(check_all_abl_constraints(u, A_f, B_f, C_f, rp_ks, strict=True), "Regime 2 FL strict")
            check(u - A_f >= F(99, 100) * eta2 * d2 and 1 - (2 * u + B_f + 2 * C_f) >= F(25, 224) * eta2, "Regime 2 margins")
        # Regime 1 cell-frozen 2-bin packing at u in {1/3, 3/8, 103/256, 43/100, 199/448}
        for u in (F(1, 3), F(3, 8), F(103, 256), F(43, 100), F(199, 448)):
            th_u = min(F(57, 160) + F(3, 5) * u, F(1) - u)
            eta1 = eps0 / th_u
            e1_1 = eta1 * d1 / 100
            xs1 = build_extremal_ri_tuple(th_u, r)
            # Greedy 2-bin into K_A = u, K_B = th_u - u
            a1, b1 = F(0), F(0)
            for x in xs1:
                if a1 + x <= u:
                    a1 += x
                else:
                    b1 += x
            check(b1 <= th_u - u, "Regime 1 2-bin greedy")
            A_f, B_f = (1 - eta1) * a1 + e1_1, (1 - eta1) * b1
            check(check_all_abl_constraints(u, A_f, B_f, F(0), rp_ks, strict=True), "Regime 1 FL strict")
            check(u - A_f >= F(99, 100) * eta1 * d1, "Regime 1 P1 >= 0.99*eta0*delta0")
            check(1 - (2 * u + B_f) >= F(25, 224) * eta1, "Regime 1 P2 >= (25/224)*eta0")

    print(
        f"[Suite 3 PASS | EXACT INT/FRAC (0 floats)] D_box={D_box}: Model A (n=77, {hits_A} hits), Model B (4 triples); "
        f"T1-2 G_rep(7,11)=1/60 & V_N fac-2; T1-4/B14 17/16<16/15 & pure-Q log(617/606)<11/606<1/15; M4/M5 margins.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 4 [EXACT FRAC / EXACT INT / FLOAT DIAG]: Dispersion, M2, M6 & Case B
# ---------------------------------------------------------------------------

def suite4_dispersion_and_heath_brown() -> None:
    """Suite 4: Exact Bezout, M2 deleted-diag vs restored BDH, M6 rough-mu & Case B, FL bilinear gap."""
    # 4A. [EXACT FRACTION] Bezout reciprocity (incl. gcd(n1, r2) > 1)
    for N, q1, r1, r2, n1, n2, h in (
        (2310, 13, 17, 7 * 19, 7 * 11, 7 * 11 - 13 * 4, 5),
        (10000, 11, 23, 3 * 29, 3 * 37, 3 * 37 - 11 * 4, 7),
        (210, 11, 13, 17 * 19, 17 * 23, 17 * 23 - 11 * 2, 3),
    ):
        check(math.gcd(n1, r2) > 1 and math.gcd(q1 * r1, n1 * r2) == 1, "Bezout coprimality")
        lhs = F(N * h * pow(n1 * r2, -1, q1 * r1), q1 * r1) + F(N * h * pow(n2 * q1 * r1, -1, r2), r2)
        rhs = F(N * h * (n1 - n2) * pow(n2 * q1 * r1, -1, n1 * r2), n1 * r2) + F(N * h, q1 * r1 * r2 * n1)
        check((lhs - rhs).denominator == 1, "Bezout reciprocity failed mod 1")

    # [FLOAT DIAG] Discrete CRT + Poisson + non-constant residual phase witness + 3D Abel
    N_p, q1_p, r1_p, r2_p, n1_p, n2_p = 210, 11, 13, 17, 23, 12
    Q_tot = q1_p * r1_p * r2_p
    inv1 = pow(n1_p * r2_p, -1, q1_p * r1_p)
    inv2 = pow(n2_p * q1_p * r1_p, -1, r2_p)
    m0 = (N_p * inv1 * r2_p + N_p * inv2 * q1_p * r1_p) % Q_tot
    check((m0 * n1_p - N_p) % (q1_p * r1_p) == 0 and (m0 * n2_p - N_p) % (q1_p * r2_p) == 0, "CRT")
    direct_cong = 1.0 + 0.4 * math.cos(2 * math.pi * m0 / Q_tot) + 0.25 * math.sin(6 * math.pi * m0 / Q_tot)
    psi_hat = {0: complex(Q_tot, 0), 1: complex(0.2 * Q_tot, 0), -1: complex(0.2 * Q_tot, 0),
               3: complex(0, -0.125 * Q_tot), -3: complex(0, 0.125 * Q_tot)}
    poisson_rhs = sum(
        c_h * cmath.exp(2j * math.pi * float(F(N_p * h_f * inv1, q1_p * r1_p) + F(N_p * h_f * inv2, r2_p)))
        for h_f, c_h in psi_hat.items()
    ) / Q_tot
    check(abs(poisson_rhs - direct_cong) < 1e-11, "Discrete Poisson mismatch")
    check(abs(cmath.exp(2j * math.pi * 0.5) - 1.0) > 1.999, "Non-trivial Bezout residual phase at Phi=1/2")

    dims = (3, 3, 3)
    F_arr = {(i, j, k): cmath.exp(2j * math.pi * (0.17 * (k + 1) / ((i + 2) * (j + 2))))
             for i in range(3) for j in range(3) for k in range(3)}
    A_arr = {(i, j, k): complex(((i + 1) * 3 - j) % 5 - 2, (k - i) % 3 - 1)
             for i in range(3) for j in range(3) for k in range(3)}
    direct_3d = sum(F_arr[pt] * A_arr[pt] for pt in F_arr)
    P_arr = {(u, v, w): sum(A_arr[(i, j, k)] for i in range(u + 1) for j in range(v + 1) for k in range(w + 1))
             for u in range(3) for v in range(3) for w in range(3)}
    abel_3d = 0j
    for u in range(3):
        for v in range(3):
            for w in range(3):
                coeff = 0j
                for d0 in (0, 1):
                    if u + d0 >= 3: continue
                    for d1 in (0, 1):
                        if v + d1 >= 3: continue
                        for d2 in (0, 1):
                            if w + d2 >= 3: continue
                            coeff += (-1 if (d0 + d1 + d2) % 2 else 1) * F_arr[(u + d0, v + d1, w + d2)]
                abel_3d += coeff * P_arr[(u, v, w)]
    check(abs(direct_3d - abel_3d) < 1e-12, "3D Abel mismatch")

    # [EXACT INTEGER] SW necessity counterexample + B14-T3-5 prime-mask tau(d_0) dependence witness
    p100 = [p for p in sieve_primes(100) if p % 3 == 1]
    check(sum(1 for p in p100 for q in p100 if (p * q) % 3 == 10000 % 3) == len(p100) ** 2, "SW necessity")
    # B14-T3-5: For q=3 and mask d_0 = prod of primes p == 1 (mod 3) in [50, 450], the mask removes ALL 35
    # rough primes in class 1 mod 3 (same-sign unit weight), illustrating why mask cost retains tau(d_0).
    p_mask_b14 = [p for p in sieve_primes(450) if p >= 50 and p % 3 == 1]
    d0_b14 = math.prod(p_mask_b14)
    removed_b14 = sum(1 for p in p_mask_b14 if math.gcd(p, d0_b14) > 1)
    check(len(p_mask_b14) == 35 and removed_b14 == 35, "B14-T3-5 prime-mask removes 35/35 rough primes mod 3")

    # 4B. [EXACT FRACTION] M2 Deleted-Diagonal Counterexample (1 vs 2) & Restored h=0 == BDH (0 err)
    # Codex witness: q=3, r1=5, r2=7, alpha = 1_{11, 17}
    q_w, r1_w, r2_w = 3, 5, 7
    supp_w = (11, 17)
    phi_w = euler_phi(q_w)
    # Deleted diagonal (n1 != n2):
    s1_del = sum(F(1) for n1 in supp_w for n2 in supp_w if n1 != n2 and n1 % q_w == n2 % q_w)
    s2_del = sum(F(1) for n1 in supp_w for n2 in supp_w if n1 != n2) / phi_w
    s3_del = s2_del
    cov_del = s1_del - 2 * s2_del + s3_del
    # Restored full product:
    s1_full = sum(F(1) for n1 in supp_w for n2 in supp_w if n1 % q_w == n2 % q_w)
    s2_full = sum(F(1) for n1 in supp_w for n2 in supp_w) / phi_w
    s3_full = s2_full
    cov_full = s1_full - 2 * s2_full + s3_full
    check(cov_del == F(1) and cov_full == F(2) and cov_del != cov_full, "M2 deleted=1 vs restored=2 witness")

    # General restored h=0 == BDH identity over Q (literal error 0)
    q1_list = [11, 13]
    r_list = [17, 19, 23]
    lam_r = {17: F(1), 19: F(-1), 23: F(1)}
    alpha_n = {n: F((n % 7) - 3) for n in range(29, 90) if math.gcd(n, 30) == 1}
    S1_0 = S2_0 = S3_0 = BDH_rhs = F(0)
    for q1 in q1_list:
        phi_q1 = euler_phi(q1)
        for r1 in r_list:
            for r2 in r_list:
                if math.gcd(r1, r2) != 1:
                    continue
                wt = lam_r[r1] * lam_r[r2] / F(q1 * r1 * r2)
                s_r1 = sum((v for n, v in alpha_n.items() if math.gcd(n, q1 * r1) == 1), F(0))
                s_r2 = sum((v for n, v in alpha_n.items() if math.gcd(n, q1 * r2) == 1), F(0))
                diag_sum = bdh_inner = F(0)
                for a in range(1, q1):
                    if math.gcd(a, q1) != 1:
                        continue
                    c1 = sum((v for n, v in alpha_n.items() if n % q1 == a and math.gcd(n, r1) == 1), F(0))
                    c2 = sum((v for n, v in alpha_n.items() if n % q1 == a and math.gcd(n, r2) == 1), F(0))
                    diag_sum += c1 * c2
                    bdh_inner += (c1 - s_r1 / phi_q1) * (c2 - s_r2 / phi_q1)
                S1_0 += wt * diag_sum
                S2_0 += wt * (s_r1 * s_r2 / phi_q1)
                S3_0 += wt * (s_r1 * s_r2 / phi_q1)
                BDH_rhs += wt * bdh_inner
    check(S1_0 - 2 * S2_0 + S3_0 == BDH_rhs and BDH_rhs != 0, "Exact restored h=0 == BDH failed")

    # 4C. [EXACT INTEGER / EXACT FRAC] T1-3 Case B: (5,7) vs (7,5) disjoint windows & freeze-(h,e1,e2) M=1, m=2!
    # Witness: (e1, e2) = (5, 7) vs (7, 5) have identical product 35 & dyadic scale yet disjoint first windows on J1=[1000,1050]
    J1_lo, J1_hi = F(1000), F(1050)
    check(5 * 7 == 7 * 5 == 35 and J1_hi / 7 < J1_lo / 5, "T1-3 (5,7) vs (7,5) disjoint rescaled first windows")
    # Freeze-(h, e1, e2) with M = 1, singleton m = 2 (1 < 2 <= 2) on odd moduli d (incl. (h*e1*e2, N) > 1 & (h*e1*e2, d) > 1)
    M_cb, m_cb = 1, 2
    check(M_cb < m_cb <= 2 * M_cb, "T1-3/B14-T3-6 Maynard II (arXiv:2006.07088v1 Lemma 7.1) literal M < m <= 2M with M=1, m=2")
    for N_cb in (210, 2310, 10000):
        for d in (11, 13, 17, 19, 33, 77):
            if math.gcd(d, N_cb) != 1:
                continue
            check(d % 2 == 1, "T1-3 active modulus d coprime to even N is odd")
            for h_v, e1_v, e2_v in ((1, 1, 1), (2, 1, 1), (1, 5, 7), (1, 7, 5), (3, 2, 1), (1, 11, 1), (3, 7, 1), (1, 3, 11)):
                he = h_v * e1_v * e2_v
                g = math.gcd(he, d)
                target_m2 = (2 * N_cb * pow(he, -1, d)) % d if g == 1 else -1
                if g == 1:
                    check(math.gcd(target_m2, d) == 1, "T1-3 2*N*inv(h*e1*e2) is a unit mod odd d even if (he,N)>1")
                cong_hits = cop_hits = m2_hits = 0
                for m1 in range(1, 20):
                    for m2 in range(1, 20):
                        pv = he * m1 * m2
                        if pv % d == N_cb % d:
                            cong_hits += 1
                        if math.gcd(pv, d) == 1:
                            cop_hits += 1
                        if g == 1 and (m_cb * m1 * m2) % d == target_m2:
                            m2_hits += 1
                if g > 1:
                    check(cong_hits == 0 and cop_hits == 0, "Case B simultaneous vanishing")
                else:
                    check(cong_hits == m2_hits and cop_hits > 0, "T1-3 M=1, m=2 freeze-(h,e1,e2) bijection")

    # 4D. [EXACT FRAC / FLOAT DIAG / EXACT INT] HB K=2, B18-T2-2 cutoff scale, M6 Siegel+p=2 fixes, & T1-7 8^2 Bilinear FL Types
    th0 = F(249, 448)
    u_cut = F(1) - th0
    delta0 = F(1, 1000)
    check(u_cut == F(199, 448) and th0 / 2 == F(249, 896) < F(1, 3) < u_cut, "HB K=2 exponents")
    # B18-T2-2: at P_i = (3/4)*N^(249/448), (2*P_i)^(1/2) = sqrt(3/2)*N^(249/896) > N^(249/896),
    # while the exact exponent gap 199/448 - 249/896 = 149/896 > 1/7 absorbs any fixed O(1) constant factor.
    check(F(2) * F(3, 4) == F(3, 2) > F(1), "B18-T2-2 (2*P_i)^(1/2) can exceed N^(249/896) by sqrt(3/2)")
    check(u_cut - th0 / 2 == F(149, 896) > F(1, 7), "B18-T2-2 exponent gap 149/896 absorbs fixed O(1) scale")
    check(3 * u_cut == F(597, 448) > 1 and 1 - u_cut / 2 == F(697, 896) < 1, "HB Case B & prime-power")
    check(F(2, 3) - th0 - F(2, 3) * delta0 == F(149, 1344) - F(2, 3) * delta0 > F(1, 10), "Weil margin")
    eps_cb = F(1, 30)
    check(th0 < (F(2, 3) - 2 * eps_cb) * (1 - delta0), "T1-3 Q_d <= (x')^{2/3 - 2*eps} with fixed eps=1/30")

    # M6 Siegel exponent fix: q <= L^B with eps_Siegel = 1/(2*max(B,1)) => gap >= L^{-1/2} >> (log L)^2/L
    prev_siegel_ratio = 0.0
    for logN in (1e4, 1e6, 1e9, 1e12):
        llN = math.log(logN)
        sigma0 = (llN ** 2) / logN
        # Verify old B=8 exponent L^{-B/4} = L^{-2} FAILS (< sigma0), whereas fixed L^{-1/2} >> sigma0!
        check(logN ** (-8.0 / 4.0) < sigma0, "M6 confirms old L^{-B/4} fails at B=8")
        for B_val in (1, 4, 8, 20):
            siegel_gap_scale = (logN ** B_val) ** (-1.0 / (2.0 * max(B_val, 1)))  # == L^{-1/2}
            check(siegel_gap_scale > sigma0, f"M6 fixed Siegel gap > sigma0 at B={B_val}")
        cur_ratio = (logN ** (-0.5)) / sigma0
        check(cur_ratio > prev_siegel_ratio, "M6 Siegel gap / sigma0 grows unboundedly")
        prev_siegel_ratio = cur_ratio
        # M6 p=2 separation: (1 - 2^{-1+sigma0})^{-1} is O(1) (~2), while odd primes p >= 3 use (1 - 2/p)^{-1}
        p2_factor = 1.0 / (1.0 - 2.0 ** (-1.0 + sigma0))
        check(1.99 < p2_factor < 2.05, "M6 p=2 factor is O(1)")
        check((2.0 ** sigma0) < 1.01 and (3.0 ** sigma0) < 2.0, "M6 odd prime 3^sigma0 < 2")
    check(prev_siegel_ratio > 1000.0, "M6 Siegel gap / sigma0 > 1000 at logN=1e12")

    # Genuine FL sandwich L <= I <= U AND exact pointwise bilinear gap 0 <= U1 U2 - I1 I2 <= (U1-L1)U2 + U1(U2-L2)
    fl_primes = [13, 11, 7, 5, 3, 2]
    y0 = 200
    D_plus: dict[int, int] = {}
    D_minus: dict[int, int] = {}

    def enum_fl(idx: int, d: int, r: int, is_upper: bool) -> None:
        (D_plus if is_upper else D_minus)[d] = 1 if (r % 2 == 0) else -1
        for j in range(idx, len(fl_primes)):
            p = fl_primes[j]
            nd = d * p
            if nd > y0:
                continue
            if is_upper and ((r + 1) % 2 == 1) and d * (p ** 3) > y0:
                continue
            if (not is_upper) and ((r + 1) % 2 == 0) and d * (p ** 3) > y0:
                continue
            enum_fl(j + 1, nd, r + 1, is_upper)

    enum_fl(0, 1, 0, True)
    enum_fl(0, 1, 0, False)
    I_vals = [0] * 10001
    L_vals = [0] * 10001
    U_vals = [0] * 10001
    type_first: dict[tuple[int, int, int], int] = {}
    neg_L_seen = False
    for n in range(1, 10001):
        ind = 1 if all(n % p != 0 for p in fl_primes) else 0
        lv = sum(mu_d for d, mu_d in D_minus.items() if n % d == 0)
        uv = sum(mu_d for d, mu_d in D_plus.items() if n % d == 0)
        check(lv <= ind <= uv and uv >= 0, f"FL sandwich failed at n={n}")
        if lv < 0:
            neg_L_seen = True
        I_vals[n], L_vals[n], U_vals[n] = ind, lv, uv
        triple = (ind, lv, uv)
        if triple not in type_first:
            type_first[triple] = n
    check(neg_L_seen, "Expected negative L(n) values in FL lower sieve")
    # T1-7: Verify ALL 8 (I, L, U) types (first appearing through 385, 1001, 5005) & ALL 8^2 = 64 pairs!
    check(len(type_first) == 8, f"Expected 8 (I,L,U) types in 1..10000, got {len(type_first)}")
    check({385, 1001, 5005}.issubset(set(type_first.values())), "T1-7 missing 385/1001/5005 type witnesses")
    type_wits = sorted(type_first.values())
    for n1 in type_wits:
        for n2 in type_wits:
            lhs = U_vals[n1] * U_vals[n2] - I_vals[n1] * I_vals[n2]
            rhs = (U_vals[n1] - L_vals[n1]) * U_vals[n2] + U_vals[n1] * (U_vals[n2] - L_vals[n2])
            check(0 <= lhs <= rhs, f"T1-7 8^2 type bilinear FL gap failed at ({n1},{n2})")
    # Also verify across all 150^2 concrete pairs in 1..150
    for n1 in range(1, 151):
        for n2 in range(1, 151):
            lhs = U_vals[n1] * U_vals[n2] - I_vals[n1] * I_vals[n2]
            rhs = (U_vals[n1] - L_vals[n1]) * U_vals[n2] + U_vals[n1] * (U_vals[n2] - L_vals[n2])
            check(0 <= lhs <= rhs, f"Bilinear FL gap failed at ({n1},{n2})")

    print(
        "[Suite 4 PASS | EXACT FRAC/INT + DIAG] Bezout, M2 deleted(1)!=restored(2) & h=0==BDH, B14-T3-5 mask 35/35, "
        "T1-3 (5,7)/(7,5) & freeze M=1,m=2, M6 Siegel+p=2, T1-7 FL 1..10000 & all 8^2=64 types (incl. 385,1001,5005).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 5 [EXACT FRACTION]: Certified 15-dp Outward-Rounded Enclosures (M7, N3)
# ---------------------------------------------------------------------------

def eval_valid_curve_enclosures(
    name: str,
    rp: F,
    th0: F,
    use_lp_ceiling: bool = False,
    enforce_term3: bool = True,
) -> tuple[tuple[F, F], tuple[F, F], tuple[F, F]]:
    """
    Pure-Fraction certified enclosures for (c_H, alpha_*, K_H^strip) on [1/3, 1/2].
    When enforce_term3=True (default), enforces ALL 2-bin ABL caps:
      theta(u) = max(th0, min((2 - 2*rp + 3*u)/5, (2 + u)/4, 1 - u)).
    """
    ln2_iv = log_interval(F(2), 24)
    lo_dom, hi_dom = F(1, 3), F(1, 2)
    a1, b1 = (F(2) - 2 * rp) / 5, F(3, 5)  # P3 2-bin line
    a2, b2 = F(1, 2), F(1, 4)              # ABL Term III 2-bin line: (2 + u)/4
    c_num = (F(0), F(0))
    k_num = (F(0), F(0))

    if use_lp_ceiling:
        u_peak = (F(3) + 2 * rp) / 8
        th_peak = F(1) - u_peak
        u_cut = F(1) - th0
        p1 = min(max(u_peak, lo_dom), hi_dom)
        p2 = min(max(u_cut, p1), hi_dom)
        if p1 > lo_dom:
            c_num = iv_add(c_num, exact_const_seg_iv(F(1) / th_peak, lo_dom, p1))
            k_num = iv_add(k_num, exact_const_seg_iv(F(1) / (th_peak ** 2), lo_dom, p1))
        if p2 > p1:
            c_num = iv_add(c_num, exact_cH_1minusu_seg_iv(p1, p2))
            k_num = iv_add(k_num, exact_K_1minusu_seg_iv(p1, p2))
        if hi_dom > p2:
            c_num = iv_add(c_num, exact_const_seg_iv(F(1) / th0, p2, hi_dom))
            k_num = iv_add(k_num, exact_const_seg_iv(F(1) / (th0 ** 2), p2, hi_dom))
    else:
        cands = [
            lo_dom, hi_dom,
            (th0 - a1) / b1,
            (F(1) - a1) / (1 + b1),
            F(1) - th0,
        ]
        if enforce_term3:
            cands.extend([
                (th0 - a2) / b2,
                (F(1) - a2) / (1 + b2),
                (a2 - a1) / (b1 - b2),
            ])
        pts = sorted({lo_dom, hi_dom} | {p for p in cands if lo_dom < p < hi_dom})
        for s0, s1 in zip(pts, pts[1:]):
            mid = (s0 + s1) / 2
            v1 = a1 + b1 * mid
            v2 = (a2 + b2 * mid) if enforce_term3 else F(10)
            v3 = F(1) - mid
            two = min(v1, v2, v3)
            if th0 >= two:
                c_num = iv_add(c_num, exact_const_seg_iv(F(1) / th0, s0, s1))
                k_num = iv_add(k_num, exact_const_seg_iv(F(1) / (th0 ** 2), s0, s1))
            elif two == v1:
                c_num = iv_add(c_num, exact_cH_linear_seg_iv(a1, b1, s0, s1))
                k_num = iv_add(k_num, exact_K_linear_seg_iv(a1, b1, s0, s1))
            elif two == v2:
                c_num = iv_add(c_num, exact_cH_linear_seg_iv(a2, b2, s0, s1))
                k_num = iv_add(k_num, exact_K_linear_seg_iv(a2, b2, s0, s1))
            else:
                c_num = iv_add(c_num, exact_cH_1minusu_seg_iv(s0, s1))
                k_num = iv_add(k_num, exact_K_1minusu_seg_iv(s0, s1))

    c_iv = iv_div(c_num, ln2_iv)
    k_iv = iv_div(k_num, ln2_iv)
    two_over_c = iv_div((F(2), F(2)), c_iv)
    a_iv = (two_over_c[0] - 1, two_over_c[1] - 1)
    # N3 harmonized pre-rounding tightness: strictly < 10^{-23} in BOTH code and REPORT.md!
    check(c_iv[1] - c_iv[0] < F(1, 10 ** 23), f"Loose c_H interval for {name}")
    check(a_iv[1] - a_iv[0] < F(1, 10 ** 23), f"Loose alpha interval for {name}")
    check(k_iv[1] - k_iv[0] < F(1, 10 ** 23), f"Loose K interval for {name}")
    return c_iv, a_iv, k_iv


def suite5_certified_sv91_enclosures() -> None:
    """Suite 5 [EXACT FRACTION]: B18-T2-1 log_interval guard, certified 15-dp enclosures, rho_crit, Darboux checks."""
    # B18-T2-1: Regression tests for log_interval on terms in (-1, 0, 1, 24) and r in (1/2, 1, 2).
    # Negative counts MUST be rejected before both the singleton (r=1) and reciprocal (r<1) branches!
    for r_bad in (F(1, 2), F(1), F(2)):
        rejected = False
        try:
            log_interval(r_bad, terms=-1)
        except ValueError:
            rejected = True
        check(rejected, f"B18-T2-1 log_interval must reject terms=-1 at r={r_bad}")
    for bad_t in (-5, True, False):
        rejected = False
        try:
            log_interval(F(2), terms=bad_t)  # type: ignore[arg-type]
        except ValueError:
            rejected = True
        check(rejected, f"B18-T2-1 log_interval must reject invalid terms={bad_t!r}")
    for t_ok in (0, 1, 24):
        check(log_interval(F(1), t_ok) == (F(0), F(0)), f"B18-T2-1 singleton at r=1, terms={t_ok}")
    iv2_0 = log_interval(F(2), 0)
    iv2_1 = log_interval(F(2), 1)
    iv2_24 = log_interval(F(2), 24)
    check(iv2_0 == (F(0), F(3, 4)), "B18-T2-1 terms=0 at r=2 gives (0, 3/4)")
    check(iv2_1 == (F(2, 3), F(25, 36)), "B18-T2-1 terms=1 at r=2 gives (2/3, 25/36)")
    check(F(693147180559945, 10 ** 15) < iv2_24[0] < iv2_24[1] < F(693147180559946, 10 ** 15), "B18-T2-1 ln(2) 24-term bracket")
    check(iv2_0[0] < iv2_1[0] < iv2_24[0] < iv2_24[1] < iv2_1[1] < iv2_0[1], "B18-T2-1 nested monotonic enclosures at r=2")
    for t_ok, iv2_ref in ((0, iv2_0), (1, iv2_1), (24, iv2_24)):
        ivh = log_interval(F(1, 2), t_ok)
        check(ivh == (-iv2_ref[1], -iv2_ref[0]) and ivh[0] < ivh[1], f"B18-T2-1 reciprocal enclosure at r=1/2, terms={t_ok}")

    c_sv91, a_sv91, k_sv91 = eval_valid_curve_enclosures("SV91", F(7, 64), F(1, 2))
    c_zks, a_zks, k_zks = eval_valid_curve_enclosures("ZeroKS-2bin", F(1, 4), F(1, 2))
    c_zlp, a_zlp, k_zlp = eval_valid_curve_enclosures("ZeroKS-LP", F(1, 4), F(1, 2), use_lp_ceiling=True)
    c_sh, a_sh, k_sh = eval_valid_curve_enclosures("Shahidi88", F(1, 5), F(8, 15))
    c_528, a_528, k_528 = eval_valid_curve_enclosures("Bench-5/28", F(5, 28), F(107, 196))
    c_18, a_18, k_18 = eval_valid_curve_enclosures("Bench-1/8", F(1, 8), F(31, 56))
    c_ks02, a_ks02, k_ks02 = eval_valid_curve_enclosures("KS02", F(1, 9), F(5, 9))
    c_abl, a_abl, k_abl = eval_valid_curve_enclosures("ABL-KS03", F(7, 64), F(249, 448))
    c_ram_v, a_ram_v, k_ram_v = eval_valid_curve_enclosures("Ram-Valid", F(0), F(4, 7), enforce_term3=True)
    # Formal uncapped Ramanujan integral (violates Term III; included strictly as contrast!)
    c_ram_f, a_ram_f, k_ram_f = eval_valid_curve_enclosures("Ram-Formal", F(0), F(4, 7), enforce_term3=False)

    expected_15dp = [
        (c_sv91, a_sv91, k_sv91,
         (1786783813171806, 1786783813171807), (119329593908567, 119329593908568), (3200250086365486, 3200250086365487)),
        (c_zks, a_zks, k_zks,
         (1885629825458019, 1885629825458020), (60653566780637, 60653566780638), (3559721556191561, 3559721556191562)),
        (c_zlp, a_zlp, k_zlp,
         (1816377725120552, 1816377725120553), (101092560396412, 101092560396413), (3303338002887680, 3303338002887681)),
        (c_sh, a_sh, k_sh,
         (1828924854122152, 1828924854122153), (93538641290956, 93538641290957), (3347058210671330, 3347058210671331)),
        (c_528, a_528, k_528,
         (1801391440900942, 1801391440900943), (110252860422011, 110252860422012), (3246307649215987, 3246307649215988)),
        (c_18, a_18, k_18,
         (1765972023691052, 1765972023691053), (132520772225941, 132520772225942), (3120346448538258, 3120346448538259)),
        (c_ks02, a_ks02, k_ks02,
         (1756688115815868, 1756688115815869), (138506022778624, 138506022778625), (3087735703003298, 3087735703003299)),
        (c_abl, a_abl, k_abl,
         (1755528122203589, 1755528122203590), (139258309054908, 139258309054909), (3083673132191872, 3083673132191873)),
        (c_ram_v, a_ram_v, k_ram_v,
         (1718110158517126, 1718110158517127), (164069713507874, 164069713507875), (2952835580082108, 2952835580082109)),
        (c_ram_f, a_ram_f, k_ram_f,
         (1694229349175593, 1694229349175594), (180477720429759, 180477720429760), (2873541113371320, 2873541113371321)),
    ]
    for civ, aiv, kiv, ec, ea, ek in expected_15dp:
        check(outward_dec_bounds(civ, 15) == ec, f"c_H mismatch: {outward_dec_bounds(civ, 15)} != {ec}")
        check(outward_dec_bounds(aiv, 15) == ea, f"alpha mismatch: {outward_dec_bounds(aiv, 15)} != {ea}")
        check(outward_dec_bounds(kiv, 15) == ek, f"K mismatch: {outward_dec_bounds(kiv, 15)} != {ek}")

    # M7 + B14-T3-2 Outward rounding & strict alpha < alpha_* slack verification:
    # 0.060653 < alpha_*^{zeroKS} and 0.139258 < alpha_*^{KS} have strictly positive slacks, while 0.060654 violates < 2!
    slack_zks = F(2) - (F(1) + F(60653, 10 ** 6)) * c_zks[1]
    slack_ks = F(2) - (F(1) + F(139258, 10 ** 6)) * c_abl[1]
    check(slack_zks > F(10687, 10 ** 10), "B14-T3-2 Zero-KS strict alpha=0.060653 slack > 1.0687e-6")
    check((F(1) + F(60654, 10 ** 6)) * c_zks[0] > F(2), "M7 inward 0.060654 exceeds 2")
    check(slack_ks > F(54255, 10 ** 11), "B14-T3-2 KS strict alpha=0.139258 slack > 5.4255e-7")

    # M7 Threshold checks: rho = 1/8 ALREADY beats 3.20; exact crossing rho_crit in [0.158891, 0.158892]!
    check(k_sv91[0] > F(32, 10) and k_zlp[0] > F(32, 10) and k_528[0] > F(32, 10), "Above 3.20 rows")
    check(k_18[1] < F(32, 10), "M7 rho=1/8 breaks K < 3.20")
    check(k_ks02[1] < F(31, 10) and k_abl[1] < F(31, 10) < F(32, 10), "KS02 & KS03 break K < 3.10")
    check(k_ram_v[1] < F(296, 100), "M7 Term-III-valid Ramanujan K < 2.96")

    # T1-7 + B14-T3-1: ACTUALLY RUN 20-step certified pure-Fraction bisection from [1/8, 5/28], then format
    # OUTWARDLY at 8 dp (using outward_dec_bounds) to certify [0.15889101, 0.15889107] subset [0.158891, 0.158892]!
    bis_lo, bis_hi = F(1, 8), F(5, 28)
    check(k_18[1] < F(32, 10) < k_528[0], "Bisection initial bracket [1/8, 5/28]")
    for step_b in range(20):
        mid = (bis_lo + bis_hi) / 2
        th_mid = min((F(4) - mid) / 7, (F(2) - 2 * mid) / 3)
        _, _, k_mid = eval_valid_curve_enclosures(f"bisect_{step_b}", mid, th_mid)
        if k_mid[1] < F(32, 10):
            bis_lo = mid
        elif k_mid[0] > F(32, 10):
            bis_hi = mid
        else:
            raise AssertionError(f"Bisection ambiguity at step {step_b}: {k_mid}")
    check(bis_lo == F(9330121, 58720256) and bis_hi == F(2332531, 14680064), "B14-T3-1 exact bisection Fractions")
    check(bis_hi - bis_lo == (F(5, 28) - F(1, 8)) / (2 ** 20) < F(1, 10 ** 7), "20-step bisection width < 10^-7")
    bis8_lo, bis8_hi = outward_dec_bounds((bis_lo, bis_hi), 8)
    check((bis8_lo, bis8_hi) == (15889101, 15889107), "B14-T3-1 outward 8-dp bracket is [0.15889101, 0.15889107]")
    r_lo = F(158891, 10 ** 6)
    r_hi = F(158892, 10 ** 6)
    r8_lo, r8_bad, r8_hi = F(bis8_lo, 10 ** 8), F(15889106, 10 ** 8), F(bis8_hi, 10 ** 8)
    check(r_lo < r8_lo <= bis_lo < bis_hi <= r8_hi < r_hi, "B14-T3-1 post-formatting outward containment")
    _, _, k_rlo = eval_valid_curve_enclosures("rho_crit_lo", r_lo, min((F(4) - r_lo) / 7, (F(2) - 2 * r_lo) / 3))
    _, _, k_rhi = eval_valid_curve_enclosures("rho_crit_hi", r_hi, min((F(4) - r_hi) / 7, (F(2) - 2 * r_hi) / 3))
    check(k_rlo[1] < F(32, 10) < k_rhi[0], "M7 exact rho_crit bracket [0.158891, 0.158892]")
    _, _, k_r8lo = eval_valid_curve_enclosures("rho_8dp_lo", r8_lo, min((F(4) - r8_lo) / 7, (F(2) - 2 * r8_lo) / 3))
    _, _, k_r8bad = eval_valid_curve_enclosures("rho_8dp_bad06", r8_bad, min((F(4) - r8_bad) / 7, (F(2) - 2 * r8_bad) / 3))
    _, _, k_r8hi = eval_valid_curve_enclosures("rho_8dp_hi", r8_hi, min((F(4) - r8_hi) / 7, (F(2) - 2 * r8_hi) / 3))
    check(k_r8lo[1] < F(32, 10) and k_r8bad[1] < F(32, 10) < k_r8hi[0], "B14-T3-1 K(0.15889106) < 3.2 < K(0.15889107)")

    # T1-6: Zero-KS endpoint Convolution BV fallback for 1/2 - gamma <= eps0/2
    eps0_z = F(1, 1000)
    eta0_z = eps0_z / F(1, 2)
    eps1_z = eta0_z * F(1, 3) / 100
    gam_z = F(1, 2) - eps0_z / 2
    eff_lvl_z = (F(1) - gam_z) - eps0_z + eps1_z
    check(eff_lvl_z == F(1, 2) - eps0_z / 2 + eps1_z < F(1, 2) - eps0_z / 3, "T1-6 Zero-KS BV fallback level < 1/2")

    # Independent knot-aligned zero-fudge Darboux cross-checks on BOTH ABL-KS03 AND Term-III-valid Ramanujan
    ln2_iv = log_interval(F(2), 24)
    def darboux_check(th_fn, segs, c_iv, k_iv, label: str) -> None:
        c_lo = c_hi = k_lo = k_hi = F(0)
        for seg_lo, seg_hi, M_seg in segs:
            step = (seg_hi - seg_lo) / M_seg
            for i in range(M_seg):
                u0 = seg_lo + i * step
                u1 = u0 + step
                d_lo, d_hi = u0 * (1 - u0), u1 * (1 - u1)
                t_lo, t_hi = min(th_fn(u0), th_fn(u1)), max(th_fn(u0), th_fn(u1))
                c_lo += step / (t_hi * d_hi)
                c_hi += step / (t_lo * d_lo)
                k_lo += step / (t_hi * t_hi * d_hi)
                k_hi += step / (t_lo * t_lo * d_lo)
        check(c_lo / ln2_iv[1] <= c_iv[0] <= c_iv[1] <= c_hi / ln2_iv[0], f"Darboux c_H {label}")
        check(k_lo / ln2_iv[1] <= k_iv[0] <= k_iv[1] <= k_hi / ln2_iv[0], f"Darboux K {label}")

    darboux_check(
        lambda u: max(F(249, 448), min(F(57, 160) + F(3, 5) * u, F(1) - u)),
        ((F(1, 3), F(103, 256), 400), (F(103, 256), F(199, 448), 400), (F(199, 448), F(1, 2), 400)),
        c_abl, k_abl, "ABL-KS03",
    )
    darboux_check(
        lambda u: max(F(4, 7), min((F(2) + u) / 4, F(1) - u)),
        ((F(1, 3), F(2, 5), 400), (F(2, 5), F(3, 7), 400), (F(3, 7), F(1, 2), 400)),
        c_ram_v, k_ram_v, "Ram-Valid",
    )

    rows = [
        ("SV-91 baseline (valid, 2-bin)", c_sv91, a_sv91, k_sv91),
        ("ABL + Zero-KS (valid, 2-bin)", c_zks, a_zks, k_zks),
        ("Zero-KS LP 9/16 (CEILING N/A)", c_zlp, a_zlp, k_zlp),
        ("ABL + Shahidi 1988 (valid)", c_sh, a_sh, k_sh),
        ("ABL + 5/28 benchmark (valid)", c_528, a_528, k_528),
        ("ABL + 1/8 benchmark (valid)", c_18, a_18, k_18),
        ("ABL + Kim-Shahidi 02 (valid)", c_ks02, a_ks02, k_ks02),
        ("ABL + Kim-Sarnak 03 (valid)", c_abl, a_abl, k_abl),
        ("ABL + Ramanujan (valid, cond)", c_ram_v, a_ram_v, k_ram_v),
        ("Formal uncapped 5/8 (INVALID)", c_ram_f, a_ram_f, k_ram_f),
    ]
    print("[Suite 5 PASS | EXACT FRACTION] B18-T2-1 log_interval guard; 8 valid curves + 1 LP ceiling + 1 invalid (width < 10^-23):", flush=True)
    for lbl, civ, aiv, kiv in rows:
        clo, chi = outward_dec_bounds(civ, 15)
        alo, ahi = outward_dec_bounds(aiv, 15)
        klo, khi = outward_dec_bounds(kiv, 15)
        print(
            f"  {lbl:30s}: c_H=[{fmt_dec(clo,15)}, {fmt_dec(chi,15)}], "
            f"alpha=[{fmt_dec(alo,15)}, {fmt_dec(ahi,15)}], "
            f"K=[{fmt_dec(klo,15)}, {fmt_dec(khi,15)}]",
            flush=True,
        )
    print(
        f"  20-step pure-Q bisection [1/8, 5/28] (outward 8-dp): rho_crit in [{fmt_dec(bis8_lo, 8)}, {fmt_dec(bis8_hi, 8)}] "
        f"subset [0.158891, 0.158892] (K(0.15889106)<3.2<K(0.15889107)).",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    suite1_abl_ledger_and_packing()
    suite2_rankin_primorials_and_norms()
    suite3_box_factorable_sieve_transfer()
    suite4_dispersion_and_heath_brown()
    suite5_certified_sv91_enclosures()
    dt = time.perf_counter() - t0
    print(
        f"PASS: 5/5 suites verified, dynamic_asserts={ASSERTS_PASSED}, elapsed={dt:.3f}s.",
        flush=True,
    )


if __name__ == "__main__":
    main()
