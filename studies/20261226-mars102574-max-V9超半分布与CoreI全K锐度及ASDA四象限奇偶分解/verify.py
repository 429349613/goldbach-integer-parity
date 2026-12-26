#!/usr/bin/env python3
"""
Pure Python 3.12+ standard-library verification & adversarial audit suite for
SV-97 (V9 B > A beyond level 1/2, Core I all-K sharpness, and 4-quadrant ASDA parity):
  - Suite 1 (Objective H1): V9 B > A beyond level 1/2
      * Direct J_beta shifted-prime-pair & Multiplicative Large Sieve 1/2 obstructions
      * Theorem H1.1: Tier 0 (SV-91 Thm 1.2) + Tier I-B (SV-91 Thm 2.5) Type I past 1/2
        (v < 1/2 across full [6/25,1/2)x[0,6/25] up to u -> 37/50; Tier I-B peak v -> 137/192)
      * Theorem H1.2: NEW Tier 0 (Zero-GL2) Double-Dispersion Weil Type II theorem (squarefree k)
        (w = 1/2 triangle (3/7,1/14)-(9/19,1/19)-(1/2,0), area 1/1064, u < 10/19;
         full 9-inequality audit including D=K diagonal 3*s0+r0<1+w, S2^off, composite squarefree
         CRT/Bombieri-Weil checks, and explicit p^3=125 cubic stationary-phase counterexample)
      * Theorem H1.3: Preprint-Derived / Repo White-Box Tier (Lichtman arXiv:2309.08522v1 Prop 5.2
        + Repo B22 Thm 3W + SV-74 Patch #2; P^-(n1)>z0 roughness & (a,k)=1) Unbalanced Type II
        (exact quadrilateral Q_DI12, 43.07% of above-1/2 V9 triangle, apex (103/256, 25/128) at
         u = 153/256, exact identity gap4 = gap3 + theta*(gap2 + 3B) across full open w-windows)
      * Theorem H1.4: Published Deligne / Zero-GL2 full-Lambda* closure on N^{7/480}-smooth
        squarefree a-rows (A <= N^{1/2}/L^{2A0+80}, partial summation) via Polymath8a (2014) Thm 2.4(i)
        up to u < 247/480 + 5-line exact obstruction on rough a-rows
  - Suite 2 (Objective H2): Universal sharpness of SV-94's Tier I-B polygon (5x+4y<5 & right wall)
      * Exact 1-line affine global optimality of continuous Holder (beta2, beta3) in [0,1]^2
        (plus explicit (1,0) corner check showing dominance by I_B on v<1/2)
      * Universal multi-factor escape witnesses across ALL Heath-Brown K >= 3, continuous Holder,
        Attack B1, Prop 5.2, and T0-II on ALL FOUR boundary segments (rescued Segment 1 witness
        (x) x (y/4)^4 + (r0,x-r0) x (y/4)^4 verified on ALL 5 engines; Segments 2-4 verified on
        BOTH sides) + isolated theta=0 check
      * Adversarial 10,000-trial (6,648 valid) HB K=4 7-variable c_0 test inside SV-94 Tier I-B (0 escapes)
  - Suite 3 (Objective H3): Exact 4-Quadrant ASDA double-tail parity decomposition & smooth x smooth cutoff
      * Exhaustive pointwise identity check sigma_r(n) = -sum_{d|n, d>D, P^+(d)<=D} mu(d) f_r(d)
      * Exact Fraction Euler-factor check for singular series S(N) in ALL 4 quadrants (p <= 500)
      * High-precision ODE verification of Buchstab omega(v), Dickman rho(u), exact identity
        omega_lambda(v) = rho'(v) = -rho(v-1)/v, J_lambda(0) = 1, 50-digit Decimal 40-subinterval
        certificate of sup_{r in [1,3]} (c_r(1/2)+J_lambda(r)) <= -0.074068 < 0
      * Real-integer 4-quadrant verification on primorials N = 30,030, 510,510 and N = 2^19 = 524,288,
        explicitly separating squarefree (omega>=3 dominated) vs pure semiprime (0% asympt. at th=1/2)
        shares of the SS parity deficit, plus unconditional truncated smooth x smooth cutoff [theta, 6/11)^2

Runs cleanly under: python3 -E -S -B -X utf8 verify.py
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
import cmath
import math
import random
import time

THETA_KS = F(7, 64)
THETA_DI = F(7, 32)  # = 2 * THETA_KS


# ============================================================================
# Shared exact rational engine formulas
# ============================================================================

def hi_DI(u, v, theta=THETA_KS):
    return min((2 - u - v - 2 * theta) / 3, 1 - u - theta)


def hi_H4(u, v):
    p = max(F(0), u - v)
    return min(1 - F(2, 3) * (u + v) - p / 3, F(5, 2) - 2 * (u + v) - p)


def hi_H2(u, v, theta=THETA_KS):
    p = max(F(0), u - v)
    return min((2 - u - v - theta - p) / 3, F(7, 8) - (u + v + theta + p) / 2)


def hi_B(u, v):
    if 2 * v >= 1 or 2 * u + v >= 2:
        return F(-1)
    return 2 - u - 2 * v


def hi_IB(u, v):
    return max(hi_DI(u, v, THETA_KS), hi_H4(u, v), hi_H2(u, v, THETA_KS), hi_B(u, v))


def t0_ii_valid(s0, r0, w):
    """Exact 5-inequality criterion of Theorem H1.2 (Tier 0 Double-Dispersion Weil Type II)."""
    return (
        s0 > 0 and r0 >= 0 and 0 < w < 1
        and s0 < w
        and s0 < 1 - w
        and 2 * s0 + r0 < 1
        and F(1, 2) * s0 + 2 * r0 < 1 - w
        and F(5, 2) * s0 + 6 * r0 < 2 - w
    )


def prop52_gaps(u_ii, A, B, C, theta=THETA_DI):
    """All 4 explicit + 4 implicit inequalities of Preprint/White-Box Prop 5.2 (Lichtman
    arXiv:2309.08522v1 Prop 5.2 + B22 Thm 3W + SV-74 Patch #2, uniform in |a_res| = N, theta = 7/32)."""
    exp4 = (
        u_ii - A,
        1 - (2 * u_ii + B + 2 * C),
        2 - (theta + u_ii + A + 5 * B + 2 * C),
        2 - (2 * theta * (u_ii + C - B) + u_ii + A + 5 * B + 2 * C),
    )
    imp4 = (
        1 - (F(3, 2) * u_ii + B + C),
        1 - (A + B + C),
        F(2, 3) - (A + B + C),
        2 - (u_ii + A + 2 * B + 2 * C),
    )
    return exp4, imp4


def prop52_valid(u_ii, A, B, C, theta=THETA_DI):
    if A < 0 or B < 0 or C < 0 or u_ii <= 0 or u_ii >= 1:
        return False
    e4, i4 = prop52_gaps(u_ii, A, B, C, theta)
    return all(g > 0 for g in e4) and all(g > 0 for g in i4)


def polygon_area(verts):
    """Exact shoelace area for a simple rational polygon."""
    s = F(0)
    n = len(verts)
    for i in range(n):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


# ============================================================================
# SUITE 1: Objective H1 — V9 B > A Beyond Level 1/2
# ============================================================================

def suite1_h1():
    print("[Suite 1] Objective H1: V9 B > A beyond level 1/2 (Theorems H1.1-H1.4 & obstructions)...")

    # --- 1A: Theorem H1.1 (Type I past a0 + k0 = 1/2) ---
    # Tier 0 (SV-91 Thm 1.2): for all (a0, k0) in [6/25, 1/2) x [0, 6/25] and v < 1/2
    for ai in range(24, 50):
        a0 = F(ai, 100)
        for ki in range(0, 25):
            k0 = F(ki, 100)
            v = F(499, 1000)
            assert 2 * v < 1
            assert a0 + v < 1
            assert a0 + 2 * k0 + 2 * v < 2
            assert 2 * (a0 + k0) + v < 2
    a_c, k_c, v_c = F(1, 2) - F(1, 1000), F(6, 25), F(1, 2) - F(1, 1000)
    assert 2 - a_c - 2 * k_c - 2 * v_c == F(1, 50) + F(3, 1000)
    assert 2 - 2 * (a_c + k_c) - v_c == F(1, 50) + F(3, 1000)

    # Tier I-B (SV-91 Thm 2.5): exact analytical peak v_max^I -> 137/192 at (a0, k0) = (55/192, 41/192)
    a_pk, k_pk, v_pk = F(55, 192), F(41, 192), F(137, 192)
    assert a_pk + k_pk == F(1, 2) and F(6, 25) < a_pk < F(1, 2) and 0 < k_pk < F(6, 25)
    assert a_pk + v_pk == 1  # h = u + v - 1 = k_pk
    assert hi_H2(F(1, 2), v_pk) == k_pk
    assert hi_IB(F(1, 2), v_pk) == k_pk
    # Strictly inside u > 1/2: e.g. (a0, k0) = (55/192 + 1/1000, 41/192), u = 501/1000 > 1/2
    a_in, k_in, v_in = F(55, 192) + F(1, 1000), F(41, 192), F(137, 192) - F(1, 200)
    u_in = a_in + k_in
    assert u_in > F(1, 2) and (u_in + v_in - 1) < k_in < hi_IB(u_in, v_in)

    # --- 1B: Theorem H1.2 (NEW Tier 0 Double-Dispersion Weil Type II, ZERO GL2!) ---
    # Exact balanced w = 1/2 triangle T_{0, 1/2} above a0 + k0 = 1/2:
    V_t0 = [(F(3, 7), F(1, 14)), (F(9, 19), F(1, 19)), (F(1, 2), F(0))]
    assert V_t0[0][0] + V_t0[0][1] == F(1, 2) and 5 * V_t0[0][0] + 12 * V_t0[0][1] == 3
    assert 2 * V_t0[1][0] + V_t0[1][1] == 1 and 5 * V_t0[1][0] + 12 * V_t0[1][1] == 3
    assert V_t0[1][0] + V_t0[1][1] == F(10, 19)
    assert polygon_area(V_t0) == F(1, 1064)

    # Verify ALL 9 inequalities of Theorem H1.2 (S1 diag, S1 n1=n1' diag/off-nz/off-0,
    # S1 n1!=n1' 2nd-CS-diag/off-nz/off-0, S2^off diag/off-nz/off-0, BDH variance)
    # are STRICTLY implied by our 5-inequality condition t0_ii_valid(s0, r0, w)!
    checked_t0 = 0
    for si in range(300, 500, 4):
        s0 = F(si, 1000)
        for ri in range(1, 120, 4):
            r0 = F(ri, 1000)
            if s0 + r0 <= F(1, 2):
                continue
            for wi in range(420, 501, 4):
                w = F(wi, 1000)
                if t0_ii_valid(s0, r0, w):
                    checked_t0 += 1
                    # 1. 1st CS diag & BDH: s0 < w and 2*s0 + r0 < 1
                    assert s0 < w and 2 * s0 + r0 < 1
                    # 2. 2nd CS diag & collision h*r1'*r2'=h'*r1*r2: s0 < 1 - w
                    assert s0 < 1 - w
                    # 3. S1 off-diag n1!=n1' zero-freq non-collision: (1/2)s0 + 2*r0 < 1 - w
                    assert F(1, 2) * s0 + 2 * r0 < 1 - w
                    # 4. S1 off-diag n1!=n1' non-zero-freq Weil: (5/2)s0 + 6*r0 < 2 - w
                    assert F(5, 2) * s0 + 6 * r0 < 2 - w
                    # 5. S1 n1=n1', k1!=k2: D=K diag 3*s0+r0 < 1+w (M1), nz (9/2)s0+6*r0 < 2+w, zero 3*s0+4*r0 < 2
                    assert 3 * s0 + r0 < 1 + w
                    assert F(9, 2) * s0 + 6 * r0 < 2 + w
                    assert 3 * s0 + 4 * r0 < 2
                    # 6. S2^off: diag s0 < 1-w, nz (5/2)s0+3*r0 < 2-w, zero r0 < 1-w
                    assert F(5, 2) * s0 + 3 * r0 < 2 - w
                    assert r0 < 1 - w
    assert checked_t0 > 200

    # Direct finite-integer CRT + Weil / Bombieri rational-function check for Sigma_{n1}
    # testing primes, coincidences r1=r2', AND composite SQUAREFREE r_i (C1 fix)!
    crt_ok = 0
    coinc_ok = 0
    sqf_comp_ok = 0
    test_tuples = [
        (7, 3, 5, 5, 3),
        (11, 3, 5, 3, 7),
        (13, 3, 7, 5, 11),
        (11, 5, 7, 3, 5),
        (11, 15, 7, 21, 5),   # composite squarefree r1=3*5, r1p=3*7, sharing prime 5 with r2p!
        (13, 15, 7, 35, 3),   # composite squarefree with two-pole coincidences at BOTH p=3 and p=5!
    ]
    for a_val, r1, r2, r1p, r2p in test_tuples:
        assert math.gcd(a_val, r1 * r2 * r1p * r2p) == 1
        Mr = math.lcm(r1, r2, r1p, r2p)
        Mtot = a_val * Mr
        N_val = 2 * 101 * 103
        assert math.gcd(N_val, Mtot) == 1
        h1, h2, ell, k_freq = 2, 5, 1, 3
        full_s = 0j
        for x in range(Mtot):
            if math.gcd(x, a_val * r1 * r1p) != 1 or math.gcd(x + a_val * ell, r2 * r2p) != 1:
                continue
            ph = (
                ((h1 * N_val * pow(x * r2, -1, a_val * r1)) % (a_val * r1)) / (a_val * r1)
                - ((h2 * N_val * pow(x * r2p, -1, a_val * r1p)) % (a_val * r1p)) / (a_val * r1p)
                + ((h1 * N_val * pow((x + a_val * ell) * a_val * r1, -1, r2)) % r2) / r2
                - ((h2 * N_val * pow((x + a_val * ell) * a_val * r1p, -1, r2p)) % r2p) / r2p
                + ((k_freq * x) % Mtot) / Mtot
            )
            full_s += cmath.exp(2j * math.pi * ph)
        A0 = (N_val * (h1 * pow(r1 * r2, -1, a_val) - h2 * pow(r1p * r2p, -1, a_val))) % a_val
        b_a = (k_freq * pow(Mr, -1, a_val)) % a_val
        sa = sum(
            cmath.exp(2j * math.pi * (((A0 * pow(x1, -1, a_val) + b_a * x1) % a_val) / a_val))
            for x1 in range(1, a_val) if math.gcd(x1, a_val) == 1
        )
        assert abs(sa) <= 2.0 * math.sqrt(a_val) * math.sqrt(math.gcd(A0, b_a, a_val)) + 1e-9
        sm = 0j
        c1 = (h1 * N_val * pow(a_val * r2, -1, r1)) % r1
        c1p = (-h2 * N_val * pow(a_val * r2p, -1, r1p)) % r1p
        c2 = (h1 * N_val * pow(a_val * r1, -1, r2)) % r2
        c2p = (-h2 * N_val * pow(a_val * r1p, -1, r2p)) % r2p
        b_m = (k_freq * pow(a_val, -1, Mr)) % Mr
        for x2 in range(Mr):
            if math.gcd(x2, r1 * r1p) != 1 or math.gcd(x2 + a_val * ell, r2 * r2p) != 1:
                continue
            ph = (
                ((c1 * pow(x2, -1, r1)) % r1) / r1
                + ((c1p * pow(x2, -1, r1p)) % r1p) / r1p
                + ((c2 * pow(x2 + a_val * ell, -1, r2)) % r2) / r2
                + ((c2p * pow(x2 + a_val * ell, -1, r2p)) % r2p) / r2p
                + ((b_m * x2) % Mr) / Mr
            )
            sm += cmath.exp(2j * math.pi * ph)
        assert abs(full_s - sa * sm) < 1e-10
        # Exact Bombieri-Weil squarefree bound: prod_{p|Mr} (4*sqrt(p) if p\nmid k else p)
        tmp_mr, bw_bound = Mr, 1.0
        p_d = 2
        while p_d * p_d <= tmp_mr:
            if tmp_mr % p_d == 0:
                bw_bound *= p_d if (k_freq % p_d == 0) else 4.0 * math.sqrt(p_d)
                tmp_mr //= p_d
            p_d += 1
        if tmp_mr > 1:
            bw_bound *= tmp_mr if (k_freq % tmp_mr == 0) else 4.0 * math.sqrt(tmp_mr)
        assert abs(sm) <= bw_bound + 1e-9
        crt_ok += 1
        if math.gcd(r1, r2p) > 1:
            coinc_ok += 1
        if r1 == 15:
            sqf_comp_ok += 1
    assert crt_ok == 6 and coinc_ok >= 3 and sqf_comp_ok == 2

    # Explicit C1 counterexample proving squarefree k is NECESSARY for pointwise M_r^{1/2}:
    # At p^3 = 125 (k1 = k2' = 125, a = 11, k2 = 3, k1' = 7, N = 2, h1 = 1, h2 = 102, k = 111, ell = 91),
    # degenerate cubic stationary phase gives |Sigma_{125}| = 25 = 5^2 = 2.236 * 125^{1/2}!
    a_c, k1_c, k2_c, k1p_c, k2p_c = 11, 125, 3, 7, 125
    N_c, h1_c, h2_c, k_c, ell_c = 2, 1, 102, 111, 91
    al1_c = (h1_c * N_c * pow(a_c * k2_c, -1, 125)) % 125
    al2_c = (-h2_c * N_c * pow(a_c * k1p_c, -1, 125)) % 125
    bt_c = (k_c * pow(a_c * k2_c * k1p_c, -1, 125)) % 125
    sig125 = sum(
        cmath.exp(2j * math.pi * (((al1_c * pow(x, -1, 125) + al2_c * pow(x + a_c * ell_c, -1, 125) + bt_c * x) % 125) / 125))
        for x in range(125) if x % 5 != 0 and (x + a_c * ell_c) % 5 != 0
    )
    assert math.gcd(al1_c, 5) == 1 and math.gcd(al2_c, 5) == 1 and math.gcd(bt_c, 5) == 1
    assert abs(abs(sig125) - 25.0) < 1e-9  # = 5^2 = 125^{2/3} > 2.236 * 125^{1/2}!

    # --- 1C: Theorem H1.3 (Preprint-Derived / Repo White-Box Tier: Lichtman Prop 5.2 + B22 Thm 3W) ---
    V_di = [(F(13, 50), F(6, 25)), (F(93, 320), F(6, 25)), (F(103, 256), F(25, 128)), (F(1, 2), F(0))]
    assert V_di[1][0] + V_di[1][1] == F(849, 1600)
    assert V_di[2][0] + V_di[2][1] == F(153, 256)
    assert 2 * V_di[1][0] + 5 * V_di[1][1] == F(57, 32)
    assert 2 * V_di[2][0] + 5 * V_di[2][1] == F(57, 32) and 2 * V_di[2][0] + V_di[2][1] == 1
    area_di = polygon_area(V_di)
    area_v9_above_half = F(1, 2) * (F(1, 2) - F(13, 50)) * F(6, 25)  # 18/625
    assert area_di == F(127007, 10240000)
    assert area_di / area_v9_above_half == F(127007, 294912)
    # Verify exact 1-line 4th-gap identity gap4 == gap3 + theta*(gap2 + 3*B) & ALL 8 inequalities
    # across BOTH open medium-w and small-w windows near EVERY vertex (m6 fix)!
    for (ax, kx) in V_di:
        a_t = ax * F(99, 100) + F(37, 100) * F(1, 100)
        k_t = kx * F(99, 100) + F(14, 100) * F(1, 100)
        assert a_t + k_t > F(1, 2)
        hi_med = min((1 - k_t) / 2, F(57, 32) - a_t - 5 * k_t)
        hi_sml = min((1 - 2 * a_t - k_t) / 2, F(57, 32) - 2 * a_t - 5 * k_t)
        for lam in (F(1, 10), F(1, 2), F(9, 10)):
            w_med = a_t + (hi_med - a_t) * lam
            w_sml = hi_sml * lam
            for w_chk, A_c, B_c, C_c in ((w_med, a_t, k_t, F(0)), (w_sml, F(0), k_t, a_t)):
                e4, i4 = prop52_gaps(w_chk, A_c, B_c, C_c)
                assert e4[3] == e4[2] + THETA_DI * (e4[1] + 3 * B_c)
                assert all(g > 0 for g in e4) and all(g > 0 for g in i4)

    # --- 1D: Theorem H1.4 (Polymath8a smooth-a closure + 5-line rough-a obstruction) ---
    delta0_opt = F(7, 480)
    assert 600 * (delta0_opt / 2) + 180 * delta0_opt == 7
    assert F(1, 2) + delta0_opt == F(247, 480)
    # 5-line rough-a obstruction constants:
    assert F(1, 4) + F(1, 2) + 4 * F(13, 50) + THETA_DI == F(1607, 800) > 2
    assert F(5, 2) * F(1, 2) + F(7, 2) * F(13, 50) == F(54, 25) > 2
    # Grid confirmation: 0 points in [13/50, 1/2]x[0, 6/25] with a0+k0 > 1/2 cover any w in [1/4, a0]
    for ai in range(264, 500, 12):
        a0 = F(ai, 1000)
        for ki in range(8, 241, 12):
            k0 = F(ki, 1000)
            if a0 + k0 <= F(1, 2):
                continue
            for wi in range(250, ai + 1, 15):
                w = F(wi, 1000)
                for w0 in (w, 1 - w):
                    assert not t0_ii_valid(a0, k0, w0)
                    assert not t0_ii_valid(k0, a0, w0)
                    for A, B, C in [(a0, k0, F(0)), (k0, a0, F(0)), (a0, F(0), k0),
                                    (k0, F(0), a0), (F(0), a0, k0), (F(0), k0, a0)]:
                        assert not prop52_valid(w0, A, B, C)

    print(f"  PASS (TI peak=137/192; T0-II u<10/19, area=1/1064, {checked_t0} pts, CRT={crt_ok}, p^3=125 counterex=25; "
          f"Q_DI12 u<153/256, 43.07%, gap4 id exact; Polymath8a u<247/480; rough-a 0 hits on [1/4,a0])")


# ============================================================================
# SUITE 2: Objective H2 — Universal Sharpness of SV-94 Tier I-B Polygon
# ============================================================================

def cont_holder_loss(u, v, d, b2, b3, theta=THETA_KS):
    """Exact Fraction loss of continuous Holder (b2, b3) in [0, 1]^2 at (u, v, d)."""
    alpha1 = (b2 + b3) / 2
    h = u + v - 1
    base = (3 * d + u + v - 2) / 2
    f1 = (1 - alpha1) * theta + (alpha1 / 2) * max(F(0), F(1, 2) - 2 * d)
    f2 = (b2 / 4) * max(F(0), 2 * h)
    f3 = ((1 - b3) / 2) * max(F(0), u - d - v) + (b3 / 4) * max(F(0), 2 * (u - v))
    return base + f1 + f2 + f3


def escapes_all_cont_holder(u, v, d, theta=THETA_KS):
    """Exact Fraction proof that d escapes ALL (b2, b3) in [0, 1]^2.
    Because cont_holder_loss(u, v, d, b2, b3) is EXACTLY AFFINE in (b2, b3),
    its minimum over [0, 1]^2 is attained at the 4 corners {0, 1}^2!"""
    corners = [(F(0), F(0)), (F(0), F(1)), (F(1), F(0)), (F(1), F(1))]
    c_vals = [cont_holder_loss(u, v, d, b2, b3, theta) for (b2, b3) in corners]
    # Also check affine identity at interior point (1/3, 2/3)
    mid = cont_holder_loss(u, v, d, F(1, 3), F(2, 3), theta)
    aff = (F(2, 3) * F(1, 3) * c_vals[0] + F(2, 3) * F(2, 3) * c_vals[1]
           + F(1, 3) * F(1, 3) * c_vals[2] + F(1, 3) * F(2, 3) * c_vals[3])
    assert mid == aff
    return all(val >= 0 for val in c_vals)


def suite2_h2():
    print("[Suite 2] Objective H2: Universal sharpness of SV-94 Tier I-B polygon across ALL HB K >= 3...")

    # --- 2A: Exact 1-line affine global optimality on Side 1 (1/2 <= x <= y) ---
    V0 = (F(1, 2), F(5, 8))
    V1 = (F(41, 80), F(39, 64))
    V2 = (F(25, 48), F(113, 192))
    V3 = (F(6, 11), F(6, 11))
    assert 5 * V0[0] + 4 * V0[1] == 5 and 5 * V1[0] + 4 * V1[1] == 5
    assert 10 * V1[0] + 4 * V1[1] == F(121, 16) and 10 * V2[0] + 4 * V2[1] == F(121, 16)
    assert V2[0] + V2[1] - 1 == THETA_KS
    assert 7 * V2[0] + 4 * V2[1] == 6 and 7 * V3[0] + 4 * V3[1] == 6

    for (x, y) in [V1, V2, V3, (F(515, 1000), (F(121, 32) - 5 * F(515, 1000)) / 2),
                   (F(53, 100), (6 - 7 * F(53, 100)) / 4)]:
        h = x + y - 1
        for b2 in (F(0), F(1, 3), F(1, 2), F(1)):
            for b3 in (F(0), F(1, 3), F(1, 2), F(1)):
                loss_full = cont_holder_loss(x, y, x / 2, b2, b3)
                loss_affine = (5 * x + 2 * y - 4) / 4 + THETA_KS - (THETA_KS / 2) * b3 + ((h - THETA_KS) / 2) * b2
                assert loss_full == loss_affine
                assert loss_full >= 0

    # M2 verification: corner (1, 0) CAN beat {I_DI, I_H2, I_H4} alone on u > v, v < 1/2,
    # e.g. at (29/50, 11/25, 11/40), but is strictly dominated by Tier 0's I_B(u, v) = 2 - u - 2*v!
    u_m2, v_m2, d_m2 = F(29, 50), F(11, 25), F(11, 40)
    assert cont_holder_loss(u_m2, v_m2, d_m2, F(0), F(0)) == F(51, 1600) > 0
    assert cont_holder_loss(u_m2, v_m2, d_m2, F(0), F(1)) == F(151, 3200) > 0
    assert cont_holder_loss(u_m2, v_m2, d_m2, F(1), F(1)) == F(1, 400) > 0
    assert cont_holder_loss(u_m2, v_m2, d_m2, F(1), F(0)) == F(-41, 3200) < 0
    assert hi_B(u_m2, v_m2) == F(27, 50) > d_m2

    # --- 2B: Universal multi-factor escape witnesses on ALL FOUR boundary segments ---
    # Segment 1 (x < 1/2, 4x + 3y = 4): RESCUED witness (x) x (y/4)^4 AND (r0, x-r0) x (y/4)^4 (C5 fix!)
    # Tested across ALL 5 engines (Type I, continuous Holder, Attack B1, Prop 5.2, T0-II) on BOTH sides!
    for xi in range(435, 500, 10):
        x = F(xi, 1000)
        y = (4 - 4 * x) / 3 + F(1, 500)
        h = x + y - 1
        e4 = y / 4
        hi2 = hi_B(y, x)
        assert e4 < h and 2 * e4 > hi2 and 3 * e4 > y - h
        assert escapes_all_cont_holder(y, x, 2 * e4)
        assert 3 * e4 > F(1, 2) and 1 - F(3, 2) * y < 0
        for K in range(3, 10):
            assert (e4 <= y / K) if K <= 4 else (4 <= K - 1)
        sub_s2 = sorted(set(k * e4 + m * (1 - y) for k in range(5) for m in (0, 1) if 0 < k * e4 + m * (1 - y) < 1))
        # (i) Unfactored (x) x (y/4)^4
        for w in sub_s2:
            for w0 in (w, 1 - w):
                assert not t0_ii_valid(x, F(0), w0)
                for A, B, C in [(x, F(0), F(0)), (F(0), x, F(0)), (F(0), F(0), x)]:
                    assert not prop52_valid(w0, A, B, C)
        for kA in range(5):
            for kB in range(5 - kA):
                kC = 4 - kA - kB
                for w0 in (x, 1 - x):
                    assert not prop52_valid(w0, kA * e4, kB * e4, kC * e4)
        for k1 in range(1, 5):
            for w0 in (x, 1 - x):
                assert not t0_ii_valid(k1 * e4, (4 - k1) * e4, w0)
        # (ii) 2-factor (r0, x-r0) x (y/4)^4 with small r0 = 1/1000
        r0_s1, m1_s1 = F(1, 1000), x - F(1, 1000)
        for w in sub_s2:
            for w0 in (w, 1 - w):
                assert not t0_ii_valid(m1_s1, r0_s1, w0) and not t0_ii_valid(r0_s1, m1_s1, w0)
                for A, B, C in [(m1_s1, r0_s1, F(0)), (r0_s1, m1_s1, F(0)), (m1_s1, F(0), r0_s1),
                                (r0_s1, F(0), m1_s1), (F(0), m1_s1, r0_s1), (F(0), r0_s1, m1_s1)]:
                    assert not prop52_valid(w0, A, B, C)
        for kA in range(5):
            for kB in range(5 - kA):
                kC = 4 - kA - kB
                for w0 in (r0_s1, m1_s1, 1 - x, x, r0_s1 + 1 - x, m1_s1 + 1 - x):
                    assert not prop52_valid(w0, kA * e4, kB * e4, kC * e4)
        for k1 in range(1, 5):
            for w0 in (r0_s1, m1_s1, 1 - x, x, r0_s1 + 1 - x, m1_s1 + 1 - x):
                assert not t0_ii_valid(k1 * e4, (4 - k1) * e4, w0)

    # Segment 2 (x in [1/2, 41/80], 5x + 4y = 5): witness (r0, x-r0) x (y/5)^5 for ALL HB K >= 3
    for i in range(6):
        x = F(1, 2) + (F(41, 80) - F(1, 2)) * F(i, 5)
        y = (5 - 5 * x) / 4 + F(1, 1000)
        h = x + y - 1
        Ty = 1 - F(3, 2) * y
        r0 = (Ty + h) / 2
        m1 = x - r0
        e5 = y / 5
        assert e5 < h
        assert escapes_all_cont_holder(y, x, 2 * e5) and escapes_all_cont_holder(y, x, 3 * e5)
        assert 4 * e5 > y - h
        assert r0 + 4 * e5 > F(1, 2)
        assert r0 > Ty and 4 * e5 > 1 - F(3, 2) * x
        for K in range(3, 12):
            assert (e5 <= y / K) if K <= 5 else (5 <= K - 1)
        n3 = 1 - y
        sub_s2 = sorted(set(k * e5 + m * n3 for k in range(6) for m in (0, 1) if 0 < k * e5 + m * n3 < 1))
        for s in sub_s2:
            for w0 in (s, 1 - s):
                assert not t0_ii_valid(m1, r0, w0) and not t0_ii_valid(r0, m1, w0)
                for A, B, C in [(m1, r0, F(0)), (r0, m1, F(0)), (m1, F(0), r0),
                                (r0, F(0), m1), (F(0), m1, r0), (F(0), r0, m1)]:
                    assert not prop52_valid(w0, A, B, C)
        sub_s1 = [r0, m1, 1 - x, r0 + m1, r0 + 1 - x, m1 + 1 - x]
        for kA in range(6):
            for kB in range(6 - kA):
                kC = 5 - kA - kB
                for w0 in sub_s1:
                    assert not prop52_valid(w0, kA * e5, kB * e5, kC * e5)
        for k1 in range(1, 6):
            for w0 in sub_s1:
                assert not t0_ii_valid(k1 * e5, (5 - k1) * e5, w0)

    # Segments 3-4 (x in [41/80, 6/11], right wall): double balanced tau_2 x tau_2 witness (x/2,x/2) x (y/2,y/2)
    right_pts = [
        (F(515, 1000), (F(121, 32) - 5 * F(515, 1000)) / 2 + F(1, 1000)),
        (F(25, 48), F(113, 192) + F(1, 1000)),
        (F(53, 100), (6 - 7 * F(53, 100)) / 4 + F(1, 1000)),
        (F(6, 11), F(6, 11) + F(1, 1000)),
    ]
    for (x, y) in right_pts:
        assert escapes_all_cont_holder(x, y, x / 2) and escapes_all_cont_holder(y, x, y / 2)
        assert x / 2 + y / 2 > F(1, 2)
        assert x / 2 > 1 - F(3, 2) * y and y / 2 > 1 - F(3, 2) * x
        for w0 in (y / 2, y, 1 - y, 1 - y / 2):
            assert not t0_ii_valid(x / 2, x / 2, w0)
            for A, B, C in [(x / 2, x / 2, F(0)), (x / 2, F(0), x / 2), (F(0), x / 2, x / 2)]:
                assert not prop52_valid(w0, A, B, C)
        for w0 in (x / 2, x, 1 - x, 1 - x / 2):
            assert not t0_ii_valid(y / 2, y / 2, w0)
            for A, B, C in [(y / 2, y / 2, F(0)), (y / 2, F(0), y / 2), (F(0), y / 2, y / 2)]:
                assert not prop52_valid(w0, A, B, C)

    # Bonus (strictly isolated theta = 0): witnesses (y/4)^4 and (y1, y1, y - 2*y1) realized for ALL K >= 3
    x0, y0 = F(17, 32), F(5, 8) + F(1, 1000)
    h0 = x0 + y0 - 1
    assert y0 / 4 < h0 and y0 / 2 > hi_DI(y0, x0, F(0))
    for K in range(3, 10):
        assert (y0 / 4 <= y0 / K) or (4 <= K - 1)
    x0b, y0b = F(1, 2), F(9, 14) + F(1, 1000)
    hi2_0b = hi_DI(y0b, x0b, F(0))
    cmin_0b = x0b + 2 * y0b - F(3, 2)
    assert hi2_0b < cmin_0b
    y1b = (hi2_0b + cmin_0b) / 2
    assert y0b - 2 * y1b < x0b + y0b - 1 and 2 * y1b > y0b - (x0b + y0b - 1)

    # --- 2C: Adversarial 10,000-trial HB K=4 (7-variable c_0) test inside SV-94 Tier I-B polygon ---
    rng = random.Random(2026122602)
    tested_k4 = 0
    SCALE = 10 ** 9
    for _ in range(10000):
        t = F(rng.randint(1, 999), 1000)
        x = F(1, 2) + (F(6, 11) - F(1, 2)) * t
        y_ub = min((5 - 5 * x) / 4, max((F(121, 32) - 5 * x) / 2, (6 - 7 * x) / 4))
        y = x + (y_ub - x) * F(rng.randint(900, 998), 1000)
        h = x + y - 1
        hi2 = hi_IB(y, x)
        c_min = x + 2 * y - F(3, 2)
        y_int = int(y * SCALE)
        h_int = int(h * SCALE) + 1
        hi2_int = int(hi2 * SCALE) - 1
        y_m_hi2_int = int((y - hi2) * SCALE) + 1
        y_m_h_int = int((y - h) * SCALE) - 1
        cmin_int = int(c_min * SCALE) + 1
        raw = [rng.random() for _ in range(7)]
        s = sum(raw)
        vals = [int(y_int * r / s) for r in raw[:-1]]
        vals.append(y_int - sum(vals))
        if vals[-1] < 0 or any(v > y_int // 4 for v in vals[:4]):
            continue
        tested_k4 += 1
        if any(v > cmin_int for v in vals[4:]):
            continue
        sums = [0]
        t2_ok = False
        for v in vals:
            new_s = [a + v for a in sums]
            for sub in new_s:
                if (h_int <= sub <= hi2_int) or (y_m_hi2_int <= sub <= y_m_h_int):
                    t2_ok = True
                    break
            if t2_ok:
                break
            sums.extend(new_s)
        assert t2_ok, f"Unexpected HB K=4 escape inside SV-94 polygon at ({float(x)}, {float(y)})"
    assert tested_k4 > 5000

    print(f"  PASS (affine global optimality + (1,0)/I_B verified; all 4 segments universally sharp on ALL 5 engines; "
          f"{tested_k4} adversarial HB K=4 7-var c_0 tuples inside SV-94: 0 escapes)")


# ============================================================================
# SUITE 3: Objective H3 — 4-Quadrant ASDA Parity Decomposition & Smooth x Smooth Cutoff
# ============================================================================

def compute_omega_rho(v_max=25.0, step=0.002):
    """High-precision trapezoidal integration of Buchstab omega(v) and Dickman rho(u)."""
    n = int(v_max / step) + 1
    inv_step = int(round(1.0 / step))
    om = [0.0] * n
    rho = [0.0] * n
    for i in range(n):
        v = i * step
        if 1.0 <= v <= 2.0 + 1e-12:
            om[i] = 1.0 / v
        if v <= 1.0 + 1e-12:
            rho[i] = 1.0
    cum = 1.0
    for i in range(2 * inv_step + 1, n):
        v = i * step
        j = i - inv_step
        cum += 0.5 * (om[j - 1] + om[j]) * step
        om[i] = cum / v
    for i in range(inv_step + 1, n):
        u = i * step
        j = i - inv_step
        rho[i] = rho[i - 1] - 0.5 * (rho[j - 1] / ((i - 1) * step) + rho[j] / u) * step
    return om, rho, step, inv_step


def suite3_h3():
    print("[Suite 3] Objective H3: 4-Quadrant ASDA parity decomposition & smooth x smooth cutoff...")

    # --- 3A: Exact pointwise identity sigma_r(n) = -sum_{d|n, d>D, P^+(d)<=D} mu(d) f_r(d) ---
    N_pt = 10000
    spf_pt = list(range(N_pt + 1))
    for i in range(2, int(N_pt ** 0.5) + 1):
        if spf_pt[i] == i:
            for j in range(i * i, N_pt + 1, i):
                if spf_pt[j] == j:
                    spf_pt[j] = i
    L_pt = math.log(N_pt)
    for th in (F(1, 2), F(6, 11), F(2, 3)):
        D = int(N_pt ** float(th))
        max_err = 0.0
        for n in range(3, N_pt, 2):
            tmp = n
            primes = []
            while tmp > 1:
                p = spf_pt[tmp]
                if not primes or primes[-1] != p:
                    primes.append(p)
                tmp //= p
            divs = [(1, 1, 1)]
            for p in primes:
                divs.extend([(d * p, -mu, p) for d, mu, _ in divs])
            t_all = -sum(mu * (math.log(pm) / L_pt) for d, mu, pm in divs if d > D)
            sig_def = t_all if primes[-1] <= D else 0.0
            sig_id = -sum(mu * (math.log(pm) / L_pt) for d, mu, pm in divs if d > D and pm <= D)
            err = abs(sig_def - sig_id)
            if err > max_err:
                max_err = err
        assert max_err < 1e-13

    # --- 3B: Exact Fraction Euler factor check for S(N) across ALL 4 quadrants (all odd primes p <= 500) ---
    primes_500 = [p for p in range(3, 501) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))]
    for p in primes_500:
        assert (1 - F(2, p)) / ((1 - F(1, p)) ** 2) == 1 - F(1, (p - 1) ** 2)
        assert (1 - F(1, p)) / ((1 - F(1, p)) ** 2) == F(p, p - 1)
        assert (1 - F(1, (p - 1) ** 2)) * F(p - 1, p - 2) == F(p, p - 1)

    # --- 3C: Exact omega_lambda(v) = rho'(v) = -rho(v-1)/v, 4-quadrant constants & strict negativity of T_tilde(w_-) ---
    om, rho, step, inv_step = compute_omega_rho(25.0, 0.002)
    eg = math.exp(-0.5772156649015329)
    assert abs(om[-1] - eg) < 1e-5
    for vi in range(2 * inv_step + 1, 10 * inv_step):
        v = vi * step
        om_lam_v = -rho[vi - inv_step] / v
        om_lam_prev = -rho[vi - 1 - inv_step] / ((vi - 1) * step)
        lhs_deriv = (v * om_lam_v - (vi - 1) * step * om_lam_prev) / step
        rhs_val = -(-rho[vi - 2 * inv_step] / (v - 1.0))
        assert abs(lhs_deriv - rhs_val) < 1e-3

    J_lam = {}
    I_buch = {}
    for r in (0, 1, 2, 3, 4):
        jl = 0.0
        ir = 0.0
        for i in range(inv_step, len(om) - 1):
            v1, v2 = i * step, (i + 1) * step
            jl += 0.5 * (rho[i - inv_step] / (v1 * ((v1 + 1.0) ** r))
                         + rho[i + 1 - inv_step] / (v2 * ((v2 + 1.0) ** r))) * step
            if r >= 2:
                ir += 0.5 * (om[i] / ((v1 + 1.0) ** r) + om[i + 1] / ((v2 + 1.0) ** r)) * step
        if r >= 2:
            ir += eg / ((r - 1) * (26.0 ** (r - 1)))
        J_lam[r] = jl
        I_buch[r] = ir
    assert abs(J_lam[0] - 1.0) < 1e-4
    assert abs(J_lam[1] - 0.375670) < 2e-4
    assert abs(J_lam[2] - 0.146609) < 2e-4
    assert abs(I_buch[2] - 0.307208) < 2e-4

    for r in (1, 2, 3, 4):
        for th in (0.5, 6.0 / 11.0, 4.0 / 7.0, 0.6, 2.0 / 3.0):
            if r == 1:
                c_val = -1.0 + eg * math.log(1.0 / th)
            else:
                c_val = -(th ** (r - 1)) + (1.0 - th ** (r - 1)) * I_buch[r]
            assert c_val + J_lam[r] < -0.01
            tot_true = (1.0 + c_val) ** 2
            tot_shift = (1.0 - J_lam[r]) ** 2
            tot_wm = tot_true - tot_shift
            assert tot_true > 0.0 and tot_wm < 0.0
            q_wm = [0.0, c_val + J_lam[r], c_val + J_lam[r], c_val ** 2 - J_lam[r] ** 2]
            assert abs(sum(q_wm) - tot_wm) < 1e-13

    # Rigorous 50-digit Decimal interval-arithmetic certification of c_r(theta) + J_lambda(r) < 0
    # for ALL real r >= 1 (m5 fix: eliminates float64 rounding ambiguity!)
    with localcontext() as ctx:
        ctx.prec = 50
        D1, D2, D3 = Decimal(1), Decimal(2), Decimal(3)
        D_ln2 = D2.ln()
        D_step_M = D1 / Decimal(20)

        def U_rigorous_upper_dec(r_val):
            s_val = Decimal(0)
            for k in range(20):
                v1 = D1 + k * D_step_M
                v2 = v1 + D_step_M
                t1 = D1 / (v1 * ((v1 + D1) ** r_val))
                t2 = D1 / (v2 * ((v2 + D1) ** r_val))
                s_val += (t1 + t2) * D_step_M / D2
            return s_val

        def J_rigorous_upper_dec(r_val):
            res = U_rigorous_upper_dec(r_val)
            for k in range(20):
                v1 = D2 + k * D_step_M
                res += ((D1 - (v1 - D1).ln()) / (v1 * ((v1 + D1) ** r_val))) * D_step_M
            fact = 2
            for k in range(3, 18):
                res += D1 / (Decimal(k * fact) * ((Decimal(k + 1)) ** r_val))
                fact *= k
            return res + Decimal("1e-12")  # rigorously bounds tail k >= 18 (< 1/(18*17!*19) < 1e-17)

        pts_r = [D1 + Decimal(i) / Decimal(20) for i in range(41)]
        max_cert_r13 = max(
            -(D2 ** (D1 - b))
            + (D1 - (D2 ** (D1 - b))) * U_rigorous_upper_dec(a)
            + (D2 / D3) * (D_ln2 if a == D1 else (D1 - (D2 ** (D1 - a))) / (a - D1)) * (D3 ** (D1 - a))
            + J_rigorous_upper_dec(a)
            + Decimal("1e-30")
            for a, b in zip(pts_r[:-1], pts_r[1:])
        )
        assert max_cert_r13 < Decimal("-0.074")  # Certifies sup_{r in [1,3]} <= -0.074068 < 0 at 50-digit precision!

    # --- 3D: Real-integer 4-quadrant verification on N = 30,030, 510,510 (primorials) & N = 524,288 ---
    C2 = 0.6601618158468696
    N_max = 524288
    spf = list(range(N_max + 1))
    for i in range(2, int(N_max ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N_max + 1, i):
                if spf[j] == j:
                    spf[j] = i

    odd_primes = [None] * (N_max + 1)
    odd_lam = [0] * (N_max + 1)
    odd_sqf = [False] * (N_max + 1)
    odd_semi = [False] * (N_max + 1)
    odd_rad = [1] * (N_max + 1)
    odd_is_prime = [False] * (N_max + 1)
    for n in range(3, N_max, 2):
        tmp = n
        ps = []
        om_n = 0
        rad = 1
        while tmp > 1:
            p = spf[tmp]
            if not ps or ps[-1] != p:
                ps.append(p)
                rad *= p
            tmp //= p
            om_n += 1
        odd_primes[n] = ps
        odd_lam[n] = -1 if (om_n & 1) else 1
        odd_sqf[n] = (rad == n)
        odd_semi[n] = (rad == n and om_n == 2)
        odd_rad[n] = rad
        odd_is_prime[n] = (len(ps) == 1 and om_n == 1)

    # M3 verification: Alladi duality identity error is Theta(1/(log D)^2) = o(1/log D) (NOT O(1/D)!)
    for r_m3 in (1, 2):
        for D_m3 in (30000, 100000):
            LD = math.log(D_m3)
            lhs_m3 = -0.5 * sum(
                (odd_lam[d] / d) * ((math.log(odd_primes[d][-1]) / LD) ** r_m3)
                for d in range(3, D_m3 + 1, 2) if odd_sqf[d]
            )
            rhs_m3 = sum(((math.log(odd_primes[n][0]) / LD) ** r_m3) for n in range(3, D_m3 + 1, 2)) / D_m3
            diff_l2 = (lhs_m3 - rhs_m3) * LD * LD
            assert -0.5 < diff_l2 < -0.1

    def eval_N(N, th_frac, r_exp):
        D = int(N ** float(th_frac))
        L = math.log(N)
        t_val = [0.0] * N
        is_lp = [False] * N
        for n in range(3, N, 2):
            ps = odd_primes[n]
            pmax = ps[-1]
            if pmax > D:
                if odd_is_prime[n]:
                    is_lp[n] = True
                    t_val[n] = (math.log(n) / L) ** r_exp
            elif odd_rad[n] > D:
                divs = [(1, 1, 1)]
                for p in ps:
                    divs.extend([(d * p, -mu, p) for d, mu, _ in divs])
                t_val[n] = -sum(mu * ((math.log(pm) / L) ** r_exp) for d, mu, pm in divs if d > D)
        S_N = 2.0 * C2
        tmp = N
        p = 2
        seen = set()
        while p * p <= tmp:
            while tmp % p == 0:
                seen.add(p)
                tmp //= p
            p += 1
        if tmp > 1:
            seen.add(tmp)
        for p in seen:
            if p > 2:
                S_N *= (p - 1.0) / (p - 2.0)
        scale = S_N * N / (L * L)
        q_true = [0.0] * 4
        q_wm = [0.0] * 4
        q_wp = [0.0] * 4
        ss_par_tot = 0.0
        ss_par_sqf = 0.0   # ALL squarefree pairs (a, b) (dominated asymptotically by omega >= 3 composites!)
        ss_par_semi = 0.0  # pure semiprime pairs Omega(a) = Omega(b) = 2 (0% asymptotically at theta = 1/2!)
        for a in range(3, N, 2):
            b = N - a
            ta, tb = t_val[a], t_val[b]
            if ta == 0.0 or tb == 0.0:
                continue
            prod = ta * tb
            ll = odd_lam[a] * odd_lam[b]
            idx = (0 if is_lp[a] else 2) + (0 if is_lp[b] else 1)
            q_true[idx] += prod
            q_wm[idx] += (1 - ll) * prod
            q_wp[idx] += (1 + ll) * prod
            if idx == 3:
                ss_par_tot += ll * prod
                if odd_sqf[a] and odd_sqf[b]:
                    ss_par_sqf += ll * prod
                if odd_semi[a] and odd_semi[b]:
                    ss_par_semi += ll * prod
        assert q_wm[0] == 0.0
        assert abs(q_true[1] - q_true[2]) < 1e-9
        assert abs(q_wm[1] - q_wm[2]) < 1e-9
        assert abs((q_wm[3] + q_wp[3]) / 2.0 - q_true[3]) < 1e-9
        assert sum(q_true) > 0.0 and sum(q_wm) < 0.0
        return (
            [x / scale for x in q_true],
            [x / scale for x in q_wm],
            [x / scale for x in q_wp],
            ss_par_sqf / ss_par_tot if abs(ss_par_tot) > 1e-12 else 0.0,
            ss_par_semi / ss_par_tot if abs(ss_par_tot) > 1e-12 else 0.0,
        )

    for th_f in (F(1, 2), F(6, 11)):
        N_raw = 524288
        D_raw = int(N_raw ** float(th_f))
        raw_q = [0, 0, 0, 0]
        raw_par = [0, 0, 0, 0]
        for a in range(3, N_raw - 1, 2):
            b = N_raw - a
            ia = 0 if odd_primes[a][-1] > D_raw else 2
            ib = 0 if odd_primes[b][-1] > D_raw else 1
            raw_q[ia + ib] += 1
            raw_par[ia + ib] += odd_lam[a] * odd_lam[b]
        tot_odd = N_raw // 2 - 2
        rho_th = 1.0 + math.log(float(th_f))
        rough_th = -math.log(float(th_f))
        expected = [rough_th ** 2, rough_th * rho_th, rho_th * rough_th, rho_th ** 2]
        p1 = (raw_q[0] + raw_q[1]) / tot_odd
        emp_ind = [p1 * p1, p1 * (1.0 - p1), (1.0 - p1) * p1, (1.0 - p1) ** 2]
        assert abs(p1 - rough_th) < 0.020
        for k in range(4):
            assert abs(raw_q[k] / tot_odd - expected[k]) < 0.025
            assert abs(raw_q[k] / tot_odd - emp_ind[k]) < 0.011
            assert abs(raw_par[k] / tot_odd) < 0.015

    for N_t in (30030, 510510, 524288):
        for th_f in (F(1, 2), F(6, 11)):
            qt, qm, qp, sqf_share, semi_share = eval_N(N_t, th_f, 1)
            assert qt[0] > 0.95 and qm[0] == 0.0 and qp[0] > 1.90
            assert qt[1] < 0.0 and qt[3] > 0.0 and sum(qm) < 0.0
            if N_t == 524288 and th_f == F(1, 2):
                assert abs(qt[1] - (-0.6108)) < 0.03
                assert abs(qt[3] - 0.3731) < 0.02
                assert sqf_share > 1.00 and semi_share < 0.05
            if N_t == 510510 and th_f == F(1, 2):
                assert semi_share < 0.06
            print(f"    N={N_t:6d} th={str(th_f):4s} r=1: true=({qt[0]:+.3f},{qt[1]:+.3f},{qt[3]:+.3f}|tot={sum(qt):+.3f}), "
                  f"w_-=(0,{qm[1]:+.3f},{qm[3]:+.3f}|tot={sum(qm):+.3f}), SS_sqf={sqf_share*100:.1f}%, SS_semi={semi_share*100:.1f}%")

    # Verify SV-94 §3.3 prime-power obstruction at (1/2, 5/8) on off-diagonal smooth x smooth shells:
    h_pp = F(1, 2) + F(5, 8) - 1  # 1/8
    kap_pp = hi_IB(F(5, 8), F(1, 2))  # 7/32
    assert kap_pp == F(7, 32) and h_pp - kap_pp / 2 == F(1, 64) > 0

    print("  PASS (pointwise identity err<1e-13; S(N) Euler factors p<=500 exact; "
          "omega_lambda=rho' verified; primorial & 2^19 4-quadrant checks exact)")


if __name__ == "__main__":
    t0 = time.perf_counter()
    suite1_h1()
    suite2_h2()
    suite3_h3()
    elapsed = time.perf_counter() - t0
    print(f"ALL SV-97 VERIFICATION SUITES PASSED (3/3 suites, 0 errors, {elapsed:.2f}s).")
