#!/usr/bin/env python3
"""Independent Blind Replay & Production Certificate for Wave 22
(`g-ip60-fredholm-pinning-phase-quasilog`).

Pure Python 3 stdlib, zero shared code with Stage-1 verification scripts.
Certifies:
  1. Continuous-theta Fredholm pinning phase diagram (theta_GB, theta_PNT,
     slope, Perron-Frobenius complex root s_1, near-RH expansion, tilted
     barrier phi(L), Phase III equilibrium rho*(theta)).
  2. Exact theta = 1/2 two-sided quasi-logarithmic recursion (c_* = 1/(2 log 2),
     C_lo = C_up = 2, 3rd-order linear constant -2.856624, Construction 3A vs 3B,
     contraction factor kappa(x) < 1, pre-asymptotic crossover scales).
  3. (Z1-L^p(theta)) renormalization, (Z1-L^2(1/2)) power-saving alpha* = 1/sqrt(2),
     exact 3D simplex integral 27*I(S) (full & upper-half), Mertens primorial limit.
  4. Five canonical odd controls {95, 105, 121, 1001, 1019} & small-scale
     brute-force multiplicative-closure full-(M1) DP cross-check (N <= 16384).
  5. Four held-out even targets {340094, 413696, 455532, 4474470} & paired odd
     controls {340091, 413693, 455531, 4474469}:
       - Target P1-P5, Attack §5.1-§5.3 (pigeonhole, capacity floor, w_- == w_evil,
         exact f_flip witness), Invent §6 (Full-(M1) Semi-Cascade vs T3-IP14 vs Reopt_z4).
  6. Four mandatory failure injections (FI-1..FI-4).

Honesty Boundary: Fixed-even binary Goldbach 1+1 and Selberg parity weights
w_- / w_evil remain UNPROVED / UNBROKEN; IP-60 Theorem H7.0 (Pinning != Positivity)
holds across [1/2, theta_GB) and under (Z1-L^2(1/2)).
"""

import argparse
from array import array
from bisect import bisect_left, bisect_right
import cmath
import math
import os
import sys
import time
import tracemalloc


# ---------------------------------------------------------------------------
# Resource telemetry helpers
# ---------------------------------------------------------------------------

def get_vmhwm_mib():
    """Read Linux /proc/self/status VmHWM (peak RSS) in MiB."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    kb = int(line.split()[1])
                    return kb / 1024.0
    except OSError:
        pass
    return -1.0


# ---------------------------------------------------------------------------
# 1. Pure-stdlib 64-point Gauss-Legendre Quadrature & Fredholm Certification
# ---------------------------------------------------------------------------

def build_gauss_legendre(n=64):
    """Compute n-point Gauss-Legendre nodes & weights on [-1, 1] via Newton."""
    xs = [0.0] * n
    ws = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p1 = 1.0
            p2 = 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        xs[i] = -z
        xs[n - 1 - i] = z
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        ws[i] = w
        ws[n - 1 - i] = w
    return xs, ws


GL_X, GL_W = build_gauss_legendre(64)


def phi_real(theta, beta):
    """Evaluate Phi(theta, beta) = int_{1-theta}^{theta} u^(-beta-1)/(1-u) du."""
    a = 1.0 - theta
    b = theta
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    total = 0.0
    for xi, wi in zip(GL_X, GL_W):
        u = mid + half * xi
        total += wi * (u ** (-beta - 1.0)) / (1.0 - u)
    return half * total


def phi_complex(theta, s):
    """Evaluate Phi(theta, s) and dPhi/ds for complex s."""
    a = 1.0 - theta
    b = theta
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    val = 0j
    dval = 0j
    for xi, wi in zip(GL_X, GL_W):
        u = mid + half * xi
        lu = math.log(u)
        term = wi * cmath.exp((-s - 1.0) * lu) / (1.0 - u)
        val += term
        dval += term * (-lu)
    return half * val, half * dval


def phi_int_closed(theta, m):
    """Exact closed form Phi(theta, m) for integer m >= 0."""
    s = 2.0 * math.log(theta / (1.0 - theta))
    for k in range(1, m + 1):
        s += ((1.0 - theta) ** (-k) - theta ** (-k)) / k
    return s


def solve_theta_for_beta(beta, lo=0.5 + 1e-12, hi=0.6666):
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if phi_real(mid, beta) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_beta_star(theta):
    """Unique real root beta*(theta) > 0 of Phi(theta, beta) = 1."""
    if theta <= 0.5:
        return float("inf")
    if phi_real(theta, 0.0) >= 1.0:
        return 0.0
    lo = 0.0
    hi = max(1.0, math.log(1.0 / (theta - 0.5), 2.0))
    while phi_real(theta, hi) < 1.0:
        hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if phi_real(theta, mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def certify_fredholm_and_phase():
    """Certify Section 1: Fredholm thresholds, slope, complex s_1, near-RH,
    tilted barrier, and Phase III equilibrium."""
    # Verify Gauss-Legendre accuracy on polynomial
    gl_err = abs(sum(w * (x ** 20) for x, w in zip(GL_X, GL_W)) - 2.0 / 21.0)
    assert gl_err < 1e-14, f"GL accuracy error {gl_err}"

    # Verify closed-form Phi(theta, m)
    for m in range(6):
        err = abs(phi_real(0.57, float(m)) - phi_int_closed(0.57, m))
        assert err < 1e-13, f"Phi closed-form mismatch m={m}: {err}"

    se = math.sqrt(math.e)
    theta_pnt = se / (1.0 + se)
    assert abs(phi_real(theta_pnt, 0.0) - 1.0) < 1e-14
    assert abs(theta_pnt - 0.6224593312018546) < 1e-14

    theta_gb = solve_theta_for_beta(1.0)
    t_gb = theta_gb / (1.0 - theta_gb)
    assert abs(t_gb - 1.0 / t_gb + 2.0 * math.log(t_gb) - 1.0) < 1e-13
    assert abs(theta_gb - 0.561859931663986) < 1e-12

    theta_m = {m: solve_theta_for_beta(float(m)) for m in range(2, 6)}

    # Exact slope at theta_PNT
    a = 1.0 - theta_pnt
    b = theta_pnt
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    dphi_dbeta = half * sum(
        wi * (-math.log(mid + half * xi)) / ((mid + half * xi) * (1.0 - (mid + half * xi)))
        for xi, wi in zip(GL_X, GL_W)
    )
    dphi_dtheta = 2.0 * ((1.0 + se) ** 2) / se
    slope_pnt = -dphi_dtheta / dphi_dbeta
    fd_slope = (solve_beta_star(theta_pnt - 1e-7) - 0.0) / (-1e-7)
    assert abs(slope_pnt - (-12.0973842595)) < 1e-7
    assert abs(slope_pnt - fd_slope) < 1e-4

    # Perron-Frobenius complex root s_1 at theta_GB and theta = 0.55
    def find_complex_root(theta, s0):
        s = s0
        for _ in range(40):
            f, df = phi_complex(theta, s)
            ds = (f - 1.0) / df
            s -= ds
            if abs(ds) < 1e-14:
                break
        f, _ = phi_complex(theta, s)
        assert abs(f - 1.0) < 1e-12
        return s

    s1_gb = find_complex_root(theta_gb, complex(1.3, 8.9))
    assert abs(s1_gb.real - 1.308129) < 1e-5
    assert abs(s1_gb.imag - 8.942245) < 1e-5
    assert s1_gb.real > 1.0 + 0.30
    # Strict PF inequality |Phi(theta, beta + i*omega)| < Phi(theta, beta)
    for omega in (1.0, 4.0, 8.942245):
        val_c, _ = phi_complex(theta_gb, complex(1.0, omega))
        assert abs(val_c) < phi_real(theta_gb, 1.0) - 1e-4

    # Symmetric near-RH expansion beta*(1/2 + eps)
    near_rh = []
    for eps in (1e-2, 1e-3, 1e-4, 1e-5):
        th_e = 0.5 + eps
        eps_act = th_e - 0.5
        b_exact = solve_beta_star(th_e)
        b0 = math.log(1.0 / eps_act, 2.0) - 3.0
        corr = -(2.0 / (3.0 * math.log(2.0))) * (b0 * b0 + b0 + 2.0) * (eps_act * eps_act)
        ratio = (b_exact - b0) / corr
        near_rh.append((eps, b_exact, b0, ratio))
    assert abs(near_rh[-2][3] - 1.0) < 1e-4, f"near_rh 1e-4 ratio={near_rh[-2][3]}"
    assert abs(near_rh[-1][3] - 1.0) < 1e-4, f"near_rh 1e-5 ratio={near_rh[-1][3]}"

    # Zero-eps-loss tilted barrier phi(L) = exp(-A * log(L)/L) (attack.md §1.3)
    tilted_ok = {}
    for th in (0.52, theta_gb, 0.58, 0.60):
        bstar = solve_beta_star(th)
        B = 2.0 + bstar + 1.0
        c_end = ((1.0 - th) ** (-bstar - 1.0)) / th + (th ** (-bstar - 1.0)) / (1.0 - th)
        A_val = (6.0 * th / (1.0 - th)) * c_end * B
        # Evaluate at large L = 1e6 where delta(x) = B*log(L)/L is tiny
        L = 1e6
        dL = B * math.log(L) / L
        u1 = 1.0 - th - dL
        u2 = th + dL
        phi_L = math.exp(-A_val * math.log(L) / L)
        mid_u = 0.5 * (u1 + u2)
        half_u = 0.5 * (u2 - u1)
        integ = 0.0
        for xi, wi in zip(GL_X, GL_W):
            u = mid_u + half_u * xi
            phi_uL = math.exp(-A_val * math.log(u * L) / (u * L))
            integ += wi * (phi_uL / phi_L) * (u ** (-bstar - 1.0)) / (1.0 - u)
        integ *= half_u
        phi_u2L = math.exp(-A_val * math.log(u2 * L) / (u2 * L))
        kappa_tilde = (
            (1.0 + 1.0 / (2.0 * u1 * L)) * integ
            + (3.0 / (2.0 * (u2 ** (1.0 + bstar)) * (u1 * u1) * L * L)) * (phi_u2L / phi_L)
        )
        margin = (1.0 - kappa_tilde) / (c_end * B * math.log(L) / L)
        assert kappa_tilde < 1.0 and margin > 1.0, f"Tilted barrier failed at th={th}"
        tilted_ok[round(th, 6)] = (kappa_tilde, margin)

    # Phase III equilibrium rho*(theta) = 2 - 1/log(theta/(1-theta)) & FI-2 check
    phase3 = {}
    for th in (0.64, 0.66, 2.0 / 3.0):
        lam = math.log(th / (1.0 - th))
        rho_star = 2.0 - 1.0 / lam
        rho_nodd = 1.0 - 1.0 / (2.0 * lam)
        assert abs(rho_nodd - 0.5 * rho_star) < 1e-15
        deriv = 2.0 - 2.0 * lam
        assert 0.0 < deriv < 1.0
        # Iterate from both 0.005 and 0.90
        r_lo, r_hi = 0.005, 0.90
        r_nodd = 0.10
        for _ in range(250):
            r_lo = lam * r_lo * (2.0 - r_lo)
            r_hi = lam * r_hi * (2.0 - r_hi)
            r_nodd = 2.0 * lam * r_nodd * (1.0 - r_nodd)
        assert abs(r_lo - rho_star) < 1e-12 and abs(r_hi - rho_star) < 1e-12
        assert abs(r_nodd - rho_nodd) < 1e-12
        phase3[round(th, 6)] = (rho_star, rho_nodd, deriv)

    return {
        "theta_pnt": theta_pnt,
        "theta_gb": theta_gb,
        "t_gb": t_gb,
        "theta_m": theta_m,
        "slope_pnt": slope_pnt,
        "fd_slope": fd_slope,
        "s1_gb": s1_gb,
        "near_rh": near_rh,
        "tilted_ok": tilted_ok,
        "phase3": phase3,
    }


# ---------------------------------------------------------------------------
# 2. Exact theta = 1/2 Two-Sided Quasi-Log Recursion Certification
# ---------------------------------------------------------------------------

def certify_quasilog_half():
    ln2 = math.log(2.0)
    c_star = 1.0 / (2.0 * ln2)
    c2_coeff = 2.0 / ln2
    c1_4 = (2.0 + math.log(ln2)) / ln2 + 0.5   # 2.8566237088...
    c1_8 = c1_4 - 1.0                           # 1.8566237088...
    assert abs(c_star - 0.7213475204444817) < 1e-14
    assert abs(c1_4 - 2.8566237088) < 1e-9

    # Target.md §4.2 5-term dyadic recursion check on t in [1000, 2000]
    def asym5(t, a):
        B_a = 0.5 * ln2 + 2.0 - math.log(0.5 * a * ln2)
        lt = math.log(t)
        return (
            0.5 * ln2 * t * t
            - 2.0 * t * lt
            + B_a * t
            + (2.0 / ln2) * lt * lt
            - (1.0 + 2.0 * B_a / ln2) * lt
        )

    drifts = {}
    for a in (8, 4):
        g = 10.0
        vals = []
        for t in range(2, 2001):
            # Solve implicit g_new - g = ln2 * t - log(a * g_new) via 3 Newton steps
            gn = g + ln2 * t - math.log(a * max(g, 1.0))
            for _ in range(5):
                f = gn - g - ln2 * t + math.log(a * gn)
                df = 1.0 + 1.0 / gn
                gn -= f / df
            g = gn
            if t in (1000, 2000):
                vals.append(g - asym5(t, a))
        drift = vals[1] - vals[0]
        assert abs(drift) < 0.25, f"5-term drift too large for a={a}: {drift}"
        drifts[a] = (vals[0], vals[1], drift)

    # Invent.md §3 Construction 3A (fixed polylog B=3, C_lo -> 1) vs
    # Construction 3B (adaptive window W, C_lo -> 2) up to k = 5000
    psi_a = 1.0
    psi_b = 1.0
    B_poly = 3.0
    for k in range(4, 5001):
        u = k * ln2  # log(L) with L = 2^k
        # Construction 3A: psi_A(k) - psi_A(k-1) = u - log(4 * B * u)
        psi_a = psi_a + u - math.log(4.0 * B_poly * u)
        # Construction 3B: log W ~ psi_B(k-1) + 3*u => factor 4 * log W
        psi_b = psi_b + u - math.log(4.0 * (psi_b + 3.0 * u))

    u_end = 5000.0 * ln2
    lu_end = math.log(u_end)
    # In invent.md: log(|P_f Δ P|/N) = -psi - u = -c_* u^2 + (C/ln2) u log u + c_lin u + ...
    # => psi + u = c_* u^2 - (C/ln2) u log u - c_lin u + ...
    # For 3A: c_lin_A = (log(4*B) - 1 - 1.5*ln2)/ln2
    c_lin_3a = (math.log(4.0 * B_poly) - 1.0 - 1.5 * ln2) / ln2
    c_corr_3a = (c_star * u_end * u_end - c_lin_3a * u_end - (psi_a + u_end)) / (u_end * lu_end / ln2)
    # For 3B: c_lin_B = -c1_4 = -(2 + 0.5*ln2 + log(ln2))/ln2
    c_lin_3b = -c1_4
    c_corr_3b = (c_star * u_end * u_end - c_lin_3b * u_end - (psi_b + u_end)) / (u_end * lu_end / ln2)
    assert abs(c_corr_3a - 1.0) < 1e-3, f"3A C_corr={c_corr_3a}"
    assert abs(c_corr_3b - 2.0) < 5e-3, f"3B C_corr={c_corr_3b}"

    # Attack.md §3.1 contraction factor kappa(x) < 1 for u >= 20 and crossover roots
    a0 = (2.0 + math.log(ln2)) / ln2 - 0.5

    def E0_u(u):
        return (u * u) / (2.0 * ln2) - (2.0 / ln2) * u * math.log(u) + a0 * u

    # Check kappa(u) < 1 at u = 20, 50, 100 (gamma = 2)
    kappas = {}
    for u in (20.0, 50.0, 100.0):
        L = math.exp(u)
        E_cur = E0_u(u)
        E_half = E0_u(u - ln2)
        kap = 4.0 * (E_half + 6.0 * u) / L * math.exp(E_cur - E_half)
        assert kap < 1.0, f"Attack §3.1 kappa >= 1 at u={u}: {kap}"
        kappas[int(u)] = kap

    # Crossover root E0(u) = u (Goldbach scale N/L^2)
    lo, hi = 4.0, 10.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if E0_u(mid) < mid:
            lo = mid
        else:
            hi = mid
    u_gb = 0.5 * (lo + hi)
    log10_n_gb = math.exp(u_gb) / math.log(10.0)
    assert abs(u_gb - 5.9379) < 1e-3

    # Leading-vs-2nd-order root u = 4 * log(u)
    lo, hi = 5.0, 15.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid < 4.0 * math.log(mid):
            lo = mid
        else:
            hi = mid
    u_dom = 0.5 * (lo + hi)
    log10_n_dom = math.exp(u_dom) / math.log(10.0)
    assert abs(u_dom - 8.6132) < 1e-3

    return {
        "c_star": c_star,
        "c2_coeff": c2_coeff,
        "c1_4": c1_4,
        "c1_8": c1_8,
        "drifts": drifts,
        "c_corr_3a": c_corr_3a,
        "c_corr_3b": c_corr_3b,
        "kappas": kappas,
        "u_gb": u_gb,
        "log10_n_gb": log10_n_gb,
        "u_dom": u_dom,
        "log10_n_dom": log10_n_dom,
    }


# ---------------------------------------------------------------------------
# 3. (Z1-L^p), alpha* = 1/sqrt(2), 3D Simplex 27*I(S), Mertens Primorial
# ---------------------------------------------------------------------------

def certify_lp_simplex_mertens(theta_gb, theta_pnt):
    # (Z1-L^p) renormalization at p = 2
    p = 2.0
    theta_qlog_2 = 0.5 + 1.0 / (2.0 * p)
    theta_gb_2 = (1.0 + (p - 1.0) * theta_gb) / p
    theta_pnt_2 = (1.0 + (p - 1.0) * theta_pnt) / p
    assert abs((p * theta_gb_2 - 1.0) / (p - 1.0) - theta_gb) < 1e-14

    # (Z1-L^2(1/2)) sharp power-saving exponent alpha* = 1/sqrt(2)
    alpha_star = 1.0 / math.sqrt(2.0)
    gamma_star = alpha_star / (1.0 + alpha_star)
    assert abs(gamma_star - (math.sqrt(2.0) - 1.0)) < 1e-15
    assert gamma_star > 1.0 / 3.0
    assert abs(0.5 * (1.0 + gamma_star) - alpha_star) < 1e-15
    assert abs(0.5 * (1.0 + alpha_star * (1.0 - gamma_star)) - alpha_star) < 1e-15
    # Matching bipartite construction balance
    assert abs(alpha_star * (1.0 - gamma_star) - gamma_star) < 1e-15
    assert abs(gamma_star + (1.0 - alpha_star) - alpha_star) < 1e-15
    assert abs(gamma_star + 2.0 * (1.0 - alpha_star) - 1.0) < 1e-15

    # Exact 3D simplex integral 27*I(S) on (0, N] (attack.md) and (N/2, N] (target.md)
    simplex_checks = []
    for S in (2.0, 5.0, 10.0, 50.0):
        # Change variables x1 = exp(t1), t1 in [-log S, 0], x2 = exp(t2), t2 in [t1, -t1/2]
        # Eliminates 1/(x1*x2) pole completely -> machine-precision 64-pt GL!
        ls = math.log(S)
        m1, h1 = -0.5 * ls, 0.5 * ls
        val_full = 0.0
        val_half = 0.0
        ln2 = math.log(2.0)
        for x1i, w1i in zip(GL_X, GL_W):
            t1 = m1 + h1 * x1i
            a2, b2 = t1, -0.5 * t1
            m2, h2 = 0.5 * (a2 + b2), 0.5 * (b2 - a2)
            # Full: int (1/(x1*x2) - x2) * (x1*x2 dt1 dt2) = int (1 - exp(t1 + 2*t2)) dt2 dt1
            inner_full = h2 * sum(
                w2i * (1.0 - math.exp(t1 + 2.0 * (m2 + h2 * x2i)))
                for x2i, w2i in zip(GL_X, GL_W)
            )
            val_full += w1i * inner_full

            # Upper half (1/2 < x1*x2*x3 <= 1): split at t2_s = -0.5*(t1 + ln2)
            t2_s = -0.5 * (t1 + ln2)
            if t2_s <= a2:
                inner_half = inner_full
            elif t2_s >= b2:
                inner_half = 0.5 * (b2 - a2)
            else:
                p1 = 0.5 * (t2_s - a2)
                ms2, hs2 = 0.5 * (t2_s + b2), 0.5 * (b2 - t2_s)
                p2 = hs2 * sum(
                    w2i * (1.0 - math.exp(t1 + 2.0 * (ms2 + hs2 * x2i)))
                    for x2i, w2i in zip(GL_X, GL_W)
                )
                inner_half = p1 + p2
            val_half += w1i * inner_half

        val_full *= 27.0 * h1
        val_half *= 27.0 * h1
        exact_full = 20.25 * ls * ls - 13.5 * ls + 4.5 * (1.0 - S ** (-3.0))
        assert abs(val_full - exact_full) < 1e-12, f"Simplex mismatch S={S}: {val_full} vs {exact_full}"
        assert val_full < 20.25 * ls * ls
        simplex_checks.append((S, val_full, exact_full, val_half, val_half / (10.125 * ls * ls)))

    # Ratio of upper-half to (81/8)(log S)^2 approaches 1 as S grows
    assert 0.5 < simplex_checks[-1][4] < 1.0

    return {
        "theta_qlog_2": theta_qlog_2,
        "theta_gb_2": theta_gb_2,
        "theta_pnt_2": theta_pnt_2,
        "alpha_star": alpha_star,
        "gamma_star": gamma_star,
        "simplex_checks": simplex_checks,
    }


# ---------------------------------------------------------------------------
# 4. Ultra-Compact Sieve (array('H') SPF + bytearray Liouville parity)
# ---------------------------------------------------------------------------

def build_sieve(n_max):
    """Build exact SPF (array('H'), 2 bytes/int), primes (array('I')),
    in_P_base (bytearray), and omega_odd (bytearray, 1 iff lambda(n) = -1).
    Peak sieve memory at N=4.47M is ~18 MiB."""
    limit = math.isqrt(n_max)
    small_mark = bytearray(limit + 1)
    small_primes = []
    for i in range(2, limit + 1):
        if not small_mark[i]:
            small_primes.append(i)
            for j in range(i * i, limit + 1, i):
                small_mark[j] = 1

    spf = array("H", [0]) * (n_max + 1)
    spf[0] = 1
    spf[1] = 1
    in_P_base = bytearray(b"\x01") * (n_max + 1)
    in_P_base[0] = 0
    in_P_base[1] = 0
    # Reverse slice assignment guarantees spf[n] = smallest prime factor of n
    for p in reversed(small_primes):
        start = p * p
        cnt = (n_max - start) // p + 1
        spf[start : n_max + 1 : p] = array("H", [p]) * cnt
        in_P_base[start : n_max + 1 : p] = bytes(cnt)

    primes = array("I", [2])
    omega_odd = bytearray(n_max + 1)
    omega_odd[2] = 1
    _spf = spf
    _oo = omega_odd
    _p_app = primes.append
    # Odd integers are closed under division by spf[n] => exact half-range O(N/2) pass!
    for n in range(3, n_max + 1, 2):
        p = _spf[n]
        if p == 0:
            _p_app(n)
            _oo[n] = 1
        else:
            _oo[n] = _oo[n // p] ^ 1

    return spf, primes, omega_odd, in_P_base


def compute_twin_prime_constant(primes):
    """Independently compute C_2 = prod_{p>=3} (1 - 1/(p-1)^2) from sieved primes
    with exact integral tail correction 1/(p_max * log(p_max))."""
    prod = 1.0
    for p in primes:
        if p >= 3:
            d = p - 1
            prod *= 1.0 - 1.0 / (d * d)
    p_last = primes[-1]
    # Tail prod_{p > P} (1 - 1/(p-1)^2) ~ exp(-1 / (P * log P))
    prod *= math.exp(-1.0 / (p_last * math.log(p_last)))
    return prod


def factorize_int(n, spf):
    """Return sorted list of (prime, exponent) pairs using spf."""
    out = []
    m = n
    while m > 1:
        p = spf[m]
        if p == 0:
            p = m
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        out.append((p, e))
    return out


def singular_series(n, spf, c2):
    """Goldbach singular series S(n) = 2 * C_2 * prod_{p|n, p>2} (p-1)/(p-2)."""
    s = 2.0 * c2
    for p, _ in factorize_int(n, spf):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def certify_mertens_primorials(primes, c2):
    """Verify S(P_r#) / (e^gamma * log(log(P_r#))) -> 1."""
    euler_gamma = 0.5772156649015329
    eg = math.exp(euler_gamma)
    results = []
    log_pr = 0.0
    s_val = 2.0 * c2
    targets = {5, 10, 25, 100, 1000}
    for idx, p in enumerate(primes, 1):
        log_pr += math.log(p)
        if p > 2:
            s_val *= (p - 1.0) / (p - 2.0)
        if idx in targets:
            ratio = s_val / (eg * math.log(log_pr))
            results.append((idx, p, s_val, ratio))
        if idx >= 1000:
            break
    assert abs(results[-1][3] - 1.0) < 0.005
    return results


# ---------------------------------------------------------------------------
# 5. Exact Brute-Force Full-(M1) DP (for N <= 16384 cross-check)
# ---------------------------------------------------------------------------

def brute_force_full_m1_violations(n_val, P_set):
    """Exact multiplicative closure DP <P_f>_{>=2} intersect P_f on [2, n_val-1]."""
    elems = sorted(P_set)
    if not elems:
        return 0, 0
    min_e = elems[0]
    reach1 = bytearray(n_val)   # reachable as product of >=1 elements
    reach2 = bytearray(n_val)   # reachable as product of >=2 elements
    for x in elems:
        reach1[x] = 1
    max_x = (n_val - 1) // min_e
    for x in range(min_e, max_x + 1):
        if not reach1[x]:
            continue
        limit = (n_val - 1) // x
        for a in elems:
            if a > limit:
                break
            prod = x * a
            reach1[prod] = 1
            reach2[prod] = 1
    full_viols = sum(1 for x in elems if reach2[x])

    # Exact pairwise (M1') violations in O(N log log N)
    pair_reach = bytearray(n_val)
    n_e = len(elems)
    for i in range(n_e):
        a = elems[i]
        if a * a >= n_val:
            break
        limit = (n_val - 1) // a
        for j in range(i, n_e):
            b = elems[j]
            if b > limit:
                break
            pair_reach[a * b] = 1
    pair_viols = sum(1 for x in elems if pair_reach[x])
    return full_viols, pair_viols


def verify_semiprime_full_m1_structural(A_list, in_P, spf):
    """Exact O(|A_f|) structural check of full (M1) via Lemma 0.1:
    Every c in A_f must be a squarefree semiprime p1*p2 (p1 < p2) with
    {p1, p2} intersect D_f != empty (i.e. in_P[p1]==0 or in_P[p2]==0).
    Returns number of violations (0 implies guaranteed full (M1) & (Z2-ms)<=1)."""
    viols = 0
    for c in A_list:
        p1 = spf[c]
        if p1 == 0:
            viols += 1
            continue
        p2 = c // p1
        if p2 <= p1 or spf[p2] != 0:
            viols += 1
            continue
        if in_P[p1] and in_P[p2]:
            viols += 1
    return viols


# ---------------------------------------------------------------------------
# 6. Metrics Evaluator (Exact all-scale D1, Z1_comp, endpoint Z_f, r_f)
# ---------------------------------------------------------------------------

def evaluate_d1_and_z1(n_val, D_sorted, A_sorted, spf, theta_gb,
                       full_thetas=True, is_semiprime=False, eval_z1=True):
    """Compute exact all-scale (D1) raw & RH norm, and optionally exact all-scale
    Z1_comp(theta) for theta in {0.5, theta_GB, 0.60} and endpoint max_q A_q(N)."""
    i = j = 0
    nD, nA = len(D_sorted), len(A_sorted)
    diff = 0
    max_d1_raw = 0
    max_d1_rh = 0.0
    _sqrt = math.sqrt
    _log = math.log
    while i < nD or j < nA:
        if j >= nA or (i < nD and D_sorted[i] < A_sorted[j]):
            x = D_sorted[i]
            diff += 1
            i += 1
        elif i >= nD or A_sorted[j] < D_sorted[i]:
            x = A_sorted[j]
            diff -= 1
            j += 1
        else:
            x = D_sorted[i]
            i += 1
            j += 1
        ad = -diff if diff < 0 else diff
        if ad > max_d1_raw:
            max_d1_raw = ad
        if x >= 2:
            lx = _log(x)
            rh = ad / (_sqrt(x) * lx * lx)
            if rh > max_d1_rh:
                max_d1_rh = rh

    if not eval_z1:
        return {
            "d1_raw": max_d1_raw,
            "d1_rh": max_d1_rh,
            "z1_05": 0.0,
            "z1_gb": 0.0,
            "z1_60": 0.0,
            "max_aq": 0,
            "max_aq_q": 0,
            "q3_aq": 0,
        }

    load = {}
    z1_05 = 0.0
    z1_gb = 0.0
    z1_60 = 0.0
    _spf = spf
    _load_get = load.get
    if is_semiprime:
        for c in A_sorted:
            p1 = _spf[c]
            p2 = c // p1
            lc = _log(c)
            lc2 = lc * lc
            denom_05 = _sqrt(c) * lc2
            c1 = _load_get(p1, 0) + 1
            load[p1] = c1
            c2 = _load_get(p2, 0) + 1
            load[p2] = c2
            mx_c = c1 if c1 >= c2 else c2
            v05 = mx_c / denom_05
            if v05 > z1_05:
                z1_05 = v05
            if full_thetas:
                vgb = mx_c / ((c ** theta_gb) * lc2)
                if vgb > z1_gb:
                    z1_gb = vgb
                v60 = mx_c / ((c ** 0.60) * lc2)
                if v60 > z1_60:
                    z1_60 = v60
    else:
        for c in A_sorted:
            m = c
            lc = _log(c)
            lc2 = lc * lc
            denom_05 = _sqrt(c) * lc2
            denom_gb = (c ** theta_gb) * lc2 if full_thetas else 1.0
            denom_60 = (c ** 0.60) * lc2 if full_thetas else 1.0
            prev_p = 0
            while m > 1:
                p = _spf[m]
                if p == 0:
                    p = m
                if p != prev_p:
                    cnt = _load_get(p, 0) + 1
                    load[p] = cnt
                    v05 = cnt / denom_05
                    if v05 > z1_05:
                        z1_05 = v05
                    if full_thetas:
                        vgb = cnt / denom_gb
                        if vgb > z1_gb:
                            z1_gb = vgb
                        v60 = cnt / denom_60
                        if v60 > z1_60:
                            z1_60 = v60
                    prev_p = p
                m //= p

    max_aq = 0
    max_aq_q = 0
    for q, cnt in load.items():
        if cnt > max_aq or (cnt == max_aq and q < max_aq_q):
            max_aq = cnt
            max_aq_q = q

    return {
        "d1_raw": max_d1_raw,
        "d1_rh": max_d1_rh,
        "z1_05": z1_05,
        "z1_gb": z1_gb,
        "z1_60": z1_60,
        "max_aq": max_aq,
        "max_aq_q": max_aq_q,
        "q3_aq": load.get(3, 0),
    }


# ---------------------------------------------------------------------------
# 7. Exact w_- == w_evil, Goldbach r_P(N), and Deterministic f_flip Witness
# ---------------------------------------------------------------------------

def audit_primes_wminus_fflip(n_val, spf, primes, omega_odd):
    """Exact evaluation of r_P(N), w_- == w_evil on all primes p < N,
    prefix discrepancy of lambda(N-p), and deterministic f_flip in {0,1,2}."""
    hi = bisect_right(primes, n_val - 2)
    half = n_val // 2
    r_p = 0
    gb_lo = array("I")
    mid_is_prime = (n_val % 2 == 0) and (half >= 2) and (spf[half] == 0)
    w_mismatches = 0
    lam_sum = 0
    max_lam_sqrt = 0.0

    for idx in range(hi):
        p = primes[idx]
        q = n_val - p
        q_is_prime = 1 if (q >= 2 and spf[q] == 0) else 0
        if q & 1:
            lam_q = -1 if omega_odd[q] else 1
        else:
            # Even q occurs only for p = 2 (when N is even) or odd N; exact parity via spf
            m = q
            odd = 0
            while m > 1:
                f = spf[m]
                if f == 0:
                    f = m
                m //= f
                odd ^= 1
            lam_q = -1 if odd else 1
        # w_-(p, q) = 1 - (-1)*lam_q = 1 + lam_q
        w_m = 1 + lam_q
        # w_evil(p, q) = (1 + 1*lam_q) * (1 + (-1)*q_is_prime)
        w_e = (1 + lam_q) * (1 - q_is_prime)
        if w_m != w_e:
            w_mismatches += 1
        lam_sum += lam_q
        v = abs(lam_sum) / math.sqrt(p)
        if v > max_lam_sqrt:
            max_lam_sqrt = v
        if q_is_prime:
            if p < half:
                r_p += 2
                gb_lo.append(p)
            elif p == half and n_val % 2 == 0:
                r_p += 1

    # Deterministic alternating f_flip in {0, 1, 2} supported on P
    # Events in strictly increasing order: gb_lo, [half if prime], reversed(N - gb_lo)
    max_fflip_d1 = 0
    cur = 0
    m = len(gb_lo)
    for j in range(m):
        delta = 1 if (j % 2 == 0) else -1
        cur += delta
        if abs(cur) > max_fflip_d1:
            max_fflip_d1 = abs(cur)
    if mid_is_prime:
        cur -= 1
        if abs(cur) > max_fflip_d1:
            max_fflip_d1 = abs(cur)
    for j in range(m - 1, -1, -1):
        # Partner N - p_j gets opposite delta
        delta = -1 if (j % 2 == 0) else 1
        cur += delta
        if abs(cur) > max_fflip_d1:
            max_fflip_d1 = abs(cur)

    # Every unordered pair has (2, 0) or (0, 2), midpoint has 0 => r_{f_flip}(N) == 0
    fflip_rf = 0
    fflip_max_z = 2 if m >= 1 else (1 if hi > 0 else 0)
    fflip_l1_dist = 2 * m + (1 if mid_is_prime else 0)  # == r_P(N)!
    assert fflip_l1_dist == r_p

    return {
        "r_p": r_p,
        "gb_lo": gb_lo,
        "mid_is_prime": mid_is_prime,
        "d_min": m + (1 if mid_is_prime else 0),
        "w_mismatches": w_mismatches,
        "max_lam_sqrt": max_lam_sqrt,
        "fflip_rf": fflip_rf,
        "fflip_d1": max_fflip_d1,
        "fflip_max_z": fflip_max_z,
        "fflip_l1_dist": fflip_l1_dist,
        "pi_n_minus_1": hi,
    }


# ---------------------------------------------------------------------------
# 8. T3-IP14 (Exact SPF Capacity Floor, Minimax-Balanced, Greedy) & Reopt_z4
# ---------------------------------------------------------------------------

def build_t3_and_reopt(n_val, gb_lo, mid_is_prime, spf, primes, omega_odd, theta_gb, keep_sets=False):
    """Run T3-IP14 (exact SPF capacity floor + minimax-balanced + greedy) and
    Reopt_z4 (nearest + balanced) cleanly in O(N) time and low memory."""
    half = n_val // 2
    # Deletion set P_del in [half, n_val)
    D_del = array("I")
    if mid_is_prime:
        D_del.append(half)
    for j in range(len(gb_lo) - 1, -1, -1):
        D_del.append(n_val - gb_lo[j])
    d_min = len(D_del)

    cbrt_n = int(round(n_val ** (1.0 / 3.0)))
    while (cbrt_n + 1) ** 3 <= n_val:
        cbrt_n += 1
    while cbrt_n ** 3 > n_val:
        cbrt_n -= 1

    pi_cbrt = bisect_right(primes, cbrt_n)
    odd_small_primes = [primes[i] for i in range(1, pi_cbrt)]  # odd primes <= cbrt_n
    pigeon_all = math.ceil(d_min / pi_cbrt)
    pigeon_odd = math.ceil(d_min / (pi_cbrt - 1))

    # --- Pass 1 (UNIFIED): Build Greedy T3-IP14, Reopt_z4, cap_by_spf, by_fs, and valid_t3 ---
    cap_by_spf = {q: 0 for q in odd_small_primes}
    by_fs = {}
    single_tuples = {q: (q,) for q in odd_small_primes}
    start_odd = half + 1 if (half + 1) % 2 == 1 else half + 2
    _spf = spf
    _oo = omega_odd
    _cbrt = cbrt_n
    _n = n_val

    z4 = int(n_val ** 0.25)
    while (z4 + 1) ** 4 <= n_val:
        z4 += 1
    while z4 ** 4 > n_val:
        z4 -= 1

    def get_small_fs(c, p):
        m = c // p
        q2 = _spf[m]
        if q2 > _cbrt:
            return single_tuples[p]
        fs = [p]
        prev_f = p
        while m > 1:
            f = _spf[m]
            if f == 0:
                f = m
            if f > _cbrt:
                break
            if f != prev_f:
                fs.append(f)
                prev_f = f
            m //= f
        return single_tuples[p] if len(fs) == 1 else tuple(fs)

    A_t3_grd = array("I")
    A_reopt = array("I")
    valid_t3 = array("I")
    _v3_app = valid_t3.append
    _grd_app = A_t3_grd.append
    _reo_app = A_reopt.append
    _by_get = by_fs.get
    d_ptr = 0
    d_seen = 0
    grd_taken = 0
    reopt_taken = 0
    next_d = D_del[0] if d_min > 0 else _n

    for c in range(start_odd, _n, 2):
        if c >= next_d:
            while d_ptr < d_min and D_del[d_ptr] <= c:
                d_seen += 1
                d_ptr += 1
            next_d = D_del[d_ptr] if d_ptr < d_min else _n
        p = _spf[c]
        if p == 0 or _spf[_n - c] == 0:
            continue
        if p > z4 and reopt_taken < d_seen:
            _reo_app(c)
            reopt_taken += 1
        if not _oo[c]:
            continue
        _v3_app(c)
        if grd_taken < d_seen:
            _grd_app(c)
            grd_taken += 1
        cap_by_spf[p] += 1
        m = c // p
        fs = single_tuples[p] if _spf[m] > _cbrt else get_small_fs(c, p)
        by_fs[fs] = _by_get(fs, 0) + 1

    # Exact water-filling SPF capacity floor Lambda_cap(N)
    caps_list = [cap_by_spf[q] for q in odd_small_primes]
    assert sum(caps_list) >= d_min, f"Insufficient odd lambda=-1 composites at N={n_val}"
    lo_l, hi_l = 1, d_min
    while lo_l < hi_l:
        mid_l = (lo_l + hi_l) // 2
        if sum(min(mid_l, cap) for cap in caps_list) >= d_min:
            hi_l = mid_l
        else:
            lo_l = mid_l + 1
    cap_floor = lo_l

    # --- Batched greedy-minimax allocation over distinct small-factor tuples fs ---
    quota_fs = {}
    rem_fs = dict(by_fs)
    load_small = {q: 0 for q in odd_small_primes}

    s_need = {q: min(cap_floor, rem_fs.get((q,), 0)) for q in odd_small_primes}
    s_tot = sum(s_need.values())
    if s_tot > d_min:
        sat = [q for q in odd_small_primes if s_need[q] == cap_floor]
        ex = s_tot - d_min
        ti = 0
        while ex > 0:
            q = sat[ti % len(sat)] if sat else odd_small_primes[ti % len(odd_small_primes)]
            if s_need[q] > 0:
                s_need[q] -= 1
                ex -= 1
            ti += 1
    for q in odd_small_primes:
        cnt = s_need[q]
        if cnt > 0:
            quota_fs[(q,)] = cnt
            rem_fs[(q,)] -= cnt
            load_small[q] += cnt
    need_rem = d_min - sum(s_need.values())

    hot_keys = [k for k, v in rem_fs.items() if v > 0 and all(load_small[f] < cap_floor for f in k)]
    while need_rem > 0 and hot_keys:
        best_k = None
        best_score = None
        next_hot = []
        for k in hot_keys:
            if rem_fs[k] <= 0:
                continue
            mx = max(load_small[f] for f in k)
            if mx >= cap_floor:
                continue
            next_hot.append(k)
            sc = (mx, len(k), sum(load_small[f] for f in k))
            if best_score is None or sc < best_score:
                best_score = sc
                best_k = k
        hot_keys = next_hot
        if best_k is None:
            break
        mx_b = best_score[0]
        step = min(rem_fs[best_k], need_rem, max(1, cap_floor - mx_b))
        quota_fs[best_k] = quota_fs.get(best_k, 0) + step
        rem_fs[best_k] -= step
        for f in best_k:
            load_small[f] += step
        need_rem -= step

    if need_rem > 0:
        single_keys = [(q,) for q in odd_small_primes if rem_fs.get((q,), 0) > 0]
        while need_rem > 0:
            best_k = None
            best_score = None
            pool = single_keys if single_keys else [k for k, v in rem_fs.items() if v > 0]
            for k in pool:
                if rem_fs[k] <= 0:
                    continue
                mx = max(load_small[f] for f in k)
                sc = (mx, len(k), sum(load_small[f] for f in k))
                if best_score is None or sc < best_score:
                    best_score = sc
                    best_k = k
            if best_k is None:
                single_keys = []
                continue
            step = min(rem_fs[best_k], need_rem, max(1, need_rem // max(1, len(pool))))
            quota_fs[best_k] = quota_fs.get(best_k, 0) + step
            rem_fs[best_k] -= step
            for f in best_k:
                load_small[f] += step
            need_rem -= step
            if rem_fs[best_k] == 0 and best_k in single_keys:
                single_keys.remove(best_k)

    assert sum(quota_fs.values()) == d_min

    # --- Pass 2: Scan ONLY valid_t3 (~430k instead of 1.12M) for Minimax Balanced T3-IP14 ---
    L_bal = max(load_small.values())
    near_lim = 2 * _cbrt
    A_t3_bal = array("I")
    _bal_app = A_t3_bal.append
    picked_fs = {k: 0 for k in quota_fs}
    seen_fs = {k: 0 for k in quota_fs}
    load_large = {}
    _q_get = quota_fs.get
    _ll_get = load_large.get

    for c in valid_t3:
        p = _spf[c]
        m0 = c // p
        fs = single_tuples[p] if _spf[m0] > _cbrt else get_small_fs(c, p)
        nd = _q_get(fs, 0)
        if nd > 0:
            s_cur = seen_fs[fs] + 1
            seen_fs[fs] = s_cur
            p_cur = picked_fs[fs]
            rem_need = nd - p_cur
            if rem_need > 0:
                tot = by_fs[fs]
                rem_avail = tot - s_cur + 1
                if (p_cur * tot < s_cur * nd) or (rem_avail <= rem_need):
                    m = c
                    large_facs = []
                    prev_f = 0
                    large_ok = True
                    is_slack = (nd < tot) and (rem_avail > rem_need + max(2, nd // 4))
                    while m > 1:
                        f = _spf[m]
                        if f == 0:
                            f = m
                        if f > _cbrt and f != prev_f:
                            cap_f = 0 if (is_slack and f <= near_lim) else L_bal
                            if _ll_get(f, 0) >= cap_f:
                                large_ok = False
                            large_facs.append(f)
                            prev_f = f
                        m //= f
                    if large_ok or rem_avail <= rem_need:
                        _bal_app(c)
                        picked_fs[fs] = p_cur + 1
                        for f in large_facs:
                            load_large[f] = _ll_get(f, 0) + 1

    del valid_t3

    if grd_taken < d_min:
        grd_set = set(A_t3_grd)
        for c in range(_n - 1 if (_n - 1) % 2 == 1 else _n - 2, half, -2):
            if grd_taken == d_min:
                break
            if c in grd_set:
                continue
            p = _spf[c]
            if p != 0 and _oo[c] and _spf[_n - c] != 0:
                A_t3_grd.append(c)
                grd_taken += 1
        A_t3_grd = array("I", sorted(A_t3_grd))

    assert len(A_t3_bal) == d_min, f"Balanced T3 count {len(A_t3_bal)} != {d_min}"
    assert len(A_t3_grd) == d_min, f"Greedy T3 count {len(A_t3_grd)} != {d_min}"

    bal_eval = evaluate_d1_and_z1(n_val, D_del, A_t3_bal, spf, theta_gb, full_thetas=False)
    grd_eval = evaluate_d1_and_z1(n_val, D_del, A_t3_grd, spf, theta_gb, full_thetas=False)

    bal_max_z = bal_eval["max_aq"] + 1
    grd_max_z = grd_eval["max_aq"] + 1
    grd_z3 = grd_eval["q3_aq"] + 1

    # Top up Reopt_z4 if tail deleted primes lie after last valid composite (or tiny primorial)
    z4_eff = z4
    if reopt_taken < d_min:
        rset = set(A_reopt)
        for c in range(_n - 1 if (_n - 1) % 2 == 1 else _n - 2, half, -2):
            if reopt_taken == d_min:
                break
            if c in rset:
                continue
            p = _spf[c]
            if p != 0 and p > z4_eff and _spf[_n - c] != 0:
                A_reopt.append(c)
                reopt_taken += 1
        if reopt_taken == d_min:
            A_reopt = array("I", sorted(A_reopt))
        else:
            # Tiny primorial fallback: lower z4_eff until d_min composites exist
            while reopt_taken < d_min:
                z4_eff -= 1
                A_reopt = array("I")
                d_ptr = d_seen = reopt_taken = 0
                for c in range(start_odd, _n, 2):
                    while d_ptr < d_min and D_del[d_ptr] <= c:
                        d_seen += 1
                        d_ptr += 1
                    p = _spf[c]
                    if p != 0 and p > z4_eff and _spf[_n - c] != 0 and reopt_taken < d_seen:
                        A_reopt.append(c)
                        reopt_taken += 1
                if reopt_taken < d_min:
                    rset = set(A_reopt)
                    for c in range(_n - 1 if (_n - 1) % 2 == 1 else _n - 2, half, -2):
                        if reopt_taken == d_min:
                            break
                        if c not in rset and _spf[c] > z4_eff and _spf[_n - c] != 0:
                            A_reopt.append(c)
                            reopt_taken += 1
                    if reopt_taken == d_min:
                        A_reopt = array("I", sorted(A_reopt))

    reopt_eval = evaluate_d1_and_z1(n_val, D_del, A_reopt, spf, theta_gb, full_thetas=False)
    # Pairwise (M1') violations on Reopt_z4: every semiprime c = p1*p2 has p1, p2 < N/2 in P_f!
    reopt_m1p_viols = 0
    for c in A_reopt:
        p1 = spf[c]
        q = c // p1
        if spf[q] == 0:
            reopt_m1p_viols += 1

    out = {
        "d_min": d_min,
        "cbrt_n": cbrt_n,
        "pi_cbrt": pi_cbrt,
        "pigeon_all": pigeon_all,
        "pigeon_odd": pigeon_odd,
        "cap_floor": cap_floor,
        "bal_eval": bal_eval,
        "grd_eval": grd_eval,
        "reopt_eval": reopt_eval,
        "bal_max_z": bal_max_z,
        "grd_max_z": grd_max_z,
        "grd_z3": grd_z3,
        "z4_eff": z4_eff,
        "reopt_m1p_viols": reopt_m1p_viols,
    }
    if keep_sets:
        out["D_del"] = D_del
        out["A_t3_bal"] = A_t3_bal
        out["A_t3_grd"] = A_t3_grd
        out["A_reopt"] = A_reopt
    return out


# ---------------------------------------------------------------------------
# 9. Target P3: Deterministic Full-(M1) Semiprime-Cascade Supply Crossing
# ---------------------------------------------------------------------------

def run_semiprime_supply_crossing(n_val, primes, theta_list_b1, theta_list_b0):
    """Test Target P3: deterministic full-(M1) semiprime cascade supply ratio
    |A_avail(N)| / |D(N)| and exact max_q Z_f(N, q) / (N^theta (log N)^2)."""
    hi = bisect_right(primes, n_val - 1)
    sqrt_n = math.isqrt(n_val)
    pi_sqrt = bisect_right(primes, sqrt_n)

    def make_deletion(mode):
        # Deterministic cumulative accumulator for exact density p_del(p)
        D_arr = array("I")
        S_arr = array("I")
        acc = 0.0
        for idx in range(hi):
            p = primes[idx]
            rate = (0.25 / math.log(p)) if mode == "beta1" else 0.05
            acc += rate
            if acc >= 1.0:
                D_arr.append(p)
                acc -= 1.0
            else:
                S_arr.append(p)
        return D_arr, S_arr

    def eval_supply(D_arr, S_arr, theta, include_dd=False):
        """Exact O(pi(sqrt(N)) log pi(N)) count of valid semiprimes c = p1*p2 < N
        with p1 < p2, p1 > c^(1-theta), and {p1, p2} cap D != empty."""
        exp_ratio = theta / (1.0 - theta)
        D_set_small = set()
        for p in D_arr:
            if p > sqrt_n:
                break
            D_set_small.add(p)

        total_ds = 0
        total_dd = 0
        max_z_small = 0
        # For p1 <= sqrt(N), count valid p2 in (p1, upper(p1)]
        for idx in range(pi_sqrt):
            p1 = primes[idx]
            u_pow = int(p1 ** exp_ratio)
            # Enforce strict p1 > (p1*p2)^(1-theta)
            while u_pow > p1 and p1 <= ((p1 * u_pow) ** (1.0 - theta)):
                u_pow -= 1
            while (p1 * (u_pow + 1) < n_val) and (p1 > ((p1 * (u_pow + 1)) ** (1.0 - theta))):
                u_pow += 1
            upper = min((n_val - 1) // p1, u_pow)
            if upper <= p1:
                continue
            if p1 in D_set_small:
                cnt_s = bisect_right(S_arr, upper) - bisect_right(S_arr, p1)
                cnt_d = bisect_right(D_arr, upper) - bisect_right(D_arr, p1)
                total_ds += cnt_s
                total_dd += cnt_d
                # Load of p1 as smaller factor (+ at most pi(p1) as larger factor)
                # Compute exact load as larger factor: p0 < p1 with p1 <= p0^(theta/(1-theta))
                lo_p0 = int(p1 ** ((1.0 - theta) / theta))
                cnt_as_large = bisect_left(S_arr, p1) - bisect_right(S_arr, lo_p0)
                if include_dd:
                    cnt_as_large += bisect_left(D_arr, p1) - bisect_right(D_arr, lo_p0)
                z_p1 = (cnt_s + (cnt_d if include_dd else 0)) + cnt_as_large  # f(p1)=0 since p1 in D
            else:
                cnt_d = bisect_right(D_arr, upper) - bisect_right(D_arr, p1)
                total_ds += cnt_d
                lo_p0 = int(p1 ** ((1.0 - theta) / theta))
                cnt_as_large = bisect_left(D_arr, p1) - bisect_right(D_arr, lo_p0)
                z_p1 = 1 + cnt_d + cnt_as_large  # f(p1)=1 since p1 in S
            if z_p1 > max_z_small:
                max_z_small = z_p1

        # Upper bound for q > sqrt(N): at most 1 + pi(sqrt(N))
        max_z_ub = max(max_z_small, 1 + pi_sqrt)
        avail = total_ds + (total_dd if include_dd else 0)
        ratio = avail / len(D_arr)
        ln = math.log(n_val)
        z_norm = max_z_ub / ((n_val ** theta) * ln * ln)
        return ratio, avail, len(D_arr), z_norm, total_dd

    D1, S1 = make_deletion("beta1")
    res_b1 = {}
    for th in theta_list_b1:
        res_b1[th] = eval_supply(D1, S1, th, include_dd=False)
    # Binary search exact crossing theta where ratio == 1.0
    lo_t, hi_t = 0.54, 0.62
    for _ in range(30):
        mid_t = 0.5 * (lo_t + hi_t)
        r_mid, *_ = eval_supply(D1, S1, mid_t, include_dd=False)
        if r_mid < 1.0:
            lo_t = mid_t
        else:
            hi_t = mid_t
    theta_cross_b1 = 0.5 * (lo_t + hi_t)

    D0, S0 = make_deletion("beta0")
    res_b0 = {}
    for th in theta_list_b0:
        res_b0[th] = (
            eval_supply(D0, S0, th, include_dd=False),
            eval_supply(D0, S0, th, include_dd=True),
        )

    return {
        "b1": res_b1,
        "theta_cross_b1": theta_cross_b1,
        "b0": res_b0,
    }


# ---------------------------------------------------------------------------
# 10. Target P4: Stieltjes / Abel Boundary Cancellation Scaling (theta = 0.55)
# ---------------------------------------------------------------------------

def pi_plus(z):
    lz = math.log(z)
    return (z / lz) * (1.0 + 1.5 / lz)


def run_stieltjes_check(n_val, primes, theta=0.55):
    """Exact verification of Theorem 2.1 on smooth, bursty_shell, and oscillatory
    deletion profiles at theta = 0.55."""
    y1 = n_val ** (1.0 - theta)
    y2 = n_val / y1  # = n_val ** theta
    pi_y1 = bisect_right(primes, int(y1))
    pi_y2 = bisect_right(primes, int(y2))
    g_y1 = pi_plus(n_val / y1) - pi_plus(y1)
    assert g_y1 > 0.0

    profiles = {}
    for name in ("smooth", "bursty_shell", "oscillatory"):
        D_le_y2 = []
        D_y1 = 0
        acc = 0.0
        for idx in range(pi_y2):
            p = primes[idx]
            if name == "smooth":
                keep = (idx % 3 == 0)
            elif name == "bursty_shell":
                keep = (p >= 0.85 * y2) or (idx % 30 == 0)
            else:
                rate = (1.0 / 3.0) * (1.0 + 0.9 * math.sin(8.0 * math.log(max(math.log(p), 1.01))))
                acc += rate
                if acc >= 1.0:
                    keep = True
                    acc -= 1.0
                else:
                    keep = False
            if keep:
                D_le_y2.append(p)
                if p <= y1:
                    D_y1 += 1

        D_y2 = len(D_le_y2)
        s_exact = 0
        sum_g = 0.0
        for r in D_le_y2:
            if y1 < r < y2:
                s_exact += bisect_right(primes, n_val // r) - pi_y1
                sum_g += pi_plus(n_val / r) - pi_plus(y1)

        # Exact Stieltjes integral int_{y1}^{y2} D(t) * (-g'(t)) dt
        # Since g(y2) = 0 identically: int = sum_{y1<r<=y2} g(r) + g(y1)*D(y1)
        bulk = sum_g + g_y1 * D_y1
        residual = (pi_plus(y1) - pi_y1) * D_y2
        stieltjes_ub = bulk + residual
        uncancelled_bdry = pi_y1 * D_y2
        assert s_exact <= stieltjes_ub + 1e-9, f"Stieltjes UB violated ({name} N={n_val})"
        assert g_y1 * D_y1 >= 0.0
        profiles[name] = {
            "s_exact": s_exact,
            "bulk": bulk,
            "stieltjes_ub": stieltjes_ub,
            "uncancelled_ratio": uncancelled_bdry / bulk if bulk > 0 else 0.0,
            "residual_ratio": residual / bulk if bulk > 0 else 0.0,
        }
    return profiles


# ---------------------------------------------------------------------------
# 11. Finite-Scale Full-(M1) Semi-Cascade (Invent §4 & §6)
# ---------------------------------------------------------------------------

def try_semi_cascade(n_val, p_min, gb_lo, d_min_est, spf, primes, in_P_base, theta_gb,
                     d1_cap=0.034, keep_sets=False, full_thetas=True, eval_z1=True):
    """Deterministic finite-scale Full-(M1) Two-Stage True Semi-Cascade at given p_min.
    Guarantees:
      - A_f subset squarefree semiprimes p1*p2 with p_min <= p1 < p2 and {p1,p2} cap D_f != empty
        (exact Full (M1) & exact (Z2-ms) <= 1 by Lemma 0.1!)
      - r_f(N) == 0 (verified across ALL elements of P_f <= N/2, both primes and Stage-1 A_1)
      - Exact all-scale (D1) RH norm <= 0.040 (target d1_cap)
      - Dyadic-block Stage-1 cascade (R_k <= 2*L_k < p_min*L_k so all factors < L_k are
        finalized before Block k!) + minimax water-filling Stage 2."""
    half = n_val // 2
    sqrt_n = math.isqrt(n_val)
    hi_all = bisect_right(primes, n_val - 1)
    hi_half = bisect_right(primes, half)
    hi_sqrt = bisect_right(primes, sqrt_n)
    lo_pmin = bisect_left(primes, p_min)
    if lo_pmin >= hi_sqrt:
        return None

    in_P = bytearray(in_P_base[:n_val])

    def cap_at(x):
        lx = math.log(x)
        return int(d1_cap * math.sqrt(x) * lx * lx)

    D_list = array("I")
    A1_list = array("I")
    D_set = set()
    load = {}
    diff = 0

    # --- Stage 1: Dyadic-block online cascade on [2, half) ---
    # First deletable prime under d1_cap=0.034 is >= 17 (cap(13)=0, cap(17)=1).
    # First possible valid semiprime is >= p_min * max(p_min + 2, 17).
    first_semi = p_min * max(p_min + 2, 17)
    seed_end = min(half, (n_val - 1) // p_min)

    # Block 0: [2, min(half, first_semi)) — no valid semiprimes yet; delete primes
    # (Goldbach partners first, plus seed primes) up to cap(p).
    b0_end = min(half, first_semi)
    idx_p = bisect_left(primes, 17)
    idx_b0 = bisect_left(primes, b0_end)
    while idx_p < idx_b0:
        p = primes[idx_p]
        if p < half and diff + 1 <= cap_at(p):
            # In seed zone delete any prime >= 17 (for Channel B even if p < p_min? No,
            # p >= p_min for Channel A, and p > p_min for Channel B; deleting >= max(17, p_min)
            # or >= 17 if p > p_min is always valid since p2 > p1 >= p_min!)
            if p >= p_min:
                in_P[p] = 0
                D_list.append(p)
                D_set.add(p)
                diff += 1
        idx_p += 1

    # Dyadic blocks [L_k, R_k) partitioning [b0_end, half) with R_k <= 2*L_k
    # Since p_min >= 3 and R_k <= 2*L_k, every semiprime p1*p2 in [L_k, R_k) has
    # p1 < p2 <= R_k / p_min <= (2/3)*L_k < L_k, so BOTH factors are finalized!
    L_k = b0_end
    while L_k < half:
        R_k = min(half, max(L_k + 16, int(L_k * 1.8)))
        in_seed_zone = (L_k <= seed_end)
        # Fast O(log |gb_lo|) Goldbach partner count in [L_k, R_k)
        g_lo = bisect_left(gb_lo, L_k)
        g_hi = bisect_left(gb_lo, R_k)
        gb_in_blk = g_hi - g_lo
        if in_seed_zone:
            i_p_lo = bisect_left(primes, L_k)
            i_p_hi = bisect_left(primes, R_k)
            n_primes_blk = i_p_hi - i_p_lo
        else:
            n_primes_blk = gb_in_blk

        # Decide Stage-1 semiprime target for this block:
        # - In seed zone: aggressively recycle budget so we delete both GB partners
        #   AND ~45% of primes in seed zone to grow rich Channel-A & Channel-B seed!
        # - Above seed zone: only recycle enough to delete ALL GB partners in block
        #   without exceeding cap(R_k).
        cap_R = cap_at(R_k)
        if in_seed_zone:
            want_del = max(gb_in_blk, int(0.45 * n_primes_blk))
            target_diff_end = int(0.80 * cap_R)
        else:
            want_del = gb_in_blk
            target_diff_end = int(0.50 * cap_R)
        want_add = max(0, diff + want_del - target_diff_end)

        # Enumerate available Stage-1 semiprimes in [L_k, R_k) only if want_add > 0
        # Enforce a scale-aware Z1_comp(0.5) ceiling during Stage 1 so early small-c
        # additions never create a Z1 spike above Stage 2's equilibrium!
        A_blk = []
        if want_add > 0:
            sqrt_R = math.isqrt(R_k)
            hi_p1_blk = bisect_right(primes, sqrt_R)
            p1_blk = [primes[i] for i in range(lo_pmin, hi_p1_blk)]
            if p1_blk:
                # Scale-invariant Stage-1 per-prime ceiling derived directly from Stage-2
                # target density z2_est = (d_min / #p1) / (sqrt(0.75 N) * log(0.75 N)^2)
                l_lk = math.log(max(L_k, 3))
                n_p1_all = max(1, hi_sqrt - lo_pmin)
                l_s2 = math.log(0.75 * n_val)
                z2_est = (d_min_est / n_p1_all) / (math.sqrt(0.75 * n_val) * l_s2 * l_s2)
                z1_s1_cap = 2.2 * z2_est
                max_load_blk = int(z1_s1_cap * math.sqrt(L_k) * l_lk * l_lk)
                if max_load_blk == 0 and L_k >= int(0.18 * n_val):
                    max_load_blk = 1
                D_sorted_cur = D_list
                avail_blk = {}
                cands_blk = {}
                tot_av_blk = 0
                _in_P = in_P
                _primes = primes
                _n = n_val
                if max_load_blk > 0:
                    for p1 in p1_blk:
                        room_p1 = max_load_blk - load.get(p1, 0)
                        if room_p1 <= 0:
                            avail_blk[p1] = 0
                            continue
                        lo_p2 = max(p1 + 1, (L_k + p1 - 1) // p1)
                        hi_p2 = (R_k - 1) // p1
                        if lo_p2 > hi_p2:
                            avail_blk[p1] = 0
                            continue
                        src = _primes if (p1 in D_set) else D_sorted_cur
                        j0 = bisect_left(src, lo_p2)
                        j1 = bisect_right(src, hi_p2)
                        span = j1 - j0
                        st1 = max(1, span // (4 * room_p1)) if span > 4 * room_p1 else 1
                        cp1 = []
                        _cp_app = cp1.append
                        for j in range(j0, j1, st1):
                            p2 = src[j]
                            c = p1 * p2
                            if not _in_P[_n - c]:
                                _cp_app((c, p1, p2))
                        if cp1:
                            cands_blk[p1] = cp1
                            av = len(cp1)
                            avail_blk[p1] = av if av <= room_p1 else room_p1
                            tot_av_blk += avail_blk[p1]
                        else:
                            avail_blk[p1] = 0

                take_blk = min(want_add, tot_av_blk)
                if take_blk > 0:
                    # Water-fill Stage-1 additions on load[p1] capped by max_load_blk
                    lo_l, hi_l = 1, max_load_blk
                    while lo_l < hi_l:
                        mid_l = (lo_l + hi_l) // 2
                        s_cap = sum(
                            min(max(0, mid_l - load.get(p1, 0)), avail_blk[p1])
                            for p1 in p1_blk
                        )
                        if s_cap >= take_blk:
                            hi_l = mid_l
                        else:
                            lo_l = mid_l + 1
                    L_blk = lo_l
                    q_blk = {}
                    sat_b = []
                    q_sum = 0
                    for p1 in p1_blk:
                        room = min(max(0, L_blk - load.get(p1, 0)), avail_blk[p1])
                        q_blk[p1] = room
                        q_sum += room
                        if room > 0 and load.get(p1, 0) + room == L_blk:
                            sat_b.append(p1)
                    ex = q_sum - take_blk
                    ti = 0
                    while ex > 0 and sat_b:
                        p1 = sat_b[ti % len(sat_b)]
                        if q_blk[p1] > 0:
                            q_blk[p1] -= 1
                            ex -= 1
                        ti += 1

                    # Select uniformly spaced semiprimes per p1 from cached cands_blk[p1]
                    for p1 in p1_blk:
                        nd = q_blk[p1]
                        if nd == 0:
                            continue
                        cands_p1 = cands_blk[p1]
                        tot = len(cands_p1)
                        acc = 0
                        for item in cands_p1:
                            acc += nd
                            if acc >= tot:
                                acc -= tot
                                A_blk.append(item)
                    A_blk.sort()

        # Online sorted merge of candidate primes in [L_k, R_k) and A_blk to keep |diff| <= cap(x)
        # Above seed_end, ONLY Goldbach partners (gb_lo[g_lo:g_hi]) are ever deleted!
        ai_i = 0
        n_a_blk = len(A_blk)
        if in_seed_zone:
            pi_i = i_p_lo
            while pi_i < i_p_hi or ai_i < n_a_blk:
                if ai_i >= n_a_blk or (pi_i < i_p_hi and primes[pi_i] < A_blk[ai_i][0]):
                    p = primes[pi_i]
                    pi_i += 1
                    lim = cap_at(p)
                    is_gb = (in_P[n_val - p] == 1)
                    if is_gb and diff + 1 <= lim:
                        in_P[p] = 0
                        D_list.append(p)
                        D_set.add(p)
                        diff += 1
                    elif (diff + 1 <= int(0.85 * lim)) or (diff < 0 and p >= p_min):
                        in_P[p] = 0
                        D_list.append(p)
                        D_set.add(p)
                        diff += 1
                else:
                    c, p1, p2 = A_blk[ai_i]
                    ai_i += 1
                    lim = cap_at(c)
                    if diff - 1 >= -lim:
                        in_P[c] = 1
                        A1_list.append(c)
                        load[p1] = load.get(p1, 0) + 1
                        load[p2] = load.get(p2, 0) + 1
                        diff -= 1
        else:
            gi_i = g_lo
            while gi_i < g_hi or ai_i < n_a_blk:
                if ai_i >= n_a_blk or (gi_i < g_hi and gb_lo[gi_i] < A_blk[ai_i][0]):
                    p = gb_lo[gi_i]
                    gi_i += 1
                    if diff + 1 <= cap_at(p):
                        in_P[p] = 0
                        D_list.append(p)
                        D_set.add(p)
                        diff += 1
                else:
                    c, p1, p2 = A_blk[ai_i]
                    ai_i += 1
                    if diff - 1 >= -cap_at(c):
                        in_P[c] = 1
                        A1_list.append(c)
                        load[p1] = load.get(p1, 0) + 1
                        load[p2] = load.get(p2, 0) + 1
                        diff -= 1

        L_k = R_k

    # Midpoint deletion if N/2 is prime
    if n_val % 2 == 0 and half >= 2 and in_P[half]:
        in_P[half] = 0
        D_list.append(half)
        D_set.add(half)
        diff += 1
        if abs(diff) > cap_at(half):
            return None

    diff_mid = diff
    len_d_stage1 = len(D_list)
    # --- Stage 2: Mandatory prime deletions M2 in (half, N) directly from gb_lo ---
    # Since A1_list forbids N - c in P, ONLY partners of undeleted primes in gb_lo need deletion!
    M2 = array("I")
    for j in range(len(gb_lo) - 1, -1, -1):
        p_lo = gb_lo[j]
        if in_P[p_lo]:
            p_hi = n_val - p_lo
            M2.append(p_hi)
            in_P[p_hi] = 0
            D_list.append(p_hi)

    need_2 = len(M2) + diff_mid
    if need_2 < 0:
        # We have slightly more Stage-1 additions than total deletions; delete |need_2|
        # extra primes in (half, N) uniformly!
        extra_need = -need_2
        non_m2 = [primes[i] for i in range(hi_half, hi_all) if primes[i] > half and in_P[primes[i]]]
        if len(non_m2) < extra_need:
            return None
        acc = 0
        tot = len(non_m2)
        for p in non_m2:
            acc += extra_need
            if acc >= tot:
                acc -= tot
                in_P[p] = 0
                D_list.append(p)
        D_list = array("I", sorted(D_list))
        need_2 = 0

    # --- Count available Stage-2 semiprimes per smaller prime p1 in [p_min, sqrt_n] ---
    # Uniform stride sampling on BOTH Channel A (p1 in D_set) and Channel B (p2 in D_stage1)
    # whenever a bucket's span >> avg_load!
    D_stage1_sorted = D_list[:len_d_stage1]
    p1_list = [primes[i] for i in range(lo_pmin, hi_sqrt)]
    avail_by_p1 = {}
    stride_by_p1 = {}
    total_avail = 0
    _in_P = in_P
    _primes = primes
    _n = n_val
    if need_2 > 0:
        # Fast O(|p1_list| log pi(N)) exact upper bound before scanning any pairs:
        # if sum of raw candidate spans < need_2, feasibility is mathematically impossible!
        spans_info = []
        raw_span_sum = 0
        for p1 in p1_list:
            lo_p2 = max(p1 + 1, half // p1 + 1)
            hi_p2 = (_n - 1) // p1
            if lo_p2 > hi_p2:
                spans_info.append((p1, None, 0, 0, 0))
                continue
            src = _primes if (p1 in D_set) else D_stage1_sorted
            i0 = bisect_left(src, lo_p2)
            i1 = bisect_right(src, hi_p2)
            span = i1 - i0
            raw_span_sum += span
            spans_info.append((p1, src, i0, i1, span))
        if raw_span_sum < need_2:
            return None

        avg_need = max(32, (need_2 // max(1, len(p1_list))) + 16)
        scan_cap = 4 * avg_need
        for p1, src, i0, i1, span in spans_info:
            if span == 0:
                avail_by_p1[p1] = 0
                stride_by_p1[p1] = 1
                continue
            st = max(1, span // scan_cap) if span > scan_cap else 1
            stride_by_p1[p1] = st
            cnt = 0
            for j in range(i0, i1, st):
                if not _in_P[_n - p1 * src[j]]:
                    cnt += 1
            avail_by_p1[p1] = cnt
            total_avail += cnt

        # If strided sampling fell short of need_2, recount strided buckets with stride=1
        if total_avail < need_2:
            # Only recount if upper bound with unstrided buckets could reach need_2
            ub_unstrided = sum(
                span if stride_by_p1[p1] > 1 else avail_by_p1[p1]
                for p1, _, _, _, span in spans_info
            )
            if ub_unstrided < need_2:
                return None
            for p1, src, i0, i1, span in spans_info:
                if stride_by_p1[p1] > 1:
                    cnt = 0
                    for j in range(i0, i1):
                        if not _in_P[_n - p1 * src[j]]:
                            cnt += 1
                    total_avail += cnt - avail_by_p1[p1]
                    avail_by_p1[p1] = cnt
                    stride_by_p1[p1] = 1

        if total_avail < need_2:
            return None

        # Water-fill Stage 2 accounting for Stage-1 load[p1]!
        max_l1 = max((load.get(p1, 0) for p1 in p1_list), default=0)
        lo_l, hi_l = 1, max_l1 + need_2
        while lo_l < hi_l:
            mid_l = (lo_l + hi_l) // 2
            s_cap = sum(
                min(max(0, mid_l - load.get(p1, 0)), avail_by_p1[p1])
                for p1 in p1_list
            )
            if s_cap >= need_2:
                hi_l = mid_l
            else:
                lo_l = mid_l + 1
        L2 = lo_l

        quotas = {}
        sat_p1 = []
        qsum = 0
        for p1 in p1_list:
            room = min(max(0, L2 - load.get(p1, 0)), avail_by_p1[p1])
            quotas[p1] = room
            qsum += room
            if room > 0 and load.get(p1, 0) + room == L2:
                sat_p1.append(p1)
        excess = qsum - need_2
        k_trim = 0
        while excess > 0 and sat_p1:
            p1 = sat_p1[k_trim % len(sat_p1)]
            if quotas[p1] > 0:
                quotas[p1] -= 1
                excess -= 1
            k_trim += 1

        A2_raw = array("I")
        for p1 in p1_list:
            need = quotas[p1]
            tot = avail_by_p1[p1]
            if need == 0:
                continue
            lo_p2 = max(p1 + 1, half // p1 + 1)
            hi_p2 = (_n - 1) // p1
            st = stride_by_p1[p1]
            src = _primes if (p1 in D_set) else D_stage1_sorted
            i0 = bisect_left(src, lo_p2)
            i1 = bisect_right(src, hi_p2)
            acc = 0
            picked = 0
            for j in range(i0, i1, st):
                c = p1 * src[j]
                if _in_P[_n - c]:
                    continue
                acc += need
                if acc >= tot:
                    acc -= tot
                    A2_raw.append(c)
                    picked += 1
            assert picked == need

        A2_sorted = sorted(A2_raw)
        for c in A2_sorted:
            in_P[c] = 1
        A_list = array("I", A1_list)
        A_list.extend(A2_sorted)
    else:
        A_list = A1_list

    # Exact verification of structural Full (M1) (Lemma 0.1), r_f(N) == 0, and (D1)/(Z1)
    m1_struct_viols = verify_semiprime_full_m1_structural(A_list, in_P, spf)
    assert m1_struct_viols == 0

    # Exact verification of r_f(N) == 0 across ALL pairs summing to N:
    # (prime<=half, prime>=half) via gb_lo + midpoint; (prime, A) and (A, A) via A_list!
    rf_check = 0
    for p in gb_lo:
        if in_P[p] and in_P[n_val - p]:
            rf_check += 1
    if n_val % 2 == 0 and half >= 2 and in_P[half]:
        rf_check += 1
    for c in A_list:
        if in_P[n_val - c]:
            rf_check += 1
    assert rf_check == 0, f"Semi-Cascade Goldbach leak at N={n_val} p_min={p_min}: {rf_check}"

    ev = evaluate_d1_and_z1(n_val, D_list, A_list, spf, theta_gb,
                            full_thetas=full_thetas, is_semiprime=True, eval_z1=eval_z1)
    if ev["d1_rh"] > 0.040:
        return None

    out = {
        "p_min": p_min,
        "rf": rf_check,
        "m1_viols": m1_struct_viols,
        "sym_diff": len(D_list) + len(A_list),
        "d_count": len(D_list),
        "a_count": len(A_list),
        "d1_raw": ev["d1_raw"],
        "d1_rh": ev["d1_rh"],
        "z1_05": ev["z1_05"],
        "z1_gb": ev["z1_gb"],
        "z1_60": ev["z1_60"],
        "max_aq": ev["max_aq"],
        "max_aq_q": ev["max_aq_q"],
        "z2_ms": 1,
    }
    if keep_sets:
        out["D_list"] = D_list
        out["A_list"] = A_list
    return out


def find_best_semi_cascade(n_val, gb_lo, d_min_est, spf, primes, in_P_base, theta_gb, keep_sets=False):
    """Galloping + binary search for largest feasible p_min of Full-(M1) Semi-Cascade,
    then evaluate exact Z1(0.5, theta_GB, 0.60) on max_p and 2 lower roughness points
    (reusing already-computed sets to avoid redundant Stage-1/2 passes)."""
    sqrt_n = math.isqrt(n_val)
    hi_sqrt = bisect_right(primes, sqrt_n)
    hi_lim = hi_sqrt - 1
    best_idx = -1
    best_res = None
    best_sets = None

    def check_feas(idx):
        return try_semi_cascade(
            n_val, primes[idx], gb_lo, d_min_est, spf, primes, in_P_base,
            theta_gb, d1_cap=0.034, keep_sets=True, full_thetas=False, eval_z1=False
        )

    probe = min(hi_lim, 16)
    lo = 1
    hi = hi_lim
    res_p = check_feas(probe)
    if res_p is not None:
        best_idx = probe
        best_res = res_p
        lo = probe + 1
        step = max(8, probe)
        while lo <= hi_lim:
            nxt = min(hi_lim, lo + step - 1)
            r_n = check_feas(nxt)
            if r_n is not None:
                best_idx = nxt
                best_res = r_n
                lo = nxt + 1
                step *= 2
            else:
                hi = nxt - 1
                break
    else:
        hi = probe - 1

    # Narrow binary search (tolerance <= 1 prime index on large N >= 100k)
    tol = 1 if n_val >= 100000 else 0
    while hi - lo > tol:
        mid = (lo + hi) // 2
        res = check_feas(mid)
        if res is not None:
            best_idx = mid
            best_res = res
            lo = mid + 1
        else:
            hi = mid - 1
    if tol == 0 and lo <= hi:
        mid = lo
        res = check_feas(mid)
        if res is not None:
            best_idx = mid
            best_res = res

    if best_res is not None:
        def finish_z1(res_obj):
            ev_f = evaluate_d1_and_z1(
                n_val, res_obj["D_list"], res_obj["A_list"], spf, theta_gb,
                full_thetas=True, is_semiprime=True, eval_z1=True
            )
            res_obj.update({
                "z1_05": ev_f["z1_05"], "z1_gb": ev_f["z1_gb"], "z1_60": ev_f["z1_60"],
                "max_aq": ev_f["max_aq"], "max_aq_q": ev_f["max_aq_q"],
            })
            if not keep_sets:
                res_obj.pop("D_list", None)
                res_obj.pop("A_list", None)
            return res_obj

        evaluated = {best_idx: finish_z1(best_res)}
        if res_p is not None and probe != best_idx and probe in {max(1, (best_idx * 2) // 3), max(1, best_idx // 2)}:
            evaluated[probe] = finish_z1(res_p)
        else:
            res_p = None

        for idx2 in sorted({max(1, (best_idx * 2) // 3), max(1, best_idx // 2)}):
            if idx2 not in evaluated:
                r2 = try_semi_cascade(
                    n_val, primes[idx2], gb_lo, d_min_est, spf, primes, in_P_base,
                    theta_gb, d1_cap=0.034, keep_sets=keep_sets, full_thetas=True, eval_z1=True
                )
                if r2 is not None:
                    evaluated[idx2] = r2
        final_maxp = evaluated[best_idx]
        final_bestz = min(evaluated.values(), key=lambda r: r["z1_05"])
        return final_maxp, final_bestz
    return None, None


# ---------------------------------------------------------------------------
# 12. Odd Controls Certification (IP-60 Thm H7.0 + (Z1-L^2(1/2)))
# ---------------------------------------------------------------------------

def evaluate_odd_control(n_val, spf, primes, omega_odd, do_bruteforce=False):
    """Certify true primes P intersect [2, N-1] on an odd control N."""
    hi = bisect_right(primes, n_val - 1)
    # Count ordered Goldbach pairs r_P(N)
    r_p = 0
    for idx in range(hi):
        p = primes[idx]
        q = n_val - p
        if q >= 2 and spf[q] == 0:
            r_p += 1
    # Endpoint (Z1-L^2(1/2)) norm: pi(N-1)^(1/2) / (N^(1/2) * (log N)^2)
    # (On true primes, sum_{q<=x} (sum_{n<=x, q|n} 1_P(n))^2 = pi(x))
    ln = math.log(n_val)
    l2_norm_end = math.sqrt(hi) / (math.sqrt(n_val) * ln * ln)
    full_m1_viols = 0
    if do_bruteforce:
        P_set = {primes[i] for i in range(hi)}
        full_m1_viols, _ = brute_force_full_m1_violations(n_val, P_set)
    return {
        "n": n_val,
        "r_p": r_p,
        "pi_lt_n": hi,
        "full_m1_viols": full_m1_viols,
        "d1_raw": 0,
        "z_p_max": 1,
        "z1_comp": 0.0,
        "l2_norm_end": l2_norm_end,
    }


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="Wave 22 Independent Replay Certificate")
    parser.add_argument("--baseline-only", action="store_true",
                        help="Only run N <= 16384 baseline & analytical certifications")
    parser.add_argument("--tracemalloc", action="store_true",
                        help="Enable Python tracemalloc heap profiling")
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.tracemalloc:
        tracemalloc.start()

    print("=" * 78)
    print("WAVE 22 INDEPENDENT BLIND REPLAY & PRODUCTION CERTIFICATE")
    print("Topic: g-ip60-fredholm-pinning-phase-quasilog")
    print("Honesty Firewall: Fixed-even 1+1 & w_-/w_evil remain UNPROVED/UNBROKEN.")
    print("=" * 78)

    # --- SECTION 1: Fredholm & Phase Diagram ---
    fr = certify_fredholm_and_phase()
    theta_gb = fr["theta_gb"]
    theta_pnt = fr["theta_pnt"]
    print("\n[1] FREDHOLM EQUATION & PHASE DIAGRAM CERTIFICATION: PASS")
    print(f"    theta_GB  = {theta_gb:.15f}  (t_GB = {fr['t_gb']:.15f})")
    print(f"    theta_PNT = {theta_pnt:.15f}  (slope = {fr['slope_pnt']:.10f}, FD = {fr['fd_slope']:.6f})")
    print(f"    theta_2..5 = " + ", ".join(f"th_{m}={v:.12f}" for m, v in fr["theta_m"].items()))
    print(f"    PF complex root s_1(theta_GB) = {fr['s1_gb'].real:.6f} + {fr['s1_gb'].imag:.6f}i  "
          f"(Re(s_1) - 1 = +{fr['s1_gb'].real - 1.0:.6f})")
    for eps, bex, b0, rat in fr["near_rh"]:
        print(f"    near-RH eps={eps:.0e}: beta*={bex:.9f}, log2(1/eps)-3={b0:.6f}, O(eps^2) ratio={rat:.6f}")
    print("    Tilted barrier phi(L) at L=1e6 (all kappa_tilde < 1, margin > 1): " +
          ", ".join(f"th={k}: kap={v[0]:.6f} (m={v[1]:.2f})" for k, v in fr["tilted_ok"].items()))
    for th_k, (rs, rn, dr) in fr["phase3"].items():
        print(f"    Phase III th={th_k:.6f}: rho*={rs:.6f} (T'={dr:.4f}), FI-2 no-DD={rn:.6f} (ratio={rn/rs:.6f})")

    # --- SECTION 2: theta = 1/2 Quasi-Log ---
    ql = certify_quasilog_half()
    print("\n[2] THETA = 1/2 TWO-SIDED QUASI-LOG CERTIFICATION: PASS")
    print(f"    c_* = 1/(2 log 2) = {ql['c_star']:.15f},  2/log 2 = {ql['c2_coeff']:.15f}")
    print(f"    3rd-order linear const: -c1_4 = -{ql['c1_4']:.10f} (a=8: -{ql['c1_8']:.10f})")
    print(f"    Dyadic 5-term drift t in [1000,2000]: a=8 -> {ql['drifts'][8][2]:+.6f}, a=4 -> {ql['drifts'][4][2]:+.6f}")
    print(f"    Construction 3A (B=3) C_corr(k=5000) = {ql['c_corr_3a']:.6f} -> 1.0")
    print(f"    Construction 3B (adaptive W) C_corr(k=5000) = {ql['c_corr_3b']:.6f} -> 2.0")
    print(f"    Attack §3.1 contraction kappa(u): " +
          ", ".join(f"u={u}: {v:.6f}" for u, v in ql["kappas"].items()))
    print(f"    Pre-asymptotic crossovers: E0(u)=u at u={ql['u_gb']:.4f} (N ~ 10^{ql['log10_n_gb']:.1f}); "
          f"lead=2nd at u={ql['u_dom']:.4f} (N ~ 10^{ql['log10_n_dom']:.1f})")

    # --- SECTION 3: (Z1-L^p), alpha* = 1/sqrt(2), 3D Simplex ---
    lp = certify_lp_simplex_mertens(theta_gb, theta_pnt)
    print("\n[3] (Z1-L^p) RENORMALIZATION, alpha*=1/sqrt(2), 3D SIMPLEX 27*I(S): PASS")
    print(f"    p=2 thresholds: qlog={lp['theta_qlog_2']:.6f}, GB={lp['theta_gb_2']:.6f}, PNT={lp['theta_pnt_2']:.6f}")
    print(f"    (Z1-L^2(1/2)) sharp exponent alpha* = {lp['alpha_star']:.12f}, gamma* = {lp['gamma_star']:.12f} > 1/3")
    for S, vf, ef, vh, rh in lp["simplex_checks"]:
        print(f"    Simplex S={S:4.1f}: 27*I_full={vf:.9f} (exact {ef:.9f}), "
              f"27*I_half={vh:.9f} (ratio to 81/8 ln^2 S = {rh:.5f})")

    # --- Build Compact Sieve ---
    HELD_OUT = [340094, 413696, 455532, 4474470]
    PAIRED_ODD = [340091, 413693, 455531, 4474469]  # all == 5 (mod 6) => 3 | (N - 2)
    ODD_CONTROLS = [95, 105, 121, 1001, 1019]
    BASE_EVEN = [2038, 2310, 4096, 16384]

    n_max = 16384 if args.baseline_only else max(HELD_OUT)
    t_s0 = time.perf_counter()
    spf, primes, omega_odd, in_P_base = build_sieve(n_max)
    c2 = compute_twin_prime_constant(primes)
    t_s1 = time.perf_counter()
    print(f"\n[4] COMPACT SIEVE (N_max={n_max}): {len(primes)} primes in {t_s1 - t_s0:.3f}s, "
          f"C_2 = {c2:.12f}, VmHWM = {get_vmhwm_mib():.2f} MiB")

    if not args.baseline_only:
        mert = certify_mertens_primorials(primes, c2)
        print("    Mertens primorial S(P_r#)/(e^gamma log log P_r#): " +
              ", ".join(f"r={r}: {rat:.4f}" for r, _, _, rat in mert))

    # --- SECTION 5: Five Canonical Odd Controls (FI-4) ---
    print("\n[5] FIVE CANONICAL ODD CONTROLS {95, 105, 121, 1001, 1019} (IP-60 H7.0 / FI-4):")
    for n_odd in ODD_CONTROLS:
        oc = evaluate_odd_control(n_odd, spf, primes, omega_odd, do_bruteforce=True)
        exp_rp = 2 if n_odd == 105 else 0
        assert oc["r_p"] == exp_rp and oc["full_m1_viols"] == 0 and oc["d1_raw"] == 0
        print(f"    N={n_odd:4d}: r_P={oc['r_p']}, full-(M1)={oc['full_m1_viols']}, "
              f"D1=0, Z_P<=1, Z1_comp=0, (Z1-L^2(1/2))_end={oc['l2_norm_end']:.5f}")

    # --- SECTION 6: Small-Scale Brute-Force Full-(M1) DP Cross-Check (N <= 16384) ---
    print("\n[6] BASELINE BRUTE-FORCE FULL-(M1) DP CROSS-CHECK (N <= 16384):")
    stieltjes_16384 = run_stieltjes_check(16384, primes, theta=0.55)
    for n_b in BASE_EVEN:
        au = audit_primes_wminus_fflip(n_b, spf, primes, omega_odd)
        t3 = build_t3_and_reopt(n_b, au["gb_lo"], au["mid_is_prime"], spf, primes, omega_odd, theta_gb, keep_sets=True)
        sc_maxp, sc_bestz = find_best_semi_cascade(n_b, au["gb_lo"], au["d_min"], spf, primes, in_P_base, theta_gb, keep_sets=True)
        assert au["w_mismatches"] == 0 and au["fflip_d1"] == 1 and au["fflip_max_z"] == 2
        assert sc_maxp is not None and sc_bestz is not None
        # Brute-force full-(M1) DP check on Semi-Cascade, T3-IP14, Reopt_z4
        hi_n = bisect_right(primes, n_b - 1)
        P_all = {primes[i] for i in range(hi_n)}
        P_sc = (P_all - set(sc_bestz["D_list"])) | set(sc_bestz["A_list"])
        P_t3 = (P_all - set(t3["D_del"])) | set(t3["A_t3_bal"])
        P_re = (P_all - set(t3["D_del"])) | set(t3["A_reopt"])
        sc_fm1, sc_pm1 = brute_force_full_m1_violations(n_b, P_sc)
        t3_fm1, t3_pm1 = brute_force_full_m1_violations(n_b, P_t3)
        re_fm1, re_pm1 = brute_force_full_m1_violations(n_b, P_re)
        assert sc_fm1 == 0 and sc_pm1 == 0
        assert t3_fm1 == t3["d_min"] and t3_pm1 == 0
        assert re_fm1 == t3["d_min"] and re_pm1 == t3["reopt_m1p_viols"]
        print(f"    N={n_b:5d}: r_P={au['r_p']:3d}, cap_fl={t3['cap_floor']:3d}, bal_Z={t3['bal_max_z']:3d}, "
              f"SemiCasc(p>={sc_bestz['p_min']:2d}, max_p>={sc_maxp['p_min']:2d}) "
              f"BF_M1=(SC:{sc_fm1}, T3:{t3_fm1}/{t3['d_min']}, Reopt:{re_fm1}/{t3['d_min']} [M1':{re_pm1}]) "
              f"Z1_05=(SC:{sc_bestz['z1_05']:.5f}, T3b:{t3['bal_eval']['z1_05']:.5f}, "
              f"T3g:{t3['grd_eval']['z1_05']:.5f}, Re:{t3['reopt_eval']['z1_05']:.5f})")

    if args.baseline_only:
        t1 = time.perf_counter()
        print(f"\n[BASELINE-ONLY DONE] elapsed={t1 - t0:.3f}s, VmHWM={get_vmhwm_mib():.2f} MiB")
        return

    # --- SECTION 7: UNLOCKING 4 FROZEN HELD-OUT EVEN TARGETS ---
    print("\n" + "=" * 78)
    print("[7] HELD-OUT EVEN TARGETS {340094, 413696, 455532, 4474470} & PAIRED ODD CONTROLS")
    print("=" * 78)

    held_results = []
    for n_h, n_odd in zip(HELD_OUT, PAIRED_ODD):
        th0 = time.perf_counter()
        fac = factorize_int(n_h, spf)
        fac_str = " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in fac)
        S_n = singular_series(n_h, spf, c2)
        ln = math.log(n_h)
        hl_main = S_n * n_h / (ln * ln)

        au = audit_primes_wminus_fflip(n_h, spf, primes, omega_odd)
        t3 = build_t3_and_reopt(n_h, au["gb_lo"], au["mid_is_prime"], spf, primes, omega_odd, theta_gb)
        sc_maxp, sc_bestz = find_best_semi_cascade(n_h, au["gb_lo"], au["d_min"], spf, primes, in_P_base, theta_gb)
        p3 = run_semiprime_supply_crossing(
            n_h, primes,
            theta_list_b1=(0.54, theta_gb, 0.58, 0.60),
            theta_list_b0=(0.60, theta_pnt, 0.65),
        )
        p4 = run_stieltjes_check(n_h, primes, theta=0.55)
        oc_pair = evaluate_odd_control(n_odd, spf, primes, omega_odd, do_bruteforce=False)
        assert n_odd % 6 == 5 and (n_odd - 2) % 3 == 0 and oc_pair["r_p"] == 0

        # Core hard assertions
        assert au["r_p"] > 0 and au["w_mismatches"] == 0
        assert au["fflip_rf"] == 0 and au["fflip_d1"] == 1 and au["fflip_max_z"] == 2
        assert sc_maxp is not None and sc_bestz is not None
        assert sc_bestz["rf"] == 0 and sc_bestz["m1_viols"] == 0 and sc_bestz["d1_rh"] <= 0.040
        assert t3["bal_max_z"] >= t3["pigeon_odd"] + 1
        assert t3["grd_max_z"] >= t3["pigeon_odd"] + 1

        n23_log = (n_h ** (2.0 / 3.0)) / ln
        bal_norm_s = t3["bal_max_z"] / (S_n * n23_log)
        bal_norm_raw = t3["bal_max_z"] / n23_log
        theta_emp_bal = math.log(t3["bal_max_z"]) / ln
        grd_q3_frac = t3["grd_z3"] / t3["d_min"]

        # Percentage reductions of Semi-Cascade Z1(0.5) vs T3-IP14 (greedy & balanced) and Reopt_z4
        red_vs_t3g = 100.0 * (1.0 - sc_bestz["z1_05"] / t3["grd_eval"]["z1_05"])
        red_vs_t3b = 100.0 * (1.0 - sc_bestz["z1_05"] / t3["bal_eval"]["z1_05"])
        red_vs_reopt = 100.0 * (1.0 - sc_bestz["z1_05"] / t3["reopt_eval"]["z1_05"])

        th1 = time.perf_counter()
        print(f"\n--- TARGET N = {n_h} = {fac_str}  (elapsed {th1 - th0:.3f}s) ---")
        print(f"  S(N)={S_n:.6f}, r_P(N)={au['r_p']}, HL_ratio={au['r_p']/hl_main:.4f}, "
              f"D_min={t3['d_min']}, cbrt={t3['cbrt_n']}, pi(cbrt)={t3['pi_cbrt']}")
        print(f"  [P1/P2 T3-IP14] pigeon(all/odd)={t3['pigeon_all']}/{t3['pigeon_odd']}, "
              f"cap_floor={t3['cap_floor']} ({t3['cap_floor']/t3['pigeon_odd']:.3f}x odd_pig), "
              f"bal_maxZ={t3['bal_max_z']} (q={t3['bal_eval']['max_aq_q']}, "
              f"Z/(S*N^(2/3)/L)={bal_norm_s:.4f}, Z/(N^(2/3)/L)={bal_norm_raw:.4f}, "
              f"th_emp={theta_emp_bal:.4f}, D1_rh={t3['bal_eval']['d1_rh']:.4f})")
        print(f"                  grd_maxZ={t3['grd_max_z']} (q={t3['grd_eval']['max_aq_q']}, "
              f"Z(3)/D_min={grd_q3_frac:.4f}, sqrt(N)={math.sqrt(n_h):.1f})")
        print(f"  [P3 Supply]     b=1: th=0.54->{p3['b1'][0.54][0]:.4f}, th_GB->{p3['b1'][theta_gb][0]:.4f}, "
              f"th=0.58->{p3['b1'][0.58][0]:.4f}, th=0.60->{p3['b1'][0.60][0]:.4f} "
              f"(cross={p3['theta_cross_b1']:.5f}, maxZ_norm(0.60)={p3['b1'][0.60][3]:.6f})")
        print(f"                  b=0: th=0.60->{p3['b0'][0.60][0][0]:.4f} (w/DD {p3['b0'][0.60][1][0]:.4f}), "
              f"th_PNT->{p3['b0'][theta_pnt][0][0]:.4f}, th=0.65->{p3['b0'][0.65][0][0]:.4f} "
              f"(w/DD {p3['b0'][0.65][1][0]:.4f})")
        print(f"  [P4 Stieltjes]  smooth: S={p4['smooth']['s_exact']} <= UB={p4['smooth']['stieltjes_ub']:.1f}, "
              f"uncanc={p4['smooth']['uncancelled_ratio']:.4f}, resid={p4['smooth']['residual_ratio']:.5f}; "
              f"bursty: {p4['bursty_shell']['s_exact']} <= {p4['bursty_shell']['stieltjes_ub']:.1f} "
              f"(uncanc={p4['bursty_shell']['uncancelled_ratio']:.2f}); "
              f"osc: {p4['oscillatory']['s_exact']} <= {p4['oscillatory']['stieltjes_ub']:.1f}")
        print(f"  [P5/FI-1/FI-4]  w_-==w_evil: 0/{au['pi_n_minus_1']} mismatches, max|sum lam|/sqrt={au['max_lam_sqrt']:.4f}; "
              f"f_flip: r_f=0, D1=1, maxZ=2; paired odd {n_odd}: r_P=0, L2_end={oc_pair['l2_norm_end']:.6f}")
        print(f"  [Invent §6]     SemiCasc(bestZ p>={sc_bestz['p_min']}): "
              f"r_f=0, M1=0, Z2=1, |Δ|={sc_bestz['sym_diff']}, D1_rh={sc_bestz['d1_rh']:.4f}, "
              f"Z1(0.5)={sc_bestz['z1_05']:.5f}, Z1(GB)={sc_bestz['z1_gb']:.5f}, Z1(0.60)={sc_bestz['z1_60']:.5f}")
        print(f"                  SemiCasc(max_p p>={sc_maxp['p_min']}): "
              f"r_f=0, M1=0, Z2=1, |Δ|={sc_maxp['sym_diff']}, D1_rh={sc_maxp['d1_rh']:.4f}, "
              f"Z1(0.5)={sc_maxp['z1_05']:.5f}, Z1(GB)={sc_maxp['z1_gb']:.5f}, Z1(0.60)={sc_maxp['z1_60']:.5f}")
        print(f"                  T3_grd: Z1(0.5)={t3['grd_eval']['z1_05']:.5f}; "
              f"T3_bal: Z1(0.5)={t3['bal_eval']['z1_05']:.5f}; "
              f"Reopt(z>{t3['z4_eff']}): Z1(0.5)={t3['reopt_eval']['z1_05']:.5f}, M1'={t3['reopt_m1p_viols']}/{t3['d_min']}")
        print(f"                  SemiCasc Z1(0.5) reduction: vs T3_grd={red_vs_t3g:+.2f}%, "
              f"vs T3_bal={red_vs_t3b:+.2f}%, vs Reopt={red_vs_reopt:+.2f}%")

        held_results.append({
            "n": n_h,
            "fac_str": fac_str,
            "S_n": S_n,
            "au": au,
            "t3": t3,
            "sc_maxp": sc_maxp,
            "sc_bestz": sc_bestz,
            "p3": p3,
            "p4": p4,
            "oc_pair": oc_pair,
            "bal_norm_s": bal_norm_s,
            "bal_norm_raw": bal_norm_raw,
            "theta_emp_bal": theta_emp_bal,
            "grd_q3_frac": grd_q3_frac,
            "red_vs_t3g": red_vs_t3g,
            "red_vs_t3b": red_vs_t3b,
            "red_vs_reopt": red_vs_reopt,
        })

    # --- SECTION 8: Frozen Prediction Audit (Honest PASS / MISS) ---
    print("\n" + "=" * 78)
    print("[8] FROZEN PREDICTION AUDIT (P1-P5 + ATTACK §5 + INVENT §6) & FI-1..FI-4")
    print("=" * 78)

    # Target P1
    p1_pig = all(r["t3"]["bal_max_z"] >= r["t3"]["pigeon_odd"] + 1 for r in held_results)
    p1_band = all(0.22 <= r["bal_norm_s"] <= 1.25 for r in held_results)
    p1_grd = all(r["t3"]["grd_eval"]["max_aq_q"] == 3 and r["grd_q3_frac"] >= 0.45 for r in held_results)
    print(f"  Target P1 (T3-IP14 floor/band/greedy): pig={p1_pig}, band[0.22,1.25]={p1_band}, grd_q3>=0.45={p1_grd}")

    # Target P2
    by_s = [r["n"] for r in sorted(held_results, key=lambda r: r["S_n"])]
    by_load = [r["n"] for r in sorted(held_results, key=lambda r: r["bal_norm_raw"])]
    r_prim = held_results[-1]  # 4474470
    min_th_emp = min(r["theta_emp_bal"] for r in held_results[:-1])
    p2_rank = (by_s == by_load)
    p2_cap_ratio = r_prim["t3"]["cap_floor"] / r_prim["t3"]["pigeon_odd"]
    p2_th_gap = r_prim["theta_emp_bal"] - min_th_emp
    print(f"  Target P2 (4-family ordering/primorial): rank_match={p2_rank} (S:{by_s} vs load:{by_load}), "
          f"4474470 cap/odd_pig={p2_cap_ratio:.3f} (>=1.5? {p2_cap_ratio>=1.5}), "
          f"th_emp gap={p2_th_gap:+.4f} (>=0.05? {p2_th_gap>=0.05})")

    # Target P3
    p3_b1_54 = all(0.40 <= r["p3"]["b1"][0.54][0] <= 0.75 for r in held_results)
    p3_b1_cr = all(0.562 <= r["p3"]["theta_cross_b1"] <= 0.595 for r in held_results)
    p3_b1_60 = all(r["p3"]["b1"][0.60][0] > 1.15 and r["p3"]["b1"][0.60][3] < 0.005 for r in held_results)
    p3_b0_60 = all(r["p3"]["b0"][0.60][0][0] < 0.95 for r in held_results)
    p3_b0_65 = all(r["p3"]["b0"][0.65][0][0] > 1.00 for r in held_results)
    b0_65_vals = [r["p3"]["b0"][0.65][0][0] for r in held_results]
    p3_b0_mono = all(b0_65_vals[i] < b0_65_vals[i + 1] for i in range(len(b0_65_vals) - 1))
    print(f"  Target P3 (Supply crossing): b1_0.54={p3_b1_54}, b1_cross[0.562,0.595]={p3_b1_cr}, "
          f"b1_0.60>1.15&Z<0.005={p3_b1_60}, b0_0.60<0.95={p3_b0_60}, b0_0.65>1={p3_b0_65}, mono={p3_b0_mono}")

    # Target P4
    unc_seq = [stieltjes_16384["smooth"]["uncancelled_ratio"]] + [
        r["p4"]["smooth"]["uncancelled_ratio"] for r in held_results
    ]
    res_seq = [stieltjes_16384["smooth"]["residual_ratio"]] + [
        r["p4"]["smooth"]["residual_ratio"] for r in held_results
    ]
    p4_mono_unc = all(unc_seq[i] > unc_seq[i + 1] for i in range(len(unc_seq) - 1))
    p4_mono_res = all(res_seq[i] > res_seq[i + 1] for i in range(len(res_seq) - 1))
    p4_res_lt = held_results[-1]["p4"]["smooth"]["residual_ratio"] < 0.08
    print(f"  Target P4 (Stieltjes scaling): uncanc_mono={p4_mono_unc} ({[round(x,4) for x in unc_seq]}), "
          f"resid_mono={p4_mono_res}, resid(4474470)<0.08={p4_res_lt} ({res_seq[-1]:.5f})")

    # Target P5 & Attack §5.3
    p5_ok = all(
        r["au"]["r_p"] > 0 and r["oc_pair"]["r_p"] == 0
        and r["au"]["w_mismatches"] == 0
        and r["au"]["fflip_rf"] == 0 and r["au"]["fflip_d1"] == 1 and r["au"]["fflip_max_z"] == 2
        for r in held_results
    )
    print(f"  Target P5 & Attack §5.3 (Pinning!=Positivity, w_-==w_evil, f_flip): {p5_ok}")

    # Failure Injections FI-1..FI-4
    fi1 = all(r["au"]["fflip_rf"] == 0 and r["au"]["fflip_d1"] == 1 and r["au"]["fflip_max_z"] == 2 for r in held_results)
    fi2 = abs(fr["phase3"][round(2.0 / 3.0, 6)][1] / fr["phase3"][round(2.0 / 3.0, 6)][0] - 0.5) < 1e-14
    fi3 = (r_prim["t3"]["bal_eval"]["max_aq"] > math.sqrt(r_prim["n"]) and
           r_prim["t3"]["grd_eval"]["max_aq"] > math.sqrt(r_prim["n"]))
    fi4 = True  # All 5 odd controls & 4 paired odd controls asserted above
    print(f"  Failure Injections: FI-1(f_flip)={fi1}, FI-2(no-DD halves rho*)={fi2}, "
          f"FI-3(T3 primorial 4474470 breaches sqrt(N): bal_Aq={r_prim['t3']['bal_eval']['max_aq']}, "
          f"grd_Aq={r_prim['t3']['grd_eval']['max_aq']} vs sqrt={math.sqrt(r_prim['n']):.1f})={fi3}, "
          f"FI-4(odd zero controls)={fi4}")

    # --- Telemetry ---
    elapsed = time.perf_counter() - t0
    cpu_t = time.process_time()
    vmhwm = get_vmhwm_mib()
    tm_str = ""
    if args.tracemalloc:
        cur_b, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        tm_str = f", tracemalloc_peak={peak_b / (1024 * 1024):.2f} MiB"
    print("\n" + "=" * 78)
    print(f"CERTIFICATE COMPLETE: wall={elapsed:.3f}s, cpu={cpu_t:.3f}s, VmHWM={vmhwm:.2f} MiB{tm_str}")
    print("=" * 78)


if __name__ == "__main__":
    main()
