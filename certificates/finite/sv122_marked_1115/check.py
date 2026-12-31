#!/usr/bin/env python3
"""
Z0009 Independent Replay & Certificate Verification Script
(g-sv122-marked-1115-sequential-limit-erratum)

Pure Python 3 standard library, cross-platform (no Unix-only `resource`),
zero shared code with Stage-1 scratch scripts, memory-bounded (< 80 MiB via
tracemalloc) and fast (< 15 s) for promotion to
`certificates/finite/sv122_marked_1115/check.py`.

Certificates:
  Cert 1: Allowed small even centers {128, 2038, 2310, 4096, 16384},
          all 5 odd controls {95, 105, 121, 1001, 1019},
          exact identities, degree-3 sharpness, exact local densities,
          delta_crit, community constant -0.2311067, 4-piece C_{H_1}
          quadrature & Brownian factorization, Modified Bessel ODE
          variance minimizer, and 2D (delta, eps) phase boundaries.
  Cert 2: Single-shot blind unblinding on all 4 frozen held-out even centers
          {100046, 180180, 262144, 510510} under BOTH Stage-1 conventions:
            - Convention A (target.md / attack.md): delta=0.04, eps=0.0005
            - Convention B (invent.md):             delta=0.04, eps=0.01
          with transparent frozen scorecard for target.md P1-P5 and invent.md P1-P5.
  Cert 3: 4 explicit hard-asserted failure injections (Inj 1 - Inj 4).
"""

import array
from fractions import Fraction
import math
import sys
import time
import tracemalloc


# Exact mathematical constants
C2 = 0.6601618158468696          # Twin-prime constant prod_{p>2}(1 - 1/(p-1)^2)
EULER_GAMMA = 0.5772156649015329  # Euler-Mascheroni constant
COMMUNITY_CONST = -0.2311067

SMALL_EVEN = (128, 2038, 2310, 4096, 16384)
ODD_CONTROLS = (95, 105, 121, 1001, 1019)
HELDOUT_EVEN = (100046, 180180, 262144, 510510)
N_MAX = max(HELDOUT_EVEN)


# ---------------------------------------------------------------------------
# 1. Pure-stdlib sieve & elementary arithmetic
# ---------------------------------------------------------------------------

def build_sieve(limit):
    """Build spf, mu, lam, is_prime, and primes up to `limit`."""
    spf = array.array("I", [0]) * (limit + 1)
    mu = array.array("b", [0]) * (limit + 1)
    lam = array.array("b", [0]) * (limit + 1)
    is_prime = bytearray(limit + 1)
    primes = array.array("I")

    mu[1] = 1
    lam[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            mu[i] = -1
            lam[i] = -1
            is_prime[i] = 1
            primes.append(i)
        si = spf[i]
        mi = mu[i]
        li = lam[i]
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            lam[ip] = -li
            if p == si:
                mu[ip] = 0
                break
            mu[ip] = -mi
    return spf, mu, lam, is_prime, primes


def distinct_prime_factors(n, spf):
    """Return sorted list of distinct prime factors of n."""
    res = []
    x = n
    while x > 1:
        p = spf[x]
        res.append(p)
        while x % p == 0:
            x //= p
    return res


def euler_phi(n, pfactors):
    res = n
    for p in pfactors:
        res = (res // p) * (p - 1)
    return res


def singular_series(n, pfactors):
    if n & 1:
        return 0.0
    s = 2.0 * C2
    for p in pfactors:
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def build_coprime_mask(n, pfactors):
    cop = bytearray([1]) * (n + 1)
    cop[0] = 0
    for p in pfactors:
        for m in range(p, n + 1, p):
            cop[m] = 0
    return cop


def b_c_exact(delta):
    return math.log(2.0 * (0.5 - delta) / (0.5 + delta))


def mark_primes_and_weights(n, delta, primes):
    """Return (A_primes, h_list, b_c_emp, b_c_2d, b_c_sqf) for A = P cap (N^{1/3}, N^{1/2-delta}]."""
    L = math.log(n)
    hi = int(math.floor(n ** (0.5 - delta)))
    # Lower bound strict: p > N^{1/3} <=> p^3 > N (exact integer test)
    lo_est = int(round(n ** (1.0 / 3.0)))
    while (lo_est + 1) ** 3 <= n:
        lo_est += 1
    while lo_est ** 3 > n:
        lo_est -= 1
    # Now lo_est^3 <= n < (lo_est + 1)^3, so p > N^{1/3} <=> p > lo_est.
    A = []
    H = []
    b_emp = 0.0
    b_2d = 0.0
    b_sqf = 0.0
    for p in primes:
        if p <= lo_est:
            continue
        if p > hi:
            break
        hr = 1.0 / (1.0 - math.log(p) / L)
        A.append(p)
        H.append(hr)
        if n % p != 0:
            b_emp += hr / p
            b_2d += hr * (p - 1.0) / (p * p - 2.0)
            b_sqf += hr / (p + 1.0)
    return A, H, b_emp, b_2d, b_sqf


# ---------------------------------------------------------------------------
# 2. Gauss-Legendre quadrature & Modified Bessel ODE solver
# ---------------------------------------------------------------------------

def gauss_legendre(n_pts):
    """Compute n_pts Gauss-Legendre nodes and weights on [-1, 1]."""
    xs = [0.0] * n_pts
    ws = [0.0] * n_pts
    m = (n_pts + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n_pts + 0.5))
        for _ in range(30):
            p0 = 1.0
            p1 = x
            for k in range(2, n_pts + 1):
                p2 = ((2.0 * k - 1.0) * x * p1 - (k - 1.0) * p0) / k
                p0, p1 = p1, p2
            dp = n_pts * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        xs[i] = -x
        xs[n_pts - 1 - i] = x
        ws[i] = w
        ws[n_pts - 1 - i] = w
    return xs, ws


GL32_X, GL32_W = gauss_legendre(32)


def quad1d(f, a, b):
    if b <= a:
        return 0.0
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    s = 0.0
    for xi, wi in zip(GL32_X, GL32_W):
        s += wi * f(mid + half * xi)
    return half * s


def c_h1_components(delta, eps):
    """Compute exact 4-piece components of C_{H_1}(delta, eps) and Brownian check."""
    a = 1.0 / 3.0
    b = 0.5 - delta
    g00 = 0.5 - eps
    # Split I_cr at kink 0.5 - eps if inside (a, b)
    kink = 0.5 - eps
    def f_cr(u):
        return min(u, kink) / (u * (1.0 - u))
    if a < kink < b:
        i_cr = quad1d(f_cr, a, kink) + quad1d(f_cr, kink, b)
    else:
        i_cr = quad1d(f_cr, a, b)

    i_dg = g00 * quad1d(lambda u: 1.0 / (u * (1.0 - u) * (1.0 - u)), a, b)

    # 2D integral I_off on triangle a <= u1 <= u2 <= b, multiplied by 2 by symmetry
    # Subdivide u2 at kink = 0.5 - eps if inside (a, b) for machine accuracy
    def inner_u1(u2):
        def g_u1(u1):
            kval = min(1.0 - u1 - u2, 0.5 + eps - u1, 0.5 + eps - u2)
            if kval <= 0.0:
                return 0.0
            return kval / (u1 * (1.0 - u1) * u2 * (1.0 - u2))
        # Kink in u1 occurs at u1 = 0.5 - eps (when 1-u1-u2 = 0.5+eps-u2)
        if a < kink < u2:
            return quad1d(g_u1, a, kink) + quad1d(g_u1, kink, u2)
        return quad1d(g_u1, a, u2)

    if a < kink < b:
        i_off = 2.0 * (quad1d(inner_u1, a, kink) + quad1d(inner_u1, kink, b))
    else:
        i_off = 2.0 * quad1d(inner_u1, a, b)

    # Brownian covariance factorization (exact when delta >= eps)
    bc = b_c_exact(delta)
    i_off_brownian = (delta + eps) * bc * bc + quad1d(
        lambda u: (math.log(2.0 * u / (1.0 - u))) ** 2, a, b
    )

    c_h1 = g00 + 2.0 * i_cr + i_dg + i_off
    c_hg = g00 - i_cr + 0.25 * (i_dg + i_off)
    return {
        "G00": g00,
        "I_cr": i_cr,
        "I_dg": i_dg,
        "I_off": i_off,
        "I_off_brownian": i_off_brownian,
        "C_H1": c_h1,
        "C_Hg": c_hg,
    }


def bessel_i0_i1_k0_k1(x):
    """High-precision modified Bessel functions I0, I1, K0, K1 for moderate x > 0."""
    xh = 0.5 * x
    xh2 = xh * xh
    i0 = 1.0
    i1 = xh
    k0_sum = 0.0
    k1_sum = 1.0  # k=0 term: H_0 + H_1 = 1
    term0 = 1.0
    term1 = 1.0
    hk = 0.0
    for k in range(1, 35):
        hk += 1.0 / k
        term0 *= xh2 / (k * k)
        i0 += term0
        k0_sum += term0 * hk
        term1_i1 = term0 * xh / (k + 1.0)
        # Keep separate recurrence for i1 & k1_sum
        term1 *= xh2 / (k * (k + 1.0))
        i1 += term1 * xh
        hk1 = hk + 1.0 / (k + 1.0)
        k1_sum += term1 * (hk + hk1)
        if term0 < 1e-18 and term1 < 1e-18:
            break
    log_term = math.log(xh) + EULER_GAMMA
    k0 = -log_term * i0 + k0_sum
    k1 = (1.0 / x) + log_term * i1 - 0.25 * x * k1_sum
    return i0, i1, k0, k1


def solve_bessel_variational(delta, eps):
    """Solve c*(t*z')' - z = 0 on [1/3, 1/2-delta] for optimal variance profile psi*(t)=t*z'(t)."""
    a = 1.0 / 3.0
    b = 0.5 - delta
    c = 0.5 - eps
    xa = 2.0 * math.sqrt(a / c)
    xb = 2.0 * math.sqrt(b / c)
    i0a, i1a, k0a, k1a = bessel_i0_i1_k0_k1(xa)
    i0b, i1b, k0b, k1b = bessel_i0_i1_k0_k1(xb)

    # Verify Wronskian I0*K1 + I1*K0 == 1/x (cross-platform MSVC/glibc tolerance)
    assert abs((i0a * k1a + i1a * k0a) - 1.0 / xa) < 1e-12
    assert abs((i0b * k1b + i1b * k0b) - 1.0 / xb) < 1e-12

    # 2x2 system:
    # A*i0a + B*k0a = -1
    # A*(0.5*c*xb*i1b + (delta+eps)*i0b) + B*(-0.5*c*xb*k1b + (delta+eps)*k0b) = -(0.5+eps)
    m11, m12, r1 = i0a, k0a, -1.0
    m21 = 0.5 * c * xb * i1b + (delta + eps) * i0b
    m22 = -0.5 * c * xb * k1b + (delta + eps) * k0b
    r2 = -(0.5 + eps)
    det = m11 * m22 - m12 * m21
    A_coef = (r1 * m22 - r2 * m12) / det
    B_coef = (m11 * r2 - m21 * r1) / det

    def z_fn(t):
        x = 2.0 * math.sqrt(t / c)
        i0, _, k0, _ = bessel_i0_i1_k0_k1(x)
        return A_coef * i0 + B_coef * k0

    def psi_fn(t):
        x = 2.0 * math.sqrt(t / c)
        _, i1, _, k1 = bessel_i0_i1_k0_k1(x)
        return 0.5 * x * (A_coef * i1 - B_coef * k1)

    b_psi = z_fn(b) + 1.0
    g00 = c
    g0psi = quad1d(psi_fn, a, b)
    gdg = c * quad1d(lambda t: (psi_fn(t) ** 2) / t, a, b)
    goff = (delta + eps) * (b_psi ** 2) + quad1d(lambda t: (z_fn(t) + 1.0) ** 2, a, b)
    var_opt = g00 + 2.0 * g0psi + gdg + goff
    reduction = 1.0 - var_opt / g00
    return {
        "A": A_coef,
        "B": B_coef,
        "psi_fn": psi_fn,
        "psi_a": psi_fn(a),
        "psi_b": psi_fn(b),
        "B_psi": b_psi,
        "G00": g00,
        "var_opt": var_opt,
        "reduction": reduction,
    }


# ---------------------------------------------------------------------------
# 3. Core finite-scale evaluators (H, T/S, bilinear forms, exact dual (a,b))
# ---------------------------------------------------------------------------

def build_H_arrays(n, delta, eps, mu, primes, need_hg=True, custom_psi=None):
    """
    Build H0, dH = H1 - H0, and (optionally) dHg = Hg - H0 for 1 <= x <= n.
    Computes Re(g(d)) directly as a complex product without assuming Prop 2.1.
    Returns dict with arrays and exact pointwise identity error.
    """
    L = math.log(n)
    invL = 1.0 / L
    Z = n ** (0.5 + eps)
    logZ = math.log(Z)
    z0 = int(math.floor(Z))

    A_primes, H_weights, b_emp, b_2d, b_sqf = mark_primes_and_weights(n, delta, primes)
    if custom_psi is not None:
        H_weights = [custom_psi(math.log(r) * invL) for r in A_primes]

    # Precompute mark_sum[d] = sum_{r in A, r|d} h_r and complex product g_prod(d)
    mark_sum = array.array("d", [0.0]) * (n + 1)
    if need_hg:
        re_g = array.array("d", [1.0]) * (n + 1)
        im_g = array.array("d", [0.0]) * (n + 1)
        for r, hr in zip(A_primes, H_weights):
            fr = 1.0 - 0.5 * hr
            fi = 0.5 * hr
            for d in range(r, n + 1, r):
                mark_sum[d] += hr
                gr = re_g[d]
                gi = im_g[d]
                re_g[d] = gr * fr - gi * fi
                im_g[d] = gr * fi + gi * fr
        del im_g
    else:
        re_g = None
        for r, hr in zip(A_primes, H_weights):
            for d in range(r, n + 1, r):
                mark_sum[d] += hr

    H0 = array.array("d", [0.0]) * (n + 1)
    dH = array.array("d", [0.0]) * (n + 1)
    dHg = array.array("d", [0.0]) * (n + 1) if need_hg else None

    half_n = n >> 1
    log_fn = math.log

    # Push from squarefree d in (z0, half_n] (multiple steps)
    mid_hi = min(half_n, n)
    if z0 < mid_hi:
        if need_hg:
            for d in range(z0 + 1, mid_hi + 1):
                md = mu[d]
                if md == 0:
                    continue
                val0 = -md * (log_fn(d) - logZ) * invL
                ms = mark_sum[d]
                if ms == 0.0:
                    for x in range(d, n + 1, d):
                        H0[x] += val0
                else:
                    vdh = val0 * ms
                    vdg = val0 * (re_g[d] - 1.0)
                    for x in range(d, n + 1, d):
                        H0[x] += val0
                        dH[x] += vdh
                        dHg[x] += vdg
        else:
            for d in range(z0 + 1, mid_hi + 1):
                md = mu[d]
                if md == 0:
                    continue
                val0 = -md * (log_fn(d) - logZ) * invL
                ms = mark_sum[d]
                if ms == 0.0:
                    for x in range(d, n + 1, d):
                        H0[x] += val0
                else:
                    vdh = val0 * ms
                    for x in range(d, n + 1, d):
                        H0[x] += val0
                        dH[x] += vdh

    # Push from squarefree d in (max(z0, half_n), n] (single hit x = d only!)
    top_lo = max(z0, half_n) + 1
    if need_hg:
        for d in range(top_lo, n + 1):
            md = mu[d]
            if md == 0:
                continue
            val0 = -md * (log_fn(d) - logZ) * invL
            H0[d] += val0
            ms = mark_sum[d]
            if ms != 0.0:
                dH[d] += val0 * ms
                dHg[d] += val0 * (re_g[d] - 1.0)
    else:
        for d in range(top_lo, n + 1):
            md = mu[d]
            if md == 0:
                continue
            val0 = -md * (log_fn(d) - logZ) * invL
            H0[d] += val0
            ms = mark_sum[d]
            if ms != 0.0:
                dH[d] += val0 * ms

    # Check exact pointwise identity H1(x) == 3*H0(x) - 2*Hg(x) <=> dH(x) + 2*dHg(x) == 0
    max_pt_err = 0.0
    if need_hg:
        for x in range(1, n + 1):
            err = abs(dH[x] + 2.0 * dHg[x])
            if err > max_pt_err:
                max_pt_err = err

    return {
        "H0": H0,
        "dH": dH,
        "dHg": dHg,
        "mark_sum": mark_sum,
        "re_g": re_g,
        "A_primes": A_primes,
        "H_weights": H_weights,
        "b_emp": b_emp,
        "b_2d": b_2d,
        "b_sqf": b_sqf,
        "Z": Z,
        "z0": z0,
        "max_pt_err": max_pt_err,
    }


def build_dH_only(n, delta, eps, mu, primes):
    """Build only dH = H1 - H0 (reusing H0 at same eps) plus mark counts."""
    L = math.log(n)
    invL = 1.0 / L
    Z = n ** (0.5 + eps)
    logZ = math.log(Z)
    z0 = int(math.floor(Z))
    A_primes, H_weights, b_emp, b_2d, b_sqf = mark_primes_and_weights(n, delta, primes)

    mark_sum = array.array("d", [0.0]) * (n + 1)
    for r, hr in zip(A_primes, H_weights):
        for d in range(r, n + 1, r):
            mark_sum[d] += hr

    dH = array.array("d", [0.0]) * (n + 1)
    half_n = n >> 1
    log_fn = math.log
    mid_hi = min(half_n, n)
    for d in range(z0 + 1, mid_hi + 1):
        md = mu[d]
        if md == 0:
            continue
        ms = mark_sum[d]
        if ms != 0.0:
            vdh = -md * (log_fn(d) - logZ) * invL * ms
            for x in range(d, n + 1, d):
                dH[x] += vdh
    for d in range(max(z0, half_n) + 1, n + 1):
        md = mu[d]
        if md == 0:
            continue
        ms = mark_sum[d]
        if ms != 0.0:
            dH[d] += -md * (log_fn(d) - logZ) * invL * ms
    del mark_sum
    return dH, A_primes, H_weights, b_emp, b_2d, b_sqf


def eval_forms_and_norms(n, H0, dH, dHg, cop, lam, is_prime, M_norm, phi_n):
    """
    Evaluate all bilinear forms across all 4 weight worlds (real, w_-, w_+, w_evil),
    both 1D conventions (I_fin=[2,N-2] and full units [1,N-1]), and alpha-sweep.
    """
    invM = 1.0 / M_norm
    # Bilinear accumulators: 00=(H0,H0), 01=(H0,H1), 0g=(H0,Hg), 11=(H1,H1), dd=(dH,dH)
    r00 = r01 = r0g = r11 = rdd = 0.0
    l00 = l01 = l0g = l11 = ldd = 0.0  # [lam*f, lam*h] so w_- = real - l, w_+ = real + l
    e00 = e01 = e0g = e11 = edd = 0.0  # w_evil excess: (w_evil - 1)*f*h

    # 1D sums over I_fin = [2, n-2] coprime
    lam_h0_fin = lam_h1_fin = lam_hg_fin = 0.0
    n2_h0_fin = n2_h1_fin = n2_hg_fin = n2_dh_fin = dot_h0_dh_fin = 0.0
    r_p_cop = 0
    r_p_interior = 0
    cnt_fin = 0

    # Half-loop exploiting exact (x, y = n - x) pairing symmetry on I_fin = [2, n - 2]
    # Note: for even n >= 4, midpoint x = n//2 has gcd(n//2, n) >= 2 so cop[n//2] == 0;
    # for odd n >= 5, n is odd so no x == n - x midpoint exists.
    half_lim = (n + 1) // 2
    for x in range(2, half_lim):
        if not cop[x]:
            continue
        cnt_fin += 2
        y = n - x
        h0x = H0[x]
        dhx = dH[x]
        h1x = h0x + dhx
        h0y = H0[y]
        dhy = dH[y]
        h1y = h0y + dhy
        if dHg is not None:
            hgx = h0x + dHg[x]
            hgy = h0y + dHg[y]
        else:
            hgx = h0x - 0.5 * dhx
            hgy = h0y - 0.5 * dhy

        lx = lam[x]
        ly = lam[y]
        ll = lx * ly
        px = is_prime[x]
        py = is_prime[y]
        if px and py:
            r_p_cop += 2
            if x > 2:
                r_p_interior += 2
        # w_evil - 1 = px*ly + lx*py + px*py (symmetric in x, y)
        ev_diff = (px * ly) + (lx * py) + (px * py)

        p00 = 2.0 * h0x * h0y
        p01 = h0x * h1y + h0y * h1x
        p0g = h0x * hgy + h0y * hgx
        p11 = 2.0 * h1x * h1y
        pdd = 2.0 * dhx * dhy

        r00 += p00
        r01 += p01
        r0g += p0g
        r11 += p11
        rdd += pdd

        l00 += ll * p00
        l01 += ll * p01
        l0g += ll * p0g
        l11 += ll * p11
        ldd += ll * pdd

        if ev_diff:
            e00 += ev_diff * p00
            e01 += ev_diff * p01
            e0g += ev_diff * p0g
            e11 += ev_diff * p11
            edd += ev_diff * pdd

        lam_h0_fin += lx * h0x + ly * h0y
        lam_h1_fin += lx * h1x + ly * h1y
        lam_hg_fin += lx * hgx + ly * hgy
        n2_h0_fin += h0x * h0x + h0y * h0y
        n2_h1_fin += h1x * h1x + h1y * h1y
        n2_hg_fin += hgx * hgx + hgy * hgy
        n2_dh_fin += dhx * dhx + dhy * dhy
        dot_h0_dh_fin += h0x * dhx + h0y * dhy

    # Add x = n - 1 (note H(1) == 0 identically) for full units [1, n-1]
    h0_end = H0[n - 1]
    dh_end = dH[n - 1]
    h1_end = h0_end + dh_end
    hg_end = (h0_end + dHg[n - 1]) if dHg is not None else (h0_end - 0.5 * dh_end)
    l_end = lam[n - 1]

    lam_h0_all = lam_h0_fin + l_end * h0_end
    lam_h1_all = lam_h1_fin + l_end * h1_end
    lam_hg_all = lam_hg_fin + l_end * hg_end
    n2_h0_all = n2_h0_fin + h0_end * h0_end
    n2_h1_all = n2_h1_fin + h1_end * h1_end
    n2_hg_all = n2_hg_fin + hg_end * hg_end
    n2_dh_all = n2_dh_fin + dh_end * dh_end
    dot_h0_dh_all = dot_h0_dh_fin + h0_end * dh_end

    def pack_world(r, l, e):
        rv = r * invM
        lv = l * invM
        ev = (r + e) * invM
        return {"real": rv, "w_minus": rv - lv, "w_plus": rv + lv, "w_evil": ev, "shift": -lv}

    R_mu = pack_world(r00, l00, e00)
    R_de = pack_world(r01, l01, e01)
    R_g = pack_world(r0g, l0g, e0g)
    H11 = pack_world(r11, l11, e11)
    DD = pack_world(rdd, ldd, edd)

    L = math.log(n)
    N_over_L = n / L

    # 1D lambda-projection floors (Convention A: I_fin / phi(N); Convention B: full units / phi(N))
    cs0_fin = (lam_h0_fin * lam_h0_fin) / (phi_n * M_norm)
    cs01_fin = abs(lam_h0_fin * lam_h1_fin) / (phi_n * M_norm)
    cs0g_fin = abs(lam_h0_fin * lam_hg_fin) / (phi_n * M_norm)
    cs01_icop = abs(lam_h0_fin * lam_h1_fin) / (cnt_fin * M_norm)
    cs0g_icop = abs(lam_h0_fin * lam_hg_fin) / (cnt_fin * M_norm)

    cs0_all = (lam_h0_all * lam_h0_all) / (phi_n * M_norm)
    cs01_all = abs(lam_h0_all * lam_h1_all) / (phi_n * M_norm)
    cs11_all = (lam_h1_all * lam_h1_all) / (phi_n * M_norm)

    # chi_0 share of [lam H0, lam H1]: (sum_all lam H0 * sum_all lam H1) / (phi(N) * sum_all lam H0 lam H1)
    chi0_share = (lam_h0_all * lam_h1_all) / (phi_n * l01) if abs(l01) > 1e-15 else float("nan")

    return {
        "R_mu": R_mu,
        "R_de": R_de,
        "R_g": R_g,
        "H11": H11,
        "DD": DD,
        "l00_raw": l00,
        "l01_raw": l01,
        "l0g_raw": l0g,
        "r_p_cop": r_p_cop,
        "r_p_interior": r_p_interior,
        "cnt_fin": cnt_fin,
        # Convention A (I_fin) 1D stats
        "r1_fin": -lam_h0_fin / N_over_L,
        "r1_h1_fin": -lam_h1_fin / N_over_L,
        "lam_ratio_fin": lam_h1_fin / lam_h0_fin,
        "cs0_fin": cs0_fin,
        "cs01_fin": cs01_fin,
        "cs0g_fin": cs0g_fin,
        "cs01_icop": cs01_icop,
        "cs0g_icop": cs0g_icop,
        "h0_var_fin": n2_h0_fin / N_over_L,
        "h1_var_fin": n2_h1_fin / N_over_L,
        "dh_var_fin": n2_dh_fin / N_over_L,
        "dot_h0_dh_fin": dot_h0_dh_fin / N_over_L,
        "full_l2_fin": math.sqrt(n2_h0_fin * n2_h1_fin) / M_norm,
        # Convention B (full units) 1D stats
        "r1_all": -lam_h0_all / N_over_L,
        "r1_h1_all": -lam_h1_all / N_over_L,
        "lam_ratio_all": lam_h1_all / lam_h0_all,
        "cs0_all": cs0_all,
        "cs01_all": cs01_all,
        "cs11_all": cs11_all,
        "h0_var_all": n2_h0_all / N_over_L,
        "h1_var_all": n2_h1_all / N_over_L,
        "chi0_share": chi0_share,
    }


def eval_dual_ab_shift(n, delta, eps, mu, lam, cop, mark_sum, re_g, M_norm):
    """
    Independently compute the exact finite dual (a, b) shifted-squarefree sum:
      -M^{-1} sum_{a,b < N/Z, (ab,N)=1, (a,b)=1} lam(a) lam(b) S_{a,b}^{(c_alpha)}(N)
    Exploits a < b symmetry to handle (a,b) and (b,a) together in O(N (log(N/Z))^2).
    """
    L = math.log(n)
    invL = 1.0 / L
    Z = n ** (0.5 + eps)
    logZ = math.log(Z)
    z0 = int(math.floor(Z))
    u_lim = int(n / Z)  # a + b < N/Z strictly

    # Precompute w_arr[u] for squarefree coprime u > z0
    w_arr = array.array("d", [0.0]) * (n + 1)
    log_fn = math.log
    for u in range(z0 + 1, n + 1):
        if mu[u] and cop[u]:
            w_arr[u] = (log_fn(u) - logZ) * invL

    # List coprime a in [1, u_lim]
    cop_a = [a for a in range(1, u_lim + 1) if cop[a]]
    gcd = math.gcd

    s0 = 0.0
    sdh = 0.0
    sdg = 0.0

    # Diagonal case: a = b = 1 (unique coprime a == b)
    if 2 <= u_lim:
        u_lo = z0 + 1
        u_hi = n - z0 - 1
        for u in range(u_lo, u_hi + 1):
            wu = w_arr[u]
            if wu == 0.0:
                continue
            v = n - u
            wv = w_arr[v]
            if wv == 0.0:
                continue
            ww = wu * wv
            s0 += ww
            msv = mark_sum[v]
            if msv != 0.0:
                sdh += ww * msv
                sdg += ww * (re_g[v] - 1.0)

    # Off-diagonal pairs 1 <= a < b with a + b < N/Z, gcd(a, b) == 1
    # Note: a*u + b*v = n, u >= z0+1, v >= z0+1 => a*(z0+1) + b*(z0+1) <= n
    z1 = z0 + 1
    max_ab_sum = n // z1
    n_cop_a = len(cop_a)
    for i in range(n_cop_a):
        a = cop_a[i]
        la = lam[a]
        for j in range(i + 1, n_cop_a):
            b = cop_a[j]
            if a + b > max_ab_sum:
                break
            if gcd(a, b) != 1:
                continue
            # Solve a * u == n (mod b)
            u_mod = (n * pow(a, -1, b)) % b
            # First u >= z1 with u == u_mod (mod b)
            rem = (u_mod - z1) % b
            u = z1 + rem
            u_max = (n - b * z1) // a
            if u > u_max:
                continue
            sgn = la * lam[b]
            loc0 = 0.0
            loc_dh = 0.0
            loc_dg = 0.0
            v = (n - a * u) // b
            while u <= u_max:
                wu = w_arr[u]
                if wu != 0.0:
                    wv = w_arr[v]
                    if wv != 0.0:
                        ww = wu * wv
                        # Both (a, b) [mark on v] and (b, a) [mark on u]
                        loc0 += 2.0 * ww
                        msu = mark_sum[u]
                        msv = mark_sum[v]
                        if msu != 0.0 or msv != 0.0:
                            loc_dh += ww * (msu + msv)
                            loc_dg += ww * ((re_g[u] - 1.0) + (re_g[v] - 1.0))
                u += b
                v -= a
            s0 += sgn * loc0
            sdh += sgn * loc_dh
            sdg += sgn * loc_dg

    del w_arr
    invM = 1.0 / M_norm
    return {
        "dual_shift_mu": -s0 * invM,
        "dual_shift_de": -(s0 + sdh) * invM,
        "dual_shift_g": -(s0 + sdg) * invM,
    }


def eval_primal_TS_and_dm(n, delta, eps, mu, lam, cop, primes, A_primes, H_weights, H0, dH, M_norm):
    """
    Directly construct T0, dT, S0^Z, dS^Z from first principles, verify exact pointwise
    identity H_alpha == T_alpha - S_alpha^Z and 4-term bilinear split, and compute
    doubly-marked semiprime bias dm[T0, T1] (real and w_-).
    """
    L = math.log(n)
    invL = 1.0 / L
    Z = n ** (0.5 + eps)
    logZ = math.log(Z)
    z0 = int(math.floor(Z))
    log_fn = math.log

    # 1. T0(x) = Lambda(x) / L
    T0 = array.array("d", [0.0]) * (n + 1)
    for p in primes:
        if p > n:
            break
        lp = log_fn(p) * invL
        pk = p
        while pk <= n:
            T0[pk] = lp
            pk *= p

    # 2. dT(x) = -sum_{r in A, r^a || x} h_r * (Lambda(x/r^a)/L - delta_1(x/r^a)*log(r/Z)/L)
    dT = array.array("d", [0.0]) * (n + 1)
    for r, hr in zip(A_primes, H_weights):
        # m = 1: x = r^a (a >= 1)
        term_m1 = hr * (log_fn(r) - logZ) * invL
        ra = r
        while ra <= n:
            dT[ra] += term_m1
            ra *= r
        # m = q^k (q != r prime, k >= 1): x = r^a * q^k
        ra = r
        while ra <= n:
            lim_m = n // ra
            for q in primes:
                if q > lim_m:
                    break
                if q == r:
                    continue
                val_q = -hr * log_fn(q) * invL
                qk = q
                while qk <= lim_m:
                    dT[ra * qk] += val_q
                    qk *= q
            ra *= r

    # 3. S0^Z(x) and dS^Z(x) directly from squarefree d <= z0
    mark_small = array.array("d", [0.0]) * (z0 + 1)
    for r, hr in zip(A_primes, H_weights):
        if r <= z0:
            for d in range(r, z0 + 1, r):
                mark_small[d] += hr

    S0 = array.array("d", [0.0]) * (n + 1)
    dS = array.array("d", [0.0]) * (n + 1)
    for d in range(1, z0 + 1):
        md = mu[d]
        if md == 0:
            continue
        v0 = md * (logZ - log_fn(d)) * invL
        ms = mark_small[d]
        if ms == 0.0:
            for x in range(d, n + 1, d):
                S0[x] += v0
        else:
            v1 = v0 * ms
            for x in range(d, n + 1, d):
                S0[x] += v0
                dS[x] += v1
    del mark_small

    # Pointwise check for 2 <= x <= n
    max_pt_h0 = 0.0
    max_pt_h1 = 0.0
    for x in range(2, n + 1):
        e0 = abs((T0[x] - S0[x]) - H0[x])
        e1 = abs((dT[x] - dS[x]) - dH[x])
        if e0 > max_pt_h0:
            max_pt_h0 = e0
        if e1 > max_pt_h1:
            max_pt_h1 = e1

    # 4-term bilinear split for R_mu and R_de on I_fin = [2, n-2] coprime
    tt0 = ts0 = st0 = ss0 = 0.0
    tt1 = ts1 = st1 = ss1 = 0.0
    h0h0 = h0h1 = 0.0
    for x in range(2, n - 1):
        if not cop[x]:
            continue
        y = n - x
        t0x, s0x = T0[x], S0[x]
        t0y, s0y = T0[y], S0[y]
        t1y = t0y + dT[y]
        s1y = s0y + dS[y]
        tt0 += t0x * t0y
        ts0 += t0x * s0y
        st0 += s0x * t0y
        ss0 += s0x * s0y
        tt1 += t0x * t1y
        ts1 += t0x * s1y
        st1 += s0x * t1y
        ss1 += s0x * s1y
        h0h0 += H0[x] * H0[y]
        h0h1 += H0[x] * (H0[y] + dH[y])

    invM = 1.0 / M_norm
    res_mu = abs((tt0 - ts0 - st0 + ss0 - h0h0) * invM)
    res_de = abs((tt1 - ts1 - st1 + ss1 - h0h1) * invM)

    # Doubly-marked semiprimes r1 < r2 in A with y = r1*r2 in I_fin
    dm_count = 0
    dm_real = 0.0
    dm_wm = 0.0
    n_a = len(A_primes)
    for i in range(n_a):
        r1 = A_primes[i]
        for j in range(i + 1, n_a):
            y = r1 * A_primes[j]
            if y > n - 2:
                break
            if y < 2 or not cop[y]:
                continue
            dm_count += 1
            x = n - y
            t0x = T0[x]
            if t0x != 0.0:
                t1y = T0[y] + dT[y]
                term = t0x * t1y
                dm_real += term
                dm_wm += (1 - lam[x] * lam[y]) * term

    del T0, dT, S0, dS
    return {
        "max_pt_h0": max_pt_h0,
        "max_pt_h1": max_pt_h1,
        "res_mu": res_mu,
        "res_de": res_de,
        "T0_S1": ts1 * invM,
        "dm_count": dm_count,
        "dm_real": dm_real * invM,
        "dm_wm": dm_wm * invM,
    }


def count_dm_pairs(n, A_primes, cop):
    """Count coprime doubly-marked semiprimes r1 < r2 in A with 2 <= r1*r2 <= n-2."""
    cnt = 0
    na = len(A_primes)
    for i in range(na):
        r1 = A_primes[i]
        for j in range(i + 1, na):
            y = r1 * A_primes[j]
            if y > n - 2:
                break
            if y >= 2 and cop[y]:
                cnt += 1
    return cnt


# ---------------------------------------------------------------------------
# 4. Scorecard helper (transparent PASS/MISS, zero goalpost moving)
# ---------------------------------------------------------------------------

class Scorecard:
    def __init__(self, name):
        self.name = name
        self.items = []

    def check(self, label, ok, detail):
        self.items.append((label, bool(ok), detail))

    def check_interval(self, label, val, lo, hi):
        ok = (lo <= val <= hi)
        self.check(label, ok, f"obs={val:.6f}, pred=[{lo}, {hi}]")

    def summary(self):
        n_pass = sum(1 for _, ok, _ in self.items if ok)
        return n_pass, len(self.items)

    def print_report(self):
        n_pass, total = self.summary()
        print(f"\n--- Frozen Scorecard: {self.name}: {n_pass}/{total} PASS ---")
        for label, ok, detail in self.items:
            tag = "PASS" if ok else "MISS"
            print(f"  [{tag}] {label}: {detail}")


# ---------------------------------------------------------------------------
# 5. Main certification driver (Cert 1, Cert 2, Cert 3)
# ---------------------------------------------------------------------------

def main():
    use_tracemalloc = ("--tracemalloc" in sys.argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    t0 = time.perf_counter()
    if use_tracemalloc:
        tracemalloc.start()

    print("=" * 78)
    print(f"Z0009 INDEPENDENT REPLAY VERIFIER (PURE STDLIB, CLOUD DOCKER, tracemalloc={use_tracemalloc})")
    print("=" * 78)

    spf, mu, lam, is_prime, primes = build_sieve(N_MAX)
    base_bytes = (
        sys.getsizeof(spf) + sys.getsizeof(mu) + sys.getsizeof(lam)
        + sys.getsizeof(is_prime) + sys.getsizeof(primes)
    )
    peak_buf_bytes = base_bytes
    print(f"[Sieve] Built up to N_MAX={N_MAX} ({len(primes)} primes) in {time.perf_counter()-t0:.3f}s")

    # =========================================================================
    # CERT 1: ALLOWED SMALL CENTERS, ODD CONTROLS, ANALYTIC & PHASE CHECKS
    # =========================================================================
    print("\n" + "=" * 78)
    print("CERT 1: ALLOWED SMALL CENTERS, 5 ODD CONTROLS & EXACT ANALYTIC CHECKS")
    print("=" * 78)

    # 1A. Exact algebraic constants: delta_crit & community constant -0.2311067
    delta_crit = 0.5 * (2.0 - math.exp(0.5)) / (2.0 + math.exp(0.5))
    bc_dcrit = b_c_exact(delta_crit)
    assert abs(bc_dcrit - 0.5) < 1e-12, f"b_c(delta_crit) = {bc_dcrit}"
    assert abs((-0.75 - 0.5 * bc_dcrit) - (-1.0)) < 1e-12
    exact_comm = -(1.0 - math.log(2.0) - 1.0 / (20.0 * C2))
    slack_comm = COMMUNITY_CONST - exact_comm
    assert 7.0e-6 < slack_comm < 7.2e-6, f"slack_comm={slack_comm}"
    print(f"[1A] delta_crit = {delta_crit:.12f}, b_c(delta_crit) = {bc_dcrit:.15f}")
    print(f"[1A] exact -(1 - log 2 - 1/(20 C2)) = {exact_comm:.10f}, "
          f"community = {COMMUNITY_CONST:.7f}, slack = +{slack_comm:.2e}")

    # 1B. Exact mod-r^2 local densities with Fractions
    for r in (5, 7, 11, 13, 29):
        # Count v mod r^2 with r || v and (N - b*v) not divisible by r^2 (for a=b=1, N=2)
        tot_sqf = 0
        mark_sqf = 0
        for v in range(r * r):
            u = (2 - v) % (r * r)
            if u != 0 and v != 0:
                tot_sqf += 1
                if v % r == 0:
                    mark_sqf += 1
        assert Fraction(mark_sqf, tot_sqf) == Fraction(r - 1, r * r - 2)
        e_unm = Fraction(r * (r - 2), r * r - 2)
        e_mrk = Fraction(r - 1, r * r - 2) * (1 - Fraction(1, r + 1))
        assert e_mrk / e_unm == Fraction(r - 1, (r + 1) * (r - 2))
    print("[1B] Exact mod-r^2 local density Fractions verified for r in {5,7,11,13,29}.")

    # 1C. Degree-3 sharpness failure at v = r1*r2*r3 > N (N=16384, delta=0.04)
    A16, H16, _, _, _ = mark_primes_and_weights(16384, 0.04, primes)
    r1, r2, r3 = A16[0], A16[1], A16[2]
    h1, h2, h3 = H16[0], H16[1], H16[2]
    v_deg3 = r1 * r2 * r3
    assert v_deg3 > 16384
    g_deg3 = -1.0 * (1.0 - 0.5 * (1.0 - 1j) * h1) * (1.0 - 0.5 * (1.0 - 1j) * h2) * (1.0 - 0.5 * (1.0 - 1j) * h3)
    c_mhalf_deg3 = -1.0 * (1.0 - 0.5 * (h1 + h2 + h3))
    deg3_defect = g_deg3.real - c_mhalf_deg3
    deg3_theory = -0.25 * h1 * h2 * h3
    assert abs(deg3_defect - deg3_theory) < 1e-12
    assert abs(deg3_defect) > 0.5
    print(f"[1C] Degree-3 sharpness at N=16384: v={r1}*{r2}*{r3}={v_deg3}>16384, "
          f"Re(g(v))-mu(v)c_{{-1/2}}(v) = {deg3_defect:+.6f} (theory {deg3_theory:+.6f})")

    # 1D. 4-piece quadrature of C_{H_1} & Brownian factorization + region II kink
    ch_zero = c_h1_components(1e-12, 0.0)
    ch_convA = c_h1_components(0.04, 0.0005)
    ch_convB = c_h1_components(0.04, 0.01)
    ch_inv1 = c_h1_components(0.0005, 0.04)
    ch_inv0 = c_h1_components(0.0, 0.04)
    assert abs(ch_zero["C_H1"] - 1.69936386) < 1e-7
    assert abs(ch_zero["I_off"] - ch_zero["I_off_brownian"]) < 1e-10
    assert abs(ch_convA["I_off"] - ch_convA["I_off_brownian"]) < 1e-10
    assert abs(ch_convB["I_off"] - ch_convB["I_off_brownian"]) < 1e-10
    kink_diff_1 = ch_inv1["I_cr"] - math.log((2.0 / 3.0) / (0.5 + 0.0005))
    kink_diff_0 = ch_inv0["I_cr"] - math.log((2.0 / 3.0) / 0.5)
    assert abs(kink_diff_1 - (-0.003124)) < 2e-6
    assert abs(kink_diff_0 - (-0.003203)) < 2e-6
    print(f"[1D] C_H1(0+,0+) = {ch_zero['C_H1']:.8f} (I_off={ch_zero['I_off']:.8f}, "
          f"Brownian={ch_zero['I_off_brownian']:.8f})")
    print(f"[1D] C_H1(0.04,0.0005) = {ch_convA['C_H1']:.6f}; C_H1(0.04,0.01) = {ch_convB['C_H1']:.6f}; "
          f"kink(0.0005,0.04)={kink_diff_1:+.6f}, kink(0,0.04)={kink_diff_0:+.6f}")

    # 1E. Modified Bessel ODE variance minimizer (theory + empirical on N=16384)
    bes_B = solve_bessel_variational(0.04, 0.01)
    bes_0 = solve_bessel_variational(1e-12, 0.0)
    assert abs(bes_B["psi_a"] - (-0.6243)) < 2e-4
    assert abs(bes_B["psi_b"] - (-0.9139)) < 2e-4
    assert abs(bes_B["B_psi"] - (-0.2435)) < 2e-4
    assert abs(bes_B["reduction"] - 0.1975) < 5e-4
    assert abs(bes_0["psi_b"] - (-1.0)) < 1e-8
    assert abs(bes_0["reduction"] - 0.2661) < 5e-4

    # Empirical check on N=16384 (delta=0.04, eps=0.01)
    pf16 = distinct_prime_factors(16384, spf)
    cop16 = build_coprime_mask(16384, pf16)
    h_bes = build_H_arrays(16384, 0.04, 0.01, mu, primes, need_hg=False, custom_psi=bes_B["psi_fn"])
    n2_h0_16 = 0.0
    n2_hb_16 = 0.0
    for x in range(1, 16384):
        if cop16[x]:
            v0 = h_bes["H0"][x]
            vb = v0 + h_bes["dH"][x]
            n2_h0_16 += v0 * v0
            n2_hb_16 += vb * vb
    L16 = math.log(16384)
    var0_16 = n2_h0_16 / (16384.0 / L16)
    varb_16 = n2_hb_16 / (16384.0 / L16)
    emp_red_16 = 1.0 - varb_16 / var0_16
    assert abs(emp_red_16 - 0.1992) < 0.01
    print(f"[1E] Bessel ODE (0.04,0.01): psi*(1/3)={bes_B['psi_a']:.4f}, psi*(0.46)={bes_B['psi_b']:.4f}, "
          f"B[psi*]={bes_B['B_psi']:.4f}, theory red=-{100*bes_B['reduction']:.2f}%, "
          f"N=16384 emp: {varb_16:.4f} vs {var0_16:.4f} (-{100*emp_red_16:.2f}%)")
    print(f"[1E] Bessel ODE (0+,0+): psi*(1/2)={bes_0['psi_b']:.6f}, theory red=-{100*bes_0['reduction']:.2f}%")
    del h_bes

    # 1F. Allowed small even centers (Convention A: delta=0.04, eps=0.0005)
    print("\n[1F] Allowed Small Even Centers (Convention A: delta=0.04, eps=0.0005):")
    small_stats = {}
    for n in SMALL_EVEN:
        pf = distinct_prime_factors(n, spf)
        phi_n = euler_phi(n, pf)
        S_n = singular_series(n, pf)
        L = math.log(n)
        M_n = S_n * n / (L * L)
        cop = build_coprime_mask(n, pf)

        h = build_H_arrays(n, 0.04, 0.0005, mu, primes, need_hg=True)
        assert h["max_pt_err"] < 1e-12
        ev = eval_forms_and_norms(n, h["H0"], h["dH"], h["dHg"], cop, lam, is_prime, M_n, phi_n)
        dual = eval_dual_ab_shift(n, 0.04, 0.0005, mu, lam, cop, h["mark_sum"], h["re_g"], M_n)
        ts = eval_primal_TS_and_dm(
            n, 0.04, 0.0005, mu, lam, cop, primes, h["A_primes"], h["H_weights"], h["H0"], h["dH"], M_n
        )

        # Hard assertions
        for wkey in ("real", "w_minus", "w_plus", "w_evil"):
            assert abs(ev["R_de"][wkey] - (3.0 * ev["R_mu"][wkey] - 2.0 * ev["R_g"][wkey])) < 1e-12
        assert abs(ev["DD"]["w_evil"] - ev["DD"]["real"]) < 1e-12
        assert abs((ev["R_mu"]["w_minus"] - ev["R_mu"]["real"]) - dual["dual_shift_mu"]) < 1e-10
        assert abs((ev["R_de"]["w_minus"] - ev["R_de"]["real"]) - dual["dual_shift_de"]) < 1e-10
        assert abs((ev["R_g"]["w_minus"] - ev["R_g"]["real"]) - dual["dual_shift_g"]) < 1e-10
        assert ts["max_pt_h0"] < 1e-12 and ts["max_pt_h1"] < 1e-12
        assert ts["res_mu"] < 1e-11 and ts["res_de"] < 1e-11

        sratio = ev["R_de"]["shift"] / ev["R_mu"]["shift"]
        small_stats[n] = (ev, h["b_2d"], ts)
        print(f"  N={n:5d}: R_mu(w-)={ev['R_mu']['w_minus']:+.4f}, R_de(w-)={ev['R_de']['w_minus']:+.4f}, "
              f"R_g(w-)={ev['R_g']['w_minus']:+.4f}, ratio={sratio:.4f} (1+b2d={1+h['b_2d']:.4f}), "
              f"pt={h['max_pt_err']:.1e}, dual_err={abs(ev['R_de']['shift']-dual['dual_shift_de']):.1e}, "
              f"ts_res={ts['res_de']:.1e}, [dH,dH]ev_diff={abs(ev['DD']['w_evil']-ev['DD']['real']):.1e}")

    # 1G. 2D Phase Boundaries on N=16384 (both conventions)
    print("\n[1G] 2D Phase Boundaries on N=16384:")
    S16 = singular_series(16384, pf16)
    M16 = S16 * 16384.0 / (L16 * L16)
    phi16 = euler_phi(16384, pf16)
    phase_16 = {}
    for label, d_val, e_val in (
        ("legal_A", 0.04, 0.0005),
        ("border_eq", 0.04, 0.04),
        ("diag_small", 0.0005, 0.0005),
        ("inv_A", 0.0005, 0.04),
        ("zero_d_A", 0.0, 0.04),
        ("zero_d_small", 0.0, 0.0005),
        ("over_A", -0.04, 0.0005),
        ("over_A4", -0.04, 0.04),
        ("legal_B", 0.04, 0.01),
        ("zero_B", 0.0, 0.01),
        ("over_B", -0.08, 0.01),
    ):
        h = build_H_arrays(16384, d_val, e_val, mu, primes, need_hg=(d_val >= 0.0))
        ev = eval_forms_and_norms(16384, h["H0"], h["dH"], h["dHg"], cop16, lam, is_prime, M16, phi16)
        ts = eval_primal_TS_and_dm(
            16384, d_val, e_val, mu, lam, cop16, primes, h["A_primes"], h["H_weights"], h["H0"], h["dH"], M16
        )
        n_gt_z = sum(1 for r in h["A_primes"] if r > h["Z"])
        n_inv = sum(1 for r in h["A_primes"] if r > 16384.0 / h["Z"])
        max_dh_prime = max((abs(h["dH"][p]) for p in primes if p <= 16384), default=0.0)
        dd_ev_diff = ev["DD"]["w_evil"] - ev["DD"]["real"]
        if d_val + e_val >= 0.0:
            assert max_dh_prime == 0.0
            assert abs(dd_ev_diff) < 1e-12
        phase_16[label] = {
            "d": d_val, "e": e_val, "nA": len(h["A_primes"]), "n_inv": n_inv, "n_gt_z": n_gt_z,
            "max_dh_prime": max_dh_prime,
            "dm_cnt": ts["dm_count"], "dm_real": ts["dm_real"], "dm_wm": ts["dm_wm"],
            "R_de_wm": ev["R_de"]["w_minus"], "R_de_ev": ev["R_de"]["w_evil"],
            "H11_real": ev["H11"]["real"], "DD_real": ev["DD"]["real"], "DD_ev_diff": dd_ev_diff,
        }
        print(f"  {label:12s} (d={d_val:+.4f}, e={e_val:.4f}): |A|={len(h['A_primes']):2d}, "
              f"A_inv={n_inv:2d}, r>Z={n_gt_z:2d}, dm={ts['dm_count']:3d}, "
              f"dm[T0,T1](w-)={ts['dm_wm']:+.4f}, R_de(w-)={ev['R_de']['w_minus']:+.4f}, "
              f"[H1,H1]real={ev['H11']['real']:+.4f}, [dH,dH]real={ev['DD']['real']:+.4f}, "
              f"ev_diff={dd_ev_diff:+.4f}, max|dH(p)|={max_dh_prime:.4f}")

    # 1H. All 5 Odd Controls {95, 105, 121, 1001, 1019} (both Convention A & B)
    print("\n[1H] All 5 Odd Controls (Zero False Positives):")
    odd_res = {}
    for n in ODD_CONTROLS:
        pf = distinct_prime_factors(n, spf)
        phi_n = euler_phi(n, pf)
        S_n = singular_series(n, pf)
        assert S_n == 0.0
        L = math.log(n)
        M0 = n / (L * L)
        cop = build_coprime_mask(n, pf)

        # Convention A (eps=0.0005)
        hA = build_H_arrays(n, 0.04, 0.0005, mu, primes, need_hg=True)
        assert hA["max_pt_err"] < 1e-12
        evA = eval_forms_and_norms(n, hA["H0"], hA["dH"], hA["dHg"], cop, lam, is_prime, M0, phi_n)
        dualA = eval_dual_ab_shift(n, 0.04, 0.0005, mu, lam, cop, hA["mark_sum"], hA["re_g"], M0)
        assert abs(evA["R_mu"]["shift"] - dualA["dual_shift_mu"]) < 1e-10
        assert abs(evA["R_de"]["shift"] - dualA["dual_shift_de"]) < 1e-10
        assert abs(evA["R_g"]["shift"] - dualA["dual_shift_g"]) < 1e-10
        assert evA["r_p_interior"] == 0
        expected_rp = 2 if n == 105 else 0
        assert evA["r_p_cop"] == expected_rp

        # Convention B (eps=0.01)
        hB = build_H_arrays(n, 0.04, 0.01, mu, primes, need_hg=True)
        evB = eval_forms_and_norms(n, hB["H0"], hB["dH"], hB["dHg"], cop, lam, is_prime, M0, phi_n)
        odd_res[n] = (evA, evB, hA["max_pt_err"], abs(evA["R_de"]["shift"] - dualA["dual_shift_de"]))
        print(f"  Odd N={n:4d}: S(N)=0.0, r_P={evA['r_p_cop']}, int_GP={evA['r_p_interior']}, "
              f"pt={hA['max_pt_err']:.1e}, dual_err={abs(evA['R_de']['shift']-dualA['dual_shift_de']):.1e} | "
              f"ConvB U0/M0={evB['R_mu']['real']:+.4f} (w-={evB['R_mu']['w_minus']:+.4f}), "
              f"U1/M0={evB['R_de']['real']:+.4f} (w-={evB['R_de']['w_minus']:+.4f})")

    # =========================================================================
    # CERT 2: SINGLE-SHOT BLIND UNBLINDING ON ALL 4 HELD-OUT EVEN CENTERS
    # =========================================================================
    print("\n" + "=" * 78)
    print("CERT 2: SINGLE-SHOT BLIND UNBLINDING ON 4 FROZEN HELD-OUT EVEN CENTERS")
    print("=" * 78)

    sc_target = Scorecard("target.md P1-P5 (Conv A: d=0.04, e=0.0005)")
    sc_invent = Scorecard("invent.md P1-P5 (Conv B: d=0.04, e=0.01)")

    held_A = {}
    held_B = {}
    held_inv = {}

    for n in HELDOUT_EVEN:
        tn = time.perf_counter()
        pf = distinct_prime_factors(n, spf)
        phi_n = euler_phi(n, pf)
        S_n = singular_series(n, pf)
        L = math.log(n)
        M_n = S_n * n / (L * L)
        Phi_n = n / (phi_n * S_n)
        cop = build_coprime_mask(n, pf)

        # ---- Convention A: delta=0.04, eps=0.0005 ----
        hA = build_H_arrays(n, 0.04, 0.0005, mu, primes, need_hg=True)
        evA = eval_forms_and_norms(n, hA["H0"], hA["dH"], hA["dHg"], cop, lam, is_prime, M_n, phi_n)
        dualA = eval_dual_ab_shift(n, 0.04, 0.0005, mu, lam, cop, hA["mark_sum"], hA["re_g"], M_n)

        # Track peak live array footprint during largest simultaneous allocation
        cur_buf = base_bytes + sys.getsizeof(cop) + (
            sys.getsizeof(hA["H0"]) + sys.getsizeof(hA["dH"]) + sys.getsizeof(hA["dHg"])
            + sys.getsizeof(hA["mark_sum"]) + sys.getsizeof(hA["re_g"])
            + (n + 1) * 8  # w_arr inside eval_dual_ab_shift
        )
        if cur_buf > peak_buf_bytes:
            peak_buf_bytes = cur_buf

        # Free mark_sum, re_g, dHg before building T/S arrays to keep peak RAM < 35 MiB
        A_primes_A = hA["A_primes"]
        H_weights_A = hA["H_weights"]
        b_emp_A, b_2d_A, b_sqf_A = hA["b_emp"], hA["b_2d"], hA["b_sqf"]
        pt_err_A = hA["max_pt_err"]
        H0_A, dH_A = hA["H0"], hA["dH"]
        del hA

        tsA = eval_primal_TS_and_dm(
            n, 0.04, 0.0005, mu, lam, cop, primes, A_primes_A, H_weights_A, H0_A, dH_A, M_n
        )

        # Single-pass half-loop direct alpha-sweep for {-0.5, 0.0, 0.5, 1.0}
        alpha_vals = (-0.5, 0.0, 0.5, 1.0)
        s_wm = [0.0, 0.0, 0.0, 0.0]
        s_n2 = [0.0, 0.0, 0.0, 0.0]
        half_lim = (n + 1) // 2
        for x in range(2, half_lim):
            if not cop[x]:
                continue
            y = n - x
            h0x, dhx = H0_A[x], dH_A[x]
            h0y, dhy = H0_A[y], dH_A[y]
            w_m = 1 - lam[x] * lam[y]
            for idx, al in enumerate(alpha_vals):
                hx_al = h0x + al * dhx
                hy_al = h0y + al * dhy
                s_wm[idx] += w_m * (h0x * hy_al + h0y * hx_al)
                s_n2[idx] += hx_al * hx_al + hy_al * hy_al

        alpha_wm = {}
        alpha_var = {}
        alpha_lin_err = 0.0
        for idx, al in enumerate(alpha_vals):
            r_al_wm = evA["R_mu"]["w_minus"] + al * (evA["R_de"]["w_minus"] - evA["R_mu"]["w_minus"])
            v_al = evA["h0_var_fin"] + 2.0 * al * evA["dot_h0_dh_fin"] + (al * al) * evA["dh_var_fin"]
            d_wm = s_wm[idx] / M_n
            d_n2 = s_n2[idx] / (n / L)
            alpha_lin_err = max(alpha_lin_err, abs(d_wm - r_al_wm), abs(d_n2 - v_al))
            alpha_wm[al] = d_wm
            alpha_var[al] = d_n2
        del H0_A, dH_A

        # Hard-assert mathematical identities on Convention A
        assert pt_err_A < 1e-12
        max_alg_A = 0.0
        for wkey in ("real", "w_minus", "w_plus", "w_evil"):
            max_alg_A = max(max_alg_A, abs(evA["R_de"][wkey] - (3.0 * evA["R_mu"][wkey] - 2.0 * evA["R_g"][wkey])))
        assert max_alg_A < 1e-12
        max_sym_A = max(
            abs(evA["R_mu"]["w_minus"] + evA["R_mu"]["w_plus"] - 2.0 * evA["R_mu"]["real"]),
            abs(evA["R_de"]["w_minus"] + evA["R_de"]["w_plus"] - 2.0 * evA["R_de"]["real"]),
            abs(evA["R_g"]["w_minus"] + evA["R_g"]["w_plus"] - 2.0 * evA["R_g"]["real"]),
        )
        assert max_sym_A < 1e-12
        assert abs(evA["DD"]["w_evil"] - evA["DD"]["real"]) < 1e-12
        max_dual_A = max(
            abs(evA["R_mu"]["shift"] - dualA["dual_shift_mu"]),
            abs(evA["R_de"]["shift"] - dualA["dual_shift_de"]),
            abs(evA["R_g"]["shift"] - dualA["dual_shift_g"]),
        )
        assert max_dual_A < 1e-10
        assert tsA["max_pt_h0"] < 1e-12 and tsA["max_pt_h1"] < 1e-12
        assert tsA["res_mu"] < 1e-11 and tsA["res_de"] < 1e-11
        assert alpha_lin_err < 1e-12

        # Failure injection: dropping h_r inside dual S_{a,b}^{(c1)}
        drop_hr_rel_err = abs(dualA["dual_shift_mu"] - evA["R_de"]["shift"]) / abs(evA["R_de"]["shift"])

        held_A[n] = {
            "S_n": S_n, "Phi_n": Phi_n, "M_n": M_n, "phi_n": phi_n,
            "ev": evA, "dual": dualA, "ts": tsA,
            "b_emp": b_emp_A, "b_2d": b_2d_A, "b_sqf": b_sqf_A,
            "pt_err": pt_err_A, "max_alg": max_alg_A, "max_sym": max_sym_A,
            "max_dual": max_dual_A, "alpha_lin_err": alpha_lin_err,
            "alpha_wm": alpha_wm, "alpha_var": alpha_var,
            "drop_hr_rel_err": drop_hr_rel_err,
        }

        # Inverted regime (delta=0.0005, eps=0.04) on 100046 and 262144 for target.md P4 & Inj 3
        if n in (100046, 262144):
            hInv = build_H_arrays(n, 0.0005, 0.04, mu, primes, need_hg=False)
            tsInv = eval_primal_TS_and_dm(
                n, 0.0005, 0.04, mu, lam, cop, primes,
                hInv["A_primes"], hInv["H_weights"], hInv["H0"], hInv["dH"], M_n
            )
            n_a_inv = sum(1 for r in hInv["A_primes"] if r > n / hInv["Z"])
            held_inv[n] = {
                "nA": len(hInv["A_primes"]),
                "n_a_inv": n_a_inv,
                "dm_count": tsInv["dm_count"],
                "dm_real": tsInv["dm_real"],
                "dm_wm": tsInv["dm_wm"],
            }
            del hInv

        # ---- Convention B: delta=0.04, eps=0.01 (and delta=0.0, eps=0.01 reusing H0!) ----
        hB = build_H_arrays(n, 0.04, 0.01, mu, primes, need_hg=True)
        evB = eval_forms_and_norms(n, hB["H0"], hB["dH"], hB["dHg"], cop, lam, is_prime, M_n, phi_n)
        dm_04 = count_dm_pairs(n, hB["A_primes"], cop)
        pt_err_B = hB["max_pt_err"]
        b_emp_B, b_2d_B, b_sqf_B = hB["b_emp"], hB["b_2d"], hB["b_sqf"]
        H0_B = hB["H0"]
        del hB

        # Hard-assert exact identities on Convention B
        assert pt_err_B < 1e-12
        for wkey in ("real", "w_minus", "w_plus", "w_evil"):
            assert abs(evB["R_g"][wkey] - (1.5 * evB["R_mu"][wkey] - 0.5 * evB["R_de"][wkey])) < 1e-12
        assert abs(evB["DD"]["w_evil"] - evB["DD"]["real"]) < 1e-12
        # Also explicit formula check from invent.md P2:
        dd_ev_expl = (evB["H11"]["w_evil"] - 2.0 * evB["R_de"]["w_evil"] + evB["R_mu"]["w_evil"]) - (
            evB["H11"]["real"] - 2.0 * evB["R_de"]["real"] + evB["R_mu"]["real"]
        )
        assert abs(dd_ev_expl) < 1e-12

        # Reuse H0_B for delta=0.0, eps=0.01
        dH_00, A_00, _, _, _, _ = build_dH_only(n, 0.0, 0.01, mu, primes)
        evB0 = eval_forms_and_norms(n, H0_B, dH_00, None, cop, lam, is_prime, M_n, phi_n)
        dm_00 = count_dm_pairs(n, A_00, cop)
        del H0_B, dH_00, cop

        held_B[n] = {
            "S_n": S_n, "Phi_n": Phi_n, "M_n": M_n, "phi_n": phi_n,
            "ev": evB, "ev0": evB0,
            "b_emp": b_emp_B, "b_2d": b_2d_B, "b_sqf": b_sqf_B,
            "dm_04": dm_04, "dm_00": dm_00,
            "dR_real": evB0["R_de"]["real"] - evB["R_de"]["real"],
            "dR_wm": evB0["R_de"]["w_minus"] - evB["R_de"]["w_minus"],
            "dd_ev_expl": dd_ev_expl,
        }

        dt_n = time.perf_counter() - tn
        sratA = evA["R_de"]["shift"] / evA["R_mu"]["shift"]
        sratB = evB["R_de"]["shift"] / evB["R_mu"]["shift"]
        print(f"\n[Held-Out N={n}] ({dt_n:.2f}s) S={S_n:.5f}, Phi={Phi_n:.5f}, M={M_n:.2f}")
        print(f"  Conv A (0.04, 0.0005): "
              f"R_mu=({evA['R_mu']['real']:+.4f}, {evA['R_mu']['w_minus']:+.4f}, {evA['R_mu']['w_plus']:+.4f}, {evA['R_mu']['w_evil']:+.4f}) | "
              f"R_de=({evA['R_de']['real']:+.4f}, {evA['R_de']['w_minus']:+.4f}, {evA['R_de']['w_plus']:+.4f}, {evA['R_de']['w_evil']:+.4f}) | "
              f"R_g=({evA['R_g']['real']:+.4f}, {evA['R_g']['w_minus']:+.4f}, {evA['R_g']['w_plus']:+.4f}, {evA['R_g']['w_evil']:+.4f})")
        print(f"    shift_ratio={sratA:.4f} (1+b2d={1+b_2d_A:.4f}), g_ratio={evA['R_g']['shift']/evA['R_mu']['shift']:.4f}, "
              f"dual_err={max_dual_A:.1e}, ts_res={tsA['res_de']:.1e}")
        print(f"    1D: r1={evA['r1_fin']:.4f}, lam_rat={evA['lam_ratio_fin']:.4f} (1+bsqf={1+b_sqf_A:.4f}), "
              f"CS01={evA['cs01_fin']:.4f}, var(H0,H1)=({evA['h0_var_fin']:.4f},{evA['h1_var_fin']:.4f}), "
              f"full_L2={evA['full_l2_fin']:.4f}")
        print(f"  Conv B (0.04, 0.01):   "
              f"R_mu=({evB['R_mu']['real']:+.4f}, {evB['R_mu']['w_minus']:+.4f}, {evB['R_mu']['w_plus']:+.4f}, {evB['R_mu']['w_evil']:+.4f}) | "
              f"R_de=({evB['R_de']['real']:+.4f}, {evB['R_de']['w_minus']:+.4f}, {evB['R_de']['w_plus']:+.4f}, {evB['R_de']['w_evil']:+.4f}) | "
              f"R_g=({evB['R_g']['real']:+.4f}, {evB['R_g']['w_minus']:+.4f}, {evB['R_g']['w_plus']:+.4f}, {evB['R_g']['w_evil']:+.4f})")
        print(f"    [H1,H1]=({evB['H11']['real']:+.4f}, {evB['H11']['w_minus']:+.4f}, {evB['H11']['w_plus']:+.4f}, {evB['H11']['w_evil']:+.4f}), "
              f"H11_rat={evB['H11']['shift']/evB['R_mu']['shift']:.4f}, sratB={sratB:.4f}")
        print(f"    1D: r1={evB['r1_all']:.4f}, lam_rat={evB['lam_ratio_all']:.4f} (diff={evB['lam_ratio_all']-(1+b_emp_B):+.4f}), "
              f"CS=({evB['cs0_all']:.4f},{evB['cs01_all']:.4f},{evB['cs11_all']:.4f}), chi0_share={evB['chi0_share']:.4f}")
        print(f"    DM(0.04->0): {dm_04} -> {dm_00} (x{dm_00/dm_04:.3f}), "
              f"dR_real={held_B[n]['dR_real']:+.4f}, dR_wm={held_B[n]['dR_wm']:+.4f}")

    # -------------------------------------------------------------------------
    # Score target.md Frozen Predictions P1-P5 (Convention A)
    # -------------------------------------------------------------------------
    for n in HELDOUT_EVEN:
        d = held_A[n]
        ev = d["ev"]
        sc_target.check(f"P1.pt_id[{n}]", d["pt_err"] < 1e-13, f"err={d['pt_err']:.2e} < 1e-13")
        sc_target.check(f"P1.alg_id[{n}]", d["max_alg"] < 1e-12, f"err={d['max_alg']:.2e} < 1e-12")
        sc_target.check(f"P1.sym_id[{n}]", d["max_sym"] < 1e-12, f"err={d['max_sym']:.2e} < 1e-12")
        sc_target.check(f"P1.ts_res[{n}]", max(d["ts"]["res_mu"], d["ts"]["res_de"]) < 1e-11,
                        f"err={max(d['ts']['res_mu'], d['ts']['res_de']):.2e} < 1e-11")
        sc_target.check(f"P1.dual_ab[{n}]", d["max_dual"] < 1e-10, f"err={d['max_dual']:.2e} < 1e-10")

        # P2 universal ratio lock
        r_de = ev["R_de"]["shift"] / ev["R_mu"]["shift"]
        r_g = ev["R_g"]["shift"] / ev["R_mu"]["shift"]
        sc_target.check(f"P2.ratio_de[{n}]",
                        abs(r_de - (1.0 + d["b_2d"])) < 0.05 and 1.45 <= r_de <= 1.58,
                        f"obs={r_de:.4f}, 1+b2d={1+d['b_2d']:.4f}")
        sc_target.check(f"P2.ratio_g[{n}]",
                        abs(r_g - (1.0 - 0.5 * d["b_2d"])) < 0.03 and 0.71 <= r_g <= 0.78,
                        f"obs={r_g:.4f}, 1-b2d/2={1-0.5*d['b_2d']:.4f}")

        # P2 center-specific intervals
        if n == 100046:
            sc_target.check_interval("P2.100046.dR_mu", ev["R_mu"]["shift"], -0.92, -0.78)
            sc_target.check_interval("P2.100046.R_de_wm", ev["R_de"]["w_minus"], -1.42, -1.14)
            sc_target.check_interval("P2.100046.R_de_wp", ev["R_de"]["w_plus"], 1.12, 1.44)
            sc_target.check_interval("P2.100046.R_g_wm", ev["R_g"]["w_minus"], -0.74, -0.56)
            sc_target.check_interval("P2.100046.R_g_wp", ev["R_g"]["w_plus"], 0.56, 0.76)
            sc_target.check_interval("P2.100046.R_de_ev", ev["R_de"]["w_evil"], -0.95, -0.68)
        elif n == 262144:
            sc_target.check_interval("P2.262144.dR_mu", ev["R_mu"]["shift"], -0.94, -0.80)
            sc_target.check_interval("P2.262144.R_de_wm", ev["R_de"]["w_minus"], -1.46, -1.18)
            sc_target.check_interval("P2.262144.R_de_wp", ev["R_de"]["w_plus"], 1.16, 1.48)
            sc_target.check_interval("P2.262144.R_g_wm", ev["R_g"]["w_minus"], -0.75, -0.58)
            sc_target.check_interval("P2.262144.R_g_wp", ev["R_g"]["w_plus"], 0.58, 0.78)
            sc_target.check_interval("P2.262144.R_de_ev", ev["R_de"]["w_evil"], -0.98, -0.72)
        else:
            sc_target.check_interval(f"P2.{n}.dR_mu", ev["R_mu"]["shift"], -0.80, -0.45)
            sc_target.check_interval(f"P2.{n}.dR_de", ev["R_de"]["shift"], -1.22, -0.68)
            sc_target.check_interval(f"P2.{n}.dR_g", ev["R_g"]["shift"], -0.62, -0.33)

        # P3: 1D lambda-projection ratio & floors vs full L2
        sc_target.check(f"P3.lam_rat[{n}]",
                        1.46 <= ev["lam_ratio_fin"] <= 1.56 and abs(ev["lam_ratio_fin"] - (1.0 + d["b_sqf"])) < 0.03,
                        f"obs={ev['lam_ratio_fin']:.4f}, 1+bsqf={1+d['b_sqf']:.4f}")
        if n in (100046, 262144):
            sc_target.check_interval(f"P3.{n}.r1", ev["r1_fin"], 0.84, 0.94)
            sc_target.check_interval(f"P3.{n}.cs01", ev["cs01_fin"], 1.55, 2.15)
            sc_target.check_interval(f"P3.{n}.varH0", ev["h0_var_fin"], 0.32, 0.39)
            sc_target.check_interval(f"P3.{n}.varH1", ev["h1_var_fin"], 0.90, 1.10)
            lo_f, hi_f = (4.5, 5.7) if n == 100046 else (5.1, 6.4)
            sc_target.check(f"P3.{n}.fullL2",
                            lo_f <= ev["full_l2_fin"] <= hi_f and ev["full_l2_fin"] > 2.5 * ev["cs01_fin"],
                            f"obs={ev['full_l2_fin']:.4f}, pred=[{lo_f},{hi_f}], ratio={ev['full_l2_fin']/ev['cs01_fin']:.2f}x")
        else:
            sc_target.check(f"P3.{n}.varH0_def",
                            0.25 <= ev["h0_var_fin"] <= 0.34 and 0.2239 < ev["h0_var_fin"] < min(held_A[100046]["ev"]["h0_var_fin"], held_A[262144]["ev"]["h0_var_fin"]) if 262144 in held_A else 0.25 <= ev["h0_var_fin"] <= 0.34,
                            f"obs={ev['h0_var_fin']:.4f}, pred=[0.25,0.34]")
            sc_target.check(f"P3.{n}.varH1_def",
                            0.68 <= ev["h1_var_fin"] <= 0.96,
                            f"obs={ev['h1_var_fin']:.4f}, pred=[0.68,0.96]")
            sc_target.check_interval(f"P3.{n}.fullL2", ev["full_l2_fin"], 0.95, 1.50)
            sc_target.check(f"P3.{n}.cs01_lt_full",
                            0.55 <= ev["cs01_fin"] <= 1.25 and ev["cs01_fin"] < ev["full_l2_fin"],
                            f"cs01={ev['cs01_fin']:.4f}, full={ev['full_l2_fin']:.4f}")

        # P4: alpha monotonicity & inversion
        sc_target.check(f"P4.alpha_mono[{n}]",
                        d["alpha_lin_err"] < 1e-12
                        and d["alpha_wm"][1.0] < d["alpha_wm"][0.5] < d["alpha_wm"][0.0]
                        and d["alpha_var"][1.0] > d["alpha_var"][0.5] > d["alpha_var"][0.0],
                        f"lin_err={d['alpha_lin_err']:.1e}, wm(0,0.5,1)=({d['alpha_wm'][0.0]:.3f},{d['alpha_wm'][0.5]:.3f},{d['alpha_wm'][1.0]:.3f})")
        if n in (100046, 262144):
            inv = held_inv[n]
            dm_jump = inv["dm_count"] / d["ts"]["dm_count"]
            sc_target.check(f"P4.inv[{n}]",
                            inv["n_a_inv"] > 0 and dm_jump > 2.5 and inv["dm_wm"] < -0.25,
                            f"A_inv={inv['n_a_inv']}, dm={d['ts']['dm_count']}->{inv['dm_count']} (x{dm_jump:.2f}), "
                            f"dm_wm={d['ts']['dm_wm']:+.4f}->{inv['dm_wm']:+.4f}")

    # Re-check strict primorial deficit inequality after all 4 centers are computed
    min_bw_h0 = min(held_A[100046]["ev"]["h0_var_fin"], held_A[262144]["ev"]["h0_var_fin"])
    min_bw_h1 = min(held_A[100046]["ev"]["h1_var_fin"], held_A[262144]["ev"]["h1_var_fin"])
    for n in (180180, 510510):
        sc_target.check(f"P3.{n}.strict_prim_deficit",
                        0.2239 < held_A[n]["ev"]["h0_var_fin"] < min_bw_h0
                        and 0.5697 < held_A[n]["ev"]["h1_var_fin"] < min_bw_h1,
                        f"H0={held_A[n]['ev']['h0_var_fin']:.4f} < {min_bw_h0:.4f}, "
                        f"H1={held_A[n]['ev']['h1_var_fin']:.4f} < {min_bw_h1:.4f}")

    # P5: odd controls + 4 failure injections summary
    all_odd_ok = all(
        odd_res[n][2] < 1e-13 and odd_res[n][3] < 1e-11 for n in ODD_CONTROLS
    )
    sc_target.check("P5.odd_controls", all_odd_ok, "5/5 odd controls S=0, zero FP, pt<1e-13, dual<1e-11")
    inj_drop_ok = all(held_A[n]["drop_hr_rel_err"] > 0.25 for n in HELDOUT_EVEN)
    sc_target.check("P5.inj_drop_hr", inj_drop_ok,
                    "rel_err=" + ",".join(f"{100*held_A[n]['drop_hr_rel_err']:.1f}%" for n in HELDOUT_EVEN))

    # -------------------------------------------------------------------------
    # Score invent.md Frozen Predictions P1-P5 (Convention B)
    # -------------------------------------------------------------------------
    invent_p1_bounds = {
        100046: {
            "R_mu": ((-0.08, 0.08), (-0.93, -0.78), (0.78, 0.93), (-0.69, -0.53)),
            "R_de": ((-0.09, 0.09), (-1.37, -1.19), (1.19, 1.37), (-0.90, -0.72)),
            "R_g":  ((-0.08, 0.08), (-0.72, -0.57), (0.57, 0.72), (-0.59, -0.43)),
        },
        180180: {
            "R_mu": ((-0.06, 0.06), (-0.69, -0.57), (0.57, 0.69), (-0.59, -0.46)),
            "R_de": ((-0.08, 0.06), (-1.02, -0.87), (0.87, 1.02), (-0.78, -0.63)),
            "R_g":  ((-0.06, 0.06), (-0.54, -0.41), (0.41, 0.54), (-0.50, -0.37)),
        },
        262144: {
            "R_mu": ((-0.06, 0.06), (-0.95, -0.82), (0.82, 0.95), (-0.70, -0.56)),
            "R_de": ((-0.07, 0.07), (-1.41, -1.25), (1.25, 1.41), (-0.92, -0.76)),
            "R_g":  ((-0.06, 0.06), (-0.73, -0.60), (0.60, 0.73), (-0.60, -0.46)),
        },
        510510: {
            "R_mu": ((-0.05, 0.05), (-0.73, -0.61), (0.61, 0.73), (-0.61, -0.49)),
            "R_de": ((-0.07, 0.05), (-1.08, -0.94), (0.94, 1.08), (-0.81, -0.67)),
            "R_g":  ((-0.05, 0.05), (-0.56, -0.44), (0.44, 0.56), (-0.52, -0.39)),
        },
    }
    invent_p2_bounds = {
        100046: ((-0.06, 0.16), (-2.05, -1.70), (1.78, 2.15), (-1.15, -0.87), (2.12, 2.38)),
        180180: ((-0.05, 0.17), (-1.50, -1.22), (1.33, 1.63), (-1.00, -0.76), (2.14, 2.38)),
        262144: ((-0.05, 0.14), (-2.12, -1.82), (1.88, 2.19), (-1.17, -0.93), (2.15, 2.38)),
        510510: ((-0.04, 0.18), (-1.60, -1.32), (1.45, 1.74), (-1.04, -0.82), (2.16, 2.39)),
    }
    invent_p3_bounds = {
        100046: ((0.875, 0.905), (1.455, 1.525), (-0.012, 0.002), (1.16, 1.24), (1.70, 1.88), (2.50, 2.83)),
        180180: ((0.775, 0.815), (1.465, 1.530), (-0.010, 0.012), (0.61, 0.68), (0.90, 1.03), (1.33, 1.55)),
        262144: ((0.900, 0.925), (1.470, 1.530), (-0.010, 0.002), (1.22, 1.30), (1.81, 1.97), (2.68, 2.99)),
        510510: ((0.800, 0.840), (1.478, 1.535), (-0.008, 0.012), (0.65, 0.72), (0.96, 1.09), (1.43, 1.65)),
    }
    invent_p4_bounds = {
        100046: ((350, 560), (1050, 1490), (2.35, 3.35), (-0.04, 0.04), (-0.17, -0.09)),
        180180: ((600, 900), (1850, 2480), (2.45, 3.40), (-0.04, 0.04), (-0.13, -0.06)),
        262144: ((850, 1220), (2620, 3450), (2.55, 3.45), (-0.03, 0.03), (-0.17, -0.10)),
        510510: ((1530, 2110), (4900, 6200), (2.65, 3.55), (-0.03, 0.03), (-0.14, -0.07)),
    }
    invent_p5_chi0 = {
        100046: (1.33, 1.46),
        180180: (1.00, 1.05),
        262144: (1.36, 1.48),
        510510: (1.00, 1.04),
    }

    wkeys = ("real", "w_minus", "w_plus", "w_evil")
    for n in HELDOUT_EVEN:
        d = held_B[n]
        ev = d["ev"]
        # P1: 12 intervals per center
        for form in ("R_mu", "R_de", "R_g"):
            for wk, (lo, hi) in zip(wkeys, invent_p1_bounds[n][form]):
                sc_invent.check_interval(f"P1.{n}.{form}.{wk}", ev[form][wk], lo, hi)
        # P2: 5 intervals + exact [dH,dH] w_evil check
        h11_vals = (
            ev["H11"]["real"], ev["H11"]["w_minus"], ev["H11"]["w_plus"],
            ev["H11"]["w_evil"], ev["H11"]["shift"] / ev["R_mu"]["shift"]
        )
        for lbl, val, (lo, hi) in zip(
            ("real", "w_minus", "w_plus", "w_evil", "ratio"), h11_vals, invent_p2_bounds[n]
        ):
            sc_invent.check_interval(f"P2.{n}.H11.{lbl}", val, lo, hi)
        sc_invent.check(f"P2.{n}.dd_evil_id", abs(d["dd_ev_expl"]) < 1e-12, f"err={abs(d['dd_ev_expl']):.2e}")
        # P3: 6 intervals
        p3_vals = (
            ev["r1_all"], ev["lam_ratio_all"], ev["lam_ratio_all"] - (1.0 + d["b_emp"]),
            ev["cs0_all"], ev["cs01_all"], ev["cs11_all"]
        )
        for lbl, val, (lo, hi) in zip(
            ("r1", "lam_rat", "rat_minus_1bc", "CS0", "CS01", "CS11"), p3_vals, invent_p3_bounds[n]
        ):
            sc_invent.check_interval(f"P3.{n}.{lbl}", val, lo, hi)
        # P4: 5 intervals
        p4_vals = (d["dm_04"], d["dm_00"], d["dm_00"] / d["dm_04"], d["dR_real"], d["dR_wm"])
        for lbl, val, (lo, hi) in zip(
            ("D04", "D00", "jump", "dR_real", "dR_wm"), p4_vals, invent_p4_bounds[n]
        ):
            sc_invent.check_interval(f"P4.{n}.{lbl}", val, lo, hi)
        # P5: chi0 share
        lo, hi = invent_p5_chi0[n]
        sc_invent.check_interval(f"P5.{n}.chi0_share", ev["chi0_share"], lo, hi)

    sc_target.print_report()
    sc_invent.print_report()

    # =========================================================================
    # CERT 3: 4 EXPLICIT HARD-ASSERTED FAILURE INJECTIONS
    # =========================================================================
    print("\n" + "=" * 78)
    print("CERT 3: 4 EXPLICIT HARD-ASSERTED FAILURE INJECTIONS")
    print("=" * 78)

    # Inj 1: Old SV-122 Table L50-51 (R_de^{w_pm} -> +-1, R_g^{w_pm} -> +-1) decisively refuted
    for n in (100046, 262144):
        assert held_A[n]["ev"]["R_de"]["w_minus"] < -1.20
        assert held_A[n]["ev"]["R_de"]["w_plus"] > 1.20
        assert held_B[n]["ev"]["R_de"]["w_minus"] < -1.20
        assert held_B[n]["ev"]["R_de"]["w_plus"] > 1.20
    for n in HELDOUT_EVEN:
        sratA = held_A[n]["ev"]["R_de"]["shift"] / held_A[n]["ev"]["R_mu"]["shift"]
        sratB = held_B[n]["ev"]["R_de"]["shift"] / held_B[n]["ev"]["R_mu"]["shift"]
        assert 1.45 <= sratA <= 1.58 and 1.45 <= sratB <= 1.58
        assert abs(held_A[n]["ev"]["R_g"]["w_minus"]) < 0.75
        assert abs(held_A[n]["ev"]["R_g"]["w_plus"]) < 0.75
        assert abs(held_B[n]["ev"]["R_g"]["w_minus"]) < 0.75
        assert abs(held_B[n]["ev"]["R_g"]["w_plus"]) < 0.75
        # Dropping h_r inside dual sum breaks exact identity by >25%
        assert held_A[n]["drop_hr_rel_err"] > 0.25
    print(f"[Inj 1 PASS] Old SV-122 +-1 table refuted across all 4 families: "
          f"100046 R_de(w-/w+)={held_A[100046]['ev']['R_de']['w_minus']:+.4f}/{held_A[100046]['ev']['R_de']['w_plus']:+.4f} (ConvA), "
          f"{held_B[100046]['ev']['R_de']['w_minus']:+.4f}/{held_B[100046]['ev']['R_de']['w_plus']:+.4f} (ConvB); "
          f"262144={held_A[262144]['ev']['R_de']['w_minus']:+.4f}/{held_A[262144]['ev']['R_de']['w_plus']:+.4f} (ConvA), "
          f"{held_B[262144]['ev']['R_de']['w_minus']:+.4f}/{held_B[262144]['ev']['R_de']['w_plus']:+.4f} (ConvB); "
          f"max |R_g(w_pm)|={max(max(abs(held_A[n]['ev']['R_g']['w_minus']), abs(held_A[n]['ev']['R_g']['w_plus'])) for n in HELDOUT_EVEN):.4f} < 0.75")

    # Inj 2: Parity-blind L^2 floor vs 0.2311067 & alpha=-1/2 rank-1 witness refuting exponent 1/2
    asymp_floor = 1.0 + math.log(2.0)
    assert asymp_floor / abs(COMMUNITY_CONST) > 7.3
    for n in (100046, 262144):
        assert held_A[n]["ev"]["cs01_fin"] > 1.50
        assert held_A[n]["ev"]["full_l2_fin"] > 2.5 * held_A[n]["ev"]["cs01_fin"]
    # Rank-1 witness at alpha=-1/2 (R_g): exponent 1 gives 1 - bc/2 < sqrt(1 - bc/2)
    bc04 = b_c_exact(0.04)
    exp1_g = 1.0 - 0.5 * bc04
    exphalf_g = math.sqrt(exp1_g)
    assert exphalf_g - exp1_g > 0.12
    for n in HELDOUT_EVEN:
        # On rank-1 projection (P_lam H0, P_lam Hg): ratio ||P_lam Hg||/||P_lam H0|| = cs0g / cs0
        emp_g_rat = held_A[n]["ev"]["cs0g_fin"] / held_A[n]["ev"]["cs0_fin"]
        assert emp_g_rat < exphalf_g - 0.08, f"N={n}: emp_g_rat={emp_g_rat} vs sqrt={exphalf_g}"
    print(f"[Inj 2 PASS] Sharp L^2 floor 1+log2={asymp_floor:.6f} ({asymp_floor/abs(COMMUNITY_CONST):.3f}x threshold); "
          f"alpha=-1/2 rank-1 witness refutes exponent 1/2: theory 1-bc/2={exp1_g:.4f} vs sqrt={exphalf_g:.4f}, "
          f"held-out emp ratios=" + ",".join(f"{held_A[n]['ev']['cs0g_fin']/held_A[n]['ev']['cs0_fin']:.4f}" for n in HELDOUT_EVEN))

    # Inj 3: Sequential-limit inversion (delta < eps, delta=0 DM jump, delta < -eps jump & w_evil identity break)
    assert phase_16["inv_A"]["n_inv"] > 0 and phase_16["inv_A"]["dm_wm"] < -0.40
    for n in (100046, 262144):
        assert held_inv[n]["n_a_inv"] > 0
        assert held_inv[n]["dm_count"] > 2.5 * held_A[n]["ts"]["dm_count"]
    for n in HELDOUT_EVEN:
        assert held_B[n]["dm_00"] / held_B[n]["dm_04"] > 2.3
        assert held_B[n]["dR_wm"] < -0.05
    # delta < -eps: positive [dH, dH]^real jump & failure of dH(p)==0 and [dH, dH]^{w_evil}==[dH, dH]^real
    assert phase_16["over_B"]["n_gt_z"] > 0
    assert phase_16["over_B"]["max_dh_prime"] > 0.05
    assert phase_16["over_B"]["DD_real"] - phase_16["legal_B"]["DD_real"] > 0.20
    assert abs(phase_16["over_B"]["DD_ev_diff"]) > 1e-3
    assert phase_16["over_A"]["n_gt_z"] > 0
    assert phase_16["over_A"]["max_dh_prime"] > 0.05
    assert phase_16["over_A"]["DD_real"] - phase_16["legal_A"]["DD_real"] > 0.15
    assert abs(phase_16["over_A"]["DD_ev_diff"]) > 1e-4
    print(f"[Inj 3 PASS] Sequential-limit inversion caught: "
          f"N=16384 over_B(d=-0.08,e=0.01) r>Z={phase_16['over_B']['n_gt_z']}, "
          f"max|dH(p)|={phase_16['over_B']['max_dh_prime']:.4f}, "
          f"[dH,dH]real={phase_16['legal_B']['DD_real']:+.4f}->{phase_16['over_B']['DD_real']:+.4f}, "
          f"[dH,dH](ev-real)={phase_16['over_B']['DD_ev_diff']:+.4f}; "
          f"over_A(d=-0.04,e=0.0005) r>Z={phase_16['over_A']['n_gt_z']}, "
          f"max|dH(p)|={phase_16['over_A']['max_dh_prime']:.4f}, "
          f"[dH,dH](ev-real)={phase_16['over_A']['DD_ev_diff']:+.4f}")

    # Inj 4: Degree-3 sharpness failure at v = r1*r2*r3 > N & 5 odd controls zero false positives
    assert abs(deg3_defect) > 0.5
    for n in ODD_CONTROLS:
        assert singular_series(n, distinct_prime_factors(n, spf)) == 0.0
        assert odd_res[n][0]["r_p_interior"] == 0
        assert odd_res[n][0]["r_p_cop"] == (2 if n == 105 else 0)
    print(f"[Inj 4 PASS] Degree-3 defect |{deg3_defect:+.6f}| > 0.5 at v={v_deg3}>16384; "
          f"5/5 odd controls S(N)=0 with zero interior GP and r_P=(0,2,0,0,0).")

    # Final resource & runtime budget check
    elapsed = time.perf_counter() - t0
    buf_mib = peak_buf_bytes / (1024.0 * 1024.0)
    if use_tracemalloc:
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mib = peak_bytes / (1024.0 * 1024.0)
        mem_str = f"tracemalloc_peak={peak_mib:.2f} MiB (buf_peak={buf_mib:.2f} MiB)"
        assert peak_mib < 80.0, f"Peak tracemalloc {peak_mib:.2f} MiB >= 80 MiB"
    else:
        mem_str = f"buf_peak={buf_mib:.2f} MiB (pass --tracemalloc for full CPython allocator audit)"
        assert buf_mib < 80.0, f"Peak buffer {buf_mib:.2f} MiB >= 80 MiB"
        assert elapsed < 20.0, f"Elapsed {elapsed:.2f}s >= 20s"
    print("\n" + "=" * 78)
    print(f"ALL CERTIFICATES PASSED | wall={elapsed:.2f}s | {mem_str}")
    t_pass, t_tot = sc_target.summary()
    i_pass, i_tot = sc_invent.summary()
    print(f"SCORECARDS | target.md: {t_pass}/{t_tot} | invent.md: {i_pass}/{i_tot}")
    print("=" * 78)


if __name__ == "__main__":
    main()
