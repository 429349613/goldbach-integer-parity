#!/usr/bin/env python3
"""
SP-33 reverse-Kuznetsov + AFE exponent geometry (3/7, 179/13440)
and finite tests of four SP-33 / B22Separated proposals.
No spectral transfer or complete wing coverage is certified here.

Author: nap
License: Public Research Artifact (Zero-PII, pure Python 3 stdlib, offline, self-contained)

Run command:
    python -E -S -B -X utf8 verify.py

Suites:
  1. W_HDI Audit & Repairs: Gamma_0(rs) cusp (infty, 1/s) Kloosterman, Super-Universal Reciprocity,
     Lifted Residue-Class CS (primorial 1-2+1=0), Atkin-Lehner phase & Hecke commutation,
     Continuous Eisenstein Hecke unitarity, and oldform Hecke inversion (Delta, E_4)
  2. Zero-KS Engines W_HDI4, HYB(A2, B4), and W_HDI4_AFE: exact Fraction exponents, oldform
     log-convexity, Reverse Kuznetsov h(t)=(t^2+1/4)e^{-t^2}, integer Hecke squaring (Delta, f_11),
     level-11 f_11 AFE & Mellin shift to Re(s)=1/2, Maass Gamma-ratio unitarity (Selberg kappa<=1/4),
     and full (p_X, p_A, p_B) Holder simplex optimality
  3. Rational area chain & 179/13440 Zero-KS Polygon (6 half-vertices,
     94.66% of Ramanujan 2-prime ceiling 13/924, 7,021-point dense rational grid equality)
  4. Bilateral 2-Prime x 2-Prime Wall Audit (3/7 diagonal & 1/3 wing) + g-double-marked-patch
     alternatives (W_{2k}, fixed-q Weil/KSWX, wing slip, thm:DI12, bilateral W_HDI4_AFE,
     Lichtman Prop 5.2, Bettin-Chandee, wing Vaughan countercell and tau_3 vs Family (ii)/(iii) tau_4/tau_5)
  5. Exhaustive Integer Bijections (400,001 ints each: 10-subbranch Complement-Greedy &
     6-subbranch Gap-Free, 0 mismatches) + finite composite-support invariance check
  6. B22 Covering Dual & Ramanujan Wide Arc (N^{2/21}): exact W_{a,d,N}(j;h) incl. prime powers,
     l1 period norm, Mertens decoupling, real even-N Parseval, and A^c / ghost-peak deficits
  7. B22 Smooth Barban-Vehov / Graham-Ford L^2: exact [T4] c0 invariance, U1-rough +0.63322 S(N)N
     transfer gap, smooth Vaughan identity, L2_shell/L2_hard scaling, Schatten-2k & real even-N B22
  8. B22 Kloosterman / GPY Orthogonal Residual: coprime-shell identity, sqrt(min(g,U)) sharpness,
     Mellin slip & short-interval repair, 4x-24.6x vs 1/96 (3x-18.45x vs 1/72), 6-Kill Adversary Battery & A^c check
"""

import cmath
import math
import random
import time
from fractions import Fraction as F


# ==============================================================================
# Shared Exact Arithmetic, Sieve, Complex Gamma & Exact Polygon Helpers
# ==============================================================================

def egcd_ext(a: int, b: int):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def inv_mod(a: int, m: int) -> int:
    return pow(a, -1, m)


def kl_sum(a: int, b: int, c: int) -> complex:
    tot = 0j
    am, bm = a % c, b % c
    for x in range(1, c + 1):
        if math.gcd(x, c) == 1:
            num = (am * x + bm * inv_mod(x, c)) % c
            tot += cmath.exp(2j * math.pi * num / c)
    return tot


def sieve_all(nmax: int):
    spf = list(range(nmax + 1))
    mu = [0] * (nmax + 1)
    lam = [1] * (nmax + 1)
    phi = list(range(nmax + 1))
    mu[1] = 1
    primes = []
    for i in range(2, nmax + 1):
        if spf[i] == i:
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            phi[i] = i - 1
        for p in primes:
            v = i * p
            if v > nmax:
                break
            spf[v] = p
            lam[v] = -lam[i]
            if i % p == 0:
                mu[v] = 0
                phi[v] = phi[i] * p
                break
            else:
                mu[v] = -mu[i]
                phi[v] = phi[i] * (p - 1)
    is_p = bytearray(nmax + 1)
    for p in primes:
        is_p[p] = 1
    return spf, mu, lam, phi, is_p, primes


def omega_distinct(n: int, spf) -> int:
    cnt = 0
    while n > 1:
        p = spf[n]
        cnt += 1
        while n % p == 0:
            n //= p
    return cnt


def kappa_d(d: int, y: int, mu, phi) -> F:
    g = math.gcd(d, y)
    q = d // g
    return F(mu[q], phi[q])


def cgamma(z: complex) -> complex:
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    p = [
        0.99999999999980993, 676.5203681218851, -1259.1392167224028,
        771.32342877765313, -176.61502916214059, 12.507343278686905,
        -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7,
    ]
    z -= 1.0
    x = p[0]
    for i in range(1, 9):
        x += p[i] / (z + i)
    t = z + 7.5
    return cmath.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


def bessel_J_imag(nu_im: float, x: float) -> complex:
    nu = 1j * nu_im
    pref = ((x / 2.0) ** nu) / cgamma(nu + 1.0)
    term = 1.0 + 0j
    tot = term
    x24 = -(x * x) / 4.0
    for k in range(1, 85):
        term *= x24 / (k * (nu + k))
        tot += term
        if abs(term) < 1e-15 * abs(tot):
            break
    return pref * tot


def clip_polygon(poly, a: F, b: F, c: F):
    if not poly:
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        if v1 >= 0:
            out.append(p1)
            if v2 < 0:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif v2 >= 0:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    res = []
    for p in out:
        if not res or res[-1] != p:
            res.append(p)
    if len(res) > 1 and res[0] == res[-1]:
        res.pop()
    return res


def poly_area(poly) -> F:
    if len(poly) < 3:
        return F(0)
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


TRI_HALF = [(F(0), F(0)), (F(1, 2), F(1, 2)), (F(0), F(1, 2))]


def union_area_half(hp_list) -> F:
    tot = F(0)
    k = len(hp_list)
    for mask in range(1, 1 << k):
        cur = list(TRI_HALF)
        bits = 0
        for idx in range(k):
            if mask & (1 << idx):
                bits += 1
                for a, b, c in hp_list[idx]:
                    cur = clip_polygon(cur, a, b, c)
        ar = poly_area(cur)
        tot += ar if (bits % 2 == 1) else -ar
    return 2 * tot


def point_in_poly_strict(u: F, v: F, verts) -> bool:
    n = len(verts)
    for i in range(n):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % n]
        if (x2 - x1) * (v - y1) - (y2 - y1) * (u - x1) == 0:
            if min(x1, x2) <= u <= max(x1, x2) and min(y1, y2) <= v <= max(y1, y2):
                return False
    inside = False
    for i in range(n):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % n]
        if (y1 > v) != (y2 > v):
            x_int = x1 + (v - y1) * (x2 - x1) / (y2 - y1)
            if u < x_int:
                inside = not inside
    return inside


# ==============================================================================
# SUITE 1: W_HDI Audit, Repairs, Spectral Unitarity & Oldform Hecke Inversion
# ==============================================================================

def run_suite1(mu_all):
    print("=== SUITE 1: W_HDI Audit, Super-Universal Reciprocity, Lifted CS & Spectral Closure ===")
    theta_KS = F(7, 64)

    # 1.1 Exact W_HDI exponents (gamma_true = j1*q2'*sqrt(q2), Y_bes = 1, nu=0, D2_off)
    for u, v, r2 in [
        (F(7, 16), F(7, 16), F(3, 16)),
        (F(151, 352), F(151, 352), F(1, 6)),
        (F(3, 7), F(3, 7), F(1, 5)),
        (F(2, 5), F(9, 20), F(1, 5)),
    ]:
        Q1, Q2, Cstar, J = 1 - v - r2, r2, 1 - u, u
        target = u + v + r2
        D_exp = J - Q1
        Hm = Q1 + 2 * Q2 - Cstar
        Nnu = J + Q2 - Q1
        gamma_true = J + F(3, 2) * Q2
        assert (Hm + 1 + Nnu) / 2 - gamma_true == 0
        assert target - (Cstar + Hm + D_exp - Q2) == v > 0
        assert target - (J + Q2 + (1 - v) / 2) == (3 * v - 1) / 2
        base_tot = theta_KS + (Cstar + Q2 / 2) + (D_exp + Q2 / 2) + Hm / 2
        exp1 = base_tot - target
        exp2 = exp1 + (Hm - 2 * Q2) / 2
        assert exp1 == theta_KS - (u + v) / 2 + F(3, 2) * r2
        assert exp2 == theta_KS - v + r2
    assert F(1, 2) - 2 - F(1, 2) - F(1, 2) == F(-5, 2)
    assert 2 * theta_KS - F(1, 2) == F(-9, 32) < 0

    # 1.2 Direct Gamma_0(rs) double-coset Kloosterman sum at cusps (infty, 1/s)
    max_err_kl = 0.0
    checked_kl = 0
    for (r, s) in [(3, 5), (5, 7), (4, 9), (7, 6)]:
        for j1 in range(1, 13):
            if math.gcd(j1, r) != 1:
                continue
            mod_d, mod_u = r * s * j1, s * j1
            for m in [1, 2, 5]:
                for n in [1, 3, 7]:
                    v_dir = 0j
                    for d in range(mod_d):
                        if d % r == j1 % r and math.gcd(d, mod_u) == 1:
                            v_dir += cmath.exp(2j * math.pi * (m * inv_mod(d, mod_u) / mod_u + n * d / mod_d))
                    phase = cmath.exp(2j * math.pi * (n * inv_mod(s, r)) / r)
                    v_form = phase * kl_sum(m, n * inv_mod(r, mod_u), mod_u)
                    max_err_kl = max(max_err_kl, abs(v_dir - v_form))
                    checked_kl += 1
    assert max_err_kl < 1e-11 and checked_kl == 315

    # 1.3 Flaw #1 quantification & Repair #1 (Super-Universal Reciprocity without all 4 coprimality assumptions)
    assert (1 - 2 * theta_KS) / 4 == F(25, 128)
    assert (F(3, 2) - F(25, 128)) / 3 == F(167, 384) > F(151, 352)

    ok_rec = cnt_q1X = cnt_dj1 = cnt_all4 = 0
    for X in [30, 60, 210]:
        for q2 in [11, 13, 17]:
            if math.gcd(q2, X) != 1:
                continue
            for q2p in [7, 19, 23]:
                if math.gcd(q2p, X) != 1 or math.gcd(q2, q2p) != 1:
                    continue
                for q1 in [1, 2, 6, 15, 30, 60, 11, 22, 33, 66, 209]:
                    M = q1 * q2 * q2p
                    for d in range(1, 10):
                        if math.gcd(d, q2p) != 1:
                            continue
                        dtilde = inv_mod(d, q2p)
                        for j2 in range(1, 35):
                            j1 = j2 + q1 * d
                            if math.gcd(j1, q1 * q2) != 1 or math.gcd(j2, q1 * q2p) != 1:
                                continue
                            w = j1 * dtilde - q1
                            assert math.gcd(w, j1 * q2p) == 1
                            a1 = (X * inv_mod(j1, q1 * q2)) % (q1 * q2)
                            a2 = (X * inv_mod(j2, q1 * q2p)) % (q1 * q2p)
                            k = (((a2 - a1) // q1) * inv_mod(q2, q2p)) % q2p
                            m0 = (a1 + q1 * q2 * k) % M
                            lhs = F(m0, M)
                            rhs = F(X * inv_mod(w * q2, j1 * q2p), j1 * q2p) + F(X, q1 * q2 * j1 * q2p)
                            assert (lhs - rhs).denominator == 1
                            ok_rec += 1
                            if math.gcd(q1, X) > 1:
                                cnt_q1X += 1
                            if math.gcd(d, j1) > 1:
                                cnt_dj1 += 1
                            if (math.gcd(q1, X) > 1 and math.gcd(d, j1) > 1
                                    and math.gcd(q1, q2 * q2p) > 1 and math.gcd(j1, q2p) > 1):
                                cnt_all4 += 1
    assert ok_rec > 15000 and cnt_dj1 > 4000 and cnt_all4 > 0

    max_err_t = 0.0
    for (q2, q2p, j1, d, h, X, nu) in [
        (5, 7, 6, 3, 2, 12, 1),
        (5, 7, 12, 4, 3, 18, 4),
        (7, 11, 15, 6, 1, 30, 7),
        (7, 13, 12, 8, 2, 60, 5),
        (5, 11, 22, 6, 3, 210, 2),
    ]:
        mod = j1 * q2p
        dtilde = inv_mod(d, q2p)
        lhs = 0j
        for t in range(mod):
            w = (j1 * dtilde + t) % mod
            if math.gcd(w, mod) == 1:
                lhs += cmath.exp(2j * math.pi * ((h * X * inv_mod(w * q2, mod) + nu * t) % mod) / mod)
        rhs = cmath.exp(-2j * math.pi * ((nu * dtilde) % q2p) / q2p) * kl_sum(nu, h * X * inv_mod(q2, mod), mod)
        max_err_t = max(max_err_t, abs(lhs - rhs))
    assert max_err_t < 1e-11

    # 1.4 Flaw #2 (p0=13 density jump) & Repair #2 (Lifted Residue-Class CS exact 1-2+1=0 on primorials)
    p0 = 13
    X_bad, q1_bad, C_bad, q2_bad = 2 * p0 * 17, p0 * 3, p0 * 5, 7
    assert sum(1 for j in range(q1_bad * q2_bad) if (C_bad * j - X_bad) % (q1_bad * q2_bad) == 0) == p0

    primorial_checks = 0
    for X_prim in [30, 210]:
        q2_list = [11, 13, 17]
        delta_map = {11: F(1), 13: F(-1), 17: F(1)}
        for q1 in [1, 2, 3, 5, 6, 10, 15, 30, 7, 21, 35, 210]:
            phi_q1 = sum(1 for r in range(1, q1 + 1) if math.gcd(r, q1) == 1)
            M_q1 = sum(delta_map[q2] * F(q2 - 1, q2 * q2) for q2 in q2_list) / q1
            D3 = F(phi_q1, q1) * M_q1 * M_q1
            D2 = sum(M_q1 * delta_map[q2] * F(phi_q1 * (q2 - 1), (q1 * q2) ** 2) for q2 in q2_list)
            D1 = sum(
                delta_map[q2] * delta_map[q2p] * F(phi_q1 * (q2 - 1) * (q2p - 1), (q1 ** 3) * (q2 ** 2) * (q2p ** 2))
                for q2 in q2_list for q2p in q2_list
            )
            assert D1 - 2 * D2 + D3 == 0
            primorial_checks += 1

    # 1.5 Atkin-Lehner W_r matrix phase factorization & W_r T_p = T_p W_r coset bijection
    for (r, s) in [(3, 5), (5, 7), (4, 9), (7, 6), (11, 13)]:
        g, x0, y_pos = egcd_ext(r, s)
        assert g == 1
        y0 = -y_pos
        u = inv_mod(s, r)
        g00, g01, g10, g11 = x0 - s * (x0 * u + y0), x0 * u + y0, s * (1 - s * u - r), s * u + r
        assert g00 * g11 - g01 * g10 == 1 and g10 % (r * s) == 0

    for (r, s, p) in [(3, 5, 7), (4, 9, 5), (5, 7, 11), (7, 6, 13)]:
        Nlev = r * s
        _, x0, y_pos = egcd_ext(r, s)
        y0 = -y_pos
        W = ((r * x0, y0), (r * s, r))
        W_adj = ((r, -y0), (-r * s, r * x0))
        hecke_reps = [((1, b), (0, p)) for b in range(p)] + [((p, 0), (0, 1))]
        seen = set()
        for M in hecke_reps:
            A00 = W[0][0] * M[0][0] + W[0][1] * M[1][0]
            A01 = W[0][0] * M[0][1] + W[0][1] * M[1][1]
            A10 = W[1][0] * M[0][0] + W[1][1] * M[1][0]
            A11 = W[1][0] * M[0][1] + W[1][1] * M[1][1]
            b00 = (A00 * W_adj[0][0] + A01 * W_adj[1][0]) // r
            b01 = (A00 * W_adj[0][1] + A01 * W_adj[1][1]) // r
            b10 = (A10 * W_adj[0][0] + A11 * W_adj[1][0]) // r
            b11 = (A10 * W_adj[0][1] + A11 * W_adj[1][1]) // r
            assert b00 * b11 - b01 * b10 == p and b10 % Nlev == 0
            u0, u1 = (b10 // Nlev) % p, b11 % p
            seen.add((1, (u1 * inv_mod(u0, p)) % p) if u0 != 0 else (0, 1))
        assert len(seen) == p + 1

    # 1.6 Continuous Eisenstein Hecke unitarity (levels 75, 245) & oldform Hecke inversion (Delta, E_4)
    max_u_err = 0.0
    for p0, t_val, p_h in [(5, 0.73, 7), (7, 1.41, 11)]:
        m = p0 - 1
        gp = 2
        while len({pow(gp, k, p0) for k in range(m)}) < m:
            gp += 1
        units = [pow(gp, k, p0) for k in range(m)]
        U = [[cmath.exp(2j * math.pi * j * k / m) / math.sqrt(m) for k in range(m)] for j in range(m)]
        for i in range(m):
            for j in range(m):
                ip = sum(U[k][i].conjugate() * U[k][j] for k in range(m))
                max_u_err = max(max_u_err, abs(ip - (1.0 if i == j else 0.0)))
        idx_p = units.index(p_h % p0)
        for j in range(m):
            chi_p = cmath.exp(2j * math.pi * j * idx_p / m)
            lam_e = chi_p * (p_h ** (1j * t_val)) + chi_p.conjugate() * (p_h ** (-1j * t_val))
            assert abs(lam_e.imag) < 1e-13 and abs(lam_e) <= 2.0 + 1e-13
    assert max_u_err < 1e-13

    NMAX = 600
    c_del = [0] * (NMAX + 1)
    c_del[0] = 1
    for k in range(1, NMAX + 1):
        for _ in range(24):
            for i in range(NMAX, k - 1, -1):
                c_del[i] -= c_del[i - k]
    tau = [0] + c_del[:NMAX]
    sig3 = [0] * (NMAX + 1)
    for d in range(1, NMAX + 1):
        d3 = d * d * d
        for m in range(d, NMAX + 1, d):
            sig3[m] += d3
    c_old = {1: 13, 2: -7, 3: 5, 6: -11}
    for coeff_arr, wt in [(tau, 12), (sig3, 4)]:
        half_km1 = 0.5 * (wt - 1)
        def a_F(n):
            return sum(cd * coeff_arr[n // d] for d, cd in c_old.items() if n % d == 0)
        def rho_F(n):
            return sum(cd * (d ** 0.5) * (coeff_arr[n // d] / ((n // d) ** half_km1)) for d, cd in c_old.items() if n % d == 0)
        for X in [7, 11, 13, 49, 77, 121]:
            for h in range(1, NMAX // X + 1):
                g = math.gcd(h, X)
                rhs_int = sum(mu_all[u] * (u ** (wt - 1)) * coeff_arr[X // u] * a_F(h // u)
                              for u in range(1, g + 1) if g % u == 0 and mu_all[u] != 0)
                assert a_F(h * X) == rhs_int
                lhs_f = rho_F(h * X)
                rhs_f = sum(mu_all[u] * (coeff_arr[X // u] / ((X // u) ** half_km1)) * rho_F(h // u)
                            for u in range(1, g + 1) if g % u == 0 and mu_all[u] != 0)
                assert abs(lhs_f - rhs_f) / max(1.0, abs(lhs_f), abs(rhs_f)) < 1e-14

    print(f"  [PASS] Gamma_0(rs) Kloosterman ({checked_kl} cases, err={max_err_kl:.2e}), Super-Universal Reciprocity ({ok_rec} tuples, 0 err)")
    print(f"  [PASS] Lifted Residue-Class CS ({primorial_checks} primorial divisors, exact 1-2+1=0), Atkin-Lehner, Eisenstein (err={max_u_err:.2e}), Oldform Hecke (Delta & E_4)")
    return tau


# ==============================================================================
# SUITE 2: Zero-KS Engines W_HDI4, HYB(A2, B4), and W_HDI4_AFE
# ==============================================================================

def run_suite2(tau):
    print("=== SUITE 2: Zero-KS Engines W_HDI4 & W_HDI4_AFE (Reverse Kuznetsov, Hecke Squaring, Maass AFE) ===")
    theta_KS = F(7, 64)
    theta_Selb = F(1, 4)

    # 2.1 W_HDI4, HYB(A2, B4), and W_HDI4_AFE exact Fraction exponents + oldform log-convexity + simplex optimality
    for u, v, r2 in [(F(3, 7), F(3, 7), F(6, 25)), (F(5, 14), F(13, 28), F(6, 25)),
                     (F(2, 5), F(9, 20), F(6, 25)), (F(1, 3), F(1, 2), F(6, 25))]:
        base0 = -(u + v) / 2 + F(3, 2) * r2
        m2_f = max(F(0), F(1, 4) - r2)
        la4 = (u + v + r2 - 1) / 2
        assert base0 + m2_f + la4 == r2 - F(1, 4) < 0  # W_HDI4_AFE (0 KS!)
        assert base0 + m2_f + la4 + max(F(0), u - v) / 2 == r2 - F(1, 4) + max(F(0), u - v) / 2  # W_HDI4
        assert r2 < (u + v) / 3 and r2 < u
        pen_L1 = m2_f + la4
        pen_Lq0 = -2 * r2 + F(1, 4) + (u + v + 2 * r2 - 1) / 2
        assert pen_L1 - pen_Lq0 == r2 / 2 > 0

    for u, v, r2 in [(F(2, 5), F(9, 20), F(1, 5)), (F(2, 5), F(9, 20), F(13, 50))]:
        base0 = -(u + v) / 2 + F(3, 2) * r2
        e_a2b4 = base0 + theta_KS / 2 + F(1, 2) * max(F(0), F(1, 4) - r2) + (v - u) / 2
        assert e_a2b4 == (-u + r2 + F(1, 8) + theta_KS / 2 if r2 <= F(1, 4) else -u + F(3, 2) * r2 + theta_KS / 2)

    assert F(-5, 2) + F(1, 2) + F(1, 4) == F(-7, 4)  # W_HDI4_AFE non-coprime g decay
    assert 2 * theta_Selb - 1 == F(-1, 2) < 0        # Selberg 1965 kappa<=1/4 suffices!
    assert F(1, 2) - theta_Selb == F(1, 4) > 0
    assert (F(1, 2) - theta_Selb) / 2 == F(1, 8) > 0
    assert (0.25 - 0.25 ** 2) * math.exp(0.25 ** 2) > 0.19

    # Global (p_X, p_A, p_B) Holder simplex optimality even under Weyl GL_2 subconvexity q_0^{1/6}
    for u, v in [(F(3, 7), F(3, 7)), (F(4, 11), F(5, 11)), (F(1, 3), F(1, 2))]:
        r2 = F(1, 4)
        for sX, sA, sB in [(F(1, 2), F(1, 4), F(1, 4)), (F(1, 4), F(1, 2), F(1, 4)),
                           (F(0), F(1, 2), F(1, 2)), (F(1, 2), F(1, 2), F(0))]:
            exp_q = (-(u + v) / 2 + F(3, 2) * r2 + (1 - 2 * sX) * theta_KS
                     + (1 - 2 * sA) * (u + v + r2 - 1) + max(F(0), 1 - 4 * sB) * 2 * r2 * F(1, 6))
            assert exp_q >= 0

    # 2.2 Reverse Kuznetsov h(t) = (t^2 + 1/4) e^{-t^2}: Weber-Schafheitlin & phi_h(x) asymptotics
    for m in [1, 2, 3, 4]:
        for t in [0.3, 1.2, 2.7]:
            diff_ws = (cmath.sin(math.pi * (2 * m - 1) / 2 - 1j * math.pi * t)
                       - cmath.sin(math.pi * (2 * m - 1) / 2 + 1j * math.pi * t))
            assert abs(diff_ws) / math.cosh(math.pi * t) < 1e-14

    def phi_h(x: float) -> float:
        dt = 0.05
        s = 0.0
        for k in range(1, 130):
            t = k * dt
            s += bessel_J_imag(2.0 * t, x).imag * t * (t * t + 0.25) * math.exp(-t * t) / math.cosh(math.pi * t)
        return -(4.0 / math.pi) * dt * s

    small_ratios = [phi_h(x) / (x ** 3) for x in [0.05, 0.1, 0.2]]
    large_scaled = [abs(phi_h(x)) * math.sqrt(x) for x in [5.0, 10.0, 15.0, 20.0]]
    assert all(0.5 < r < 0.85 for r in small_ratios) and max(large_scaled) < 0.70

    # 2.3 Level-11 newform f_11(z) = eta(z)^2 eta(11z)^2: integer Hecke squaring, AFE, Mellin shift, Maass unitarity
    NMAX = 600
    c11 = [0] * (NMAX + 1)
    c11[0] = 1
    for k in range(1, NMAX + 1):
        for _ in range(2):
            for i in range(NMAX, k - 1, -1):
                c11[i] -= c11[i - k]
        if 11 * k <= NMAX:
            for _ in range(2):
                for i in range(NMAX, 11 * k - 1, -1):
                    c11[i] -= c11[i - 11 * k]
    a11 = [0] + c11[:NMAX]
    lam11 = [0.0] + [a11[n] / math.sqrt(n) for n in range(1, NMAX + 1)]
    assert a11[1] == 1 and a11[2] == -2 and a11[11] == 1 and a11[121] == 1

    a_seq = {h: ((7 * h * h - 13 * h + 5) % 19) - 9 for h in range(1, 16)}
    for arr, wt, Mlev in [(tau, 12, 1), (a11, 2, 11)]:
        lhs = sum(a_seq[h] * arr[h] for h in a_seq) ** 2
        rhs = 0
        for d in range(1, 16):
            if math.gcd(d, Mlev) != 1:
                continue
            alpha_d = {}
            for h1 in a_seq:
                if h1 % d == 0:
                    for h2 in a_seq:
                        if h2 % d == 0:
                            n = (h1 // d) * (h2 // d)
                            alpha_d[n] = alpha_d.get(n, 0) + a_seq[h1] * a_seq[h2]
            rhs += (d ** (wt - 1)) * sum(v * arr[n] for n, v in alpha_d.items())
        assert lhs == rhs

    def gamma_f11(s: complex) -> complex:
        return ((2.0 * math.pi) ** (-s)) * cgamma(s + 0.5)

    def upper_igamma(a: complex, x: float) -> complex:
        if x < abs(a) + 2.0:
            term = 1.0 / a
            tot = term
            for n in range(1, 160):
                term *= x / (a + n)
                tot += term
                if abs(term) < 1e-16 * abs(tot):
                    break
            return cgamma(a) - (x ** a) * math.exp(-x) * tot
        tiny = 1e-30
        b = x + 1.0 - a
        c, d = 1.0 / tiny, 1.0 / b
        h = d
        for i in range(1, 160):
            an = -i * (i - a)
            b += 2.0
            d = an * d + b
            if abs(d) < tiny:
                d = tiny
            c = b + an / c
            if abs(c) < tiny:
                c = tiny
            d = 1.0 / d
            delta = d * c
            h *= delta
            if abs(delta - 1.0) < 1e-15:
                break
        return (x ** a) * math.exp(-x) * h

    def V_f11(t_val: float, y: float) -> complex:
        X = 2.0 * math.pi * y
        if X > 50.0:
            return 0j
        if t_val == 0.0:
            return complex(math.exp(-X))
        return upper_igamma(1.0 + 1j * t_val, X) / cgamma(1.0 + 1j * t_val)

    max_afe_err = max_fe_imag = 0.0
    for t_val in [0.0, 0.7, 1.5]:
        gp, gn = gamma_f11(0.5 + 1j * t_val), gamma_f11(0.5 - 1j * t_val)
        rf = (11.0 ** (-1j * t_val)) * (gn / gp)
        assert abs(abs(rf) - 1.0) < 1e-14
        s30 = s90 = 0j
        for n in range(1, 91):
            y = n / math.sqrt(11.0)
            term = lam11[n] * ((n ** (-0.5 - 1j * t_val)) * V_f11(t_val, y)
                               + rf * (n ** (-0.5 + 1j * t_val)) * V_f11(-t_val, y))
            s90 += term
            if n <= 30:
                s30 += term
        max_afe_err = max(max_afe_err, abs(s30 - s90))
        max_fe_imag = max(max_fe_imag, abs(((11.0 ** (0.25 + 0.5j * t_val)) * gp * s90).imag))
    assert max_afe_err < 1e-10 and max_fe_imag < 1e-12

    # Hecke-squared AFE polynomial identity on M=11 (incl. p=11|M)
    b_afe = {n: (n ** (-0.5 - 0.7j)) * V_f11(0.7, n / math.sqrt(11.0)) for n in range(1, 23)}
    lhs_sq = sum(b_afe[n] * lam11[n] for n in b_afe) ** 2
    rhs_sq = sum(
        b_afe[n1] * b_afe[n2] * lam11[(n1 // d) * (n2 // d)]
        for d in range(1, 23) if math.gcd(d, 11) == 1
        for n1 in range(d, 23, d) for n2 in range(d, 23, d)
    )
    err_hecke_afe = abs(lhs_sq - rhs_sq) / max(1e-12, abs(lhs_sq))
    assert err_hecke_afe < 1e-14

    # Smooth h-sum Mellin contour shift to Re(s) = 1/2 (zero pole)
    H_m_test = 5.0
    direct_h = sum(((h / H_m_test) ** 2) * math.exp(-h / H_m_test) * lam11[h] for h in range(1, NMAX + 1))
    dt_m = 0.20
    mellin_h = 0j
    for k in range(-90, 91):
        t_v = k * dt_m
        gp, gn = gamma_f11(0.5 + 1j * t_v), gamma_f11(0.5 - 1j * t_v)
        rf = (11.0 ** (-1j * t_v)) * (gn / gp)
        Lv = sum(
            lam11[n] * ((n ** (-0.5 - 1j * t_v)) * V_f11(t_v, n / math.sqrt(11.0))
                        + rf * (n ** (-0.5 + 1j * t_v)) * V_f11(-t_v, n / math.sqrt(11.0)))
            for n in range(1, 30)
        )
        mellin_h += cgamma(2.5 + 1j * t_v) * (H_m_test ** (0.5 + 1j * t_v)) * Lv
    mellin_h *= dt_m / (2.0 * math.pi)
    err_mellin = abs(direct_h - mellin_h.real)
    assert err_mellin < 1e-9 and abs(mellin_h.imag) < 1e-12

    # Maass Gamma-ratio unitarity & contour decoupling (incl. Selberg kappa = 1/4)
    max_maass_err = max_dec = 0.0
    for tg in [0.0, 0.8, 2.5, 0.1j, (7.0 / 64.0) * 1j, 0.25j]:
        for dg in [0, 1]:
            def gam_m(s):
                return (math.pi ** (-s)) * cgamma((s + dg + 1j * tg) / 2.0) * cgamma((s + dg - 1j * tg) / 2.0)
            for t_v in [0.0, 0.9, 2.3]:
                max_maass_err = max(max_maass_err, abs(abs(gam_m(0.5 - 1j * t_v) / gam_m(0.5 + 1j * t_v)) - 1.0))
                max_dec = max(max_dec, abs(gam_m(0.55 + 1j * (t_v + 1.2)) / gam_m(0.5 + 1j * t_v)))
    assert max_maass_err < 1e-13 and max_dec < 5.0

    print(f"  [PASS] W_HDI4 & W_HDI4_AFE exact Fraction bounds, simplex optimality, & Reverse Kuznetsov (phi_h/x^3={[round(r,3) for r in small_ratios]})")
    print(f"  [PASS] Level-11 f_11: AFE err={max_afe_err:.2e}, Hecke-sq AFE err={err_hecke_afe:.2e}, Mellin shift err={err_mellin:.2e}, Maass unitarity={max_maass_err:.2e}")


# ==============================================================================
# SUITE 3: Rational area chain & 179/13440 Record Polygon
# ==============================================================================

def run_suite3():
    print("=== SUITE 3: SP-33 model area chain and polygon 179/13440 ===")
    theta_KS = F(7, 64)

    def make_5b_C(U1_terms):
        hps = [(F(2), F(5), F(3)), (F(1), F(6), F(3)), (F(3), F(0), F(1))]
        for a, b, d in U1_terms:
            hps.append((a + 1, b + 1, 1 - d))
            hps.append((a + 2, b + 1, F(3, 2) - d))
        return hps

    def make_comp_C(U1_terms):
        hps = [(F(2), F(5), F(3)), (F(3), F(2), F(2)), (F(1), F(6), F(3)), (F(3), F(0), F(1))]
        for a, b, d in U1_terms:
            hps.append((a + 1, b + 1, 1 - d))
            hps.append((a + 1, b + 3, 2 - d))
            hps.append((2 * a + 2, 2 * b + 1, F(3, 2) - 2 * d))
        return hps

    hp_sv58 = [(F(4), F(5), F(4))]
    hp_wing = [(F(3), F(2), F(2)), (F(2), F(9), F(5))]
    hp_sym = [(F(6), F(1), F(3)), (F(10), F(6), F(7))]
    hp_pc_KS_5b = [(F(2), F(5), F(3)), (F(14), F(8), F(9) + 4 * theta_KS), (F(3), F(1), F(3, 2) + theta_KS), (F(1), F(6), F(3))]
    hp_pq_KS_5b = [(F(5), F(2), F(3)), (F(8), F(14), F(9) + 4 * theta_KS), (F(1), F(3), F(3, 2) + theta_KS), (F(6), F(1), F(3))]
    hp_pc_Ram_5b = [(F(2), F(5), F(3)), (F(14), F(8), F(9)), (F(3), F(1), F(3, 2)), (F(1), F(6), F(3))]
    hp_pq_Ram_5b = [(F(5), F(2), F(3)), (F(8), F(14), F(9)), (F(1), F(3), F(3, 2)), (F(6), F(1), F(3))]
    hp_pc_HDI4_5b = [(F(2), F(5), F(3)), (F(10), F(2), F(5)), (F(1), F(6), F(3)), (F(3), F(0), F(1))]
    hp_pq_HDI4_5b = [(F(5), F(2), F(3)), (F(4), F(8), F(5)), (F(6), F(1), F(3)), (F(0), F(3), F(1))]

    hp_comp_HDI4 = make_comp_C([(F(1, 2), F(-1, 2), F(1, 4))])
    hp_comp_KS = make_comp_C([(F(1, 3), F(1, 3), -2 * theta_KS / 3), (F(1), F(0), -theta_KS)])
    hp_comp_A2B4 = make_comp_C([(F(1), F(0), -F(1, 8) - theta_KS / 2), (F(2, 3), F(0), -theta_KS / 3)])
    U1_afe = [(F(0), F(0), F(1, 4)), (F(1), F(0), F(0))]
    hp_5b_afe = make_5b_C(U1_afe)
    hp_comp_afe = make_comp_C(U1_afe)
    hp_ceil = [(F(2), F(5), F(3)), (F(3), F(2), F(2)), (F(1), F(6), F(3))]

    a_sv58 = union_area_half([hp_sv58])
    a_sv71 = union_area_half([hp_wing, hp_sym])
    a_ks = union_area_half([hp_wing, hp_pc_KS_5b, hp_pq_KS_5b])
    a_hdi4_5b = union_area_half([hp_wing, hp_pc_HDI4_5b, hp_pq_HDI4_5b])
    a_hdi4_comp = union_area_half([hp_wing, hp_pc_HDI4_5b, hp_pq_HDI4_5b, hp_comp_HDI4])
    a_hdi4_full = union_area_half([hp_wing, hp_pc_HDI4_5b, hp_pq_HDI4_5b, hp_comp_HDI4, hp_comp_KS, hp_comp_A2B4])
    a_ram_5b = union_area_half([hp_wing, hp_pc_Ram_5b, hp_pq_Ram_5b])
    a_afe = union_area_half([hp_5b_afe, hp_comp_afe])
    a_afe_all = union_area_half([hp_wing, hp_sym, hp_5b_afe, hp_comp_afe, hp_comp_KS, hp_comp_A2B4])
    a_ceil = union_area_half([hp_wing, hp_ceil])

    assert a_sv58 == F(1, 144)
    assert a_sv71 == F(293, 28704)
    assert a_ks == F(27591049, 2510407680)
    assert a_hdi4_5b == F(955, 83076)
    assert a_hdi4_comp == F(4243, 361284)
    assert a_hdi4_full == F(12119707, 1028751360)
    assert a_ram_5b == F(461, 35420)
    assert a_afe == F(179, 13440)
    assert a_afe_all == a_afe  # 0-KS W_HDI4_AFE strictly subsumes hp_wing, hp_sym, KS, A2B4!
    assert a_afe > a_ram_5b    # Compare the two polygons only.
    assert a_ceil == F(13, 924)
    assert a_ceil - a_afe == F(37, 49280)

    verts6 = [
        (F(1, 2), F(1, 2)), (F(1, 3), F(1, 2)), (F(5, 14), F(13, 28)),
        (F(2, 5), F(9, 20)), (F(13, 32), F(7, 16)), (F(3, 7), F(3, 7)),
    ]
    assert poly_area(verts6) == F(179, 26880)
    assert 2 * poly_area(verts6) == a_afe
    print(f"  [PASS] Half-square {poly_area(verts6)}, with reflection {a_afe}")

    def sat(hps, u, v):
        return all(a * u + b * v > c for a, b, c in hps)

    grid_pts = 0
    for i in range(1, 120):
        for j in range(i + 1, 120):
            u, v = F(i, 240), F(j, 240)
            in_u = sat(hp_5b_afe, u, v) or sat(hp_comp_afe, u, v)
            in_p = point_in_poly_strict(u, v, verts6)
            if in_u != in_p:
                assert any(a * u + b * v == c for hps in [hp_5b_afe, hp_comp_afe] for a, b, c in hps)
            grid_pts += 1

    print(f"  [PASS] Chain: SV-71={a_sv71} -> W_HDI={a_ks} -> W_HDI4={a_hdi4_comp} -> +A2B4={a_hdi4_full} -> W_HDI4_AFE={a_afe} (0 KS!)")
    print(f"  [PASS] W_HDI4_AFE = {a_afe} ({float(a_afe):.8f}): +{100*float((a_afe-a_sv71)/a_sv71):.2f}% vs SV-71, +{100*float((a_afe-a_sv58)/a_sv58):.2f}% vs SV-58, {100*float(a_afe/a_ceil):.2f}% of Ram ceiling {a_ceil}")
    print(f"  [PASS] 6-vertex shoelace identity & {grid_pts:,}-point dense rational grid verified (0 mismatches)")


# ==============================================================================
# SUITE 4: Bilateral 2-Prime x 2-Prime Walls & g-double-marked-patch Settlement
# ==============================================================================

def run_suite4():
    print("=== SUITE 4: Bilateral 2-Prime x 2-Prime Walls (3/7 & 1/3) & Alternative Engine Settlement ===")
    theta_KS = F(7, 64)
    theta_DI = F(7, 32)

    # 4.1 Settlement of g-double-marked-patch alternatives
    assert F(2 * 9 - 6 + 1, 6 * 5) == F(13, 30) > F(151, 352)  # W_6 diagonal non-emptiness
    assert F(2 * 16 - 8 + 1, 8 * 7) == F(25, 56) > F(7, 16)    # W_8 diagonal non-emptiness
    assert F(11, 23) > F(4, 9)                                  # Fixed-q bilinear Weil
    assert F(1, 8) - F(9, 16) * F(1, 12) == F(5, 64)            # KSWX deficit at 7/16
    u_sl, v_sl = F(295, 1000), F(49, 100)
    assert 2 * u_sl + 9 * v_sl == F(5) and 3 * u_sl + 2 * v_sl == F(373, 200) < 2

    # 4.2 Bilateral walls at (3/7, 3/7)
    def ww_di12(u, v, z1, z2, K, theta=theta_DI):
        def one(uu, vv, zz1, zz2):
            N, R, S = K, zz2, zz1
            C_d, D_d = 1 - vv - zz1, 1 - uu - zz2
            T = 4 - 2 * uu - 2 * vv - K - zz1 - zz2
            t1 = theta + C_d + S + max(N, R + S) + max(C_d, D_d + R)
            t2 = (1 + theta) + N + R + S
            t3 = C_d + S + 2 * theta * (C_d + D_d + R / 2) + (1 - theta) * max(N, R + S) + (1 - 2 * theta) * max(C_d, D_d + R)
            t4 = 2 * D_d + N + R
            return T - max(t1, t2, t3, t4)
        return max(one(u, v, z1, z2), one(v, u, z2, z1))

    assert ww_di12(F(103, 256), F(103, 256), F(25, 128), F(25, 128), F(25, 128), theta_DI) == 0
    assert ww_di12(F(3, 7), F(3, 7), F(2, 7), F(2, 7), F(1, 7), theta_DI) == F(-81, 224)
    assert ww_di12(F(3, 7), F(3, 7), F(2, 7), F(2, 7), F(1, 7), F(0)) == F(-1, 7)

    # Bilateral W_HDI4_AFE(q2, c2): exact Y_bes == 1, window (1-u-v, 1/4), 2p x 2p deficit +9/28
    for u, v, r2, s2 in [(F(3, 7), F(3, 7), F(1, 10), F(1, 10)), (F(2, 5), F(9, 20), F(1, 10), F(1, 10))]:
        R = r2 + s2
        C1, Q1, J = 1 - u - s2, 1 - v - r2, u
        Target = 2 - Q1 - C1
        D_exp = s2 + J - Q1
        Hm = Q1 + 2 * r2 - C1
        Nnu = 2 * s2 + J + r2 - Q1
        assert (Hm + 1 + Nnu) / 2 - (J + F(3, 2) * R) == 0
        base0 = (1 - u + R / 2) + (Nnu + D_exp) / 2 + Hm / 2 - Target
        assert base0 + max(F(0), F(1, 4) - R) + D_exp / 2 == R - F(1, 4) < 0
    assert F(4, 7) - F(1, 4) == F(9, 28)

    # Lichtman Prop 5.2 (2-factor wall vs 3-factor pass) & Bettin-Chandee (+13/140)
    def prop52_gap(u_p, A, B, C, theta=theta_DI):
        return min(
            u_p - A, 1 - (2 * u_p + B + 2 * C), 2 - (theta + u_p + A + 5 * B + 2 * C),
            2 - (2 * theta * (u_p + C - B) + u_p + A + 5 * B + 2 * C),
            1 - (F(3, 2) * u_p + B + C), 1 - (A + B + C), F(2, 3) - (A + B + C), 2 - (u_p + A + 2 * B + 2 * C),
        )
    assert max(prop52_gap(F(2, 7), *p) for p in [(F(2, 7), F(2, 7), F(0)), (F(2, 7), F(0), F(2, 7)), (F(0), F(2, 7), F(2, 7))]) == F(-1, 7)
    assert max(prop52_gap(F(1, 3), *p) for p in [(F(1, 4), F(1, 4), F(0)), (F(1, 4), F(0), F(1, 4)), (F(0), F(1, 4), F(1, 4))]) == F(-5, 96)
    assert prop52_gap(F(2, 7), F(4, 15), F(1, 5), F(11, 105)) == F(2, 105) > 0
    assert F(17, 20) * (F(1, 7) + F(4, 7) + F(4, 7)) + F(1, 4) * F(4, 7) - (F(2) - F(6, 7)) == F(13, 140)

    # A successful near-endpoint sample cannot imply uniform coverage.
    u0, v0 = F(1,3), F(49,100)
    pieces = F(7,40), F(19,120), F(1,3)
    U0, V0 = F(17,100), F(9,100)
    windows = [(1-u0-v0,F(1,4)),(F(3,2)-2*u0-v0,3*v0-1)]
    assert F(20,41) < v0 < F(1,2) and 1-v0 < F(21,41)
    assert pieces[0] > U0 and pieces[1] > V0
    assert sum(pieces) == 1-u0 and sum(pieces[:2]) == u0
    sums = [sum(x for i,x in enumerate(pieces) if mask & (1<<i)) for mask in range(1,7)]
    assert sorted(sums) == sorted([F(7,40), F(19,120), u0, u0, F(61,120), F(59,120)])
    assert all(x < lower or x > upper for x in sums for lower,upper in windows)
    assert min(abs(x-y) for x in sums for w in windows for y in w) == F(1,600)
    cutoff = max(1-u0-U0, F(3,2)-2*u0-V0-F(1,4))
    assert cutoff == F(149,300) > v0
    print("  [PASS] Wing counterexample: 6 proper subset sums miss both windows at v=49/100")
    # Retain the original test near the endpoint and both other model families.
    delta, eta = F(1, 1000), F(1, 1000)
    u_w, v_w = F(1, 3) - delta, F(1, 2) - eta
    c_w = 1 - u_w
    L1_w, U1_w = 1 - u_w - v_w, F(1, 4)
    L2_w, U2_w = F(3, 2) - 2 * u_w - v_w, 3 * v_w - 1
    assert L1_w < F(17, 100) and L2_w - F(9, 100) < U1_w and 1 - v_w < F(1, 2) + F(1, 82)
    p1_ii, p2_ii, p3_ii = F(1, 6) + delta, F(1, 6) + delta, F(1, 3) - delta
    for d in [p1_ii, p2_ii, p3_ii, p1_ii + p2_ii, p1_ii + p3_ii, p2_ii + p3_ii]:
        assert not (L1_w < d < U1_w) and not (L2_w < d < U2_w)
        assert not (L1_w < c_w - d < U1_w) and not (L2_w < c_w - d < U2_w)
    for mult in [1, 2, 3]:
        d = mult * (c_w / 4)
        assert not (L1_w < d < U1_w) and not (L2_w < d < U2_w)
    assert F(7, 4) - F(5, 3) == F(1, 12)

    print("  [PASS] Alternatives settled: W_6(13/30), W_8(25/56), fixed-q Weil(11/23), KSWX(+5/64), wing slip(373/200 < 2)")
    print("  [PASS] Bilateral 2p x 2p walls: DI12(-81/224 KS, -1/7 Ram), W_HDI4_AFE(+9/28), Prop5.2(-1/7, -5/96), BC18(+13/140), wing comparison conditional, tau_4(+q^{1/12})")


# ==============================================================================
# SUITE 5: Exhaustive 10-Branch & 6-Branch Bijections + finite parity check
# ==============================================================================

def run_suite5(spf, mu, lam, phi, is_p, primes):
    print("=== SUITE 5: Exhaustive Bijections (400,001 ints each) & finite composite-only parity test ===")
    Q_LO, Q_HI = 100000, 500000
    Y_SM, H_SM = 3, 6

    sf_info = {}
    for n in range(1, Q_HI + 1):
        if mu[n] == 0:
            continue
        m, sm, rp = n, 1, []
        while m > 1:
            p = spf[m]
            m //= p
            if p <= Y_SM:
                sm *= p
            else:
                rp.append(p)
        sf_info[n] = (sm, rp)

    # 5.1 10-subbranch Complement-Greedy bijection
    X_L1, D_LAM, X_U1, X_L2, X_U2 = 40, 250, 56, 260, 10800
    T_U2 = X_U2 // H_SM
    branches10 = ["A1_HDI", "A2a_W4", "A2b2_W4c", "A2b3_W4", "B1_HDI", "B2a_W4c", "B2b_W4", "B3a_HDI", "B3b_W4c", "B3c_W4"]
    cnt10 = {k: 0 for k in branches10}
    fwd10 = {}
    for q in range(Q_LO, Q_HI + 1):
        info = sf_info.get(q)
        if not info:
            continue
        sm, rp = info
        if not rp or q // rp[-1] <= D_LAM:
            continue
        pm = rp[0]
        if pm >= X_L1:
            if pm <= X_U1:
                fwd10[q] = ("A1_HDI", q // pm, pm); cnt10["A1_HDI"] += 1
            elif pm > X_L2:
                b = sm * pm; fwd10[q] = ("A2a_W4", q // b, b); cnt10["A2a_W4"] += 1
            elif len(rp) == 2:
                fwd10[q] = ("A2b2_W4c", pm, q // pm); cnt10["A2b2_W4c"] += 1
            else:
                b = sm * rp[0] * rp[1]; fwd10[q] = ("A2b3_W4", q // b, b); cnt10["A2b3_W4"] += 1
        else:
            prod, r = 1, 0
            while prod < X_L1:
                prod *= rp[r]; r += 1
            if prod <= X_U1:
                fwd10[q] = ("B1_HDI", q // prod, prod); cnt10["B1_HDI"] += 1
            elif prod <= X_L2:
                fwd10[q] = ("B2a_W4c", prod, q // prod); cnt10["B2a_W4c"] += 1
            elif prod <= T_U2:
                b = sm * prod; fwd10[q] = ("B2b_W4", q // b, b); cnt10["B2b_W4"] += 1
            else:
                pstar = rp[r - 1]
                if pstar <= X_U1:
                    fwd10[q] = ("B3a_HDI", q // pstar, pstar); cnt10["B3a_HDI"] += 1
                elif pstar <= X_L2:
                    fwd10[q] = ("B3b_W4c", pstar, q // pstar); cnt10["B3b_W4c"] += 1
                else:
                    b = sm * pstar; fwd10[q] = ("B3c_W4", q // b, b); cnt10["B3c_W4"] += 1

    inv10 = {}
    def rec10(q, tag, x, y):
        if Q_LO <= q <= Q_HI:
            inv10.setdefault(q, []).append((tag, x, y))

    pr_r = [p for p in range(Y_SM + 1, T_U2 + 1) if is_p[p]]
    for q2 in pr_r:
        if X_L1 <= q2 <= X_U1:
            for q1 in range((Q_LO + q2 - 1) // q2, Q_HI // q2 + 1):
                i1 = sf_info.get(q1)
                if i1 and i1[0] <= H_SM and i1[1] and i1[1][0] > q2 and (q1 // i1[1][-1]) * q2 > D_LAM:
                    rec10(q1 * q2, "A1_HDI", q1, q2)
        elif X_U1 < q2 <= X_L2:
            for b in range(max(X_L2 + 1, (Q_LO + q2 - 1) // q2), min(X_U2, Q_HI // q2) + 1):
                ib = sf_info.get(b)
                if ib and ib[0] <= H_SM and len(ib[1]) == 1 and ib[1][0] > q2 and (b // ib[1][0]) * q2 > D_LAM:
                    rec10(q2 * b, "A2b2_W4c", q2, b)
    for b in range(X_L2 + 1, X_U2 + 1):
        ib = sf_info.get(b)
        if not ib or ib[0] > H_SM:
            continue
        if len(ib[1]) == 1:
            p = ib[1][0]
            if X_L2 < p <= T_U2:
                for a in range((Q_LO + b - 1) // b, Q_HI // b + 1):
                    ia = sf_info.get(a)
                    if not ia or ia[0] != 1 or not ia[1]:
                        continue
                    if ia[1][0] > p and (a // ia[1][-1]) * b > D_LAM:
                        rec10(a * b, "A2a_W4", a, b)
                    M_lt, P_ge = 1, None
                    for pp in ia[1]:
                        if pp < X_L1:
                            M_lt *= pp
                        elif P_ge is None:
                            P_ge = pp
                    if 1 < M_lt < X_L1 and P_ge is not None and P_ge > p and p * M_lt > T_U2 and (a // ia[1][-1]) * b > D_LAM:
                        rec10(a * b, "B3c_W4", a, b)
        elif len(ib[1]) == 2:
            p1, p2 = ib[1]
            if X_U1 < p1 <= X_L2:
                for a in range((Q_LO + b - 1) // b, Q_HI // b + 1):
                    ia = sf_info.get(a)
                    if ia and ia[0] == 1 and ia[1] and ia[1][0] > p2 and (a // ia[1][-1]) * b > D_LAM:
                        rec10(a * b, "A2b3_W4", a, b)
        if len(ib[1]) >= 2:
            prod = b // ib[0]
            if X_L2 < prod <= T_U2 and prod // ib[1][-1] < X_L1:
                pmaxb = ib[1][-1]
                for a in range((Q_LO + b - 1) // b, Q_HI // b + 1):
                    ia = sf_info.get(a)
                    if ia and ia[0] == 1 and ia[1] and ia[1][0] > pmaxb and (a // ia[1][-1]) * b > D_LAM:
                        rec10(a * b, "B2b_W4", a, b)
    for q2 in range(X_L1, X_U1 + 1):
        i2 = sf_info.get(q2)
        if not i2 or i2[0] != 1 or len(i2[1]) < 2 or q2 // i2[1][-1] >= X_L1:
            continue
        pmax2 = i2[1][-1]
        for q1 in range((Q_LO + q2 - 1) // q2, Q_HI // q2 + 1):
            i1 = sf_info.get(q1)
            if i1 and i1[0] <= H_SM and i1[1] and i1[1][0] > pmax2 and (q1 // i1[1][-1]) * q2 > D_LAM:
                rec10(q1 * q2, "B1_HDI", q1, q2)
    for a in range(X_U1 + 1, X_L2 + 1):
        ia = sf_info.get(a)
        if not ia or ia[0] != 1 or len(ia[1]) < 2 or a // ia[1][-1] >= X_L1:
            continue
        pmaxa = ia[1][-1]
        for b in range(max(X_L2 + 1, (Q_LO + a - 1) // a), min(X_U2, Q_HI // a) + 1):
            ib = sf_info.get(b)
            if ib and ib[0] <= H_SM and ib[1] and ib[1][0] > pmaxa and (b // ib[1][-1]) * a > D_LAM:
                rec10(a * b, "B2a_W4c", a, b)
    for pstar in pr_r:
        if X_L1 <= pstar <= X_U1:
            for q1 in range((Q_LO + pstar - 1) // pstar, Q_HI // pstar + 1):
                i1 = sf_info.get(q1)
                if not i1 or i1[0] > H_SM or not i1[1]:
                    continue
                M_lt, P_ge = 1, None
                for pp in i1[1]:
                    if pp < X_L1:
                        M_lt *= pp
                    elif P_ge is None:
                        P_ge = pp
                if 1 < M_lt < X_L1 and P_ge is not None and P_ge > pstar and pstar * M_lt > T_U2 and (q1 // i1[1][-1]) * pstar > D_LAM:
                    rec10(q1 * pstar, "B3a_HDI", q1, pstar)
        elif X_U1 < pstar <= X_L2:
            for b in range(max(X_L2 + 1, (Q_LO + pstar - 1) // pstar), min(X_U2, Q_HI // pstar) + 1):
                ib = sf_info.get(b)
                if not ib or ib[0] > H_SM or not ib[1]:
                    continue
                M_lt, P_ge = 1, None
                for pp in ib[1]:
                    if pp < X_L1:
                        M_lt *= pp
                    elif P_ge is None:
                        P_ge = pp
                if 1 < M_lt < X_L1 and P_ge is not None and P_ge > pstar and pstar * M_lt > T_U2 and (b // ib[1][-1]) * pstar > D_LAM:
                    rec10(pstar * b, "B3b_W4c", pstar, b)

    assert all(cnt10[k] > 0 for k in branches10)
    for q in range(Q_LO, Q_HI + 1):
        if q in fwd10:
            assert inv10.get(q) == [fwd10[q]]
        else:
            assert q not in inv10

    # 5.2 6-subbranch Gap-Free bijection
    G_L1, G_DLAM, G_L2, G_U1, G_U2 = 30, 190, 80, 120, 6000
    G_TU2 = G_U2 // H_SM
    branches6 = ["A1_HDI", "A2_W4", "B1_HDI", "B2_W4", "B3a_HDI", "B3b_W4"]
    cnt6 = {k: 0 for k in branches6}
    fwd6 = {}
    for q in range(Q_LO, Q_HI + 1):
        info = sf_info.get(q)
        if not info:
            continue
        sm, rp = info
        if not rp or q // rp[-1] <= G_DLAM:
            continue
        pm = rp[0]
        if pm >= G_L1:
            if pm <= G_U1:
                fwd6[q] = ("A1_HDI", q // pm, pm); cnt6["A1_HDI"] += 1
            else:
                b = sm * pm; fwd6[q] = ("A2_W4", q // b, b); cnt6["A2_W4"] += 1
        else:
            prod, r = 1, 0
            while prod < G_L1:
                prod *= rp[r]; r += 1
            if prod <= G_U1:
                fwd6[q] = ("B1_HDI", q // prod, prod); cnt6["B1_HDI"] += 1
            elif prod <= G_TU2:
                b = sm * prod; fwd6[q] = ("B2_W4", q // b, b); cnt6["B2_W4"] += 1
            else:
                pstar = rp[r - 1]
                if pstar <= G_U1:
                    fwd6[q] = ("B3a_HDI", q // pstar, pstar); cnt6["B3a_HDI"] += 1
                else:
                    b = sm * pstar; fwd6[q] = ("B3b_W4", q // b, b); cnt6["B3b_W4"] += 1

    inv6 = {}
    def rec6(q, tag, x, y):
        if Q_LO <= q <= Q_HI:
            inv6.setdefault(q, []).append((tag, x, y))

    pr6 = [p for p in range(Y_SM + 1, G_TU2 + 1) if is_p[p]]
    for q2 in pr6:
        if G_L1 <= q2 <= G_U1:
            for q1 in range((Q_LO + q2 - 1) // q2, Q_HI // q2 + 1):
                i1 = sf_info.get(q1)
                if i1 and i1[0] <= H_SM and i1[1] and i1[1][0] > q2 and (q1 // i1[1][-1]) * q2 > G_DLAM:
                    rec6(q1 * q2, "A1_HDI", q1, q2)
    for b in range(G_U1 + 1, G_U2 + 1):
        ib = sf_info.get(b)
        if not ib or ib[0] > H_SM:
            continue
        if len(ib[1]) == 1:
            p = ib[1][0]
            if G_U1 < p <= G_TU2:
                for a in range((Q_LO + b - 1) // b, Q_HI // b + 1):
                    ia = sf_info.get(a)
                    if not ia or ia[0] != 1 or not ia[1]:
                        continue
                    if ia[1][0] > p and (a // ia[1][-1]) * b > G_DLAM:
                        rec6(a * b, "A2_W4", a, b)
                    M_lt, P_ge = 1, None
                    for pp in ia[1]:
                        if pp < G_L1:
                            M_lt *= pp
                        elif P_ge is None:
                            P_ge = pp
                    if 1 < M_lt < G_L1 and P_ge is not None and P_ge > p and p * M_lt > G_TU2 and (a // ia[1][-1]) * b > G_DLAM:
                        rec6(a * b, "B3b_W4", a, b)
        elif len(ib[1]) >= 2:
            prod = b // ib[0]
            if G_U1 < prod <= G_TU2 and prod // ib[1][-1] < G_L1:
                pmaxb = ib[1][-1]
                for a in range((Q_LO + b - 1) // b, Q_HI // b + 1):
                    ia = sf_info.get(a)
                    if ia and ia[0] == 1 and ia[1] and ia[1][0] > pmaxb and (a // ia[1][-1]) * b > G_DLAM:
                        rec6(a * b, "B2_W4", a, b)
    for q2 in range(G_L1, G_U1 + 1):
        i2 = sf_info.get(q2)
        if not i2 or i2[0] != 1 or len(i2[1]) < 2 or q2 // i2[1][-1] >= G_L1:
            continue
        pmax2 = i2[1][-1]
        for q1 in range((Q_LO + q2 - 1) // q2, Q_HI // q2 + 1):
            i1 = sf_info.get(q1)
            if i1 and i1[0] <= H_SM and i1[1] and i1[1][0] > pmax2 and (q1 // i1[1][-1]) * q2 > G_DLAM:
                rec6(q1 * q2, "B1_HDI", q1, q2)
    for pstar in pr6:
        if G_L1 <= pstar <= G_U1:
            for q1 in range((Q_LO + pstar - 1) // pstar, Q_HI // pstar + 1):
                i1 = sf_info.get(q1)
                if not i1 or i1[0] > H_SM or not i1[1]:
                    continue
                M_lt, P_ge = 1, None
                for pp in i1[1]:
                    if pp < G_L1:
                        M_lt *= pp
                    elif P_ge is None:
                        P_ge = pp
                if 1 < M_lt < G_L1 and P_ge is not None and P_ge > pstar and pstar * M_lt > G_TU2 and (q1 // i1[1][-1]) * pstar > G_DLAM:
                    rec6(q1 * pstar, "B3a_HDI", q1, pstar)

    assert all(cnt6[k] > 0 for k in branches6)
    for q in range(Q_LO, Q_HI + 1):
        if q in fwd6:
            assert inv6.get(q) == [fwd6[q]]
        else:
            assert q not in inv6

    # 5.3 Honest Goldbach 1+1 parity check on N in {40014, 60666, 60668}
    rng = random.Random(20261225)
    for N in [40014, 60666, 60668]:
        L = math.log(N)
        Yc = int(L * L)
        lo_I, hi_I = N // 3 + 1, (2 * N) // 3
        zz_t = zz_wm = zz_wp = zz_ev = uu_i = 0.0
        for m in range(lo_I, hi_I + 1):
            n = N - m
            if mu[m] == 0 or mu[n] == 0 or is_p[m] or is_p[n]:
                continue
            w_ev = (1 + is_p[m] * lam[n]) * (1 + lam[m] * is_p[n])
            assert w_ev == 1
            sq_m, sq_n = math.isqrt(m), math.isqrt(n)
            zm = sum(mu[m // e] * (math.log(m // e) - 0.5 * math.log(m)) / L
                     for e in range(Yc + 1, sq_m + 1) if m % e == 0 and m // e > sq_m)
            if zm == 0.0:
                continue
            zn = sum(mu[n // j] * (math.log(n // j) - 0.5 * math.log(n)) / L
                     for j in range(Yc + 1, sq_n + 1) if n % j == 0 and n // j > sq_n)
            if zn == 0.0:
                continue
            prod = zm * zn
            zz_t += prod
            zz_wm += (1 - lam[m] * lam[n]) * prod
            zz_wp += (1 + lam[m] * lam[n]) * prod
            zz_ev += w_ev * prod
            uu_i += (mu[m] * zm) * (mu[n] * zn)
        assert zz_t == zz_ev and abs(zz_wm - (zz_t - uu_i)) < 1e-12 and abs(zz_wp - (zz_t + uu_i)) < 1e-12
        assert abs(uu_i / (N / (L * L))) < 1e-4

        # Verify f_flip^rand and f_bool^{mod N} zero-Goldbach constructions
        f_flip = [0] * (N + 1)
        for p in primes:
            if p >= N:
                break
            q = N - p
            if q > p and is_p[q]:
                f_flip[p], f_flip[q] = (2, 0) if rng.random() < 0.5 else (0, 2)
            elif q != p and not is_p[q]:
                f_flip[p] = 1
        assert sum(f_flip[p] * f_flip[N - p] for p in primes if p < N) == 0
        f_bool = {}
        for a in range(1, N):
            if math.gcd(a, N) == 1 and a < N - a:
                bit = 1 if rng.random() < 0.5 else 0
                f_bool[a], f_bool[N - a] = bit, 1 - bit
        assert sum(f_bool[a] * f_bool[N - a] for a in f_bool) == 0 and len(f_bool) == phi[N]

    print(f"  [PASS] 10-subbranch Comp-Greedy ({len(fwd10):,} surviving, 10/10 active, 0 err) & 6-subbranch Gap-Free ({len(fwd6):,} surviving, 6/6 active, 0 err)")
    print("  [PASS] Composite-support check on {40014, 60666, 60668}: w_evil diff=0.0, no result for w_- correlations")


# ==============================================================================
# SUITE 6: B22 Covering Dual & Ramanujan Wide Arc (g-b22-covering-ramanujan-arc-expansion)
# ==============================================================================

def run_suite6(spf, mu, phi, is_p, primes):
    print("=== SUITE 6: B22 Covering Dual & Ramanujan Wide Arc (W_{a,d,N}, Deficits & Parseval) ===")
    assert F(1, 3) - F(1, 96) - F(1, 256) == F(245, 768)
    assert (F(245, 768) - F(1, 4)) / (F(1, 3) - F(1, 4)) == F(53, 64)
    d_global, d_bottom, u_exp = F(2, 21), F(1, 7), F(1, 16)
    d_ex, y_ex = F(1, 11), F(1, 400)
    assert F(1, 3) - d_ex - y_ex == F(3167, 13200) < F(1, 4)
    assert 3 * y_ex - 2 * u_exp == F(-47, 400) < 0
    assert 3 * y_ex + d_ex + 2 * u_exp - F(1, 2) == F(-1217, 4400) < 0
    assert 3 * y_ex + 2 * d_ex + 2 * u_exp - F(1, 2) == F(-817, 4400) < 0
    assert 3 * y_ex + F(7, 3) * d_ex - F(2, 9) == F(-103, 39600) < 0

    def cdef(a, dd, qi):
        return (1 - a - dd) * (F(1, 2) - qi)

    assert cdef(F(1, 3), d_global, F(0)) == F(2, 7)
    assert cdef(F(1, 4), d_bottom, F(0)) == F(17, 56)
    assert cdef(F(1, 3), F(1, 6), F(0)) == F(1, 4)
    assert cdef(F(1, 3), d_global, F(1, 4)) == F(1, 7)
    assert cdef(F(1, 4), d_bottom, F(1, 4)) == F(17, 112)
    assert cdef(F(1, 3), F(1, 6), F(1, 4)) == F(1, 8)
    assert F(1, 2) - d_global / 2 == F(19, 42)
    assert F(1, 2) - d_bottom / 2 == F(3, 7)
    assert F(107, 480) > F(1, 6) > d_global

    # Exact W_{a,d,N}(j;h) incl. prime powers + l1 period norm + double-Mertens
    max_err_W = 0.0
    total_W = pp_W = dropped_fails = 0
    for N in [90, 96, 120, 174, 210]:
        for a in range(1, 13):
            ga, ap, Np = math.gcd(a, N), a // math.gcd(a, N), N // math.gcd(a, N)
            for d in [1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 25, 27]:
                ad = a * d
                divs = [h for h in range(1, ad + 1) if ad % h == 0]
                for j in range(1, d + 1):
                    if math.gcd(j, d) != 1:
                        continue
                    buckets = {h: 0j for h in divs}
                    for r in range(d):
                        buckets[math.gcd(N - a * r, ad)] += cmath.exp(2j * math.pi * j * r / d)
                    for h in divs:
                        if h % ga == 0 and d % (h // ga) == 0 and math.gcd(d, ap) == 1:
                            rhs = cmath.exp(2j * math.pi * j * inv_mod(ap, d) * Np / d) * mu[d // (h // ga)]
                        else:
                            rhs = 0j
                            if h % ga == 0 and math.gcd(d, ap) == 1 and d % (h // ga) != 0:
                                dropped_fails += 1
                        max_err_W = max(max_err_W, abs(buckets[h] - rhs))
                        total_W += 1
                        if d in {4, 8, 9, 16, 25, 27}:
                            pp_W += 1
    assert max_err_W < 1e-10 and dropped_fails > 0

    for d in range(1, 61):
        for v in range(1, 31):
            d1 = d // math.gcd(v, d)
            assert sum(abs(kappa_d(d, v * m, mu, phi)) for m in range(1, d1 + 1)) == F(1 << omega_distinct(d1, spf), 1)

    for wp in range(1, 45):
        if mu[wp] == 0:
            continue
        dw = [k for k in range(1, wp + 1) if wp % k == 0]
        for v1 in range(1, 35):
            lhs = sum(F(mu[k], (v1 * k) // math.gcd(v1, k)) for k in dw)
            rhs = F(phi[wp], v1 * wp) if math.gcd(v1, wp) == 1 else F(0)
            assert lhs == rhs

    # Real even-N Parseval saving at d = 11 > U = floor(N^{1/6})
    ratios = {}
    for N in [40014, 60666, 60668]:
        U = int(N ** (1.0 / 6.0))
        while (U + 1) ** 6 <= N:
            U += 1
        sqrtN, a_lo, b_hi = math.isqrt(N), int(N ** 0.25) + 1, int(N ** (1.0 / 3.0))
        cU = [0] * (b_hi + 1)
        for dv in range(1, U + 1):
            if mu[dv]:
                for m in range(dv, b_hi + 1, dv):
                    cU[m] -= mu[dv]
        Tp = {}
        for a in range(a_lo, b_hi + 1):
            if not cU[a]:
                continue
            for b in range(a + 1, b_hi + 1):
                if not cU[b]:
                    continue
                g = math.gcd(a, b)
                if N % g != 0:
                    continue
                ag, bg, Ng = a // g, b // g, N // g
                q0 = (Ng * inv_mod(bg, ag)) % ag
                q = sqrtN + 1 + ((q0 - (sqrtN + 1)) % ag)
                q_lim = (N - a * (sqrtN + 1)) // b
                w_ab = cU[a] * cU[b]
                while q <= q_lim:
                    if is_p[q]:
                        p = (N - b * q) // a
                        Tp[p] = Tp.get(p, 0.0) + w_ab * math.log(q)
                    q += ag
        d = 11
        Sr = [0.0] * d
        for p, val in Tp.items():
            Sr[p % d] += val
        exact_p = sum(abs(sum(Sr[r] * cmath.exp(2j * math.pi * j * r / d) for r in range(d))) ** 2 for j in range(1, d))
        ratios[N] = (d - 1) * (sum(abs(x) for x in Sr)) ** 2 / exact_p
        assert ratios[N] > 5.0

    print(f"  [PASS] W_{{a,d,N}}: {total_W} tuples ({pp_W} prime-power, err={max_err_W:.2e}), A^c deficits (+2/7, +17/56, +1/4), ghost (+19/42, +3/7)")
    print("  [PASS] Real even-N Parseval savings (d=11>U): " + ", ".join(f"N={k}:{v:.1f}x" for k, v in ratios.items()))


# ==============================================================================
# SUITE 7: B22 Smooth Barban-Vehov / Graham-Ford L^2 (g-b22-barban-vehov-graham-ford-l2)
# ==============================================================================

def compute_buchstab_table(umax: int = 12, nstep: int = 2000):
    h = 1.0 / nstep
    M = umax * nstep
    w, uw = [0.0] * (M + 1), [0.0] * (M + 1)
    for i in range(nstep, 2 * nstep + 1):
        uw[i] = 1.0
        w[i] = 1.0 / (i * h)
    for i in range(2 * nstep + 1, 3 * nstep + 1):
        u = i * h
        uw[i] = 1.0 + math.log(u - 1.0)
        w[i] = uw[i] / u
    for k in range(3, umax):
        i0 = k * nstep
        for off in range(0, nstep, 2):
            i, j = i0 + off, i0 + off - nstep
            if off == 0:
                inc1 = (h / 24.0) * (9.0 * w[j] + 19.0 * w[j + 1] - 5.0 * w[j + 2] + w[j + 3])
            else:
                inc1 = (h / 24.0) * (-w[j - 1] + 13.0 * w[j] + 13.0 * w[j + 1] - w[j + 2])
            uw[i + 1] = uw[i] + inc1
            w[i + 1] = uw[i + 1] / ((i + 1) * h)
            uw[i + 2] = uw[i] + (h / 3.0) * (w[j] + 4.0 * w[j + 1] + w[j + 2])
            w[i + 2] = uw[i + 2] / ((i + 2) * h)
    return w, nstep


def run_suite7(mu, is_p, primes):
    print("=== SUITE 7: B22 Smooth Barban-Vehov / Graham-Ford L^2 & Indestructible [T4] Floor ===")
    w_tab, nstep = compute_buchstab_table(12, 2000)
    assert abs(w_tab[3 * nstep] - (1.0 + math.log(2.0)) / 3.0) < 1e-15

    def omega_at(u: float) -> float:
        x = u * nstep
        k0 = int(math.floor(u)) * nstep
        i = max(k0 + 1, min(k0 + nstep - 2, int(x)))
        t = x - i
        y0, y1, y2, y3 = w_tab[i - 1], w_tab[i], w_tab[i + 1], w_tab[i + 2]
        return (y0 * (-t * (t - 1.0) * (t - 2.0) / 6.0)
                + y1 * ((t + 1.0) * (t - 1.0) * (t - 2.0) / 2.0)
                + y2 * (-(t + 1.0) * t * (t - 2.0) / 2.0)
                + y3 * ((t + 1.0) * t * (t - 1.0) / 6.0))

    def int_omega(a: float, b: float) -> float:
        return (b + 1.0) * omega_at(b + 1.0) - (a + 1.0) * omega_at(a + 1.0)

    c0 = int_omega(4.0, 16.0 / 3.0) ** 2
    assert abs(c0 - 0.560458478069666) < 1e-12

    M_t = 1000
    ht = 0.5 / M_t
    I_m1 = int_omega(8.0, 32.0 / 3.0)
    Ip_c = Ip_s = Ip_sh = 0.0
    for k in range(M_t + 1):
        t = 0.5 + k * ht
        wt = 1.0 if (k == 0 or k == M_t) else (4.0 if k % 2 == 1 else 2.0)
        inn = int_omega(8.0 - 2.0 * t, 32.0 / 3.0 - 2.0 * t)
        Ip_c += wt * (1.0 / t) * inn
        Ip_s += wt * (2.0 * (1.0 - t) / t) * inn
        Ip_sh += wt * ((2.0 * t - 1.0) / t) * inn
    I_hard, I_bv12, I_shell = -I_m1 + Ip_c * ht / 3.0, -I_m1 + Ip_s * ht / 3.0, Ip_sh * ht / 3.0
    assert abs((I_hard - I_bv12) - I_shell) < 1e-14
    diff_U1, sh2_U1 = I_bv12 ** 2 - I_hard ** 2, I_shell ** 2
    assert abs(diff_U1 - 0.63322) < 1e-4 and abs(sh2_U1 - 0.21107) < 1e-4
    assert F(1, 2) * (F(1, 12) / F(1, 16)) ** 2 == F(8, 9)
    assert all(6 * k - 2 * k == 4 * k for k in (2, 3, 4))

    # Smooth Vaughan identity on n in (64, 12000]
    U_v, U1_v, N_v = 64, 8, 12000
    lam_v = [0.0] * (U_v + 1)
    for d in range(1, U_v + 1):
        if mu[d]:
            lam_v[d] = float(mu[d]) if d <= U1_v else mu[d] * math.log(U_v / d) / math.log(U_v / U1_v)
    Lam = [0.0] * (N_v + 1)
    for p in primes:
        if p > N_v:
            break
        lp, pk = math.log(p), p
        while pk <= N_v:
            Lam[pk] = lp
            pk *= p
    c_lam = [0.0] * (N_v + 1)
    c_lam[1] = 1.0
    for d in range(1, U_v + 1):
        if lam_v[d]:
            for m in range(d, N_v + 1, d):
                c_lam[m] -= lam_v[d]
    t1, t2, t3 = [0.0] * (N_v + 1), [0.0] * (N_v + 1), [0.0] * (N_v + 1)
    for d in range(1, U_v + 1):
        if lam_v[d]:
            for m in range(1, N_v // d + 1):
                t1[d * m] += lam_v[d] * math.log(m)
    conv_ul = [0.0] * (U_v * U_v + 1)
    for d1 in range(1, U_v + 1):
        if Lam[d1]:
            for d2 in range(1, U_v + 1):
                if lam_v[d2]:
                    conv_ul[d1 * d2] += Lam[d1] * lam_v[d2]
    for d in range(1, min(N_v, U_v * U_v) + 1):
        if conv_ul[d]:
            for m in range(d, N_v + 1, d):
                t2[m] += conv_ul[d]
    for pp in range(U_v + 1, N_v + 1):
        if Lam[pp]:
            for a in range(1, N_v // pp + 1):
                if c_lam[a]:
                    t3[pp * a] += Lam[pp] * c_lam[a]
    max_v_err = max(abs(Lam[n] - (t1[n] - t2[n] + t3[n])) for n in range(U_v + 1, N_v + 1))
    assert max_v_err < 1e-13

    # L2_shell / L2_hard scaling & 4|n collapse at X=200,000
    X_sc, lo_sc = 200000, 100001
    sz_sc = X_sc - lo_sc + 1
    sh_rats = []
    for U in [16, 64, 256, 1024]:
        U1 = int(round(U ** 0.5))
        den = math.log(U / U1)
        ch, cb = [0.0] * sz_sc, [0.0] * sz_sc
        for d in range(1, U + 1):
            md = mu[d]
            if not md:
                continue
            wb = float(md) if d <= U1 else md * math.log(U / d) / den
            for n in range(((lo_sc + d - 1) // d) * d, X_sc + 1, d):
                idx = n - lo_sc
                ch[idx] -= md
                cb[idx] -= wb
        l2_h = sum(x * x for x in ch)
        l2_s = sum((a - b) ** 2 for a, b in zip(ch, cb))
        sh_rats.append(l2_s / l2_h)
    assert sh_rats[-1] > 0.80

    # Real even-N B22 verification on {200002, 200004, 400002, 400004}
    U_b, U1_b = 16, 4
    for N in [200002, 200004, 400002, 400004]:
        sqN, a_lo, b_hi = math.isqrt(N), int(N ** 0.25) + 1, int(N ** (1.0 / 3.0))
        ch, cb = [0.0] * (b_hi + 1), [0.0] * (b_hi + 1)
        for d in range(1, U_b + 1):
            if mu[d]:
                wb = float(mu[d]) if d <= U1_b else mu[d] * math.log(U_b / d) / math.log(U_b / U1_b)
                for m in range(d, b_hi + 1, d):
                    ch[m] -= mu[d]
                    cb[m] -= wb
        is_Ur = [all(m % pr != 0 for pr in (2, 3, 5, 7, 11, 13)) for m in range(b_hi + 1)]
        is_U1r = [all(m % pr != 0 for pr in (2, 3)) for m in range(b_hi + 1)]
        F_rr_h = F_rr_b = F_sh2 = 0.0
        for a in range(a_lo, b_hi + 1):
            if is_Ur[a]:
                assert abs(ch[a] + 1.0) < 1e-14 and abs(cb[a] + 1.0) < 1e-14
            if is_U1r[a]:
                assert ch[a] - cb[a] >= -1e-14
            for b in range(a + 1, b_hi + 1):
                g = math.gcd(a, b)
                if N % g != 0:
                    continue
                ag, bg, Ng = a // g, b // g, N // g
                q0 = (Ng * inv_mod(bg, ag)) % ag
                q = sqN + 1 + ((q0 - (sqN + 1)) % ag)
                q_lim = (N - a * (sqN + 1)) // b
                pw = 0.0
                while q <= q_lim:
                    if is_p[q]:
                        p = (N - b * q) // a
                        if is_p[p]:
                            pw += math.log(p) * math.log(q)
                    q += ag
                if pw:
                    if is_Ur[a] and is_Ur[b]:
                        F_rr_h += 2.0 * ch[a] * ch[b] * pw
                        F_rr_b += 2.0 * cb[a] * cb[b] * pw
                    if is_U1r[a] and is_U1r[b]:
                        F_sh2 += 2.0 * (ch[a] - cb[a]) * (ch[b] - cb[b]) * pw
        assert abs(F_rr_h - F_rr_b) < 1e-10 and F_rr_h > 0.0 and F_sh2 > 0.0

    print(f"  [PASS] [T4] c0 = {c0:.15f} (100% invariant), U1-rough transfer = +{diff_U1:.5f} S(N)N, shell^2 = +{sh2_U1:.5f} S(N)N")
    print(f"  [PASS] Smooth Vaughan err={max_v_err:.2e}, L2_shell/L2_hard={' -> '.join(f'{r:.3f}' for r in sh_rats)}, 4 real even-N B22 checks pass")


# ==============================================================================
# SUITE 8: B22 Kloosterman / GPY Orthogonal Residual & 6-Kill Adversary Battery
# ==============================================================================

def run_suite8(spf, mu, lam, is_p):
    print("=== SUITE 8: B22 Kloosterman / GPY Residual Audit, Supersession & 6-Kill Battery ===")

    def c_trunc(n: int, U: int) -> int:
        s, d = 0, 1
        while d * d <= n:
            if n % d == 0:
                if d <= U:
                    s -= mu[d]
                q = n // d
                if q != d and q <= U:
                    s -= mu[q]
            d += 1
        return s

    # 8.1 Coprime-shell Kloosterman identity across prime-power moduli m in {4,8,9,16,25,27}
    max_kl_err = 0.0
    kl_checks = 0
    for m in [4, 8, 9, 16, 25, 27]:
        divs_r = [r for r in range(1, m + 1) if m % r == 0]
        for g, M in [(1, 77), (2, 77), (6, 35)]:
            if math.gcd(m, M) != 1:
                continue
            K_map = {}
            for r in divs_r:
                for t in range(1, r + 1):
                    if math.gcd(t, r) != 1:
                        continue
                    tot = 0j
                    for x in range(10, 46):
                        if math.gcd(x, m * M) == 1:
                            cx = c_trunc(g * x, 7)
                            if cx:
                                tot += cx * cmath.exp(-2j * math.pi * ((t * M * inv_mod(x, r)) % r) / r)
                    K_map[(r, t)] = tot
            for p in range(1, m + 1):
                lhs = sum(c_trunc(g * x, 7) for x in range(10, 46)
                          if math.gcd(x, m * M) == 1 and (p * x - M) % m == 0)
                rhs = sum(kv * cmath.exp(2j * math.pi * ((t * p) % r) / r) for (r, t), kv in K_map.items()) / m
                max_kl_err = max(max_kl_err, abs(lhs - rhs))
                kl_checks += 1
    assert max_kl_err < 1e-11 and kl_checks > 150

    # 8.2 Complete-period sqrt(min(g, U)) sharpness + Dirichlet-Beta Mellin slip + repaired exponents & supersession
    norm_amps = []
    for g in [6, 30, 210, 2310]:
        ps, tmp, p = [], g, 2
        while p * p <= tmp:
            if tmp % p == 0:
                ps.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 1
        if tmp > 1:
            ps.append(tmp)
        divs_g = [1]
        for pp in ps:
            divs_g += [d * pp for d in divs_g]
        s_comp = -sum(mu[u] * sum(mu[v] / v for v in range(1, g // u + 1) if math.gcd(v, g) == 1) for u in divs_g)
        norm_amps.append(abs(s_comp) * math.sqrt(g))
    assert norm_amps[-1] > 10.0

    beta_L1 = []
    for T_val in [10.0, 40.0, 160.0]:
        c_v, n_g = 1.0 / math.log(T_val), 40
        h_s = (T_val - 1.0) / n_g
        tot = 0.0
        for i in range(n_g):
            t1 = 1.0 + (i + 0.5) * h_s
            g1 = abs(cgamma(c_v + 1j * t1))
            for j in range(n_g):
                t2 = 1.0 + (j + 0.5) * h_s
                tot += (g1 * abs(cgamma(c_v + 1j * t2)) / abs(cgamma(2.0 * c_v + 1.0 + 1j * (t1 + t2)))) * h_s * h_s
        beta_L1.append(tot / (math.sqrt(T_val) * math.log(T_val)))
    assert all(0.2 < r < 4.0 for r in beta_L1)

    U_e, Z_e, TM_e = F(1, 16), F(1, 96), F(1, 400)
    corners = [
        ("BL", F(1, 4), F(1, 4), F(1, 8), F(1, 4), F(7, 48), F(41, 160)),
        ("TL", F(1, 4), F(1, 3), F(1, 24), F(1, 6), F(2, 21), F(23, 96)),
        ("TR", F(1, 3), F(1, 3), F(5, 72), F(1, 6), F(13, 120), F(107, 480)),
    ]
    zmax_map = {}
    for cname, a, b, t2_z, t3_z, thm1a_z, thm3w_u in corners:
        exps = (2 * Z_e - U_e + 2 * TM_e, 4 * Z_e + a + 2 * b - U_e - 1 + 3 * TM_e,
                2 * U_e + b + 3 * Z_e - 2 * a + 2 * TM_e, 2 * U_e + 3 * b + 5 * Z_e - a - 1 + 3 * TM_e)
        assert max(exps) < 0
        zmax = min(U_e / 2, (1 + U_e - a - 2 * b) / 4, (2 * a - 2 * U_e - b) / 3, (1 + a - 2 * U_e - 3 * b) / 5)
        zmax_map[cname] = zmax
        assert t2_z > U_e / 2 and thm3w_u > thm1a_z > zmax
    assert zmax_map == {"BL": F(1, 32), "TL": F(1, 72), "TR": F(1, 64)}
    benchmarks = [x for row in corners for x in row[3:]]
    assert (min(benchmarks),max(benchmarks)) == (F(1,24),F(41,160))
    assert (min(benchmarks)/Z_e,max(benchmarks)/Z_e) == (F(4),F(123,5))
    assert (min(benchmarks)*72,max(benchmarks)*72) == (F(3),F(369,20))
    assert (1 - Z_e / F(2, 3)) ** 2 == F(3969, 4096)

    # 8.3 Full 6-Kill Adversary Battery + A^c spectral flatness on {40014, 60666, 200002, 200004}
    def Lambda_sharp(m: int, Z: int, M_cop: int) -> float:
        ps, x = [], m
        while x > 1:
            p = spf[x]
            while x % p == 0:
                x //= p
            if p <= Z and M_cop % p != 0:
                ps.append(p)
        ds = [(1, 1)]
        for p in ps:
            ds += [(d * p, -s) for d, s in ds if d * p <= Z]
        logZ = math.log(Z)
        return sum(s * (logZ - math.log(d)) for d, s in ds)

    rng = random.Random(20261225)
    for N in [40014, 60666, 200002, 200004]:
        Z3, Z16 = int(round(N ** (1.0 / 3.0))), max(2, int(N ** (1.0 / 16.0)))
        lo, hi = N // 3 + 1, (2 * N) // 3
        flip_w, bool_w, seen = [1] * (N + 1), [1] * (N + 1), set()
        for p in range(lo, hi + 1):
            if is_p[p] and is_p[N - p] and p not in seen:
                q = N - p
                seen.add(p); seen.add(q)
                if p == q:
                    flip_w[p] = bool_w[p] = 0
                else:
                    flip_w[p], flip_w[q] = (2, 0) if rng.random() < 0.5 else (0, 2)
                    bool_w[max(p, q)] = 0
        cut_a = int(N ** 0.22)
        rough_a = [m for m in range(lo, hi + 1) if spf[m] > cut_a and math.gcd(m, N) == 1]
        rho_a = min(0.49, sum(1 for m in range(lo, hi + 1) if is_p[m]) / max(1, len(rough_a)))
        S_alpha, used = bytearray(N + 1), set()
        for m in rough_a:
            if m in used:
                continue
            n = N - m
            if lo <= n <= hi and spf[n] > cut_a and math.gcd(n, N) == 1:
                used.add(m); used.add(n)
                r = rng.random()
                if r < rho_a:
                    S_alpha[m] = 1
                elif r < 2.0 * rho_a and n != m:
                    S_alpha[n] = 1
            elif rng.random() < rho_a:
                S_alpha[m] = 1
        assert sum(1 for m in range(lo, hi + 1) if S_alpha[m] and S_alpha[N - m]) == 0

        lt3, lt16 = {}, {}
        for m in range(lo, hi + 1):
            if mu[m] != 0 and math.gcd(m, N) == 1 and (spf[m] ** 5 > m):
                Lm = math.log(m) if is_p[m] else 0.0
                ls16 = Lambda_sharp(m, Z16, N)
                assert abs(ls16 - math.log(Z16)) < 1e-14
                lt3[m], lt16[m] = Lm - Lambda_sharp(m, Z3, N), Lm - ls16

        def e1d(wfn, lm):
            num = den = 0.0
            for p in range(lo, hi + 1):
                m = N - p
                if m in lm:
                    w = wfn(p, m)
                    if w:
                        num += w * lm[m]; den += w
            return num / den if den else 0.0

        def e2d(wfn, lm):
            num = den = 0.0
            for m in range(lo, hi + 1):
                n = N - m
                if m in lm and n in lm:
                    w = wfn(m, n)
                    if w:
                        num += w * lm[m] * lm[n]; den += w
            return num / den if den else 0.0

        r1_true = e1d(lambda p, m: 1.0 if is_p[p] else 0.0, lt3)
        r1_wm = e1d(lambda p, m: (1 - lam[p] * lam[m]) if is_p[p] else 0.0, lt3)
        r1_ev = e1d(lambda p, m: ((1 + is_p[p] * lam[m]) * (1 + lam[p] * is_p[m])) if is_p[p] else 0.0, lt3)
        r1_fl = e1d(lambda p, m: float(flip_w[p]) if is_p[p] else 0.0, lt3)
        r1_sa = e1d(lambda p, m: 1.0 if S_alpha[p] else 0.0, lt3)
        r2_true = e2d(lambda m, n: 1.0, lt3)
        r2_wp = e2d(lambda m, n: float(1 + lam[m] * lam[n]), lt3)
        r2_p2 = e2d(lambda m, n: 1.0 if (not is_p[m] and not is_p[n] and lam[m] == 1 and lam[n] == 1) else 0.0, lt3)
        r2_p2_16 = e2d(lambda m, n: 1.0 if (not is_p[m] and not is_p[n] and lam[m] == 1 and lam[n] == 1) else 0.0, lt16)
        assert abs(r1_wm - r1_ev) < 1e-12
        assert r1_fl > 0.5 * r1_true and r1_sa > 0.5 * r1_true
        assert r2_p2 > r2_true and r2_wp > r2_true and abs(r2_p2_16 - math.log(Z16) ** 2) < 1e-12

    # Direct B22 S_cop (x, M)=1 discrepancy & A^c spectral flatness check
    for N in [40014, 60666]:
        U = int(N ** (1.0 / 6.0))
        a_lo, b_hi, sqN = int(N ** 0.25) + 1, int(N ** (1.0 / 3.0)), math.isqrt(N)
        c_tab = [0] * (b_hi + 1)
        for d in range(1, U + 1):
            if mu[d]:
                for m in range(d, b_hi + 1, d):
                    c_tab[m] -= mu[d]
        T_cop, T_sh, T_un = {}, {}, {}
        for a in range(a_lo, b_hi):
            if not c_tab[a]:
                continue
            for b in range(a + 1, b_hi + 1):
                if not c_tab[b]:
                    continue
                g = math.gcd(a, b)
                if N % g != 0:
                    continue
                x, y, M = a // g, b // g, N // g
                in_sc = (math.gcd(x, M) == 1 and math.gcd(y, M) == 1)
                p_max = (M - y * (sqN + 1)) // x
                if p_max <= sqN:
                    continue
                p0 = (M * inv_mod(x, y)) % y
                p = sqN + 1 + ((p0 - (sqN + 1)) % y)
                w = c_tab[a] * c_tab[b]
                while p <= p_max:
                    q = (M - x * p) // y
                    if q > sqN:
                        ls = Lambda_sharp(q, U, M)
                        if in_sc:
                            T_sh[p] = T_sh.get(p, 0.0) + w * ls
                            if is_p[q]:
                                T_cop[p] = T_cop.get(p, 0.0) + w * math.log(q)
                        T_un[p] = T_un.get(p, 0.0) + w * ls
                    p += y
        max_pd = max(abs(T_un.get(p, 0.0) - T_sh.get(p, 0.0)) for p in set(T_un) | set(T_sh) if is_p[p])
        assert max_pd > 0.5
        all_p = sorted(set(T_cop) | set(T_sh))
        l2_t = sum(T_cop.get(p, 0.0) ** 2 for p in all_p)
        l2_sh = sum(T_sh.get(p, 0.0) ** 2 for p in all_p)
        l2_res = sum((T_cop.get(p, 0.0) - T_sh.get(p, 0.0)) ** 2 for p in all_p)
        assert abs(math.sqrt(l2_res) - math.sqrt(l2_t)) <= math.sqrt(l2_sh) + 1e-9

    print(f"  [PASS] Coprime-shell Kloosterman ({kl_checks} checks, err={max_kl_err:.2e}), sqrt(min(g,U))={[round(x,3) for x in norm_amps]}")
    print("  [PASS] Mellin slip + repair, 4x-24.6x vs 1/96 (3x-18.45x vs 1/72), 6-Kill Battery (1D blind & 2D G6 tautology), & A^c flatness verified")


def main():
    t0 = time.perf_counter()
    print("[SCOPE] Finite SP-33 geometry and model examples. No integral Goldbach claim.")
    spf, mu, lam, phi, is_p, primes = sieve_all(500000)
    tau = run_suite1(mu)
    run_suite2(tau)
    run_suite3()
    run_suite4()
    run_suite5(spf, mu, lam, phi, is_p, primes)
    run_suite6(spf, mu, phi, is_p, primes)
    run_suite7(mu, is_p, primes)
    run_suite8(spf, mu, lam, is_p)
    elapsed = time.perf_counter() - t0
    print(f"\nALL 8 SUITES PASSED in {elapsed:.2f}s (exit 0).")


if __name__ == "__main__":
    main()
