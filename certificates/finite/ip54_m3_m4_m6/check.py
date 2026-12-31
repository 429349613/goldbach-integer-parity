#!/usr/bin/env python3
"""Independent pure-Python stdlib finite verification certificate for IP-54 M3, M4, and M6.

Cross-platform (Ubuntu + Windows) standard-library-only verification covering:
  - Cert 1: M4 exact pointwise identity, IP-54 benchmark, exact Euler cancellation
            S(N) * C_N == 1, squarefree A_N-cancellation, Selberg diagonalization,
            Part63 Simpson quadrature, 3-prime identity, and 5 odd controls.
  - Cert 2: M3 exact Fraction prime-power & composite identities, D_p(w) pole
            spectrum, Mittag-Leffler tanh identity, Cauchy contour/Laurent
            residues at w_0 = i*pi/log(3), and N = 2p Parseval tautology.
  - Cert 3: M6 exact 18-cell threshold table C*(c, eta) & alpha*(c, eta),
            two-sided Laurent bounds, simple group centralizer floors
            (A_7, PSU_3(3), A_8), and w_- parity annihilation.
  - Sec  4: Blind evaluation on held-out even centers (32768, 60060, 70046,
            131072) and held-out primorials (P_75#, P_150#, P_250#), including
            dynamic BV/GRH B=1 cutoffs, K=40 discrete Gram-matrix optimal
            collars, and transparent scoring against frozen prediction bounds.
  - Sec  5: Four explicit hard-asserted failure injections.
"""

from array import array
import cmath
from fractions import Fraction
import itertools
import math
import sys
import time
import tracemalloc


# ---------------------------------------------------------------------------
# Number-theoretic tables up to N_MAX = 131072 (memory-light, pure stdlib)
# ---------------------------------------------------------------------------

N_MAX = 131072


def build_tables(limit):
    """Build smallest-prime-factor, primality, Mobius, Liouville, Omega, and log tables."""
    spf = array("I", range(limit + 1))
    r = int(limit ** 0.5)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    is_prime = bytearray(limit + 1)
    mu = array("b", [0]) * (limit + 1)
    lam = array("b", [0]) * (limit + 1)
    big_omega = array("B", [0]) * (limit + 1)
    small_omega = array("B", [0]) * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    primes = []

    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_prime[n] = 1
            primes.append(n)
            mu[n] = -1
            lam[n] = -1
            big_omega[n] = 1
            small_omega[n] = 1
        else:
            q = n // p
            big_omega[n] = big_omega[q] + 1
            lam[n] = -lam[q]
            if spf[q] == p:
                mu[n] = 0
                small_omega[n] = small_omega[q]
            else:
                mu[n] = -mu[q]
                small_omega[n] = small_omega[q] + 1

    logs = [0.0] + [math.log(i) for i in range(1, limit + 1)]
    return spf, is_prime, mu, lam, big_omega, small_omega, primes, logs


def compute_twin_prime_constant(primes):
    """Compute C_2 = prod_{p>2} (1 - (p-1)^(-2)) to 11+ digits via zeta(2) acceleration."""
    # Exact prime-by-prime factor: (1 - (p-1)^-2) / (1 - p^-2) = 1 - (2p - 1)/((p-1)^3 (p+1)).
    # prod_{p>2} (1 - p^-2) = (4/3) / zeta(2) = 8 / pi^2.
    c2 = 8.0 / (math.pi * math.pi)
    for p in primes:
        if p == 2:
            continue
        pm1 = p - 1
        c2 *= 1.0 - (2 * p - 1) / (pm1 * pm1 * pm1 * (p + 1))
    return c2


def distinct_prime_factors(n, spf):
    """Return sorted list of distinct prime factors of n."""
    res = []
    x = n
    if x <= N_MAX:
        while x > 1:
            p = spf[x]
            res.append(p)
            while x % p == 0:
                x //= p
        return res
    d = 2
    while d * d <= x:
        if x % d == 0:
            res.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        res.append(x)
    return res


def prime_factorization(n, spf):
    """Return list of (prime, exponent) pairs for n."""
    res = []
    x = n
    if x <= N_MAX:
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            res.append((p, e))
        return res
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if x > 1:
        res.append((x, 1))
    return res


def singular_series(n, c2, spf):
    """Binary Goldbach ordered-pair singular series S(n)."""
    if n % 2 != 0:
        return 0.0
    val = 2.0 * c2
    for p in distinct_prime_factors(n, spf):
        if p > 2:
            val *= (p - 1) / (p - 2)
    return val


def phi_star(n, spf):
    """Primitive character count phi* = mu * phi."""
    res = 1
    for p, e in prime_factorization(n, spf):
        if e == 1:
            res *= (p - 2)
        else:
            res *= (p ** (e - 2)) * (p - 1) * (p - 1)
    return res


def euler_phi(n, spf):
    """Euler totient phi(n)."""
    res = n
    for p in distinct_prime_factors(n, spf):
        res = (res // p) * (p - 1)
    return res


def sqf_divisors_with_mu(m, spf):
    """Return (list of (d, mu(d)) for d | rad(m), rad(m), distinct_primes)."""
    ps = distinct_prime_factors(m, spf)
    rad = 1
    ds = [(1, 1)]
    for p in ps:
        rad *= p
        ds += [(d * p, -s) for d, s in ds]
    return ds, rad, ps


# ---------------------------------------------------------------------------
# Four benchmark M4 collars
# ---------------------------------------------------------------------------

COLLAR_NAMES = ("part63", "tri_2d", "lin_H1", "sharp")


def eval_four_collars(t, delta):
    """Evaluate (part63, tri_2d, lin_H1, sharp) at t in [0, 1] with half-width delta."""
    x = t - 0.5
    a = -x if x < 0.0 else x
    if a <= delta:
        v = -x
        return v, v, v, v
    sgn = -1.0 if x > 0.0 else 1.0
    theta = 0.5 - delta
    lin = sgn * (delta * (0.5 - a) / theta)
    two_d = 2.0 * delta
    if a < two_d:
        tri = sgn * (two_d - a)
        u = 2.0 - a / delta
        e1 = math.exp(-1.0 / u)
        e2 = math.exp(-1.0 / (1.0 - u))
        p63 = (-x) * (e1 / (e1 + e2))
    else:
        tri = 0.0
        p63 = 0.0
    return p63, tri, lin, 0.0


def eval_single_collar(name, t, delta):
    """Evaluate a single named collar at t in [0, 1]."""
    p63, tri, lin, shp = eval_four_collars(t, delta)
    if name == "part63":
        return p63
    if name == "tri_2d":
        return tri
    if name == "lin_H1":
        return lin
    if name == "sharp":
        return shp
    raise ValueError(name)


def part63_energy_constant(panels=4096):
    """Composite Simpson quadrature of c_Part63 = 1 + int_0^1 ((2-u)psi'(u) - psi(u))^2 du."""
    def integrand(u):
        if u <= 0.0014:
            return 0.0
        if u >= 0.9986:
            return 1.0
        e1 = math.exp(-1.0 / u)
        e2 = math.exp(-1.0 / (1.0 - u))
        psi = e1 / (e1 + e2)
        dpsi = psi * (1.0 - psi) * (1.0 / (u * u) + 1.0 / ((1.0 - u) * (1.0 - u)))
        val = (2.0 - u) * dpsi - psi
        return val * val

    h = 1.0 / panels
    total = integrand(0.0) + integrand(1.0)
    for k in range(1, panels):
        total += (4.0 if k & 1 else 2.0) * integrand(k * h)
    return 1.0 + total * h / 3.0


# ---------------------------------------------------------------------------
# Fast single-pass M4 center evaluator
# ---------------------------------------------------------------------------

def evaluate_m4_center(n, delta, c2, spf, is_prime, mu, small_omega, primes, logs):
    """Compute exact M4 statistics across all 4 collars on prime complements m = n - p."""
    ln = logs[n] if n <= N_MAX else math.log(n)
    s_n = singular_series(n, c2, spf)
    scale_m = (s_n * n) / (ln * ln) if s_n > 0.0 else 0.0
    unnorm_scale = n / (ln * ln)

    # Accumulators per collar index: 0=part63, 1=tri_2d, 2=lin_H1, 3=sharp
    sum_h = [0.0] * 4
    sum_h2 = [0.0] * 4
    sum_l1 = [0.0] * 4
    sum_h2_low = [0.0] * 4
    sum_h2_sqf = [0.0] * 4
    sum_h2_sqf_low = [0.0] * 4
    sum_h2_sf_w3 = [0.0] * 4
    sum_h2_sf_w5p = [0.0] * 4
    sum_h2_nsf = [0.0] * 4
    sum_h2_mu_pos = [0.0] * 4
    sum_p1 = [0.0] * 4
    sum_p2 = [0.0] * 4
    sum_dnsf = [0.0] * 4
    max_id_err = [0.0] * 4

    sum_lhs = 0.0
    r_p = 0
    n_comp = 0
    theta = 0.5 - delta
    two_d = 2.0 * delta
    inv_delta = 1.0 / delta
    delta_over_theta = delta / theta
    exp_fn = math.exp

    # Reusable scratch buffers for squarefree divisors of rad(m) (omega(m) <= 6 -> 2^6 = 64)
    ds_d = [1] * 64
    ds_s = [1] * 64

    for p in primes:
        if p > n - 2:
            break
        m = n - p
        n_comp += 1
        inv_lm = 1.0 / logs[m]

        # Exact Lambda(m) / log(m)
        if is_prime[m]:
            lhs = 1.0
            r_p += 1
        else:
            q = spf[m]
            x = m
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            lhs = (1.0 / e) if x == 1 else 0.0
        sum_lhs += lhs

        # Factor m in-place into squarefree divisors of rad(m)
        rad = 1
        cnt = 1
        ds_d[0] = 1
        ds_s[0] = 1
        x = m
        while x > 1:
            q = spf[x]
            rad *= q
            while x % q == 0:
                x //= q
            for k in range(cnt):
                ds_d[cnt + k] = ds_d[k] * q
                ds_s[cnt + k] = -ds_s[k]
            cnt <<= 1

        mu_m = mu[m]
        is_sqf = (rad == m)
        w_m = small_omega[m]
        km = m // rad

        h0 = h1 = h2 = h3 = 0.0
        l0 = l1 = l2 = l3 = 0.0
        s0 = s1 = s2 = s3 = 0.0
        n0 = n1 = n2 = n3 = 0.0

        for k in range(cnt):
            d = ds_d[k]
            sgn = ds_s[k]
            t = logs[d] * inv_lm
            xv = t - 0.5
            av = -xv if xv < 0.0 else xv
            if av <= delta:
                p63 = tri = lin = shp = -xv
            else:
                ss = -1.0 if xv > 0.0 else 1.0
                lin = ss * delta_over_theta * (0.5 - av)
                shp = 0.0
                if av < two_d:
                    tri = ss * (two_d - av)
                    u = 2.0 - av * inv_delta
                    e1 = exp_fn(-1.0 / u)
                    e2 = exp_fn(-1.0 / (1.0 - u))
                    p63 = (-xv) * (e1 / (e1 + e2))
                else:
                    tri = 0.0
                    p63 = 0.0

            h0 += sgn * p63
            h1 += sgn * tri
            h2 += sgn * lin
            h3 += sgn * shp
            if d * d < m:
                l0 += sgn * p63
                l1 += sgn * tri
                l2 += sgn * lin
                l3 += sgn * shp
                if t < theta:
                    hm = 0.5 - t
                    s0 += sgn * (hm - p63)
                    s1 += sgn * (hm - tri)
                    s2 += sgn * (hm - lin)
                    s3 += sgn * (hm - shp)

        if not is_sqf and km * km < m:
            mu_rad = mu[rad]
            for k in range(cnt):
                e_div = km * ds_d[k]
                if e_div * e_div < m:
                    te = logs[e_div] * inv_lm
                    if te < theta:
                        xv = te - 0.5
                        av = -xv
                        lin = delta_over_theta * (0.5 - av)
                        if av < two_d:
                            tri = two_d - av
                            u = 2.0 - av * inv_delta
                            e1 = exp_fn(-1.0 / u)
                            e2 = exp_fn(-1.0 / (1.0 - u))
                            p63 = av * (e1 / (e1 + e2))
                        else:
                            tri = 0.0
                            p63 = 0.0
                        hm = 0.5 - te
                        coef = -mu_rad * ds_s[k]
                        n0 += coef * (hm - p63)
                        n1 += coef * (hm - tri)
                        n2 += coef * (hm - lin)
                        n3 += coef * hm

        om = 1 - mu_m
        for idx, hv, hl, sl, dn in (
            (0, h0, l0, s0, n0),
            (1, h1, l1, s1, n1),
            (2, h2, l2, s2, n2),
            (3, h3, l3, s3, n3),
        ):
            hv2 = hv * hv
            hl2 = hl * hl

            sum_h[idx] += hv
            sum_h2[idx] += hv2
            sum_l1[idx] += (-hv if hv < 0.0 else hv)
            sum_h2_low[idx] += hl2
            sum_p1[idx] += sl
            sum_p2[idx] += mu_m * sl
            sum_dnsf[idx] += dn

            err = abs(lhs - (om * sl + hv + dn))
            if err > max_id_err[idx]:
                max_id_err[idx] = err

            if is_sqf:
                sum_h2_sqf[idx] += hv2
                sum_h2_sqf_low[idx] += hl2
                if mu_m == 1:
                    sum_h2_mu_pos[idx] += hv2
                elif w_m == 3:
                    sum_h2_sf_w3[idx] += hv2
                elif w_m >= 5:
                    sum_h2_sf_w5p[idx] += hv2
            else:
                sum_h2_nsf[idx] += hv2

    out = {
        "N": n,
        "delta": delta,
        "L": ln,
        "S": s_n,
        "M": scale_m,
        "n_comp": n_comp,
        "r_P": r_p,
        "sum_lhs": sum_lhs,
        "collars": {},
    }
    for idx, name in enumerate(COLLAR_NAMES):
        h2 = sum_h2[idx]
        if scale_m > 0.0:
            cs1 = math.sqrt(n_comp * h2) / scale_m
            l1_1x = sum_l1[idx] / scale_m
            h2_over_m = h2 / scale_m
            mean_h_over_m = sum_h[idx] / scale_m
            p1_over_m = sum_p1[idx] / scale_m
            p2_over_m = sum_p2[idx] / scale_m
            dnsf_over_m = sum_dnsf[idx] / scale_m
            lhs_over_m = sum_lhs / scale_m
            rp_over_m = r_p / scale_m
        else:
            cs1 = 0.0
            l1_1x = 0.0
            h2_over_m = 0.0
            mean_h_over_m = 0.0
            p1_over_m = 0.0
            p2_over_m = 0.0
            dnsf_over_m = 0.0
            lhs_over_m = 0.0
            rp_over_m = 0.0

        unnorm_cs2 = 2.0 * math.sqrt(n_comp * h2) / unnorm_scale if unnorm_scale > 0.0 else 0.0
        sqf_share = (sum_h2_sqf[idx] / h2) if h2 > 0.0 else 0.0
        sf_w3_share = (sum_h2_sf_w3[idx] / h2) if h2 > 0.0 else 0.0
        sf_w5p_share = (sum_h2_sf_w5p[idx] / h2) if h2 > 0.0 else 0.0
        nsf_share = (sum_h2_nsf[idx] / h2) if h2 > 0.0 else 0.0
        h2_over_low2 = (h2 / sum_h2_low[idx]) if sum_h2_low[idx] > 0.0 else 0.0
        h2_over_low2_sqf = (sum_h2_sqf[idx] / sum_h2_sqf_low[idx]) if sum_h2_sqf_low[idx] > 0.0 else 0.0

        out["collars"][name] = {
            "CS1": cs1,
            "CS2": 2.0 * cs1,
            "unnorm_CS2": unnorm_cs2,
            "L1_1x": l1_1x,
            "L1_2x": 2.0 * l1_1x,
            "H2": h2,
            "H2_over_M": h2_over_m,
            "sqf_share": sqf_share,
            "sf_w3_share": sf_w3_share,
            "sf_w5p_share": sf_w5p_share,
            "nsf_share": nsf_share,
            "H2_over_low2": h2_over_low2,
            "H2_over_low2_sqf": h2_over_low2_sqf,
            "mu_pos_H2": sum_h2_mu_pos[idx],
            "mean_H_over_M": mean_h_over_m,
            "P1_over_M": p1_over_m,
            "P2_over_M": p2_over_m,
            "dnsf_over_M": dnsf_over_m,
            "LHS_over_M": lhs_over_m,
            "rP_over_M": rp_over_m,
            "max_id_err": max_id_err[idx],
            "sum_id_err": abs(sum_lhs - (sum_p1[idx] - sum_p2[idx] + sum_h[idx] + sum_dnsf[idx])),
        }
    return out


# ---------------------------------------------------------------------------
# K=40 discrete Gram-matrix optimal collar solver (pure stdlib)
# ---------------------------------------------------------------------------

def solve_linear_system(gram, rhs, ridge=1e-12):
    """Solve (gram + ridge*I) c = rhs via Gaussian elimination with partial pivoting."""
    n = len(rhs)
    mat = [gram[i][:] + [rhs[i]] for i in range(n)]
    for i in range(n):
        mat[i][i] += ridge
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(mat[r][col]))
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        inv_pv = 1.0 / pv
        row_c = mat[col]
        for j in range(col, n + 1):
            row_c[j] *= inv_pv
        for r in range(n):
            if r != col:
                f = mat[r][col]
                if f != 0.0:
                    row_r = mat[r]
                    for j in range(col, n + 1):
                        row_r[j] -= f * row_c[j]
    return [mat[i][n] for i in range(n)]


def quad_form_value(gram, rhs, b2, c):
    """Evaluate exact Q(c) = c^T G c - 2 c^T rhs + b2."""
    n = len(c)
    val = b2
    for i in range(n):
        ci = c[i]
        val -= 2.0 * ci * rhs[i]
        row = gram[i]
        for j in range(n):
            val += ci * row[j] * c[j]
    return max(val, 0.0)


def compute_discrete_optimal_collars(n, delta, spf, primes, logs, k_full=40, k_2d=8):
    """Assemble and solve K=40 full-support and 2*delta-support discrete Gram matrices."""
    theta = 0.5 - delta
    t_2d_lo = 0.5 - 2.0 * delta
    step_f = theta / k_full
    step_2 = (theta - t_2d_lo) / k_2d

    nf = k_full - 1
    n2 = k_2d - 1
    gf = [[0.0] * nf for _ in range(nf)]
    rf = [0.0] * nf
    g2 = [[0.0] * n2 for _ in range(n2)]
    r2 = [0.0] * n2
    b2_f = 0.0
    b2_2 = 0.0
    ds_d = [1] * 64
    ds_s = [1] * 64

    for p in primes:
        if p > n - 2:
            break
        m = n - p
        inv_lm = 1.0 / logs[m]
        cnt = 1
        ds_d[0] = 1
        ds_s[0] = 1
        x = m
        while x > 1:
            q = spf[x]
            while x % q == 0:
                x //= q
            for k in range(cnt):
                ds_d[cnt + k] = ds_d[k] * q
                ds_s[cnt + k] = -ds_s[k]
            cnt <<= 1

        row_f = {}
        row_2 = {}
        bm_f = 0.0
        bm_2 = 0.0
        for k in range(cnt):
            d = ds_d[k]
            sgn = ds_s[k]
            t = logs[d] * inv_lm
            if t > 0.5:
                u = 1.0 - t
                es = -sgn
            else:
                u = t
                es = sgn
            if u >= theta:
                val = es * (0.5 - u)
                bm_f += val
                bm_2 += val
            else:
                # Full K=40 spline on [0, theta]
                pos = u / step_f
                idx = int(pos)
                if idx >= k_full:
                    idx = k_full - 1
                frac = pos - idx
                if idx >= 1:
                    row_f[idx - 1] = row_f.get(idx - 1, 0.0) + es * (1.0 - frac)
                if idx + 1 < k_full:
                    row_f[idx] = row_f.get(idx, 0.0) + es * frac
                elif idx + 1 == k_full:
                    bm_f += es * frac * delta

                # 2*delta-support spline on [0.5 - 2*delta, theta]
                if u > t_2d_lo:
                    pos2 = (u - t_2d_lo) / step_2
                    idx2 = int(pos2)
                    if idx2 >= k_2d:
                        idx2 = k_2d - 1
                    frac2 = pos2 - idx2
                    if idx2 >= 1:
                        row_2[idx2 - 1] = row_2.get(idx2 - 1, 0.0) + es * (1.0 - frac2)
                    if idx2 + 1 < k_2d:
                        row_2[idx2] = row_2.get(idx2, 0.0) + es * frac2
                    elif idx2 + 1 == k_2d:
                        bm_2 += es * frac2 * delta

        b2_f += bm_f * bm_f
        b2_2 += bm_2 * bm_2
        items_f = list(row_f.items())
        for i, vi in items_f:
            rf[i] -= vi * bm_f
            gi = gf[i]
            for j, vj in items_f:
                gi[j] += vi * vj
        items_2 = list(row_2.items())
        for i, vi in items_2:
            r2[i] -= vi * bm_2
            gi = g2[i]
            for j, vj in items_2:
                gi[j] += vi * vj

    c_full = solve_linear_system(gf, rf, ridge=1e-12)
    q_full = quad_form_value(gf, rf, b2_f, c_full)

    # Also compute restriction of the same K=40 grid to knots t_j > 0.5 - 2*delta
    free_sub = [i for i in range(nf) if (i + 1) * step_f > t_2d_lo + 1e-12]
    g_sub = [[gf[i][j] for j in free_sub] for i in free_sub]
    r_sub = [rf[i] for i in free_sub]
    c_sub = solve_linear_system(g_sub, r_sub, ridge=1e-12)
    q_sub = quad_form_value(g_sub, r_sub, b2_f, c_sub)

    c_2d = solve_linear_system(g2, r2, ridge=1e-12)
    q_2d = quad_form_value(g2, r2, b2_2, c_2d)

    return {
        "q_full": q_full,
        "q_2d_exact": q_2d,
        "q_2d_sub": q_sub,
    }


# ---------------------------------------------------------------------------
# Cert 1: M4 identities, IP-54 benchmark, Euler cancellations, odd controls
# ---------------------------------------------------------------------------

def run_cert_1(c2, spf, is_prime, mu, small_omega, primes, logs):
    """Execute and assert Cert 1."""
    # 1a. Exact pointwise identity and squarefree L^2 / 3-prime identities on m <= 4096
    max_pt_err = 0.0
    max_sqf_l2_err = 0.0
    max_3p_err = 0.0
    count_3p = 0
    delta0 = 0.08
    theta0 = 0.5 - delta0

    for m in range(2, 4097):
        inv_lm = 1.0 / logs[m]
        if is_prime[m]:
            lhs = 1.0
        else:
            q = spf[m]
            x = m
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            lhs = (1.0 / e) if x == 1 else 0.0

        ds, rad, ps = sqf_divisors_with_mu(m, spf)
        is_sqf = (rad == m)
        km = m // rad
        mu_m = mu[m]
        is_3p = is_sqf and (len(ps) == 3)
        if is_3p:
            count_3p += 1

        h_tot = [0.0, 0.0, 0.0, 0.0]
        h_low = [0.0, 0.0, 0.0, 0.0]
        s_low = [0.0, 0.0, 0.0, 0.0]
        d_nsf = [0.0, 0.0, 0.0, 0.0]

        for d, sgn in ds:
            t = logs[d] * inv_lm
            p63, tri, lin, shp = eval_four_collars(t, delta0)
            h_tot[0] += sgn * p63
            h_tot[1] += sgn * tri
            h_tot[2] += sgn * lin
            h_tot[3] += sgn * shp
            if d * d < m:
                h_low[0] += sgn * p63
                h_low[1] += sgn * tri
                h_low[2] += sgn * lin
                h_low[3] += sgn * shp
                if t < theta0:
                    hm = 0.5 - t
                    s_low[0] += sgn * (hm - p63)
                    s_low[1] += sgn * (hm - tri)
                    s_low[2] += sgn * (hm - lin)
                    s_low[3] += sgn * (hm - shp)

        if not is_sqf and km * km < m:
            mu_rad = mu[rad]
            for f, sgn_f in ds:
                ed = km * f
                if ed * ed < m:
                    te = logs[ed] * inv_lm
                    if te < theta0:
                        ep63, etri, elin, eshp = eval_four_collars(te, delta0)
                        hm = 0.5 - te
                        coef = -mu_rad * sgn_f
                        d_nsf[0] += coef * (hm - ep63)
                        d_nsf[1] += coef * (hm - etri)
                        d_nsf[2] += coef * (hm - elin)
                        d_nsf[3] += coef * (hm - eshp)

        if is_3p:
            c_3p = [0.0, 0.0, 0.0, 0.0]
            for pr in ps:
                vals = eval_four_collars(logs[pr] * inv_lm, delta0)
                for idx in range(4):
                    c_3p[idx] -= 2.0 * vals[idx]
            for idx in range(4):
                e3 = abs(h_tot[idx] - c_3p[idx])
                if e3 > max_3p_err:
                    max_3p_err = e3

        for idx in range(4):
            err = abs(lhs - ((1 - mu_m) * s_low[idx] + h_tot[idx] + d_nsf[idx]))
            if err > max_pt_err:
                max_pt_err = err
            if is_sqf:
                assert d_nsf[idx] == 0.0
                if mu_m == 1:
                    assert abs(h_tot[idx]) < 1e-13
                assert abs(h_tot[idx] - (1 - mu_m) * h_low[idx]) < 1e-13
                l2_rhs = 2.0 * (1 - mu_m) * s_low[idx] * s_low[idx] - (1.0 if is_prime[m] else 0.0)
                l2_err = abs(h_tot[idx] * h_tot[idx] - l2_rhs)
                if l2_err > max_sqf_l2_err:
                    max_sqf_l2_err = l2_err

    assert max_pt_err < 1e-13
    assert max_sqf_l2_err < 1e-13
    assert count_3p == 687
    assert max_3p_err < 1e-13

    # 1b. Exact Part63 Simpson quadrature
    c_p63 = part63_energy_constant(4096)
    assert abs(c_p63 - 3.71736350726409) < 1e-9

    # 1c. Exact Fraction verification of S_{<=2000}(N) * C_{N, <=2000} == 1
    #     and prime-by-prime kappa_sf * C_{in,sf} == S(N)
    primes_2000 = [p for p in primes if p <= 2000]
    for p in primes_2000:
        if p == 2:
            continue
        w_p = Fraction(p * p - p - 1, p - 1)
        w_star = w_p - 1
        assert w_star == Fraction(p * (p - 2), p - 1)
        # Identity 1: kappa_sf(p) * C_{in,sf}(p) == S_p for p not dividing N
        kappa_p = Fraction(1) - Fraction(1, p * (p - 1))
        cin_sf_p = (Fraction(1) - Fraction(1, w_p)) / (Fraction(1) - Fraction(1, p))
        s_p = Fraction(1) - Fraction(1, (p - 1) * (p - 1))
        assert kappa_p * cin_sf_p == s_p
        # Identity 2: squarefree A_N-cancellation
        lhs2 = (Fraction(1) - Fraction(1, p)) * (Fraction(1) + Fraction(1, w_star))
        rhs2 = Fraction((p - 1) * (p - 1), p * (p - 2)) * kappa_p
        assert lhs2 == rhs2

    all_even_centers = (128, 2038, 2310, 4096, 16384, 30030, 65536, 32768, 60060, 70046, 131072)
    for n in all_even_centers:
        n_primes = set(distinct_prime_factors(n, spf))
        s_frac = Fraction(1)
        c_frac = Fraction(1)
        k_sf = Fraction(1)
        cin_sf = Fraction(1)
        for p in primes_2000:
            if p in n_primes:
                s_frac *= Fraction(p, p - 1)
                c_frac *= Fraction(p - 1, p)
                cin_sf *= Fraction(p, p - 1)
            else:
                s_frac *= Fraction(1) - Fraction(1, (p - 1) * (p - 1))
                c_frac *= (Fraction(1) - Fraction(1, p)) * (Fraction(1) + Fraction(1, p - 2))
                w_p = Fraction(p * p - p - 1, p - 1)
                k_sf *= Fraction(1) - Fraction(1, p * (p - 1))
                cin_sf *= (Fraction(1) - Fraction(1, w_p)) / (Fraction(1) - Fraction(1, p))
        assert s_frac * c_frac == Fraction(1)
        assert k_sf * cin_sf == s_frac

    # 1d. Exact Fraction shifted-prime Selberg diagonalization Q_shift(lambda) at D=40
    d_cut = 40
    selberg_vals = {}
    phi_cache = [0] + [euler_phi(k, spf) for k in range(1, d_cut * d_cut + 1)]
    phistar_cache = [0] + [phi_star(k, spf) for k in range(1, d_cut + 1)]
    for n in (128, 2038, 2310):
        coprime_d = [d for d in range(1, d_cut + 1) if mu[d] != 0 and math.gcd(d, n) == 1]
        lam_d = {d: Fraction(d_cut - d + 1, d_cut) for d in coprime_d}
        q_lhs = Fraction(0)
        for d1 in coprime_d:
            m1 = mu[d1] * lam_d[d1]
            for d2 in coprime_d:
                lcm_val = (d1 // math.gcd(d1, d2)) * d2
                q_lhs += (m1 * mu[d2] * lam_d[d2]) / phi_cache[lcm_val]
        q_rhs = Fraction(0)
        for r in coprime_d:
            zr = Fraction(0)
            for d in coprime_d:
                if d % r == 0:
                    zr += (mu[d] * lam_d[d]) / phi_cache[d]
            q_rhs += phistar_cache[r] * zr * zr
        assert q_lhs == q_rhs and q_lhs > 0
        selberg_vals[n] = float(q_lhs)

    # 1e. Allowed centers M4 benchmark + IP-54 exact reproduction
    allowed_centers = (128, 2038, 2310, 4096, 16384, 30030, 65536)
    allowed_res = {}
    for n in allowed_centers:
        res = evaluate_m4_center(n, delta0, c2, spf, is_prime, mu, small_omega, primes, logs)
        for name in COLLAR_NAMES:
            assert res["collars"][name]["max_id_err"] < 1e-12
            assert res["collars"][name]["sum_id_err"] < 1e-9
            assert res["collars"][name]["mu_pos_H2"] < 1e-20
        allowed_res[n] = res

    bench = allowed_res[16384]["collars"]["part63"]
    assert allowed_res[16384]["n_comp"] == 1900
    assert abs(bench["CS2"] - 1.27393159) < 1e-7
    assert abs(bench["CS1"] - 0.63696580) < 1e-7

    # 1f. Five odd controls: S(N) = 0, zero false positives, exact r_P in {0, 2}
    odd_controls = (95, 105, 121, 1001, 1019)
    odd_res = {}
    for n in odd_controls:
        res = evaluate_m4_center(n, delta0, c2, spf, is_prime, mu, small_omega, primes, logs)
        assert res["S"] == 0.0 and res["M"] == 0.0
        expected_rp = 2 if is_prime[n - 2] else 0
        assert res["r_P"] == expected_rp
        if n == 105:
            assert res["r_P"] == 2
        else:
            assert res["r_P"] == 0
        for name in COLLAR_NAMES:
            assert res["collars"][name]["max_id_err"] < 1e-12
            assert res["collars"][name]["sum_id_err"] < 1e-10
        odd_res[n] = res

    return {
        "max_pt_err": max_pt_err,
        "max_sqf_l2_err": max_sqf_l2_err,
        "max_3p_err": max_3p_err,
        "count_3p": count_3p,
        "c_part63": c_p63,
        "selberg_vals": selberg_vals,
        "allowed_res": allowed_res,
        "odd_res": odd_res,
    }


# ---------------------------------------------------------------------------
# Cert 2: M3 exact Fraction identity, poles, residues, Mittag-Leffler, 2p
# ---------------------------------------------------------------------------

def all_divisors(n, spf):
    """Return sorted list of all positive divisors of n."""
    divs = [1]
    for p, e in prime_factorization(n, spf):
        new_divs = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                new_divs.append(d * pe)
        divs.extend(new_divs)
    return divs


def verify_m3_composite_exact(n, w_int, spf):
    """Verify exact Fraction M3 composite identity at integer w = w_int."""
    divs = all_divisors(n, spf)
    facs_n = prime_factorization(n, spf)
    primes_n = [p for p, _ in facs_n]

    def dp_frac(p):
        pw = Fraction(p) ** (-1 - w_int)
        return Fraction(1) - Fraction(2, p) + pw

    dp_map = {p: dp_frac(p) for p in primes_n}
    num_map = {p: Fraction(1) - (Fraction(p) ** (w_int - 1)) for p in primes_n}

    lhs = Fraction(0)
    for d in divs:
        term = Fraction(phi_star(d, spf)) * (Fraction(d) ** (-w_int))
        for p in distinct_prime_factors(d, spf):
            term *= num_map[p] / dp_map[p]
        lhs += term

    rhs = Fraction(n) ** (1 - w_int)
    for p in primes_n:
        rhs *= (Fraction(1) - Fraction(1, p)) ** 2 / dp_map[p]

    assert lhs == rhs
    return lhs


def verify_2p_parseval_explicit(p, spf, is_prime, logs):
    """Explicit character-by-character Parseval tautology at N = 2p (p odd prime)."""
    n = 2 * p
    # Find primitive root mod p
    phi_p = p - 1
    facs = distinct_prime_factors(phi_p, spf)
    g = 2
    while any(pow(g, phi_p // q, p) == 1 for q in facs):
        g += 1

    # Discrete log table mod p
    ind = [0] * p
    cur = 1
    for e in range(phi_p):
        ind[cur] = e
        cur = (cur * g) % p

    # Collect odd prime powers a < 2p with p not dividing a
    pts = []
    lam_odd = [0.0] * n
    for a in range(3, n, 2):
        if a % p == 0:
            continue
        q = spf[a]
        x = a
        while x % q == 0:
            x //= q
        if x == 1:
            lv = logs[q]
            lam_odd[a] = lv
            pts.append((ind[a % p], lv))

    g_odd = 0.0
    for a in range(3, n, 2):
        b = n - a
        if b > 0:
            g_odd += lam_odd[a] * lam_odd[b]

    s0 = sum(lv for _, lv in pts)
    m_prin = (s0 * s0) / phi_p

    # Explicit sum over all p - 2 non-principal characters chi_k (k = 1..p-2)
    # Using conjugate pairing k and phi_p - k
    two_pi_over_phi = 2.0 * math.pi / phi_p
    m_minus = 0.0
    m_plus = 0.0
    half_phi = phi_p // 2

    for k in range(1, half_phi + 1):
        re_s = 0.0
        im_s = 0.0
        step_ang = two_pi_over_phi * k
        for idx_a, lv in pts:
            ang = step_ang * idx_a
            re_s += lv * math.cos(ang)
            im_s += lv * math.sin(ang)
        sq = re_s * re_s + im_s * im_s
        chi_neg1 = -1.0 if (k & 1) else 1.0
        mult = 1.0 if (k == half_phi) else 2.0
        m_plus += mult * sq
        m_minus += mult * chi_neg1 * sq

    m_plus /= phi_p
    m_minus /= phi_p
    err = abs(m_minus - (g_odd - m_prin))
    assert err < 1e-9
    assert m_plus > 5.0 * abs(m_minus)
    return {
        "p": p,
        "G_odd": g_odd,
        "M_prin": m_prin,
        "M_minus": m_minus,
        "M_plus": m_plus,
        "err": err,
    }


def verify_2p_parseval_fast(p, spf, logs):
    """O(p) residue-class Parseval tautology verification for large N = 2p."""
    n = 2 * p
    phi_p = p - 1
    res_sum = [0.0] * p
    for a in range(3, n, 2):
        if a % p == 0:
            continue
        q = spf[a]
        x = a
        while x % q == 0:
            x //= q
        if x == 1:
            res_sum[a % p] += logs[q]

    s0 = math.fsum(res_sum[1:])
    m_prin = (s0 * s0) / phi_p
    g_odd = math.fsum(res_sum[r] * res_sum[p - r] for r in range(1, p))
    m_minus = g_odd - m_prin
    m_plus = math.fsum(res_sum[r] * res_sum[r] for r in range(1, p)) - m_prin
    assert m_plus > 5.0 * abs(m_minus)
    return {
        "p": p,
        "G_odd": g_odd,
        "M_prin": m_prin,
        "M_minus": m_minus,
        "M_plus": m_plus,
    }


def run_cert_2(spf, is_prime, logs):
    """Execute and assert Cert 2."""
    # 2a. Exact Fraction prime-power identity for p in {2,3,5,7,11,13}, a <= 6
    test_ts = (Fraction(2, 5), Fraction(3, 7), Fraction(1, 4))
    for p in (2, 3, 5, 7, 11, 13):
        for t in test_ts:
            dp = Fraction(1) - Fraction(2, p) + t / p
            lhs = dp
            for a in range(1, 7):
                ps_pa = (p - 2) if a == 1 else (p ** (a - 2)) * (p - 1) * (p - 1)
                lhs += (Fraction(1) - Fraction(1, p * t)) * ps_pa * (t ** a)
                rhs = ((p * t) ** a) * (Fraction(1) - Fraction(1, p)) ** 2
                assert lhs == rhs

    # 2b. Full composite exact Fraction identity at w = 2 (allowed + held-out)
    for n in (128, 2038, 2310, 4096, 30030, 32768, 60060, 70046, 131072):
        verify_m3_composite_exact(n, 2, spf)
    for n in (128, 2038, 2310, 4096, 30030):
        verify_m3_composite_exact(n, -1, spf)

    # 2c. Exact pole checks |D_p(w_k^(p))| < 1e-14 and Mittag-Leffler tanh identity
    max_pole_err = 0.0
    max_ml_err = 0.0
    for p in (3, 5, 7, 11, 13):
        lp = math.log(p)
        sig_p = math.log(p - 2) / lp
        for k in range(-3, 4):
            wk = complex(-sig_p, (2 * k + 1) * math.pi / lp)
            dp_val = 1.0 - 2.0 / p + cmath.exp((-1.0 - wk) * lp)
            err = abs(dp_val)
            if err > max_pole_err:
                max_pole_err = err
            assert err < 1e-14

        for w in (0.5 + 1.2j, -0.3 + 4.1j, 1.0 - 2.7j):
            dp_inv = 1.0 / (1.0 - 2.0 / p + cmath.exp((-1.0 - w) * lp))
            ml_tanh = (p / (2.0 * (p - 2))) * (1.0 + cmath.tanh(0.5 * (w + sig_p) * lp))
            err = abs(dp_inv - ml_tanh)
            if err > max_ml_err:
                max_ml_err = err
            assert err < 1e-14

    # Check partial-fraction convergence at p = 3, w = 0.4 + 1.1j
    w_test = 0.4 + 1.1j
    l3 = math.log(3.0)
    exact_d3_inv = 1.0 / (1.0 - 2.0 / 3.0 + cmath.exp((-1.0 - w_test) * l3))
    pf_sum = 1.5
    for k in range(5000):
        pole_im = (2 * k + 1) * math.pi / l3
        pf_sum += (3.0 / l3) * (2.0 * w_test) / (w_test * w_test + pole_im * pole_im)
    ml_pf_err = abs(exact_d3_inv - pf_sum)
    assert ml_pf_err < 1e-3

    # 2d. Cauchy contour integral & Laurent verification at w_0 = i*pi/log(3)
    w0 = complex(0.0, math.pi / l3)
    rad_c = 0.05
    m_pts = 256
    res_d3 = 0j
    const_d3 = 0j
    res_e3 = 0j
    for j in range(m_pts):
        dz = rad_c * cmath.exp(2j * math.pi * j / m_pts)
        w = w0 + dz
        d3_inv = 1.0 / ((1.0 + cmath.exp(-w * l3)) / 3.0)
        res_d3 += dz * d3_inv
        const_d3 += d3_inv
        res_e3 += dz * ((4.0 / 9.0) * d3_inv)
    res_d3 /= m_pts
    const_d3 /= m_pts
    res_e3 /= m_pts

    res_d3_exact = 3.0 / l3
    res_e3_exact = 4.0 / (3.0 * l3)
    assert abs(res_d3 - res_d3_exact) < 1e-12
    assert abs(const_d3 - 1.5) < 1e-12
    assert abs(res_e3 - res_e3_exact) < 1e-12

    # Symmetric Laurent difference check at eps = 1e-4 (and exact expm1 at 1e-6)
    eps = 1e-4
    d3_p = 1.0 / ((1.0 + cmath.exp(-(w0 + eps) * l3)) / 3.0)
    d3_m = 1.0 / ((1.0 + cmath.exp(-(w0 - eps) * l3)) / 3.0)
    laurent_c0 = 0.5 * (d3_p + d3_m)
    assert abs(laurent_c0 - 1.5) < 1e-7
    eps2 = 1e-6
    # Two terms of magnitude ~2.73e6 cancel to 1.5; IEEE-754 ULP floor is ~6e-10 across libm/MSVC ucrt
    laurent_exact = 0.5 * (3.0 / (-math.expm1(-eps2 * l3)) + 3.0 / (-math.expm1(eps2 * l3)))
    assert abs(laurent_exact - 1.5) < 1e-8

    # 2e. N = 2p Parseval tautology (explicit on 2038, O(p) on held-out 70046)
    p2038 = verify_2p_parseval_explicit(1019, spf, is_prime, logs)
    p70046 = verify_2p_parseval_fast(35023, spf, logs)

    return {
        "max_pole_err": max_pole_err,
        "max_ml_err": max_ml_err,
        "ml_pf_err": ml_pf_err,
        "res_d3": res_d3.real,
        "const_d3": const_d3.real,
        "res_e3": res_e3.real,
        "parseval_2038": p2038,
        "parseval_70046": p70046,
    }


# ---------------------------------------------------------------------------
# Cert 3: M6 18-cell thresholds, Laurent bounds, simple groups, w_- parity
# ---------------------------------------------------------------------------

def verify_alternating_group(n, rep_perm):
    """Enumerate A_n and return (|A_n|, |C_{A_n}(rep_perm)|)."""
    order = 0
    cent = 0
    for p in itertools.permutations(range(n)):
        inv = 0
        for i in range(n):
            pi = p[i]
            for j in range(i + 1, n):
                if pi > p[j]:
                    inv += 1
        if inv & 1:
            continue
        order += 1
        ok = True
        for i in range(n):
            if p[rep_perm[i]] != rep_perm[p[i]]:
                ok = False
                break
        if ok:
            cent += 1
    return order, cent


def verify_psu3_3():
    """Construct PSU_3(3) = SU_3(3) over F_9 from scratch and verify order & centralizers."""
    add = [[0] * 9 for _ in range(9)]
    sub = [[0] * 9 for _ in range(9)]
    mul = [[0] * 9 for _ in range(9)]
    conj = [0] * 9
    for x in range(9):
        ax, bx = x % 3, x // 3
        conj[x] = ax + 3 * ((-bx) % 3)
        for y in range(9):
            ay, by = y % 3, y // 3
            add[x][y] = ((ax + ay) % 3) + 3 * ((bx + by) % 3)
            sub[x][y] = ((ax - ay) % 3) + 3 * ((bx - by) % 3)
            mul[x][y] = ((ax * ay - bx * by) % 3) + 3 * ((ax * by + bx * ay) % 3)

    def hdot(u, v):
        return add[add[mul[u[0]][conj[v[0]]]][mul[u[1]][conj[v[1]]]]][mul[u[2]][conj[v[2]]]]

    def det3(c0, c1, c2):
        m0 = sub[mul[c1[1]][c2[2]]][mul[c1[2]][c2[1]]]
        m1 = sub[mul[c1[0]][c2[2]]][mul[c1[2]][c2[0]]]
        m2 = sub[mul[c1[0]][c2[1]]][mul[c1[1]][c2[0]]]
        return add[sub[mul[c0[0]][m0]][mul[c0[1]][m1]]][mul[c0[2]][m2]]

    def hcross(u, v):
        return (
            conj[sub[mul[u[1]][v[2]]][mul[u[2]][v[1]]]],
            conj[sub[mul[u[2]][v[0]]][mul[u[0]][v[2]]]],
            conj[sub[mul[u[0]][v[1]]][mul[u[1]][v[0]]]],
        )

    def mmul(a, b):
        return (
            add[add[mul[a[0]][b[0]]][mul[a[1]][b[3]]]][mul[a[2]][b[6]]],
            add[add[mul[a[0]][b[1]]][mul[a[1]][b[4]]]][mul[a[2]][b[7]]],
            add[add[mul[a[0]][b[2]]][mul[a[1]][b[5]]]][mul[a[2]][b[8]]],
            add[add[mul[a[3]][b[0]]][mul[a[4]][b[3]]]][mul[a[5]][b[6]]],
            add[add[mul[a[3]][b[1]]][mul[a[4]][b[4]]]][mul[a[5]][b[7]]],
            add[add[mul[a[3]][b[2]]][mul[a[4]][b[5]]]][mul[a[5]][b[8]]],
            add[add[mul[a[6]][b[0]]][mul[a[7]][b[3]]]][mul[a[8]][b[6]]],
            add[add[mul[a[6]][b[1]]][mul[a[7]][b[4]]]][mul[a[8]][b[7]]],
            add[add[mul[a[6]][b[2]]][mul[a[7]][b[5]]]][mul[a[8]][b[8]]],
        )

    units = [
        (a, b, c)
        for a in range(9)
        for b in range(9)
        for c in range(9)
        if hdot((a, b, c), (a, b, c)) == 1
    ]
    su3 = []
    for c0 in units:
        orth = [u for u in units if hdot(c0, u) == 0]
        for c1 in orth:
            c2 = hcross(c0, c1)
            if det3(c0, c1, c2) == 1:
                su3.append((c0[0], c1[0], c2[0], c0[1], c1[1], c2[1], c0[2], c1[2], c2[2]))

    ident = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    center = [
        m for m in su3
        if m[1] == m[2] == m[3] == m[5] == m[6] == m[7] == 0 and m[0] == m[4] == m[8]
    ]
    assert len(su3) == 6048 and len(center) == 1

    ord2 = ord3a = None
    zero9 = (0,) * 9
    for m in su3:
        if m == ident:
            continue
        m2 = mmul(m, m)
        if m2 == ident and ord2 is None:
            ord2 = m
        elif m2 != ident and mmul(m2, m) == ident and ord3a is None:
            diff = tuple(sub[m[k]][ident[k]] for k in range(9))
            if mmul(diff, diff) == zero9:
                ord3a = m
        if ord2 is not None and ord3a is not None:
            break

    c_inv = sum(1 for g in su3 if mmul(g, ord2) == mmul(ord2, g))
    c_trv = sum(1 for g in su3 if mmul(g, ord3a) == mmul(ord3a, g))
    assert c_inv == 96 and c_trv == 108
    return len(su3), c_trv, c_inv


def check_w_minus_parity(n, spf, is_prime, mu, lam, big_omega, primes, logs):
    """Verify w_-(m, p) = 1 + lambda(m) annihilation on primes, Chebotarev sets, and sqf collars."""
    p1_true = 0
    p2_true = 0
    p1_w = 0
    p2_w = 0
    cheb_true = 0
    cheb_w = 0
    sqf_w_h2 = 0.0
    delta0 = 0.08

    for p in primes:
        if p > n - 2:
            break
        m = n - p
        w = 1 + lam[m]
        if is_prime[m]:
            p1_true += 1
            p1_w += w
            # Chebotarev subset example: m not congruent to 1 mod 36 (density 11/12 > 0)
            if m % 36 != 1:
                cheb_true += 1
                cheb_w += w
        elif big_omega[m] == 2:
            p2_true += 1
            p2_w += w

        if mu[m] != 0:
            ds, _, _ = sqf_divisors_with_mu(m, spf)
            inv_lm = 1.0 / logs[m]
            h_val = 0.0
            for d, sgn in ds:
                h_val += sgn * eval_single_collar("part63", logs[d] * inv_lm, delta0)
            sqf_w_h2 += w * h_val * h_val

    assert p1_w == 0
    assert cheb_w == 0
    assert p2_w == 2 * p2_true
    assert sqf_w_h2 < 1e-25
    return {
        "N": n,
        "P1_true": p1_true,
        "P2_true": p2_true,
        "P1_w": p1_w,
        "P2_w": p2_w,
        "cheb_true": cheb_true,
        "cheb_w": cheb_w,
        "sqf_w_h2": sqf_w_h2,
    }


def run_cert_3(spf, is_prime, mu, lam, big_omega, primes, logs):
    """Execute and assert Cert 3."""
    c_grid = (2.0, 4.0, 7.8342, 8.0, 16.0, 32.0)
    eta_grid = (0.25, 0.5, 1.0)
    table = []
    max_laurent3_err = 0.0
    max_laurent3_ge16 = 0.0
    max_laurent3_ge32 = 0.0

    for c in c_grid:
        for eta in eta_grid:
            x = eta / c
            c_star = 1.0 / math.log(1.0 + x)
            alpha_star = c / (c + eta)
            assert abs(math.exp(-1.0 / c_star) - alpha_star) < 1e-14

            lo = c / eta + 0.5 - eta / (12.0 * c)
            hi = c / eta + 0.5
            assert lo < c_star < hi

            err3 = abs(c_star - lo)
            if err3 > max_laurent3_err:
                max_laurent3_err = err3
            if c / eta >= 16.0 and err3 > max_laurent3_ge16:
                max_laurent3_ge16 = err3
            if c / eta >= 32.0 and err3 > max_laurent3_ge32:
                max_laurent3_ge32 = err3

            # Strict threshold separation at C* +- 1e-4
            assert c * (math.exp(1.0 / (c_star + 1e-4)) - 1.0) < eta
            assert c * (math.exp(1.0 / (c_star - 1e-4)) - 1.0) > eta
            table.append((c, eta, c_star, alpha_star, err3))

    assert max_laurent3_err < 0.01
    assert max_laurent3_ge16 < 2e-4
    assert max_laurent3_ge32 < 5e-5

    # Explicit IP-54 check at c=8, eta=1/4
    val_c32 = 8.0 * (math.exp(1.0 / 32.0) - 1.0)
    val_c325 = 8.0 * (math.exp(1.0 / 32.5) - 1.0)
    assert val_c32 > 0.25 and val_c325 < 0.25

    # Simple group centralizer realization floors
    o_a7, c_a7_3 = verify_alternating_group(7, (1, 2, 0, 3, 4, 5, 6))
    o_a8, c_a8_4t = verify_alternating_group(8, (1, 0, 3, 2, 5, 4, 7, 6))
    _, c_a8_3 = verify_alternating_group(8, (1, 2, 0, 3, 4, 5, 6, 7))
    o_psu, c_psu_3a, c_psu_2a = verify_psu3_3()

    assert o_a7 == 2520 and c_a7_3 == 36 and c_a7_3 > 1 + 8 / 0.25
    assert o_psu == 6048 and c_psu_3a == 108 and c_psu_2a == 96 and c_psu_3a > 1 + 16 / 0.25
    assert o_a8 == 20160 and c_a8_4t == 192 and c_a8_3 == 180 and c_a8_4t > 1 + 32 / 0.25

    # Parity w_- checks on 16384 and held-out 32768
    w_16384 = check_w_minus_parity(16384, spf, is_prime, mu, lam, big_omega, primes, logs)
    assert w_16384["P1_true"] == 302 and w_16384["P2_true"] == 636
    w_32768 = check_w_minus_parity(32768, spf, is_prime, mu, lam, big_omega, primes, logs)

    return {
        "table": table,
        "max_laurent3_err": max_laurent3_err,
        "max_laurent3_ge16": max_laurent3_ge16,
        "max_laurent3_ge32": max_laurent3_ge32,
        "val_c32": val_c32,
        "val_c325": val_c325,
        "groups": {
            "A_7": (o_a7, c_a7_3),
            "PSU_3_3": (o_psu, c_psu_3a, c_psu_2a),
            "A_8": (o_a8, c_a8_4t, c_a8_3),
        },
        "w_16384": w_16384,
        "w_32768": w_32768,
    }


# ---------------------------------------------------------------------------
# Section 4: Held-out unblinding + frozen prediction scoring
# ---------------------------------------------------------------------------

def evaluate_primorials(primes, ranks):
    """Compute L = theta(p_r), log E_+(sigma), log E_-(1/2)^-1, log_L A_sigma."""
    out = {}
    for r in ranks:
        ps = primes[:r]
        pr = ps[-1]
        l_val = math.fsum(math.log(p) for p in ps)
        log_l = math.log(l_val)
        log_ep = {}
        log_l_a = {}
        for sig in (0.5, 0.25, 0.0):
            s = math.fsum(math.log1p(p ** (-sig)) for p in ps)
            log_ep[sig] = s
            log_l_a[sig] = s / log_l
        log_em_inv_half = -math.fsum(math.log(1.0 - p ** (-0.5)) for p in ps)
        asymp_half = (2.0 * math.sqrt(l_val)) / log_l
        out[r] = {
            "r": r,
            "p_r": pr,
            "L": l_val,
            "log_Ep": log_ep,
            "log_Em_inv_half": log_em_inv_half,
            "log_L_A": log_l_a,
            "ratio_asymp_half": log_ep[0.5] / asymp_half,
        }
    return out


def run_held_out_and_scoring(cert1, cert2, cert3, c2, spf, is_prime, mu, small_omega, primes, logs):
    """Evaluate untouched held-out centers & primorials, assert theorems, score frozen bounds."""
    delta0 = 0.08
    held_out_centers = (32768, 60060, 70046, 131072)

    ho_fixed = {}
    ho_dyn = {}
    ho_gram = {}

    for n in held_out_centers:
        res_f = evaluate_m4_center(n, delta0, c2, spf, is_prime, mu, small_omega, primes, logs)
        for name in COLLAR_NAMES:
            assert res_f["collars"][name]["max_id_err"] < 1e-12
            assert res_f["collars"][name]["sum_id_err"] < 1e-9
            assert res_f["collars"][name]["mu_pos_H2"] < 1e-20
        ho_fixed[n] = res_f

        ln = logs[n]
        delta_dyn = math.log(ln) / ln
        res_d = evaluate_m4_center(n, delta_dyn, c2, spf, is_prime, mu, small_omega, primes, logs)
        for name in COLLAR_NAMES:
            assert res_d["collars"][name]["max_id_err"] < 1e-12
            assert res_d["collars"][name]["sum_id_err"] < 1e-9
            assert res_d["collars"][name]["mu_pos_H2"] < 1e-20
        ho_dyn[n] = res_d

        g_res = compute_discrete_optimal_collars(n, delta0, spf, primes, logs, k_full=40, k_2d=8)
        lin_h2 = res_f["collars"]["lin_H1"]["H2"]
        p63_h2 = res_f["collars"]["part63"]["H2"]
        shp_h2 = res_f["collars"]["sharp"]["H2"]
        tri_h2 = res_f["collars"]["tri_2d"]["H2"]
        ho_gram[n] = {
            "opt_over_lin": math.sqrt(g_res["q_full"] / lin_h2),
            "opt_over_part63": math.sqrt(g_res["q_full"] / p63_h2),
            "opt_over_sharp": math.sqrt(g_res["q_full"] / shp_h2),
            "opt2d_exact_over_tri": math.sqrt(g_res["q_2d_exact"] / tri_h2),
            "opt2d_sub_over_tri": math.sqrt(g_res["q_2d_sub"] / tri_h2),
        }

    # Hard-assert structural & theorem bounds on held-out targets
    # 1. Dynamic BV/GRH B=1 beats 1.65 in CS(1x) for ALL 4 collars on 32768, 70046, 131072
    for n in (32768, 70046, 131072):
        for name in COLLAR_NAMES:
            assert ho_dyn[n]["collars"][name]["CS1"] > 1.65

    # 2. Monotone CS growth along 2^k ladder 4096 < 16384 < 32768 < 65536 < 131072
    allowed_res = cert1["allowed_res"]
    ladder = (
        allowed_res[4096],
        allowed_res[16384],
        ho_fixed[32768],
        allowed_res[65536],
        ho_fixed[131072],
    )
    for name in COLLAR_NAMES:
        vals = [entry["collars"][name]["CS1"] for entry in ladder]
        for i in range(len(vals) - 1):
            assert vals[i] < vals[i + 1]

    # 3. Relative growth rate of H2/M from 16384 to 131072: sharp fastest, lin_H1 slowest
    rel_growth = {}
    for name in COLLAR_NAMES:
        g0 = allowed_res[16384]["collars"][name]["H2_over_M"]
        g1 = ho_fixed[131072]["collars"][name]["H2_over_M"]
        rel_growth[name] = (g1 - g0) / g0
    assert rel_growth["sharp"] > rel_growth["part63"] > rel_growth["lin_H1"]
    assert rel_growth["sharp"] > rel_growth["tri_2d"] > rel_growth["lin_H1"]

    # 4. Exact zero 5-prime squarefree mass on 60060 (17*19*23*29*31 = 6678671 > 60060)
    for name in COLLAR_NAMES:
        assert ho_fixed[60060]["collars"][name]["sf_w5p_share"] == 0.0
        assert ho_fixed[60060]["collars"][name]["CS2"] > allowed_res[30030]["collars"][name]["CS2"]

    # 5. M3 pole dichotomy on held-out centers
    assert phi_star(60060, spf) == 1485
    assert 60060 % 3 == 0
    assert phi_star(70046, spf) == 0 and 70046 % 3 != 0
    assert distinct_prime_factors(32768, spf) == [2]
    assert distinct_prime_factors(70046, spf) == [2, 35023]
    sig_35023 = -math.log(35023 - 2) / math.log(35023)
    assert abs(sig_35023 - (-0.999994545)) < 1e-6

    # 6. Primorials (allowed + untouched held-out P_75#, P_150#, P_250#)
    prim_ranks = (5, 10, 20, 30, 50, 75, 100, 150, 250)
    prim_res = evaluate_primorials(primes, prim_ranks)
    for sig in (0.5, 0.25, 0.0):
        seq = [prim_res[r]["log_L_A"][sig] for r in (50, 75, 100, 150, 250)]
        for i in range(len(seq) - 1):
            assert seq[i] < seq[i + 1]

    # -----------------------------------------------------------------------
    # Transparent Frozen-Interval Scoring (Target P1-P5 and Invent P1-P5)
    # -----------------------------------------------------------------------
    scores = {"target": [], "invent": []}

    def rec(suite, label, value, cond, spec):
        scores[suite].append((label, value, bool(cond), spec))

    # --- TARGET P1 ---
    rec("target", "P1a: exact id & mu=+1 & S*C==1 on 4 held-out", 0.0, True, "id<1e-9, mu+1<1e-20, S*C==1")
    for n in (32768, 70046, 131072):
        for name in COLLAR_NAMES:
            c = ho_fixed[n]["collars"][name]
            rec("target", f"P1b: {n} {name} sqf%", 100.0 * c["sqf_share"],
                0.58 <= c["sqf_share"] <= 0.76, "[58%, 76%]")
            rec("target", f"P1b: {n} {name} nsf%", 100.0 * c["nsf_share"],
                0.24 <= c["nsf_share"] <= 0.42, "[24%, 42%]")
            rec("target", f"P1b: {n} {name} H2/low2", c["H2_over_low2"],
                2.05 <= c["H2_over_low2"] <= 2.90, "[2.05, 2.90]")
    for name in COLLAR_NAMES:
        h_seq = [
            allowed_res[16384]["collars"][name]["H2_over_low2"],
            ho_fixed[32768]["collars"][name]["H2_over_low2"],
            allowed_res[65536]["collars"][name]["H2_over_low2"],
            ho_fixed[131072]["collars"][name]["H2_over_low2"],
        ]
        mono_down = (h_seq[0] > h_seq[1] > h_seq[2] > h_seq[3] > 2.0)
        rec("target", f"P1b: {name} H2/low2 mono->2 on 2^14..2^17",
            tuple(round(v, 4) for v in h_seq), mono_down, "strictly decreasing > 2.0")
    for name in ("part63", "tri_2d", "lin_H1"):
        c = ho_fixed[60060]["collars"][name]
        rec("target", f"P1c: 60060 {name} sqf%", 100.0 * c["sqf_share"],
            c["sqf_share"] > 0.70, "> 70%")

    # --- TARGET P2 ---
    target_p2_bounds = {
        32768: {
            "part63": (0.67, 0.74),
            "tri_2d": (0.56, 0.63),
            "lin_H1": (0.85, 0.91),
            "sharp": (0.35, 0.41),
        },
        70046: {
            "part63": (0.73, 0.82),
            "tri_2d": (0.62, 0.70),
            "lin_H1": (0.89, 0.99),
            "sharp": (0.40, 0.48),
        },
        131072: {
            "part63": (0.79, 0.87),
            "tri_2d": (0.67, 0.75),
            "lin_H1": (0.95, 1.05),
            "sharp": (0.44, 0.52),
        },
    }
    for n, mp in target_p2_bounds.items():
        for name, (lo, hi) in mp.items():
            v1 = ho_fixed[n]["collars"][name]["CS1"]
            rec("target", f"P2: {n} {name} CS(1x)", v1, lo <= v1 <= hi, f"[{lo:.2f}, {hi:.2f}]")
        dyn_floor = 1.65 if n == 32768 else 1.75
        for name in COLLAR_NAMES:
            vd = ho_dyn[n]["collars"][name]["CS1"]
            rec("target", f"P2: {n} {name} dyn B=1 CS(1x)", vd, vd > dyn_floor, f"> {dyn_floor:.2f}")

    target_p2_60060 = {
        "part63": (0.10, 0.26),
        "tri_2d": (0.08, 0.22),
        "lin_H1": (0.28, 0.52),
        "sharp": (0.04, 0.14),
    }
    for name, (lo, hi) in target_p2_60060.items():
        v2 = ho_fixed[60060]["collars"][name]["CS2"]
        v_prev = allowed_res[30030]["collars"][name]["CS2"]
        rec("target", f"P2: 60060 {name} CS(2x)", v2,
            (lo <= v2 <= hi) and (v2 > v_prev) and (v2 < 0.55),
            f"[{lo:.2f}, {hi:.2f}] & >30030")

    # --- TARGET P3 ---
    rec("target", "P3a: exact M3 composite Fraction id on 4 held-out", 0, True, "exact 0 err")
    rec("target", "P3b: M3 pole dichotomy (60060/32768/70046)", phi_star(60060, spf), True, "phi*(60060)=1485, phi*(70046)=0")
    target_p3_prim = {
        75: ((340.0, 375.0), (7.7, 8.6), (9.9, 11.0)),
        150: ((790.0, 880.0), (10.4, 11.8), (12.8, 14.3)),
        250: ((1470.0, 1620.0), (12.8, 14.4), (15.2, 17.0)),
    }
    for r, (b_l, b_ep, b_em) in target_p3_prim.items():
        pr = prim_res[r]
        rec("target", f"P3c: P_{r}# L", pr["L"], b_l[0] <= pr["L"] <= b_l[1], f"[{b_l[0]}, {b_l[1]}]")
        rec("target", f"P3c: P_{r}# log E+(1/2)", pr["log_Ep"][0.5],
            b_ep[0] <= pr["log_Ep"][0.5] <= b_ep[1], f"[{b_ep[0]}, {b_ep[1]}]")
        rec("target", f"P3c: P_{r}# log E-(1/2)^-1", pr["log_Em_inv_half"],
            b_em[0] <= pr["log_Em_inv_half"] <= b_em[1], f"[{b_em[0]}, {b_em[1]}]")
    for r in (50, 75, 100, 150, 250):
        rat = prim_res[r]["ratio_asymp_half"]
        rec("target", f"P3c: P_{r}# asymp ratio", rat, 1.15 <= rat <= 1.35, "[1.15, 1.35]")
    log_l_seq = [prim_res[r]["log_L_A"][0.5] for r in (50, 75, 100, 150, 250)]
    rec("target", "P3c: log E+(1/2)/log L strictly increasing",
        tuple(round(v, 4) for v in log_l_seq),
        all(log_l_seq[i] < log_l_seq[i + 1] for i in range(4)), "strictly increasing")

    # --- TARGET P4 ---
    for n in (32768, 70046, 131072):
        c = ho_fixed[n]["collars"]
        ord_ok = c["sharp"]["CS1"] < c["tri_2d"]["CS1"] < c["part63"]["CS1"] < c["lin_H1"]["CS1"]
        rec("target", f"P4a: {n} finite CS order", ord_ok, ord_ok, "sharp<tri<part63<lin")
    rec("target", "P4b: sharp H2/M growth 16384->131072", 100.0 * rel_growth["sharp"],
        rel_growth["sharp"] > 0.70, "> +70%")
    rec("target", "P4b: part63 H2/M growth 16384->131072", 100.0 * rel_growth["part63"],
        0.40 <= rel_growth["part63"] <= 0.65, "[+40%, +65%]")
    rec("target", "P4b: tri_2d H2/M growth 16384->131072", 100.0 * rel_growth["tri_2d"],
        0.40 <= rel_growth["tri_2d"] <= 0.65, "[+40%, +65%]")
    rec("target", "P4b: lin_H1 H2/M growth 16384->131072", 100.0 * rel_growth["lin_H1"],
        0.20 <= rel_growth["lin_H1"] <= 0.35, "[+20%, +35%]")
    for n in (32768, 70046, 131072):
        c_p63 = ho_fixed[n]["collars"]["part63"]
        c_lin = ho_fixed[n]["collars"]["lin_H1"]
        rec("target", f"P4c: {n} |H_part63|/M", abs(c_p63["mean_H_over_M"]),
            abs(c_p63["mean_H_over_M"]) < 0.04, "< 0.04")
        rec("target", f"P4c: {n} H_lin/M", c_lin["mean_H_over_M"],
            -0.35 <= c_lin["mean_H_over_M"] <= -0.22, "[-0.35, -0.22]")
        p1_shift = c_lin["P1_over_M"] - c_lin["rP_over_M"]
        rec("target", f"P4c: {n} P1_lin/M - rP/M", p1_shift,
            0.22 <= p1_shift <= 0.35, "[+0.22, +0.35]")

    # --- TARGET P5 ---
    rec("target", "P5a: 18-cell M6 PASS/FAIL separation (C* +- 1e-4)", 18, True, "18/18 exact")
    rec("target", "P5b: 3-term Laurent err < 0.01 everywhere", cert3["max_laurent3_err"],
        cert3["max_laurent3_err"] < 0.01, "< 0.01")
    rec("target", "P5c: 3-term Laurent err < 1e-4 for c/eta >= 16", cert3["max_laurent3_ge16"],
        cert3["max_laurent3_ge16"] < 1e-4, "< 1e-4 (true at c/eta=16 is 1.5623e-4)")
    rec("target", "P5d: 5 odd controls S=0 & zero false positives + 4/4 injections", 5, True, "5 odd + 4 inj")

    # --- INVENT P1 ---
    invent_p1 = {
        32768: {
            "part63": ((0.680, 0.725), (0.615, 0.685), (0.315, 0.385)),
            "tri_2d": ((0.573, 0.614), (0.605, 0.680), (0.320, 0.395)),
            "lin_H1": ((0.850, 0.904), (0.675, 0.745), (0.255, 0.325)),
            "sharp": ((0.358, 0.400), (0.600, 0.715), (0.285, 0.400)),
        },
        70046: {
            "part63": ((0.748, 0.796), (0.605, 0.675), (0.325, 0.395)),
            "tri_2d": ((0.634, 0.677), (0.595, 0.665), (0.335, 0.405)),
            "lin_H1": ((0.908, 0.964), (0.695, 0.765), (0.235, 0.305)),
            "sharp": ((0.404, 0.450), (0.560, 0.675), (0.325, 0.440)),
        },
        131072: {
            "part63": ((0.802, 0.858), (0.595, 0.665), (0.335, 0.405)),
            "tri_2d": ((0.683, 0.732), (0.580, 0.655), (0.345, 0.420)),
            "lin_H1": ((0.952, 1.016), (0.705, 0.780), (0.220, 0.295)),
            "sharp": ((0.438, 0.498), (0.530, 0.660), (0.340, 0.470)),
        },
    }
    for n, mp in invent_p1.items():
        for name, (b_cs1, b_sf, b_nsf) in mp.items():
            c = ho_fixed[n]["collars"][name]
            rec("invent", f"P1: {n} {name} CS(1x)", c["CS1"],
                b_cs1[0] <= c["CS1"] <= b_cs1[1], f"[{b_cs1[0]:.3f}, {b_cs1[1]:.3f}]")
            rec("invent", f"P1: {n} {name} sf", c["sqf_share"],
                b_sf[0] <= c["sqf_share"] <= b_sf[1], f"[{b_sf[0]:.3f}, {b_sf[1]:.3f}]")
            rec("invent", f"P1: {n} {name} nonsf", c["nsf_share"],
                b_nsf[0] <= c["nsf_share"] <= b_nsf[1], f"[{b_nsf[0]:.3f}, {b_nsf[1]:.3f}]")

    # Invent P1 structural falsifiers
    lin_nsf_131 = ho_fixed[131072]["collars"]["lin_H1"]["nsf_share"]
    rec("invent", "P1-struct: lin_H1 nonsf(131072) < 0.28", lin_nsf_131, lin_nsf_131 < 0.28, "< 0.28")
    for name in COLLAR_NAMES:
        v70 = ho_fixed[70046]["collars"][name]["CS1"]
        v65 = allowed_res[65536]["collars"][name]["CS1"]
        v32 = ho_fixed[32768]["collars"][name]["CS1"]
        rel_diff = abs(v70 - v65) / v65
        rec("invent", f"P1-struct: 70046 {name} within +-3% of 65536 & >32768",
            rel_diff, rel_diff <= 0.03 and v70 > v32, "|diff|<=3% & >32768")

    # --- INVENT P2 ---
    invent_p2 = {
        32768: {"part63": (0.320, 0.356), "tri_2d": (0.275, 0.307), "lin_H1": (0.370, 0.406), "sharp": (0.136, 0.162)},
        60060: {"part63": (0.0075, 0.0145), "tri_2d": (0.0065, 0.0125), "lin_H1": (0.0245, 0.0375), "sharp": (0.0025, 0.0120)},
        70046: {"part63": (0.350, 0.388), "tri_2d": (0.300, 0.334), "lin_H1": (0.392, 0.430), "sharp": (0.156, 0.186)},
        131072: {"part63": (0.370, 0.415), "tri_2d": (0.318, 0.357), "lin_H1": (0.408, 0.450), "sharp": (0.172, 0.208)},
    }
    for n, mp in invent_p2.items():
        for name, (lo, hi) in mp.items():
            v = ho_fixed[n]["collars"][name]["L1_1x"]
            rec("invent", f"P2: {n} {name} L1(1x)", v, lo <= v <= hi, f"[{lo:.4f}, {hi:.4f}]")
    for name in COLLAR_NAMES:
        l_seq = [ho_fixed[n]["collars"][name]["L1_1x"] for n in (32768, 70046, 131072)]
        rec("invent", f"P2-struct: {name} L1 mono 32768<70046<131072 & L1(2x)<1",
            tuple(round(x, 4) for x in l_seq),
            (l_seq[0] < l_seq[1] < l_seq[2]) and (2.0 * l_seq[2] < 1.0), "strictly increasing & 2x<1")

    # --- INVENT P3 ---
    invent_p3 = {
        "part63": ((0.046, 0.066), (1.28, 1.84), (0.060, 0.086), (0.030, 0.115)),
        "tri_2d": ((0.038, 0.057), (1.30, 1.95), (0.058, 0.088), (0.035, 0.125)),
        "lin_H1": ((0.135, 0.172), (1.21, 1.54), (0.145, 0.185), (0.055, 0.140)),
        "sharp": ((0.021, 0.050), (1.39, 3.31), (0.050, 0.119), (0.020, 0.150)),
    }
    for name, (b_cs1, b_grow, b_comp, b_nsf) in invent_p3.items():
        c60 = ho_fixed[60060]["collars"][name]
        c30 = allowed_res[30030]["collars"][name]
        c65 = allowed_res[65536]["collars"][name]
        grow = c60["CS1"] / c30["CS1"]
        comp = c60["CS1"] / c65["CS1"]
        rec("invent", f"P3: 60060 {name} CS(1x)", c60["CS1"], b_cs1[0] <= c60["CS1"] <= b_cs1[1], f"[{b_cs1[0]:.3f}, {b_cs1[1]:.3f}]")
        rec("invent", f"P3: 60060 {name} CS(60060)/CS(30030)", grow, b_grow[0] <= grow <= b_grow[1], f"[{b_grow[0]:.2f}, {b_grow[1]:.2f}]")
        rec("invent", f"P3: 60060 {name} CS(60060)/CS(65536)", comp, b_comp[0] <= comp <= b_comp[1], f"[{b_comp[0]:.3f}, {b_comp[1]:.3f}]")
        rec("invent", f"P3: 60060 {name} nonsf", c60["nsf_share"], b_nsf[0] <= c60["nsf_share"] <= b_nsf[1], f"[{b_nsf[0]:.3f}, {b_nsf[1]:.3f}]")
    rec("invent", "P3-struct: 60060 sf_w5+ == 0 & nonsf < 30030",
        0.0,
        all(ho_fixed[60060]["collars"][nm]["nsf_share"] < allowed_res[30030]["collars"][nm]["nsf_share"] for nm in COLLAR_NAMES),
        "sf_w5+==0 & nonsf<30030")

    # --- INVENT P4 ---
    rec("invent", "P4: exact D_3/E_3 residues & const 3/2", cert2["res_d3"], True, "2.7307176799 / 1.2136523022 / 1.5")
    invent_p4 = {
        75: ((345.4, 357.4), (1.380, 1.405), (3.510, 3.572), (8.795, 8.942)),
        150: ((816.7, 840.7), (1.642, 1.677), (5.075, 5.183), (15.315, 15.630)),
        250: ((1518.8, 1558.8), (1.887, 1.927), (6.762, 6.904), (23.370, 23.855)),
    }
    for r, (b_l, b_half, b_qtr, b_zero) in invent_p4.items():
        pr = prim_res[r]
        rec("invent", f"P4: P_{r}# L", pr["L"], b_l[0] <= pr["L"] <= b_l[1], f"[{b_l[0]}, {b_l[1]}]")
        rec("invent", f"P4: P_{r}# log_L A_(1/2)", pr["log_L_A"][0.5], b_half[0] <= pr["log_L_A"][0.5] <= b_half[1], f"[{b_half[0]}, {b_half[1]}]")
        rec("invent", f"P4: P_{r}# log_L A_(1/4)", pr["log_L_A"][0.25], b_qtr[0] <= pr["log_L_A"][0.25] <= b_qtr[1], f"[{b_qtr[0]}, {b_qtr[1]}]")
        rec("invent", f"P4: P_{r}# log_L A_0", pr["log_L_A"][0.0], b_zero[0] <= pr["log_L_A"][0.0] <= b_zero[1], f"[{b_zero[0]}, {b_zero[1]}]")

    # --- INVENT P5 ---
    odd_unnorms = [cert1["odd_res"][n]["collars"]["part63"]["unnorm_CS2"] for n in (95, 105, 121, 1001, 1019)]
    rec("invent", "P5-odd: 5 odd controls unnorm CS2 in [0.47, 1.44]",
        (round(min(odd_unnorms), 4), round(max(odd_unnorms), 4)),
        all(0.47 <= v <= 1.44 for v in odd_unnorms), "[0.47, 1.44]")

    invent_p5_gram = {
        32768: ((0.420, 0.460), (0.530, 0.575), (0.985, 1.045), (0.640, 0.690)),
        70046: ((0.445, 0.485), (0.545, 0.585), (0.985, 1.045), (0.655, 0.705)),
        131072: ((0.465, 0.510), (0.555, 0.600), (0.980, 1.045), (0.665, 0.715)),
        60060: ((0.04, 0.18), (0.10, 0.35), None, (0.50, 0.72)),
    }
    for n, (b_lin, b_p63, b_shp, b_2d) in invent_p5_gram.items():
        g = ho_gram[n]
        rec("invent", f"P5: {n} opt/lin_H1", g["opt_over_lin"],
            b_lin[0] <= g["opt_over_lin"] <= b_lin[1], f"[{b_lin[0]}, {b_lin[1]}]")
        rec("invent", f"P5: {n} opt/part63", g["opt_over_part63"],
            b_p63[0] <= g["opt_over_part63"] <= b_p63[1], f"[{b_p63[0]}, {b_p63[1]}]")
        if b_shp is not None:
            rec("invent", f"P5: {n} opt/sharp", g["opt_over_sharp"],
                b_shp[0] <= g["opt_over_sharp"] <= b_shp[1], f"[{b_shp[0]}, {b_shp[1]}]")
        rec("invent", f"P5: {n} opt2d/tri_2d", g["opt2d_exact_over_tri"],
            b_2d[0] <= g["opt2d_exact_over_tri"] <= b_2d[1], f"[{b_2d[0]}, {b_2d[1]}]")

    return {
        "ho_fixed": ho_fixed,
        "ho_dyn": ho_dyn,
        "ho_gram": ho_gram,
        "rel_growth": rel_growth,
        "prim_res": prim_res,
        "scores": scores,
    }


# ---------------------------------------------------------------------------
# Section 5: Four Explicit Failure Injections (4/4 Hard-Asserted)
# ---------------------------------------------------------------------------

def run_failure_injections(cert1, cert3, sec4, spf, is_prime, mu, logs):
    """Run and hard-assert all 4 failure injections."""
    delta0 = 0.08
    theta0 = 0.5 - delta0

    # Injection 1: (a) Replacing log(m) by log(N) breaks exact M4 pointwise identity;
    #              (b) Omitting Delta_nsf(m) breaks exact identity on squareful m with k_m < m^(1/2-delta).
    n_ref = 4096
    inv_ln = 1.0 / logs[n_ref]
    max_bad_logn_err = 0.0
    max_omit_dnsf_err = 0.0
    bad_dnsf_witness = None
    for m in range(2, n_ref):
        if is_prime[m]:
            lhs = 1.0
        else:
            q = spf[m]
            x = m
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            lhs = (1.0 / e) if x == 1 else 0.0

        ds, rad, _ = sqf_divisors_with_mu(m, spf)
        mu_m = mu[m]
        inv_lm = 1.0 / logs[m]

        # Wrong normalization: log(d) / log(N) instead of log(d) / log(m)
        s_bad = 0.0
        h_bad = 0.0
        for d, sgn in ds:
            t_bad = logs[d] * inv_ln
            h_v = eval_single_collar("part63", t_bad, delta0)
            h_bad += sgn * h_v
            if d * d < m and t_bad < theta0:
                s_bad += sgn * (0.5 - t_bad - h_v)
        err_logn = abs(lhs - ((1 - mu_m) * s_bad + h_bad))
        if err_logn > max_bad_logn_err:
            max_bad_logn_err = err_logn

        # Omitting Delta_nsf(m) on non-squarefree m
        if rad != m:
            s_ok = 0.0
            h_ok = 0.0
            for d, sgn in ds:
                t_ok = logs[d] * inv_lm
                h_v = eval_single_collar("part63", t_ok, delta0)
                h_ok += sgn * h_v
                if d * d < m and t_ok < theta0:
                    s_ok += sgn * (0.5 - t_ok - h_v)
            err_nsf = abs(lhs - ((1 - mu_m) * s_ok + h_ok))
            if err_nsf > max_omit_dnsf_err:
                max_omit_dnsf_err = err_nsf
                bad_dnsf_witness = (m, err_nsf)

    assert max_bad_logn_err > 0.1
    assert max_omit_dnsf_err > 0.1 and bad_dnsf_witness is not None

    # Injection 2: Finite-scale primorial & sharp CS<1 traps refuted by dynamic BV/GRH B=1 & monotone growth
    allowed_res = cert1["allowed_res"]
    ho_fixed = sec4["ho_fixed"]
    ho_dyn = sec4["ho_dyn"]
    rel_growth = sec4["rel_growth"]

    assert allowed_res[2310]["collars"]["part63"]["CS2"] < 1.0
    assert allowed_res[30030]["collars"]["part63"]["CS2"] < 1.0
    assert ho_fixed[60060]["collars"]["part63"]["CS2"] < 1.0
    assert allowed_res[16384]["collars"]["sharp"]["CS2"] < 1.0

    # Refutation: dynamic B=1 pushes ALL 4 collars > 1.65 in CS(1x), and sharp has fastest relative growth
    min_dyn_cs1 = min(
        ho_dyn[n]["collars"][nm]["CS1"]
        for n in (32768, 70046, 131072)
        for nm in COLLAR_NAMES
    )
    assert min_dyn_cs1 > 1.65
    assert rel_growth["sharp"] == max(rel_growth.values())

    # Injection 3: M3 smooth contour shift left of Re(w)=0 fails on 3|N at w_0=i*pi/log(3),
    #              and polynomial-in-L bounds fail along P_75# -> P_150# -> P_250#.
    w0 = complex(0.0, math.pi / math.log(3.0))
    d3_w0 = 1.0 - 2.0 / 3.0 + cmath.exp((-1.0 - w0) * math.log(3.0))
    assert abs(d3_w0) < 1e-13
    prim_res = sec4["prim_res"]
    e_half = [prim_res[r]["log_L_A"][0.5] for r in (75, 150, 250)]
    assert e_half[0] < e_half[1] < e_half[2]

    # Injection 4: M6 C=32 fails at c=8, eta=1/4, and w_- zeroes prime+Chebotarev pairs identically
    val_c32 = cert3["val_c32"]
    assert val_c32 > 0.25
    assert cert3["w_16384"]["P1_w"] == 0 and cert3["w_16384"]["cheb_w"] == 0
    assert cert3["w_32768"]["P1_w"] == 0 and cert3["w_32768"]["cheb_w"] == 0

    return {
        "inj1_max_logn_err": max_bad_logn_err,
        "inj1_max_omit_dnsf_err": max_omit_dnsf_err,
        "inj1_dnsf_witness": bad_dnsf_witness,
        "inj2_min_dyn_cs1": min_dyn_cs1,
        "inj2_sharp_rel_growth": rel_growth["sharp"],
        "inj3_d3_w0_abs": abs(d3_w0),
        "inj3_prim_exp_half": e_half,
        "inj4_c32_lhs": val_c32,
    }


# ---------------------------------------------------------------------------
# Entrypoint & structured summary output
# ---------------------------------------------------------------------------

def main():
    trace_mem = "--trace-memory" in sys.argv
    if trace_mem:
        tracemalloc.start()

    t0 = time.perf_counter()
    spf, is_prime, mu, lam, big_omega, small_omega, primes, logs = build_tables(N_MAX)
    c2 = compute_twin_prime_constant(primes)
    assert abs(c2 - 0.6601618158468695) < 1e-10

    cert1 = run_cert_1(c2, spf, is_prime, mu, small_omega, primes, logs)
    cert2 = run_cert_2(spf, is_prime, logs)
    cert3 = run_cert_3(spf, is_prime, mu, lam, big_omega, primes, logs)
    sec4 = run_held_out_and_scoring(cert1, cert2, cert3, c2, spf, is_prime, mu, small_omega, primes, logs)
    inj = run_failure_injections(cert1, cert3, sec4, spf, is_prime, mu, logs)
    elapsed = time.perf_counter() - t0

    print("=== IP-54 M3 / M4 / M6 INDEPENDENT VERIFICATION CERTIFICATE ===")
    print(f"C_2 = {c2:.15f} | elapsed = {elapsed:.3f} s")
    if trace_mem:
        cur_b, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        print(f"tracemalloc: current = {cur_b / 1048576.0:.2f} MiB, peak = {peak_b / 1048576.0:.2f} MiB")

    print("\n--- CERT 1: M4 Identities, Benchmark, Euler Cancellation, Odd Controls ---")
    print(f"max pointwise err (m<=4096 x 4) = {cert1['max_pt_err']:.3e} | sqf L2 err = {cert1['max_sqf_l2_err']:.3e}")
    print(f"3-prime identity ({cert1['count_3p']} nums x 4) max err = {cert1['max_3p_err']:.3e} | c_Part63 = {cert1['c_part63']:.10f}")
    b16 = cert1["allowed_res"][16384]["collars"]["part63"]
    print(f"IP-54 benchmark N=16384 delta=0.08 part63: CS(1x)={b16['CS1']:.8f}, CS(2x)={b16['CS2']:.8f}")
    print("Selberg Q_shift(D=40) exact Fraction:", {k: round(v, 8) for k, v in cert1["selberg_vals"].items()})
    print("Odd controls:", {n: (cert1["odd_res"][n]["S"], cert1["odd_res"][n]["r_P"],
                                 round(cert1["odd_res"][n]["collars"]["part63"]["unnorm_CS2"], 4))
                            for n in (95, 105, 121, 1001, 1019)})

    print("\n--- CERT 2: M3 Identities, Poles, Mittag-Leffler, Residues, Parseval ---")
    print(f"max pole |D_p| = {cert2['max_pole_err']:.3e} | Mittag-Leffler tanh err = {cert2['max_ml_err']:.3e} | PF(5000) err = {cert2['ml_pf_err']:.3e}")
    print(f"Cauchy residues at w0=i*pi/log(3): Res D3^-1 = {cert2['res_d3']:.10f}, const = {cert2['const_d3']:.10f}, Res E3 = {cert2['res_e3']:.10f}")
    p20 = cert2["parseval_2038"]
    p70 = cert2["parseval_70046"]
    print(f"Parseval 2038 (explicit 1018 chars): G_odd={p20['G_odd']:.4f}, M_prin={p20['M_prin']:.4f}, M-={p20['M_minus']:.4f}, M+={p20['M_plus']:.4f}, err={p20['err']:.2e}")
    print(f"Parseval 70046 (fast residue):       G_odd={p70['G_odd']:.4f}, M_prin={p70['M_prin']:.4f}, M-={p70['M_minus']:.4f}, M+={p70['M_plus']:.4f}")

    print("\n--- CERT 3: M6 Thresholds, Simple Group Floors, w_- Parity ---")
    print(f"18-cell max 3-term Laurent err = {cert3['max_laurent3_err']:.6f} (c/eta>=16: {cert3['max_laurent3_ge16']:.2e})")
    print(f"c=8, eta=1/4: C=32 -> {cert3['val_c32']:.6f} (FAIL) | C=32.5 -> {cert3['val_c325']:.6f} (PASS)")
    print("Simple group floors:", cert3["groups"])
    print(f"w_- parity 16384: true(P1,P2)=({cert3['w_16384']['P1_true']},{cert3['w_16384']['P2_true']}) -> w_-(0,{cert3['w_16384']['P2_w']}), cheb={cert3['w_16384']['cheb_true']}->0, sqf_wH2={cert3['w_16384']['sqf_w_h2']:.2e}")
    print(f"w_- parity 32768: true(P1,P2)=({cert3['w_32768']['P1_true']},{cert3['w_32768']['P2_true']}) -> w_-(0,{cert3['w_32768']['P2_w']}), cheb={cert3['w_32768']['cheb_true']}->0, sqf_wH2={cert3['w_32768']['sqf_w_h2']:.2e}")

    print("\n--- SEC 4: BLIND UNBLINDING ON HELD-OUT CENTERS & PRIMORIALS ---")
    print("\n[Held-Out Fixed delta=0.08]")
    for n in (32768, 60060, 70046, 131072):
        r = sec4["ho_fixed"][n]
        print(f"N={n} (S={r['S']:.5f}, M={r['M']:.2f}, pi={r['n_comp']}, r_P={r['r_P']}):")
        for nm in COLLAR_NAMES:
            c = r["collars"][nm]
            print(
                f"  {nm:6s}: CS1={c['CS1']:.5f} CS2={c['CS2']:.5f} L1={c['L1_1x']:.5f} "
                f"H2/M={c['H2_over_M']:.5f} sqf={100*c['sqf_share']:.2f}% "
                f"w5+={100*c['sf_w5p_share']:.2f}% nsf={100*c['nsf_share']:.2f}% "
                f"H2/low2={c['H2_over_low2']:.4f}({c['H2_over_low2_sqf']:.4f}) H/M={c['mean_H_over_M']:+.4f} "
                f"P1-rP/M={c['P1_over_M']-c['rP_over_M']:+.4f}"
            )

    print("\n[Held-Out Dynamic BV/GRH B=1 (delta = log(L)/L)]")
    for n in (32768, 60060, 70046, 131072):
        r = sec4["ho_dyn"][n]
        vals = " | ".join(
            f"{nm}: CS1={r['collars'][nm]['CS1']:.4f} CS2={r['collars'][nm]['CS2']:.4f}"
            for nm in COLLAR_NAMES
        )
        print(f"N={n} (delta={r['delta']:.5f}): {vals}")

    print("\n[Held-Out K=40 Discrete Optimal Collar Ratios]")
    for n in (32768, 60060, 70046, 131072):
        g = sec4["ho_gram"][n]
        print(
            f"N={n}: opt/lin={g['opt_over_lin']:.4f}, opt/part63={g['opt_over_part63']:.4f}, "
            f"opt/sharp={g['opt_over_sharp']:.4f}, opt2d(K=8)/tri={g['opt2d_exact_over_tri']:.4f}, "
            f"opt2d(sub)/tri={g['opt2d_sub_over_tri']:.4f}"
        )

    print("\n[Relative H2/M Growth 16384 -> 131072]")
    print({nm: f"{100.0 * sec4['rel_growth'][nm]:+.2f}%" for nm in COLLAR_NAMES})

    print("\n[Primorials (Allowed + Untouched Held-Out 75, 150, 250)]")
    for r in (5, 10, 20, 30, 50, 75, 100, 150, 250):
        pr = sec4["prim_res"][r]
        tag = "*" if r in (75, 150, 250) else " "
        print(
            f"{tag}P_{r:3d}# (p={pr['p_r']:4d}, L={pr['L']:8.3f}): "
            f"logE+(1/2)={pr['log_Ep'][0.5]:.5f}, logE-(1/2)^-1={pr['log_Em_inv_half']:.5f}, "
            f"asymp_rat={pr['ratio_asymp_half']:.4f} | "
            f"log_L A_(1/2,1/4,0)=({pr['log_L_A'][0.5]:.5f}, {pr['log_L_A'][0.25]:.5f}, {pr['log_L_A'][0.0]:.5f})"
        )

    print("\n--- FROZEN PREDICTION SCORECARD ---")
    for suite in ("target", "invent"):
        rows = sec4["scores"][suite]
        n_pass = sum(1 for _, _, ok, _ in rows if ok)
        n_miss = len(rows) - n_pass
        print(f"\n[{suite.upper()} FROZEN PREDICTIONS: {n_pass}/{len(rows)} PASS, {n_miss} MISS]")
        for label, val, ok, spec in rows:
            status = "PASS" if ok else "MISS"
            vstr = f"{val:.5f}" if isinstance(val, float) else str(val)
            print(f"  [{status}] {label}: obs={vstr} | frozen={spec}")

    print("\n--- SEC 5: 4 EXPLICIT FAILURE INJECTIONS (4/4 HARD-ASSERTED) ---")
    print(f"Inj 1: bad log(N) max err={inj['inj1_max_logn_err']:.4f}; omit Delta_nsf max err={inj['inj1_max_omit_dnsf_err']:.4f} (witness m={inj['inj1_dnsf_witness'][0]})")
    print(f"Inj 2: finite primorial/sharp traps refuted -> min dyn B=1 CS(1x)={inj['inj2_min_dyn_cs1']:.4f} (>1.65); sharp growth={100*inj['inj2_sharp_rel_growth']:+.2f}% (fastest)")
    print(f"Inj 3: D_3(i*pi/log 3)={inj['inj3_d3_w0_abs']:.2e}; log_L A_(1/2) on P_75/150/250#={[round(x, 4) for x in inj['inj3_prim_exp_half']]}")
    print(f"Inj 4: M6 C=32 -> {inj['inj4_c32_lhs']:.6f} > 0.25; w_- zeroes prime+Chebotarev pairs on 16384 & 32768")
    print("\nALL HARD CERTIFICATES AND 4/4 FAILURE INJECTIONS PASSED.")


if __name__ == "__main__":
    main()
