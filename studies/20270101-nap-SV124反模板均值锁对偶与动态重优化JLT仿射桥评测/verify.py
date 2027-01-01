#!/usr/bin/env python3
"""
Self-Contained Verification Certificate:
SV-124 Anti-Template Offense, Mean-Lock Duality, Dynamic Reopt Convex QP,
Exact Integer Farkas Cliff, and O_JLT(2^k; Z_c) Parity-Phase Obstructions.

Pure Python 3 standard library only, deterministic, offline, Zero-PII,
no wall-clock timing assertions.
Run: py -3 -E -S -B -X utf8 verify.py
Author: nap
"""
import math
from collections import defaultdict
from fractions import Fraction
from operator import mul


# =============================================================================
# 0. Elementary Arithmetic, S_3 Modular/Artin Forms, Option-B Z_c & Carries
# =============================================================================

def linear_sieve(limit):
    spf = [0] * (limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if i % p == 0:
                break
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    pmin = [limit + 1] * (limit + 1)
    is_prime = [False] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for p in primes:
        is_prime[p] = True
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        pmin[n] = p
        lam[n] = -lam[m]
        omega[n] = omega[m] + 1
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return spf, mu, lam, omega, pmin, primes, is_prime


def sqf_prime_factors(n, spf):
    ps = []
    t = n
    while t > 1:
        p = spf[t]
        ps.append(p)
        t //= p
    return ps


def kronecker_symbol(a, n):
    """Exact Kronecker symbol (a/n) for integer a and integer n > 0."""
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    res = 1
    tz = 0
    while (n & 1) == 0:
        n >>= 1
        tz += 1
    if tz > 0:
        if (a & 1) == 0:
            return 0
        if (tz & 1) == 1 and (a & 7) in (3, 5):
            res = -res
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi_small(n, D):
    if D == -4:
        r = n & 3
        return 1 if r == 1 else (-1 if r == 3 else 0)
    if D == -8:
        r = n & 7
        return 1 if r in (1, 3) else (-1 if r in (5, 7) else 0)
    if D == 8:
        r = n & 7
        return 1 if r in (1, 7) else (-1 if r in (3, 5) else 0)
    if D == -3:
        r = n % 3
        return 1 if r == 1 else (-1 if r == 2 else 0)
    if D == 5:
        r = n % 5
        return 1 if r in (1, 4) else (-1 if r in (2, 3) else 0)
    if D == -7:
        r = n % 7
        return 1 if r in (1, 2, 4) else (-1 if r in (3, 5, 6) else 0)
    raise ValueError(D)


def build_a23_euler_pentagonal(limit):
    """Exact coefficients of eta(z)*eta(23z) directly via Euler pentagonal series."""
    pent1 = []
    m = 0
    while True:
        e1 = m * (3 * m - 1) // 2
        e2 = m * (3 * m + 1) // 2
        if e1 > limit and e2 > limit:
            break
        s = -1 if (m & 1) else 1
        if e1 <= limit:
            pent1.append((e1, s))
        if m > 0 and e2 <= limit:
            pent1.append((e2, s))
        m += 1
    pent23 = [(23 * e, s) for e, s in pent1 if 23 * e <= limit]
    a23 = [0] * (limit + 1)
    for e1, s1 in pent1:
        base = 1 + e1
        for e2, s2 in pent23:
            idx = base + e2
            if idx <= limit:
                a23[idx] += s1 * s2
    return a23


def build_a108_full_artin(limit, spf, primes):
    """Exact Artin L-function coefficients of the 2D S_3 rep for Q(2^(1/3)) (level 108)."""
    ap = {}
    for p in primes:
        if p in (2, 3):
            ap[p] = 0
        elif p % 3 == 2:
            if p <= 500:
                roots = sum(1 for x in range(p) if (x * x * x - 2) % p == 0)
                assert roots == 1
            ap[p] = 0
        else:
            val = 2 if pow(2, (p - 1) // 3, p) == 1 else -1
            if p <= 1000:
                roots = sum(1 for x in range(p) if (x * x * x - 2) % p == 0)
                assert roots - 1 == val
            ap[p] = val
    a_sf = [0] * (limit + 1)
    a_full = [0] * (limit + 1)
    a_sf[1] = 1
    a_full[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        if m % p != 0:
            a_sf[n] = a_sf[m] * ap[p]
            a_full[n] = a_full[m] * ap[p]
        else:
            a_sf[n] = 0
            rest = m
            k = 1
            while rest % p == 0:
                rest //= p
                k += 1
            chi_p = 0 if p in (2, 3) else kronecker_symbol(-3, p)
            c0, c1 = 1, ap[p]
            for _ in range(2, k + 1):
                c0, c1 = c1, ap[p] * c1 - chi_p * c0
            a_full[n] = a_full[rest] * c1
    return a_sf, a_full


def digit_sum_base(n, base):
    s = 0
    while n > 0:
        n, r = divmod(n, base)
        s += r
    return s


def carry_count_direct(a, b, base):
    carries = 0
    c = 0
    while a > 0 or b > 0 or c > 0:
        s = (a % base) + (b % base) + c
        if s >= base:
            c = 1
            carries += 1
        else:
            c = 0
        a //= base
        b //= base
    return carries


def v_p(n, p):
    if n == 0:
        return 999
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def euclid_convergent(a, c):
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    x, y = a, c
    steps = 0
    max_q = 0
    while y != 0:
        q, r = divmod(x, y)
        if steps >= 1 and q > max_q:
            max_q = q
        p_m2, p_m1 = p_m1, q * p_m1 + p_m2
        q_m2, q_m1 = q_m1, q * q_m1 + q_m2
        x, y = y, r
        steps += 1
    assert p_m1 == a and q_m1 == c
    return steps - 1, max_q, p_m2, q_m2


def mu_trial(k):
    res = 1
    p = 2
    while p * p <= k:
        if k % p == 0:
            k //= p
            if k % p == 0:
                return 0
            res = -res
        p += 1 if p == 2 else 2
    if k > 1:
        res = -res
    return res


def eval_direct_divisor_weights(n):
    ln = math.log(n)
    z0 = mt = za2 = 0.0
    d = 1
    while d * d <= n:
        if n % d == 0:
            for div in (d, n // d) if d * d != n else (d,):
                sig = math.log(div) / ln
                mc = float(mu_trial(n // div))
                if sig < 0.5 - 1e-14:
                    z0 += sig * mc
                    mt += mc
                elif abs(sig - 0.5) <= 1e-14:
                    z0 += 0.5 * sig * mc
                    mt += 0.5 * mc
                if sig < (1.0 / 3.0) - 1e-14:
                    za2 -= mc
                elif abs(sig - 1.0 / 3.0) <= 1e-14:
                    za2 -= 0.5 * mc
        d += 1
    return z0, mt, za2


def build_option_b_tables(limit, spf, mu):
    Z0 = [0.0] * (limit + 1)
    mt = [0.0] * (limit + 1)
    Za2 = [0.0] * (limit + 1)
    p3b = [False] * (limit + 1)
    p3u = [False] * (limit + 1)
    p4b = [False] * (limit + 1)
    p4u = [False] * (limit + 1)
    for n in range(2, limit + 1):
        if mu[n] == 0:
            continue
        ps = sqf_prime_factors(n, spf)
        r = len(ps)
        ln = math.log(n)
        xs = [math.log(p) / ln for p in ps]
        if r == 3:
            if max(xs) < 0.5:
                p3b[n] = True
            else:
                p3u[n] = True
        elif r == 4:
            if max(xs) < 0.5:
                p4b[n] = True
            else:
                p4u[n] = True
        subs = [(0.0, 0)]
        for x in xs:
            subs.extend([(s + x, k + 1) for s, k in subs])
        z0 = m_t = za2 = 0.0
        for sig, k in subs:
            mc = 1.0 if ((r - k) & 1) == 0 else -1.0
            if sig < 0.5 - 1e-14:
                z0 += sig * mc
                m_t += mc
            if sig < (1.0 / 3.0) - 1e-14:
                za2 -= mc
        Z0[n] = z0
        mt[n] = m_t
        Za2[n] = za2
    return Z0, mt, Za2, p3b, p3u, p4b, p4u


def eval_Zc_character_mimic(n, spf, mu, c, ch_fn):
    if mu[n] == 0:
        return 0.0
    cn = ch_fn(n)
    if cn == 0:
        return 0.0
    ps = sqf_prime_factors(n, spf)
    ln = math.log(n)
    xs = [math.log(p) / ln for p in ps]
    subs = [(0.0, 1)]
    for p, x in zip(ps, xs):
        cp = ch_fn(p)
        subs.extend([(s + x, ch * cp) for s, ch in subs])
    return cn * sum((s - c) * ch for s, ch in subs if s < 0.5 - 1e-14)


def enum_triples(N, j_list, mu, pmin, y_rough=2, full_A=False, enforce_muA=True, enforce_muJ=False):
    A_lo = 2 if full_A else N // 3
    A_hi = N - 2 if full_A else (2 * N) // 3
    Js = [j for j in j_list if math.gcd(j, N) == 1 and ((not enforce_muJ) or mu[j] != 0)]
    out = []
    for J in Js:
        C_lo = max(2, (N - A_hi + J - 1) // J)
        C_hi = (N - A_lo) // J
        for C in range(C_lo, C_hi + 1):
            if C % J == 0 or mu[C] == 0 or pmin[C] <= y_rough:
                continue
            A = N - J * C
            if A < A_lo or A > A_hi or pmin[A] <= y_rough:
                continue
            if enforce_muA and mu[A] == 0:
                continue
            if math.gcd(A, C) != 1 or math.gcd(A, J) != 1:
                continue
            if math.gcd(A, N) != 1 or math.gcd(C, N) != 1:
                continue
            out.append((A, J, C))
    return Js, out


def det_exact_fraction(mat):
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for j in range(col, n):
                    A[r][j] -= fac * A[col][j]
    return det


# =============================================================================
# 1. Solvers: Dykstra Projections (LP & Box), Spectral Projected Gradient QP,
#    and Phase-I Tableau Simplex (Exact Farkas Dual Extraction)
# =============================================================================

def dykstra_lp_feasibility(rows, rhs, n_vars, max_iter=1500, tol=1e-8):
    m_raw = len(rows)
    if m_raw == 0:
        return "FEASIBLE", 0.0, 1.0, 1.0, [1.0] * n_vars, 0

    keep_rows = []
    keep_b = []
    L = []
    cols = [[] for _ in range(n_vars)]
    for i in range(m_raw):
        row = rows[i]
        nrm = math.sqrt(sum(v * v for v in row.values()))
        if nrm == 0.0:
            if abs(rhs[i]) > 1e-12:
                return "INFEASIBLE", abs(rhs[i]), 0.0, 0.0, [], 0
            continue
        inv = 1.0 / nrm
        items = [(j, v * inv) for j, v in row.items() if v != 0.0]
        bi = rhs[i] * inv
        m_cur = len(keep_rows)
        g = [0.0] * m_cur
        for j, v in items:
            for r_id, rv in cols[j]:
                g[r_id] += v * rv
        z = [0.0] * m_cur
        for r_i in range(m_cur):
            Li = L[r_i]
            s = g[r_i]
            for k in range(r_i):
                s -= Li[k] * z[k]
            z[r_i] = s / Li[r_i]
        diag = 1.0 - sum(zk * zk for zk in z)
        if diag > 1e-11:
            L.append(z + [math.sqrt(diag)])
            r_id = m_cur
            keep_rows.append(items)
            keep_b.append(bi)
            for j, v in items:
                cols[j].append((r_id, v))

    m = len(keep_rows)
    LT = [[L[k][i] for k in range(i + 1, m)] for i in range(m)]
    inv_diag = [1.0 / L[i][i] for i in range(m)]

    def proj_affine(x):
        res = [0.0] * m
        for i in range(m):
            s = -keep_b[i]
            for j, v in keep_rows[i]:
                s += v * x[j]
            res[i] = s
        y = [0.0] * m
        for i in range(m):
            y[i] = (res[i] - sum(map(mul, L[i][:i], y[:i]))) * inv_diag[i] if i else res[0] * inv_diag[0]
        lam = [0.0] * m
        for i in range(m - 1, -1, -1):
            lam[i] = (y[i] - sum(map(mul, LT[i], lam[i + 1:]))) * inv_diag[i] if i < m - 1 else y[i] * inv_diag[i]
        out = x[:]
        for i in range(m):
            li = lam[i]
            if li != 0.0:
                for j, v in keep_rows[i]:
                    out[j] -= li * v
        return out

    x = [1.0] * n_vars
    p_pos = [0.0] * n_vars
    for it in range(max_iter):
        y = proj_affine(x)
        x_new = [0.0] * n_vars
        for j in range(n_vars):
            t = y[j] + p_pos[j]
            if t > 0.0:
                x_new[j] = t
                p_pos[j] = 0.0
            else:
                x_new[j] = 0.0
                p_pos[j] = t
        x = x_new
        if it % 20 == 19 or it == max_iter - 1:
            max_err = max(
                abs(sum(v * x[j] for j, v in rows[i].items()) - rhs[i])
                for i in range(m_raw)
            )
            if max_err < tol:
                return "FEASIBLE", max_err, min(x), max(x), x, it + 1
    max_err = max(
        abs(sum(v * x[j] for j, v in rows[i].items()) - rhs[i])
        for i in range(m_raw)
    )
    status = "FEASIBLE" if max_err < 1e-5 else "NOT_CONVERGED"
    return status, max_err, min(x), max(x), x, max_iter


def cholesky_factor(M_mat):
    m = len(M_mat)
    L = [[0.0] * m for _ in range(m)]
    for i in range(m):
        Mi = M_mat[i]
        Li = L[i]
        for j in range(i):
            Lj = L[j]
            s = Mi[j]
            for k in range(j):
                s -= Li[k] * Lj[k]
            Li[j] = s / Lj[j]
        s = Mi[i]
        for k in range(i):
            s -= Li[k] * Li[k]
        Li[i] = math.sqrt(max(s, 1e-15))
    LT = [[L[k][i] for k in range(i + 1, m)] for i in range(m)]
    inv_diag = [1.0 / L[i][i] for i in range(m)]
    return L, LT, inv_diag


def cholesky_solve(chol_pack, rhs):
    L, LT, inv_diag = chol_pack
    m = len(rhs)
    y = [0.0] * m
    for i in range(m):
        y[i] = (rhs[i] - sum(map(mul, L[i][:i], y[:i]))) * inv_diag[i] if i else rhs[0] * inv_diag[0]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        x[i] = (y[i] - sum(map(mul, LT[i], x[i + 1:]))) * inv_diag[i] if i < m - 1 else y[i] * inv_diag[i]
    return x


class DykstraBoxProjector:
    """Dykstra alternating projections onto {A w = b} cap [0, M]^n.
    Uses exact affine-subspace simplification P_aff(x - A^T y) = P_aff(x) = x + A^T d_0,
    maintaining y_eq += d_0 for exact dual multiplier recovery."""
    def __init__(self, rows, rhs, n_vars, M_cap):
        self.m = len(rows)
        self.n = n_vars
        self.M = M_cap
        self.rows = rows
        self.rhs = rhs
        self.row_items = [list(r.items()) for r in rows]
        G = [[0.0] * self.m for _ in range(self.m)]
        for i in range(self.m):
            ri = rows[i]
            for j in range(i, self.m):
                rj = rows[j]
                if len(ri) <= len(rj):
                    s = sum(v * rj[k] for k, v in ri.items() if k in rj)
                else:
                    s = sum(v * ri[k] for k, v in rj.items() if k in ri)
                G[i][j] = G[j][i] = s
            G[i][i] += 1e-13
        self.chol = cholesky_factor(G)

    def project(self, v, max_iter=60, tol=1e-8):
        m, n, M = self.m, self.n, self.M
        row_items, rhs = self.row_items, self.rhs
        chol = self.chol
        x = v[:]
        y_eq = [0.0] * m
        p_box = [0.0] * n
        chk_thresh = tol * 50.0
        for _ in range(max_iter):
            res = [0.0] * m
            for i in range(m):
                s = rhs[i]
                for k, val in row_items[i]:
                    s -= val * x[k]
                res[i] = s
            d0 = cholesky_solve(chol, res)
            x1 = x[:]
            for i in range(m):
                di = d0[i]
                if di != 0.0:
                    y_eq[i] += di
                    for k, val in row_items[i]:
                        x1[k] += di * val
            max_diff = 0.0
            for k in range(n):
                t = x1[k] + p_box[k]
                xk = 0.0 if t <= 0.0 else (M if t >= M else t)
                p_box[k] = t - xk
                d = abs(xk - x[k])
                if d > max_diff:
                    max_diff = d
                x[k] = xk
            if max_diff < chk_thresh:
                aerr = 0.0
                for i in range(m):
                    s = -rhs[i]
                    for k, val in row_items[i]:
                        s += val * x[k]
                    a = abs(s)
                    if a > aerr:
                        aerr = a
                if aerr < tol and max_diff < tol * 10.0:
                    break
        return x, y_eq


def solve_spg_qp(proj, fiber_rows, n_vars, max_iter=45, inner_it=30):
    """Barzilai-Borwein Spectral Projected Gradient + exact zero-regularization convex duality LB."""
    f_items = [list(r.items()) for r in fiber_rows]

    def eval_fg(w):
        Lw = [sum(v * w[j] for j, v in r) for r in f_items]
        phi = sum(r * r for r in Lw)
        g = [0.0] * n_vars
        for idx, r in enumerate(f_items):
            yr = Lw[idx]
            if yr != 0.0:
                for j, v in r:
                    g[j] += v * yr
        return phi, g

    w, _ = proj.project([1.0] * n_vars, max_iter=120, tol=1e-9)
    phi, g = eval_fg(w)
    Lg = [sum(v * g[j] for j, v in r) for r in f_items]
    denom = sum(r * r for r in Lg)
    alpha = min(max((sum(gi * gi for gi in g) / denom) if denom > 1e-15 else 1.0, 1e-6), 1e3)
    best_phi, best_w = phi, w[:]
    for _ in range(max_iter):
        v = [w[j] - alpha * g[j] for j in range(n_vars)]
        w_tr, _ = proj.project(v, max_iter=inner_it, tol=1e-6)
        d = [w_tr[j] - w[j] for j in range(n_vars)]
        gd = sum(g[j] * d[j] for j in range(n_vars))
        if gd >= -1e-13:
            break
        Ld = [sum(v * d[j] for j, v in r) for r in f_items]
        dHd = sum(r * r for r in Ld)
        lam = 1.0 if dHd <= 1e-15 else min(1.0, max(0.0, -gd / dHd))
        w_new = [w[j] + lam * d[j] for j in range(n_vars)]
        phi_new, g_new = eval_fg(w_new)
        if phi_new < best_phi:
            best_phi, best_w = phi_new, w_new[:]
        s = [w_new[j] - w[j] for j in range(n_vars)]
        y = [g_new[j] - g[j] for j in range(n_vars)]
        sy = sum(s[j] * y[j] for j in range(n_vars))
        ss = sum(s[j] * s[j] for j in range(n_vars))
        if sy > 1e-15:
            alpha = min(max(ss / sy, 1e-6), 1e4)
        w, phi, g = w_new, phi_new, g_new
        if best_phi < 1e-9:
            break

    w_pol, _ = proj.project(best_w, max_iter=180, tol=1e-10)
    phi_pol, g_pol = eval_fg(w_pol)
    aerr = max(abs(sum(v * w_pol[j] for j, v in proj.row_items[i]) - proj.rhs[i]) for i in range(proj.m))
    eta = 1.0 / max(1.0, math.sqrt(sum(gi * gi for gi in g_pol)))
    _, y_eq = proj.project([w_pol[j] - eta * g_pol[j] for j in range(n_vars)], max_iter=200, tol=1e-10)
    y_d = [yi / eta for yi in y_eq]
    ATy = [0.0] * n_vars
    for i in range(proj.m):
        yi = y_d[i]
        if yi != 0.0:
            for k, val in proj.row_items[i]:
                ATy[k] += yi * val
    dual_half = sum(y_d[i] * proj.rhs[i] for i in range(proj.m)) - 0.5 * phi_pol
    for j in range(n_vars):
        s = ATy[j] - g_pol[j]
        if s > 0.0:
            dual_half -= proj.M * s
    lb = max(0.0, 2.0 * dual_half)
    return aerr, phi_pol, lb, w_pol


def phase1_simplex_feasibility(A_rows, b_rhs):
    """Phase-I Tableau Simplex for {w >= 0, A w = b} with exact Farkas dual extraction."""
    m = len(A_rows)
    n = len(A_rows[0])
    signs = [1.0 if b_rhs[i] >= 0.0 else -1.0 for i in range(m)]
    A = [[signs[i] * A_rows[i][j] for j in range(n)] for i in range(m)]
    b = [signs[i] * b_rhs[i] for i in range(m)]
    tot_cols = n + m
    tab = []
    for i in range(m):
        row = A[i][:] + [0.0] * m + [b[i]]
        row[n + i] = 1.0
        tab.append(row)
    obj = [-sum(A[i][j] for i in range(m)) for j in range(n)] + [0.0] * m + [-sum(b)]
    basis = [n + i for i in range(m)]

    for _ in range(5000):
        ent = -1
        best_rc = -1e-11
        for j in range(tot_cols):
            if obj[j] < best_rc:
                best_rc = obj[j]
                ent = j
        if ent == -1:
            break
        leave = -1
        best_rat = 1e300
        for i in range(m):
            a_ie = tab[i][ent]
            if a_ie > 1e-11:
                rat = tab[i][tot_cols] / a_ie
                if rat < best_rat - 1e-13 or (abs(rat - best_rat) <= 1e-13 and basis[i] < basis[leave]):
                    best_rat = rat
                    leave = i
        if leave == -1:
            break
        inv = 1.0 / tab[leave][ent]
        row_l = tab[leave]
        for j in range(tot_cols + 1):
            row_l[j] *= inv
        for i in range(m):
            if i != leave:
                f = tab[i][ent]
                if f != 0.0:
                    ri = tab[i]
                    for j in range(tot_cols + 1):
                        ri[j] -= f * row_l[j]
        f = obj[ent]
        if f != 0.0:
            for j in range(tot_cols + 1):
                obj[j] -= f * row_l[j]
        basis[leave] = ent

    opt_val = -obj[tot_cols]
    if opt_val <= 1e-7:
        w = [0.0] * n
        for i in range(m):
            if basis[i] < n:
                w[basis[i]] = max(0.0, tab[i][tot_cols])
        err = max(abs(sum(A_rows[i][j] * w[j] for j in range(n)) - b_rhs[i]) for i in range(m))
        return "FEASIBLE", err, max(w), None, 0.0, 0.0
    u = [(obj[n + i] - 1.0) * signs[i] for i in range(m)]
    ub = sum(u[i] * b_rhs[i] for i in range(m))
    min_uA = min(sum(u[i] * A_rows[i][j] for i in range(m)) for j in range(n))
    return "INFEASIBLE_FARKAS", 0.0, 0.0, u, ub, min_uA


# =============================================================================
# MAIN VERIFICATION SUITES (8 AUDITED SUITES)
# =============================================================================

def main():
    LIMIT = 105000
    OPTB_LIMIT = 70000
    spf, mu, lam, omega, pmin, primes, is_p = linear_sieve(LIMIT)
    a23 = build_a23_euler_pentagonal(LIMIT)
    a108_sf, a108_full = build_a108_full_artin(LIMIT, spf, primes)
    D_S3 = [0] + [
        a23[n] * a23[n] - a23[n] - kronecker_symbol(-23, n) - 1
        for n in range(1, LIMIT + 1)
    ]
    D_S3_sq = [v * v for v in D_S3]
    Z0, mt, Za2, p3b, p3u, p4b, p4u = build_option_b_tables(OPTB_LIMIT, spf, mu)
    Z1 = [Z0[i] - mt[i] for i in range(OPTB_LIMIT + 1)]
    Z05 = [Z0[i] - 0.5 * mt[i] for i in range(OPTB_LIMIT + 1)]
    Z094 = [Z0[i] - 0.94 * mt[i] for i in range(OPTB_LIMIT + 1)]

    print("=" * 82)
    print("AUDITED VERIFICATION: SV-124 ANTI-TEMPLATE OFFENSE, REOPT QP & O_JLT(2^k; Z_c)")
    print("=" * 82)

    # -------------------------------------------------------------------------
    # SUITE 1: Mean-Lock Duality, q=1 mod 4 Sign Flip, P_6# Odd D, Non-Sqf Split
    # -------------------------------------------------------------------------
    print("\n[SUITE 1] Mean-Lock Duality: Exact Sign Flip, P_6# Odd Mimics & Non-Squarefree Split")
    ml_cases = [
        ("2q q=3m4 (20014)", 20014, -10007, 5, 19, -1),
        ("2q q=1m4 (20018)", 20018, +10009, 5, 19, +1),
        ("2^14 (16384)",     16384, -4,     5, 19, -1),
        ("4*M_odd (20020)",  20020, -4,    17, 31, -1),
        ("P_6# D=-3",        30030, -3,    17, 31, -1),
        ("P_6# D=-7",        30030, -7,    17, 31, -1),
        ("P_6# D=-11",       30030, -11,   17, 31, -1),
        ("P_6# D=-15015",    30030, -15015, 17, 31, -1),
    ]
    for label, N, disc, J_lo, J_hi, exp_sgn in ml_cases:
        j_sub = [p for p in primes if J_lo <= p <= J_hi]
        _, trs = enum_triples(N, j_sub, mu, pmin, y_rough=2)
        assert len(trs) > 0
        s_phi = s_t = s_wm = s_ad = 0
        for A, J, C in trs:
            phi = a23[A] * a23[C] + (A % 17) - (C % 11)
            v = mu[A] * mu[J * C]
            assert v == -mu[A] * mu[C]
            wm = 1 - lam[A] * lam[J * C]
            ad = kronecker_symbol(disc, A) * kronecker_symbol(disc, J * C)
            assert ad == exp_sgn
            s_phi += phi
            s_t += phi * v
            s_wm += wm * phi * v
            s_ad += phi * ad
        assert (s_wm - s_t) == -s_phi and s_ad == exp_sgn * s_phi
        tag = "S_aD == Delta_{w_-}" if exp_sgn == -1 else "S_aD == +sum(Phi) == -Delta_{w_-}"
        print(f"  1.1 {label:18s} |B|={len(trs):4d} | prod={exp_sgn:+d} | {tag}")

    for q in (13, 17, 29, 37, 10009):
        N = 2 * q
        for A in range(1, N, 2):
            if math.gcd(A, q) == 1:
                assert kronecker_symbol(q, A) * kronecker_symbol(q, N - A) == 1
                assert kronecker_symbol(-4, A) * kronecker_symbol(-4, N - A) == 1
                assert kronecker_symbol(-4 * q, A) * kronecker_symbol(-4 * q, N - A) == 1
    # Relaxing mu^2(AJC)=1: even 2|A, J=2 break & non-squarefree split at N=1000
    assert 6 + 2 * 47 == 100 and kronecker_symbol(-4, 6) * kronecker_symbol(-4, 94) == 0
    nsqf_tr = [
        (1000 - J * C, J, C)
        for J in (3, 7, 11, 13)
        for C in range(3, 1000 // J, 2)
        if 1000 - J * C > 1 and ((1000 - J * C) & 1) == 1
        and math.gcd(1000 - J * C, C) == 1 and math.gcd(1000 - J * C, J) == 1 and math.gcd(C, J) == 1
    ]
    s_all = len(nsqf_tr)
    s_sqf = sum(1 for A, J, C in nsqf_tr if mu[A] and mu[J * C])
    d_wlam_mu = sum((-lam[A] * lam[J * C]) * mu[A] * mu[J * C] for A, J, C in nsqf_tr)
    d_wlam_lam = sum((-lam[A] * lam[J * C]) * lam[A] * lam[J * C] for A, J, C in nsqf_tr)
    s_ad_nsqf = sum(
        (mu[A] * mu[A] * chi_small(A, -4)) * (mu[J * C] * mu[J * C] * chi_small(J * C, -4))
        for A, J, C in nsqf_tr
    )
    assert s_all == 195 and s_sqf == 156
    assert d_wlam_mu == s_ad_nsqf == -156 != d_wlam_lam == -195
    print(f"  1.2 Non-sqf split (N=1000): Delta(w_lam,mu)=S_aD={s_ad_nsqf} != Delta(w_lam,lam)={d_wlam_lam}; "
          f"q=1m4 no -1 mod-4q mimic; 6+2*47=100 -> a_-4=0.")

    # -------------------------------------------------------------------------
    # SUITE 2: Non-Abelian S_3 (a_{23}, a_{108} J=3 Break), f_{na,D}^{(full)}, D_{S3}
    # -------------------------------------------------------------------------
    print("\n[SUITE 2] Non-Abelian S_3 Forms: a_{23}/a_{108}, J=3 Counterexample & D_{S3} Moments")
    for p in primes:
        if p > 1000:
            break
        if p == 23:
            assert a23[23] == 1
            continue
        roots = sum(1 for x in range(p) if (x * x * x - x - 1) % p == 0)
        assert a23[p] == roots - 1
        if p * p <= LIMIT:
            assert a23[p * p] == a23[p] * a23[p] - kronecker_symbol(-23, p)
    for m in range(1, 150):
        for n in range(1, 150):
            if math.gcd(m, n) == 1 and m * n <= LIMIT:
                assert a23[m * n] == a23[m] * a23[n]

    non_sqf_nz = sum(1 for n in range(1, 30000) if a108_full[n] != 0 and mu[n] == 0)
    for n in range(1, 30000):
        if a108_full[n] != 0:
            assert n % 3 == 1 and (n & 1) == 1
    assert non_sqf_nz == 244 and a108_full[25] == 1
    # Explicit J=3 counterexample on N = 2^8 = 256, plus counts on 16384 and 20014
    assert 127 + 3 * 43 == 256 and a108_sf[127] * a108_sf[43] == 4
    ce_16384 = sum(
        1 for A, J, C in enum_triples(16384, [3], mu, pmin, y_rough=2)[1]
        if a108_sf[A] * a108_sf[C] != 0
    )
    ce_20014 = sum(
        1 for A, J, C in enum_triples(20014, [3], mu, pmin, y_rough=2)[1]
        if a108_sf[A] * a108_sf[C] != 0
    )
    assert ce_16384 == 87 and ce_20014 == 105
    # Exact vanishing when 3 nmid J (even on non-squarefree A, C!)
    for N_ok in (256, 16384, 20014):
        for J in (5, 7, 11, 13):
            for C in range(1, N_ok // J):
                assert a108_full[N_ok - J * C] * a108_full[C] == 0
    print(f"  2.1 a_108(A)a_108(C)==0 on N=1 mod 3 holds iff 3 nmid J: J=3 counterexamples "
          f"N=256 (127,3,43)->4, N=16384 ({ce_16384}), N=20014 ({ce_20014}); 3 nmid J exact 0 (incl. {non_sqf_nz} non-sqf nz).")

    # D_{S3}: D_{S3}(p)==0 (p<=5000, p!=23), signedness D_{S3}(35)==-2, exact 3^k-3, 4*kappa^6, N=346 cex
    cnt_p = 0
    for p in primes:
        if p > 5000:
            break
        if p == 23:
            assert D_S3[23] == -1
        else:
            assert D_S3[p] == 0
            cnt_p += 1
    assert cnt_p == 668 and D_S3[35] == -2 and D_S3[1] == -2 and D_S3_sq[1] == 4
    s3_classes = [(2, 1, Fraction(1, 6)), (-1, 1, Fraction(1, 3)), (0, -1, Fraction(1, 2))]
    dist = {(1, 1): Fraction(1, 1)}
    for k in range(1, 7):
        nxt = defaultdict(Fraction)
        for (aa, cc), pr in dist.items():
            for ap_v, cp_v, pp in s3_classes:
                nxt[(aa * ap_v, cc * cp_v)] += pr * pp
        dist = nxt
        exp_sq = sum(pr * ((av * av - av - cv - 1) ** 2) for (av, cv), pr in dist.items())
        assert exp_sq == Fraction(3 ** k - 3, 1)
    for kappa in (0.1, 0.05, 0.01):
        lp = math.log(1.0 / kappa)
        mm = sum(math.exp(-lp) * (lp ** k) / math.factorial(k) * (3 ** k - 3) for k in range(1, 95))
        ma = sum(math.exp(-lp) * ((-lp) ** k) / math.factorial(k) * (3 ** k - 3) for k in range(1, 95))
        assert abs(mm - (kappa ** -2 - 3.0 + 2.0 * kappa)) < 1e-10
        assert abs(ma - (kappa ** 4 - 3.0 * kappa ** 2 + 2.0 * kappa)) < 1e-12
    # Counterexample N = 346 = 23 + 17*19 on R(N^(1/3)) (requires N > 23^3 = 12167)
    assert 23 + 17 * 19 == 346 and min(pmin[23], pmin[323]) > 346 ** (1.0 / 3.0)
    assert (1 - lam[23] * lam[323]) * D_S3_sq[23] * D_S3_sq[323] == 8

    # Full-support non-abelian mimic (multiplicative on squarefrees) exact 100% L^1 saturation
    eps23 = [0] * (LIMIT + 1)
    eps23[1] = 1
    for n in range(2, LIMIT + 1):
        p = spf[n]
        m = n // p
        if m % p != 0:
            eps23[n] = eps23[m] * (1 if a23[p] > 0 else (-1 if a23[p] < 0 else 1))
    assert eps23[9] == 0  # Multiplicative on squarefrees (NOT completely multiplicative!)
    for N, disc, J_lo, J_hi, exp_sgn in [
        (20014, -10007, 5, 19, -1), (20018, 10009, 5, 19, +1),
        (16384, -4, 5, 19, -1), (30030, -3, 17, 31, -1),
    ]:
        _, tr = enum_triples(N, [p for p in primes if J_lo <= p <= J_hi], mu, pmin, y_rough=2)
        for A, J, C in tr:
            if a23[A] and a23[C]:
                fA = kronecker_symbol(disc, A) * eps23[A]
                fJC = kronecker_symbol(disc, J * C) * eps23[J * C]
                assert a23[A] * a23[C] * fA * fJC == exp_sgn * eps23[J] * abs(a23[A]) * abs(a23[C])
    print(f"  2.2 D_S3(p)==0 ({cnt_p} primes), signed D_S3(35)=-2, exact E[D_S3(P_k)^2]=3^k-3 (k=1..6), "
          f"4*kappa^6, N=346->8 (needs N>23^3=12167), and f_na^(full) 100% L^1 saturation verified.")

    # -------------------------------------------------------------------------
    # SUITE 3: 2-Adic Carry Law, E_carry^(3), & Dykstra PIN_B_N = 1 Reopt
    # -------------------------------------------------------------------------
    print("\n[SUITE 3] 2-Adic Carry Law, E_carry^(3) & Independent Dykstra PIN_B_N=1 Reopt")
    for k in range(2, 14):
        Nk = 1 << k
        for A in range(1, Nk):
            c_dir = carry_count_direct(A, Nk - A, 2)
            assert c_dir == k - v_p(A, 2)
            if (A & 1) == 1:
                assert c_dir == k
            else:
                assert c_dir < k
        assert carry_count_direct(1 << (k - 1), 1 << (k - 1), 2) == 1
    for N_chk in (2038, 2310, 4096, 1001):
        for base in (2, 3, 5, 6):
            br = base * base
            n_mod = N_chk % br
            for A in range(1, min(N_chk, 400)):
                assert (1 if (A % br) + ((N_chk - A) % br) >= br else 0) == (1 if (A % br) > n_mod else 0)
    # Hensel 2-adic lock on N = 2^12
    for A in range(3, 4096, 2):
        B = 4096 - A
        if min(v_p(A - 1, 2), v_p(B + 1, 2)) < 12:
            assert v_p(A - 1, 2) == v_p(B + 1, 2)

    # E_carry^(3) separation (using valid odd mimic D=-3 on P_6#=30030)
    ec_summary = []
    for label, N, disc, J_lo, J_hi in [
        ("20014", 20014, -10007, 5, 17),
        ("100046", 100046, -50023, 7, 17),
        ("65536", 65536, -4, 5, 17),
        ("30030(-3)", 30030, -3, 17, 29),
    ]:
        _, trs = enum_triples(N, [p for p in primes if J_lo <= p <= J_hi], mu, pmin, y_rough=2)
        B = len(trs)
        s_t = s_w = s_a = 0
        ft, fw, fa = defaultdict(int), defaultdict(int), defaultdict(int)
        for A, J, C in trs:
            k3 = carry_count_direct(A, J * C, 3)
            s3C = digit_sum_base(C, 3)
            d3 = (digit_sum_base(J * C, 3) - digit_sum_base(J, 3) - s3C) & 1
            phi = -1 if ((k3 + s3C) & 1) else 1
            v = -mu[A] * mu[C]
            va = kronecker_symbol(disc, A) * kronecker_symbol(disc, J * C)
            s_t += phi * v
            s_w += phi * (1 - v) * v
            s_a += phi * va
            ft[(k3, d3)] += v
            fw[(k3, d3)] += (1 - v) * v
            fa[(k3, d3)] += va
        assert s_a == (s_w - s_t)
        Et = sum(x * x for x in ft.values()) / B
        Ew = sum(x * x for x in fw.values()) / B
        Ea = sum(x * x for x in fa.values()) / B
        assert Ew / Et > 40.0 and Ea / Et > 35.0
        ec_summary.append(f"{label}:{Ew/Et:.0f}x/{Ea/Et:.0f}x")
    print(f"  3.1 kappa_2(A,2^k-A)=k-v_2(A) (k=2..13), step/Hensel locks, & E_carry^(3) sep ({', '.join(ec_summary)}).")

    # Independent Dykstra PIN_B_N = 1 Reopt on 2038, 2020, 2310, 4096 + r_P(2038)=65 (33 unordered)
    rP_2038_ord = sum(1 for m in range(2, 2037) if is_p[m] and is_p[2038 - m])
    rP_2038_unord = sum(1 for m in range(2, 1020) if is_p[m] and is_p[2038 - m])
    assert rP_2038_ord == 65 and rP_2038_unord == 33
    for N, D_sqrt in [(2038, 45), (2020, 44), (2310, 48), (4096, 64)]:
        half = N // 2
        all_pairs = list(range(2, half + 1))
        allowed = [m for m in all_pairs if not (is_p[m] and is_p[N - m])]
        k3 = {m: carry_count_direct(m, N - m, 3) for m in all_pairs}
        k3_vals = sorted(set(k3.values()))
        P = N ** (1.0 / 7.0)
        J_lo = int(math.floor(P)) + 1
        J_hi = max(J_lo + 4, int(math.floor((4.5 if N == 2310 else 2.5) * P)))
        _, trs = enum_triples(N, [p for p in primes if J_lo <= p <= J_hi], mu, pmin, y_rough=2)
        atom1_pairs = {min(A, J * C) for A, J, C in trs}
        free_list = [m for m in allowed if m not in atom1_pairs]
        f_idx = {m: i for i, m in enumerate(free_list)}
        for mode in ("unord", "exact_ord"):
            rows, rhs = [], []
            for d in range(1, D_sqrt + 1):
                row, rv = {}, 0.0
                for m in all_pairs:
                    c = (1 if m % d == 0 else 0) + (1 if (N - m) % d == 0 and m != N - m else 0)
                    if c and m not in atom1_pairs:
                        rv += c
                        if m in f_idx:
                            row[f_idx[m]] = float(c)
                if row:
                    rows.append(row)
                    rhs.append(rv)
            rp, vp = {}, 0.0
            for m in all_pairs:
                c = (1 if is_p[m] else 0) + (1 if is_p[N - m] and m != N - m else 0)
                if c and m not in atom1_pairs:
                    vp += c
                    if m in f_idx:
                        rp[f_idx[m]] = float(c)
            rows.append(rp)
            rhs.append(vp)
            for b in k3_vals[:-1]:
                row, rv = {}, 0.0
                for m in all_pairs:
                    if k3[m] == b and m not in atom1_pairs:
                        wt = 1.0 if (mode == "unord" or m == N - m) else 2.0
                        rv += wt
                        if m in f_idx:
                            row[f_idx[m]] = wt
                if row:
                    rows.append(row)
                    rhs.append(rv)
            row, rv = {}, 0.0
            for m in all_pairs:
                wt = 1.0 if (mode == "unord" or m == N - m) else 2.0
                v = wt * float(D_S3_sq[m] * D_S3_sq[N - m])
                if v and m not in atom1_pairs:
                    rv += v
                    if m in f_idx:
                        row[f_idx[m]] = v
            if row:
                rows.append(row)
                rhs.append(rv)
            st, err, mn, mx, _, it = dykstra_lp_feasibility(rows, rhs, len(free_list))
            assert st == "FEASIBLE" and err < 1e-7 and mn >= 0.0
            if mode == "exact_ord":
                print(f"  3.2 Dykstra PIN_B_N=1 N={N:4d} (pin={len(atom1_pairs):3d}, free={len(free_list):4d}): "
                      f"FEASIBLE err={err:.2e} w=[{mn:.3f},{mx:.2f}] (it={it})")

    # -------------------------------------------------------------------------
    # SUITE 4: Z_c / Z_{a2}, Parity Projection, Siegel-Zero Flip, Poisson/Cond-8/SL_2,
    #          True Delta_13, det M_4 = -2, Delta_1234, & 2^16 Static Separation
    # -------------------------------------------------------------------------
    print("\n[SUITE 4] Z_c / Z_{a2}, Thm A.2, Siegel-Zero Flip, det M_4=-2, Delta_13/1234 & 2^16 Separation")
    max_z_err = max_optb_err = 0.0
    za2_p3b_hist = defaultdict(int)
    n_sqf = 0
    for n in range(2, OPTB_LIMIT + 1):
        if mu[n] == 0:
            continue
        n_sqf += 1
        ps = sqf_prime_factors(n, spf)
        r = len(ps)
        ln = math.log(n)
        xs = [math.log(p) / ln for p in ps]
        if r == 1:
            max_z_err = max(max_z_err, abs(Z0[n]), abs(mt[n] + 1.0), abs(Za2[n] - 1.0))
        elif r == 2:
            max_z_err = max(max_z_err, abs(Z0[n] + xs[0]), abs(mt[n]))
        elif r == 3:
            if p3u[n]:
                max_z_err = max(max_z_err, abs(Z0[n]), abs(mt[n]))
            else:
                max_z_err = max(max_z_err, abs(Z0[n] - 1.0), abs(mt[n] - 2.0))
                za2_p3b_hist[round(Za2[n])] += 1
        elif r == 4:
            max_z_err = max(max_z_err, abs(mt[n]))
            if p4u[n]:
                max_z_err = max(max_z_err, abs(Z0[n]))
            else:
                max_z_err = max(max_z_err, abs(Z0[n] - min(2.0 * xs[0], 1.0 - 2.0 * xs[3])))
        if n <= 5000:
            subs = [(0.0, 0)]
            for x in xs:
                subs.extend([(s + x, k + 1) for s, k in subs])
            uc = sum((1.0 if (k & 1) == 0 else -1.0) * (1.0 - 0.94 - s) for s, k in subs if s < 0.5 - 1e-14)
            max_optb_err = max(max_optb_err, abs((Z094[n] + uc) - (1.0 if r == 1 else 0.0)))
    assert max_z_err < 1e-14 and max_optb_err < 1e-14
    assert -2 not in za2_p3b_hist and dict(za2_p3b_hist) == {-1: 754, 0: 2229}
    assert abs(eval_direct_divisor_weights(11 * 13 * 17 * 19 * 23)[1] - (-6.0)) < 1e-14
    assert abs(eval_direct_divisor_weights(9)[1] - (-0.5)) < 1e-14

    # Exact Fraction det(M_4) == -2 (independent of x1_bar) & exact 5-class Delta_1234 kernel
    for x1_f in (Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)):
        M4 = [[1, 1, 1, 1], [-1, 1, -1, -1], [0, -x1_f, 1, 0], [1, 0, -2, 0]]
        assert det_exact_fraction(M4) == Fraction(-2)
    x1_f, z4_f = Fraction(26, 100), Fraction(15, 100)
    dm_vec = [Fraction(1), Fraction(1) / (2 * (x1_f + z4_f)), Fraction(1, 2), Fraction(-3, 2), -Fraction(1) / (2 * (x1_f + z4_f))]
    M5 = [[1, 1, 1, 1, 1], [-1, 1, -1, -1, 1], [0, -x1_f, 1, 0, z4_f], [1, 0, -2, 0, 0]]
    assert all(sum(row[i] * dm_vec[i] for i in range(5)) == 0 for row in M5)

    # Thm A.2 y=2 parity projection exact constants (-2/log N on odd, -pi^2/(4 log N) on odd sqf)
    N16 = 65536
    I_odd = [A for A in range(N16 // 3, (2 * N16) // 3 + 1) if (A & 1) == 1]
    I_odd_sqf = [A for A in I_odd if mu[A] != 0]
    pi_I = sum(1 for A in I_odd_sqf if is_p[A])
    e_odd = -pi_I / len(I_odd)
    e_sqf = -pi_I / len(I_odd_sqf)
    assert abs(e_odd / (-2.0 / math.log(N16 / 2.0)) - 1.0) < 0.01
    assert abs(e_sqf / (-(math.pi ** 2) / (4.0 * math.log(N16 / 2.0))) - 1.0) < 0.01
    s_muz1 = sum(mu[A] * Z1[A] for A in I_odd_sqf)
    assert abs(s_muz1 / (-pi_I) - 1.0) < 0.10

    # Siegel-zero identity sign flip on N = 2q: +mu*Z_1 on 20014 (q=3m4), -mu*Z_1 on 20018 (q=1m4)
    for N0, q in ((20014, 10007), (20018, 10009)):
        sgn_m1 = 1 if (q % 4 == 1) else -1
        _, tr_q = enum_triples(N0, [p for p in primes if 5 <= p <= 19], mu, pmin, y_rough=2)
        err_p = err_m = 0.0
        for A, J, C in tr_q:
            ps = sqf_prime_factors(A, spf)
            ln = math.log(A)
            subs = [(0.0, 1)]
            for p in ps:
                x = math.log(p) / ln
                subs.extend([(s + x, -md) for s, md in subs])
            lhs = sum((s - 1.0) * (-sgn_m1) * md for s, md in subs if s < 0.5 - 1e-14)
            rhs = mu[A] * Z1[A]
            err_p = max(err_p, abs(lhs - rhs))
            err_m = max(err_m, abs(lhs + rhs))
        assert (err_p < 1e-14 and err_m > 1.9) if q % 4 == 3 else (err_m < 1e-14 and err_p > 1.9)

    # Anti-self-dual Poisson, Cond-8 across q=1,3,5,7 mod 8, & SL_2(Z) convergents
    def f_asd(x, alpha=2.5):
        return (alpha ** -0.25) * math.exp(-math.pi * x * x / alpha) - (alpha ** 0.25) * math.exp(-math.pi * alpha * x * x)
    max_err_asd = 0.0
    for ell in (1, 5, 13, 17, 29, 37, 65):
        for Y in (4.1, 9.7):
            lhs = sum(kronecker_symbol(d, ell) * f_asd(d / Y) for d in range(1, 260))
            dual = (Y / math.sqrt(ell)) * sum(kronecker_symbol(m, ell) * f_asd(m * Y / ell) for m in range(1, 260))
            rhs = (abs(f_asd(0.0)) / 2.0) * (Y + 1.0) if ell == 1 else 0.0
            max_err_asd = max(max_err_asd, abs((lhs + dual) - rhs))
    assert max_err_asd < 1e-13
    err_ell9 = abs(
        sum(kronecker_symbol(d, 9) * f_asd(d / 4.1) for d in range(1, 260))
        + (4.1 / 3.0) * sum(kronecker_symbol(m, 9) * f_asd(m * 4.1 / 9.0) for m in range(1, 260))
    )
    assert err_ell9 > 0.1
    for q in (13, 17, 19, 23, 10007, 10009, 50023):
        exp_d = -8 if (q % 4 == 3) else 8
        for C in range(3, 300, 2):
            if C % q != 0 and mu[C]:
                assert kronecker_symbol(C, q) * kronecker_symbol(2 * q, C) == kronecker_symbol(exp_d, C)

    # Support hygiene (O_exact = -100 vs O_naive = -184 on 2^16, J in [5,17]) + SL_2(Z) + true global Delta_13
    Js16_17, trs16_17 = enum_triples(N16, [p for p in primes if 5 <= p <= 17], mu, pmin, y_rough=2)
    f_ex = defaultdict(int)
    for A, J, C in trs16_17:
        ell, _, pp, qp = euclid_convergent(A, C)
        eps = -1 if (ell & 1) else 1
        M = pp + J * qp
        assert M * C - N16 * qp == eps and N16 * pp - M * A == eps * J
        sgn_qr = -1 if (((A - 1) // 2) * ((C - 1) // 2)) & 1 else 1
        assert kronecker_symbol(J, A) == sgn_qr * kronecker_symbol(N16, A) * kronecker_symbol(N16, C)
        f_ex[C] += mu[A] * mu[C]
    O_ex = sum(v * v for v in f_ex.values()) - len(trs16_17)
    A_lo16, A_hi16 = N16 // 3, (2 * N16) // 3
    f_na = defaultdict(int)
    n_na = 0
    for J in Js16_17:
        for C in range(max(2, (N16 - A_hi16 + J - 1) // J), (N16 - A_lo16) // J + 1):
            if (C & 1) == 0:
                continue
            A = N16 - J * C
            if A_lo16 <= A <= A_hi16 and (A & 1) == 1 and mu[A] != 0:
                f_na[C] += mu[A]
                n_na += 1
    O_na = sum(v * v for v in f_na.values()) - n_na
    assert O_ex == -100 and O_na == -184

    # Global Delta_13 feasibility check across centers + true global Delta_13 on valid centers (65536, 100046)
    def global_n11_n13_n33(N0):
        n11 = n13 = n33 = 0
        for m in range(3, N0, 2):
            y = N0 - m
            if mu[m] and mu[y] and math.gcd(m, N0) == 1:
                om, oy = omega[m], omega[y]
                if om == 1 and oy == 1: n11 += 1
                elif om == 1 and oy == 3: n13 += 1
                elif om == 3 and oy == 3: n33 += 1
        return n11, n13, n33

    for N_bad in (4096, 16384, 2310, 30030, 20014):
        n11, n13, n33 = global_n11_n13_n33(N_bad)
        assert n33 < n11  # True global Delta_13 is illegal (would force negative weights or mass leak!)
    # Valid center 100046 (mu)
    n11_100k, n13_100k, n33_100k = global_n11_n13_n33(100046)
    assert n33_100k >= n11_100k
    _, tr100k = enum_triples(100046, [p for p in primes if 7 <= p <= 17], mu, pmin, y_rough=2)
    f_t100, f_d100 = defaultdict(float), defaultdict(float)
    for A, J, C in tr100k:
        w = (1.0 + n11_100k / n13_100k) if (omega[C] == 2 and omega[A] == 1) else ((1.0 - n11_100k / n33_100k) if (omega[C] == 2 and omega[A] == 3) else 1.0)
        f_t100[C] += mu[A] * mu[C]
        f_d100[C] += w * mu[A] * mu[C]
    rt_100k = sum(v * v for v in f_t100.values()) / len(tr100k)
    rd_100k = sum(v * v for v in f_d100.values()) / len(tr100k)
    assert abs(rt_100k - 1.0170) < 0.002 and abs(rd_100k - 1.0615) < 0.002

    # Valid center 2^16 = 65536: mu true_d13 on [5,17] + multi-weight simultaneous static separation on [5,29]
    n11_16, n13_16, n33_16 = global_n11_n13_n33(N16)
    assert n33_16 >= n11_16
    a1_16, a3_16 = n11_16 / n13_16, n11_16 / n33_16
    f_d13_17 = defaultdict(float)
    for A, J, C in trs16_17:
        w = (1.0 + a1_16) if (omega[C] == 2 and omega[A] == 1) else ((1.0 - a3_16) if (omega[C] == 2 and omega[A] == 3) else 1.0)
        f_d13_17[C] += w * mu[A] * mu[C]
    rt_16_17 = sum(v * v for v in f_ex.values()) / len(trs16_17)
    rd_16_17 = sum(v * v for v in f_d13_17.values()) / len(trs16_17)
    assert abs(rt_16_17 - 0.9722) < 0.002 and abs(rd_16_17 - 1.0355) < 0.002

    Js16_29, trs16 = enum_triples(N16, [p for p in primes if 5 <= p <= 29], mu, pmin, y_rough=2)
    cnt = defaultdict(int)
    x1s, z4s = [], []
    for A, J, C in trs16:
        if omega[C] == 2:
            if omega[A] == 1: cnt["1"] += 1
            elif omega[A] == 2: cnt["2"] += 1; x1s.append(-Z0[A])
            elif p3b[A]: cnt["3b"] += 1
            elif p3u[A]: cnt["3u"] += 1
            elif omega[A] == 4: cnt["4"] += 1; z4s.append(Z0[A])

    sep_16 = {}
    ft_z1 = None
    for bname, arr, c_val in (("mu", mu, None), ("Z_0.5", Z05, 0.5), ("Z_0.94", Z094, 0.94), ("Z_1.0", Z1, 1.0), ("Z_a2", Za2, None)):
        ft, fwm, fev, fd13 = (defaultdict(float) for _ in range(4))
        Dt = 0.0
        for A, J, C in trs16:
            bA = float(arr[A])
            Dt += bA * bA
            mC = float(mu[C])
            ft[C] += bA * mC
            fwm[C] += (1.0 + mu[A] * mu[C]) * bA * mC
            fev[C] += ((1.0 - mC) if is_p[A] else 1.0) * bA * mC
            w13 = (1.0 + a1_16) if (omega[C] == 2 and omega[A] == 1) else ((1.0 - a3_16) if (omega[C] == 2 and omega[A] == 3) else 1.0)
            fd13[C] += w13 * bA * mC
        rt = sum(v * v for v in ft.values()) / Dt
        rwm = sum(v * v for v in fwm.values()) / Dt
        rev = sum(v * v for v in fev.values()) / Dt
        rd13 = sum(v * v for v in fd13.values()) / Dt
        aD_map = {}
        for Dval in (-4, -8, 8):
            fD = defaultdict(float)
            DD = 0.0
            chf = lambda x, D=Dval: chi_small(x, D)
            for A, J, C in trs16:
                if c_val is not None:
                    bD = eval_Zc_character_mimic(A, spf, mu, c_val, chf)
                elif bname == "mu":
                    bD = float(chf(A))
                else:
                    bD = float(arr[A]) * chf(A) * mu[A]
                DD += bD * bD
                fD[C] += bD * chf(C)
            aD_map[Dval] = sum(v * v for v in fD.values()) / DD
        sep_16[bname] = (rt, rwm, rev, rd13, aD_map)
        if c_val is not None:
            assert rwm > 2.0 and rev > 1.60 and rd13 > 1.40 and all(v < 1.0 for v in aD_map.values())
        if bname == "Z_1.0":
            ft_z1 = ft
    rt16, rwm16, rev16, rd13_16, aD_16 = sep_16["Z_1.0"]
    ft = ft_z1
    # Verify JLT K-shell bound for 7.9988*K <= 14.07*K <= 25*K (including signed +-d per dyadic shell)
    C_vals16 = [C for _, _, C in trs16]
    C_min16, C_max16 = min(C_vals16), max(C_vals16)
    K16 = int(math.floor(math.log2(C_max16 / C_min16))) + 1
    d_sqf32 = [d for d in range(32, 64) if mu[d] != 0]
    lhs_jlt = sum(sum(val * kronecker_symbol(d, C) for C, val in ft.items()) ** 2 for d in d_sqf32)
    L2_16 = sum(v * v for v in ft.values())
    assert lhs_jlt <= 7.9988 * K16 * (32 + C_max16) * L2_16 <= 14.07 * K16 * (32 + C_max16) * L2_16 <= 25.0 * K16 * (32 + C_max16) * L2_16
    shells = defaultdict(dict)
    for C, val in ft.items():
        shells[int(math.floor(math.log2(C / C_min16)))][C] = val
    for sgn_d in (1, -1):
        for sh, smap in shells.items():
            sh_lo = C_min16 * (1 << sh)
            sh_L2 = sum(v * v for v in smap.values())
            qls = sum(sum(v * kronecker_symbol(sgn_d * d, C) for C, v in smap.items()) ** 2 for d in d_sqf32)
            assert qls <= 7.9988 * (32 + sh_lo) * sh_L2
    # Finite-2^16 Delta_1234 nonnegativity violation at 100% zero-Goldbach deficit
    x1b, z4b = sum(x1s) / len(x1s), sum(z4s) / len(z4s)
    dm1_true = a1_16 * cnt["1"]
    w4_100 = 1.0 - dm1_true / (2.0 * (x1b + z4b) * cnt["4"])
    w3u_100 = 1.0 - 1.5 * dm1_true / cnt["3u"]
    assert abs(w4_100 - (-2.932)) < 0.01 and abs(w3u_100 - (-0.308)) < 0.01
    print(f"  4.1 Z_c exact ({n_sqf} sqf), Z_a2(P_3^bal)={dict(za2_p3b_hist)} (0 '-2'), det(M_4)=-2, "
          f"y=2 odd/sqf=({e_odd:.5f}/{e_sqf:.5f}), Sgl flip, Poisson err={max_err_asd:.1e}, O_ex={O_ex} vs {O_na}.")
    print(f"  4.2 2^16 Z_1 sep: true={rt16:.3f}, w-={rwm16:.3f}, ev={rev16:.3f}, true_d13={rd13_16:.3f}, "
          f"aD={ {k: round(v,3) for k,v in aD_16.items()} }, JLT(7.9988K)={lhs_jlt/(7.9988*K16*(32+C_max16)*L2_16):.5f}<=1; "
          f"100% Delta_1234 w(P_4)={w4_100:.3f}<0.")

    # -------------------------------------------------------------------------
    # SUITE 5: Dynamic Reopt Convex QP + Zero-Regularization Duality Bounds
    # -------------------------------------------------------------------------
    print("\n[SUITE 5] Dynamic Reopt Convex QP (Dykstra + SPG) & Zero-Regularization Duality LB")

    def run_qp_suite(qp_specs):
        proj_cache = {}
        triples_cache = {}
        out = {}
        for N, is_sqf, stage, M_cap, all3 in qp_specs:
            D_sqrt = math.isqrt(N)
            half = N // 2
            pkey = (N, is_sqf, M_cap)
            if pkey not in proj_cache:
                if is_sqf:
                    pairs = [m for m in range(3, half + 1, 2) if mu[m] and mu[N - m]]
                    d_list = [d for d in range(1, D_sqrt + 1, 2) if mu[d]]
                else:
                    pairs = list(range(2, half + 1))
                    d_list = list(range(1, D_sqrt + 1))
                allowed = [m for m in pairs if not (is_p[m] and is_p[N - m])]
                idx = {m: i for i, m in enumerate(allowed)}
                n_vars = len(allowed)
                rows, rhs = [], []
                for d in d_list:
                    r, rv = {}, 0.0
                    for m in pairs:
                        c = (1 if m % d == 0 else 0) + (1 if (N - m) % d == 0 and m != N - m else 0)
                        if c:
                            rv += c
                            if m in idx:
                                r[idx[m]] = float(c)
                    if r:
                        rows.append(r)
                        rhs.append(rv)
                rp, vp = {}, 0.0
                for m in pairs:
                    c = (1 if is_p[m] else 0) + (1 if is_p[N - m] and m != N - m else 0)
                    if c:
                        vp += c
                        if m in idx:
                            rp[idx[m]] = float(c)
                rows.append(rp)
                rhs.append(vp)
                proj_cache[pkey] = (DykstraBoxProjector(rows, rhs, n_vars, M_cap), allowed, idx, n_vars)
            proj, allowed, idx, n_vars = proj_cache[pkey]
            tkey = (N, stage)
            if tkey not in triples_cache:
                if stage == "S1":
                    P17 = N ** (1.0 / 7.0)
                    j_sub = [p for p in primes if int(P17) + 1 <= p <= max(int(2.5 * P17), int(P17) + 5)]
                    _, trs = enum_triples(N, j_sub, mu, pmin, y_rough=2, full_A=False)
                else:
                    J_hi = D_sqrt if stage == "S3" else int(N ** 0.25)
                    _, trs = enum_triples(N, [p for p in primes if 3 <= p <= J_hi], mu, pmin, y_rough=2, full_A=True)
                by_C = defaultdict(list)
                for A, J, C in trs:
                    by_C[C].append((A, J, min(A, J * C)))
                triples_cache[tkey] = by_C
            by_C = triples_cache[tkey]
            arrs = (mu, Z0, mt) if all3 else (Z1,)
            f_rows = []
            Phi1 = 0.0
            for arr in arrs:
                for C, items in by_C.items():
                    r, s1 = {}, 0.0
                    for A, J, m in items:
                        c = float(arr[A]) * mu[C]
                        s1 += c
                        if abs(c) > 1e-14 and m in idx:
                            r[idx[m]] = r.get(idx[m], 0.0) + c
                    Phi1 += s1 * s1
                    if r:
                        f_rows.append(r)
            max_it = 24 if (N == 4096 and not is_sqf) else (30 if N == 4096 else (40 if N == 2048 else 75))
            in_it = 16 if (N == 4096 and not is_sqf) else (22 if N == 4096 else (24 if N == 2048 else 35))
            aerr, phi, lb, w = solve_spg_qp(proj, f_rows, n_vars, max_iter=max_it, inner_it=in_it)
            assert aerr < 1e-7 and min(w) >= -1e-12 and max(w) <= M_cap + 1e-12 and lb <= phi + 1e-6
            gb = sum(1 for m in range(2, half + 1) if is_p[m] and is_p[N - m])
            nsp = None
            if not is_sqf and stage == "S3":
                exc_ns = sum(
                    (w[i] - 1.0) for i, m in enumerate(allowed)
                    if ((1 if is_p[m] else 0) + (1 if is_p[N - m] else 0)) == 1 and (mu[m] == 0 or mu[N - m] == 0)
                )
                nsp = 100.0 * exc_ns / (2.0 * gb)
            out[(N, is_sqf, stage, M_cap, all3)] = (phi / Phi1, lb / Phi1, aerr, max(w), nsp)
            ns_s = f" nonsqf={nsp:+.0f}%" if nsp is not None else ""
            print(f"  5.1 N={N:4d} {'SQF ' if is_sqf else 'FULL'} {stage} {'ALL3' if all3 else 'Z1  '} M={M_cap:4.1f} | "
                  f"Phi*/Phi1={phi/Phi1:.4f} LB={lb/Phi1:.4f} Ae={aerr:.1e} maxw={max(w):.3f}{ns_s}")
        return out

    qp_specs = [
        (1024, False, "S1",  3.0, False),
        (1024, False, "S3",  3.0, False),
        (1024, True,  "S2",  3.0, False),
        (1024, True,  "S3",  3.0, False),
        (1024, True,  "S3", 10.0, False),
        (1024, True,  "S3", 10.0, True),
        (2048, False, "S3",  3.0, False),
        (2048, True,  "S3",  3.0, False),
        (4096, False, "S3",  3.0, False),
        (4096, True,  "S2",  3.0, False),
        (4096, True,  "S3",  3.0, False),
        (4096, True,  "S3",  3.0, True),
    ]
    qp_out = run_qp_suite(qp_specs)
    assert qp_out[(1024, False, "S1", 3.0, False)][0] < 1e-4
    assert qp_out[(1024, False, "S3", 3.0, False)][0] < 0.10
    assert qp_out[(1024, True, "S3", 10.0, False)][1] > 1.11 and qp_out[(1024, True, "S3", 10.0, False)][3] < 6.5
    assert qp_out[(1024, True, "S3", 10.0, True)][1] > 1.04 and qp_out[(1024, True, "S3", 10.0, True)][3] < 6.0
    assert qp_out[(2048, False, "S3", 3.0, False)][0] < 0.08
    assert qp_out[(2048, True, "S3", 3.0, False)][0] < 0.70
    assert qp_out[(4096, False, "S3", 3.0, False)][0] < 0.08
    assert qp_out[(4096, True, "S2", 3.0, False)][0] < 0.45
    assert qp_out[(4096, True, "S3", 3.0, False)][0] < 0.62 and qp_out[(4096, True, "S3", 3.0, True)][0] < 0.69

    # -------------------------------------------------------------------------
    # SUITE 6: Roughness Cliff R(y)^2 (75/75 Phase-I Simplex) & Exact Int Farkas
    # -------------------------------------------------------------------------
    print("\n[SUITE 6] Roughness Cliff R(y)^2 (75/75 Simplex) & Repaired Exact Integer Farkas")
    n_lp = 0
    y5_n3p, y5_ub = {}, {}
    for N0 in (1024, 2048, 4096, 2038, 2310):
        for y in (2, 3, 5):
            pairs = [m for m in range(2, N0 // 2 + 1) if mu[m] and mu[N0 - m] and pmin[m] > y and pmin[N0 - m] > y]
            allowed = [m for m in pairs if not (is_p[m] and is_p[N0 - m])]
            idx = {m: i for i, m in enumerate(allowed)}
            n = len(allowed)
            if y == 5:
                y5_n3p[N0] = sum(1 for m in pairs if omega[m] >= 3 or omega[N0 - m] >= 3)
                n11_off = sum(1 for m in pairs if is_p[m] and is_p[N0 - m] and m != N0 - m)
                n_comp2 = sum(1 for m in pairs if (not is_p[m]) and (not is_p[N0 - m]))
                y5_ub[N0] = n_comp2 - n11_off
                assert y5_n3p[N0] >= 1 and y5_ub[N0] < 0
            st_map = {}
            for mode in ("marg", "mu", "Z1mu", "Z1Z1", "all3"):
                rows = [[1.0] * n]
                rhs = [float(len(pairs))]
                rp, vp = [0.0] * n, 0.0
                for m in pairs:
                    c = (1 if is_p[m] else 0) + (1 if is_p[N0 - m] and m != N0 - m else 0)
                    if c:
                        vp += c
                        if m in idx:
                            rp[idx[m]] = float(c)
                rows.append(rp)
                rhs.append(vp)

                def add_sym(fa, ga):
                    r, v = [0.0] * n, 0.0
                    for m in pairs:
                        val = float(fa[m]) * float(ga[N0 - m]) + (float(fa[N0 - m]) * float(ga[m]) if m != N0 - m else 0.0)
                        if abs(val) > 1e-14:
                            v += val
                            if m in idx:
                                r[idx[m]] = val
                    if any(abs(x) > 1e-14 for x in r):
                        rows.append(r)
                        rhs.append(v)

                if mode == "mu":
                    add_sym(mu, mu)
                elif mode == "Z1mu":
                    add_sym(Z1, mu)
                elif mode == "Z1Z1":
                    add_sym(Z1, mu)
                    add_sym(Z1, Z1)
                elif mode == "all3":
                    for fa, ga in ((mu, mu), (Z0, mu), (mt, mu), (Z0, Z0), (mt, mt), (Z0, mt)):
                        add_sym(fa, ga)
                st, err, _, _, ub, min_uA = phase1_simplex_feasibility(rows, rhs)
                if st == "FEASIBLE":
                    assert err < 1e-11
                else:
                    assert ub < -1e-6 and min_uA >= -1e-9
                    if y == 5 and mode == "marg":
                        assert abs(ub - y5_ub[N0]) < 1e-9
                st_map[mode] = st
                n_lp += 1
            if N0 == 1024 and y == 2:
                assert st_map["Z1Z1"] == "FEASIBLE" and st_map["all3"] == "INFEASIBLE_FARKAS"
            if N0 in (2048, 4096, 2038) and y == 2:
                assert st_map["all3"] == "FEASIBLE"
            if N0 in (2048, 4096, 2038) and y == 3:
                assert st_map["mu"] == "FEASIBLE" and st_map["Z1mu"] == "FEASIBLE" and st_map["Z1Z1"] == "INFEASIBLE_FARKAS"
            if N0 == 2310 and y == 2:
                assert st_map["marg"] == "FEASIBLE" and st_map["mu"] == "INFEASIBLE_FARKAS"
            if y == 5:
                assert all(v == "INFEASIBLE_FARKAS" for v in st_map.values())

    # Exact integer Farkas on 2310 y=2: u=(2,-4,-1) on (tot, pm, 2*mu*mu), u^T b = -828 (equiv u=(1,-2,-1): -414)
    p2310 = [m for m in range(2, 1156) if mu[m] and mu[2310 - m] and pmin[m] > 2 and pmin[2310 - m] > 2]
    n1_odd3 = sum(
        1 for m in p2310
        if (is_p[m] and mu[2310 - m] == -1 and omega[2310 - m] >= 3)
        or (is_p[2310 - m] and mu[m] == -1 and omega[m] >= 3)
    )
    assert n1_odd3 == 0
    ub_2310 = sum(2 - 4 * ((1 if is_p[m] else 0) + (1 if is_p[2310 - m] else 0)) - 2 * mu[m] * mu[2310 - m] for m in p2310)
    min_2310 = min(
        2 - 4 * ((1 if is_p[m] else 0) + (1 if is_p[2310 - m] else 0)) - 2 * mu[m] * mu[2310 - m]
        for m in p2310 if not (is_p[m] and is_p[2310 - m])
    )
    assert ub_2310 == -828 and min_2310 == 0
    # Exact Fraction primal witnesses on 2038 (N_33=3<<33) and 4096 (N_33=7<<53) refuting N_33<N_11 diagnosis!
    for N_ex in (2038, 4096):
        ps_ex = [m for m in range(2, N_ex // 2 + 1) if mu[m] and mu[N_ex - m] and pmin[m] > 2 and pmin[N_ex - m] > 2]
        bk = defaultdict(list)
        for m in ps_ex:
            pm_v = (1 if is_p[m] else 0) + (1 if is_p[N_ex - m] and m != N_ex - m else 0)
            bk[(is_p[m] and is_p[N_ex - m], pm_v, mu[m] * mu[N_ex - m])].append(m)
        n_tot = len(ps_ex)
        n_pm = sum((1 if is_p[m] else 0) + (1 if is_p[N_ex - m] and m != N_ex - m else 0) for m in ps_ex)
        n_mu = sum(mu[m] * mu[N_ex - m] for m in ps_ex)
        S_pos, S_neg = (n_tot + n_mu) // 2, (n_tot - n_mu) // 2
        wA = min(n_pm, S_pos)
        wB, wC, wD = n_pm - wA, S_pos - wA, S_neg - (n_pm - wA)
        wt = {
            (False, 1, +1): Fraction(wA, len(bk[(False, 1, +1)])),
            (False, 1, -1): Fraction(wB, len(bk[(False, 1, -1)])),
            (False, 0, +1): Fraction(wC, len(bk[(False, 0, +1)])),
            (False, 0, -1): Fraction(wD, len(bk[(False, 0, -1)])),
        }
        assert all(v >= 0 for v in wt.values())
        assert sum(wt[k] * len(bk[k]) for k in wt) == n_tot
        assert sum(wt[k] * k[1] * len(bk[k]) for k in wt) == n_pm
        assert sum(wt[k] * k[2] * len(bk[k]) for k in wt) == n_mu
    # Also confirm 1001+1309=2310 has min(omega)=3 at y=5
    assert 1001 + 1309 == 2310 and omega[1001] == 3 and omega[1309] == 3 and min(pmin[1001], pmin[1309]) == 7
    print(f"  6.1 ALL {n_lp}/75 Simplex statuses confirmed; 2310 y=2: N_{{1,odd>=3}}=0, int Farkas u=(2,-4,-1) u^Tb={ub_2310};")
    print(f"      2038/4096 exact Fraction +mu witnesses despite N_33<<N_11; y=5 N_3+={y5_n3p}, int Farkas u=(1,-1) u^Tb={y5_ub}.")

    # -------------------------------------------------------------------------
    # SUITE 7: Parity-Phase Factorization, Mod-q Lock (q=3,5,7), JLT Penalty
    # -------------------------------------------------------------------------
    print("\n[SUITE 7] Parity-Phase Factorization, Mod-q Pretentious Lock & JLT Sparsity Penalty")
    all_odd_59 = list(range(5, 60, 2))
    primes_59 = [p for p in primes if 5 <= p <= 59]
    assert [j for j in all_odd_59 if mu[j] == 0] == [9, 25, 27, 45, 49]

    def b1_run(jset, wJ, enf_muA=True, enf_I=True, enf_muJ=False):
        _, trs = enum_triples(N16, jset, mu, pmin, y_rough=2, full_A=(not enf_I), enforce_muA=enf_muA, enforce_muJ=enf_muJ)
        f_wm, f_id, f_ref = defaultdict(float), defaultdict(float), defaultdict(float)
        for A, J, C in trs:
            bj = wJ(J)
            f_wm[C] += bj * (1.0 - lam[A] * lam[J * C]) * mu[A] * mu[C]
            f_id[C] += bj * mu[A] * mu[C] - bj * lam[J] * (mu[A] * mu[A])
            f_ref[C] += bj * (-lam[J * C]) * mu[C]
        id_err = max(abs(f_wm[C] - f_id[C]) for C in f_wm) if enf_muA else -1.0
        return len(trs), id_err, sum(v * v for v in f_ref.values()) - len(trs), sum(v * v for v in f_ref.values()) / len(trs)

    _, e_p, O_p, r_p = b1_run(primes_59, lambda j: 1.0, True, True, True)
    _, e_o, _, r_o = b1_run(all_odd_59, lambda j: 1.0, True, True, False)
    _, e_s, _, r_s = b1_run(all_odd_59, lambda j: 1.0, True, True, True)
    _, e_l, _, r_l = b1_run(all_odd_59, lambda j: float(lam[j]), True, True, False)
    _, _, O_box, _ = b1_run(primes_59, lambda j: 1.0, False, False, True)
    assert max(e_p, e_o, e_s, e_l) < 1e-12
    assert r_p > 2.6 and r_s < 0.90 and r_o < 0.65 and r_l > 5.4 and O_box / O_p > 16.0
    ns_breaks = sum(
        1 for J in (5, 7, 11) for C in range(3, 5000, 2)
        if mu[C] != 0 and C % J != 0 and (N16 // 3 <= N16 - J * C <= 2 * N16 // 3) and mu[N16 - J * C] == 0
        and abs((1 - lam[N16 - J * C] * lam[J * C]) * mu[C] - (mu[C] - lam[J] * mu[N16 - J * C])) > 1e-12
    )
    assert ns_breaks == 318

    # Mod-3 lock across k=12,14,15,16 + true univariate a_{-3} (no 3|C mixing) + Z_c blowup + q=3,5,7
    for k in (12, 14, 15, 16):
        Nk = 1 << k
        exp3 = -1 if (k % 2 == 0) else 1
        _, trk = enum_triples(Nk, Js16_29, mu, pmin, y_rough=2)
        for A, J, C in trk:
            if C % 3 == 0:
                assert chi_small(A, -3) == -exp3
            elif A % 3 != 0 and J % 3 != 0:
                assert chi_small(A, -3) == exp3 and chi_small(J * C, -3) == exp3
    f_mix, f_a3, f_z1a3, f_z05a3 = (defaultdict(float) for _ in range(4))
    D_mix = D_a3 = D_z1a3 = D_z05a3 = 0.0
    ch3 = lambda x: chi_small(x, -3)
    for A, J, C in trs16:
        cA, cC = ch3(A), ch3(C)
        f_mix[C] += cA * mu[C]
        if A % 3 != 0:
            D_mix += 1.0
        if A % 3 != 0 and C % 3 != 0:
            f_a3[C] += cA * cC
            D_a3 += 1.0
            z1a = eval_Zc_character_mimic(A, spf, mu, 1.0, ch3)
            z05a = eval_Zc_character_mimic(A, spf, mu, 0.5, ch3)
            f_z1a3[C] += z1a * cC
            f_z05a3[C] += z05a * cC
            D_z1a3 += z1a * z1a
            D_z05a3 += z05a * z05a
    r_mix = sum(v * v for v in f_mix.values()) / D_mix
    r_a3 = sum(v * v for v in f_a3.values()) / D_a3
    r_z1a3 = sum(v * v for v in f_z1a3.values()) / D_z1a3
    r_z05a3 = sum(v * v for v in f_z05a3.values()) / D_z05a3
    assert abs(r_mix - 1.668) < 0.01 and abs(r_a3 - 1.333) < 0.01 and r_z1a3 > 1.18 and r_z05a3 > 1.24
    q_means = {}
    for q, Dq in ((3, -3), (5, 5), (7, -7)):
        vals = [chi_small(A, Dq) for A, J, C in trs16 if A % q != 0 and J % q != 0 and C % q != 0]
        emp = sum(vals) / len(vals)
        thy = -chi_small(N16, Dq) / (q - 2.0)
        assert abs(emp - thy) < 0.01
        q_means[q] = (round(emp, 4), round(thy, 4))

    # JLT omega(log N) sparsity penalty on 2^16 across y in {2,3,5,7}
    rats = []
    for yk in (2, 3, 5, 7):
        _, tr_y = enum_triples(N16, Js16_29, mu, pmin, y_rough=yk)
        cs = {C for _, _, C in tr_y}
        rats.append(max(cs) / len(cs))
    assert rats[0] < rats[1] < rats[2] < rats[3] and rats[3] / rats[0] > 2.6
    I_r7 = [A for A in range(N16 // 3, (2 * N16) // 3 + 1) if mu[A] != 0 and pmin[A] > 7]
    ez2 = {c: sum((Z0[A] - c * mt[A]) ** 2 for A in I_r7) / len(I_r7) for c in (0.0, 0.5, 0.94, 1.0)}
    assert all(v > 0.02 for v in ez2.values())
    print(f"  7.1 Thm B.1: PRIME={r_p:.3f}, SQF_ODD={r_s:.3f}, ALL_ODD={r_o:.3f}, LAM={r_l:.3f}; "
          f"omitted-box inflation={O_box/O_p:.1f}x; non-sqf A breaks={ns_breaks}.")
    print(f"  7.2 Mod-q lock: true a_-3={r_a3:.3f} (mixed={r_mix:.3f}), Z_1={r_z1a3:.3f}, Z_0.5={r_z05a3:.3f}; "
          f"q=3,5,7 means={q_means}; JLT Cmax/|C|={[round(x,2) for x in rats]} ({rats[3]/rats[0]:.2f}x).")

    # -------------------------------------------------------------------------
    # SUITE 8: Primorial Strict v=1/7 Empty Support & All 5 Odd Controls
    # -------------------------------------------------------------------------
    print("\n[SUITE 8] Primorial Strict v=1/7 Empty Support & 5 Odd Controls")
    for N_prim in (2310, 30030, 510510):
        P = N_prim ** (1.0 / 7.0)
        lo, hi = int(math.floor(P)) + 1, int(math.floor(2.0 * P))
        assert [p for p in primes if lo <= p <= hi and N_prim % p != 0] == []
    for N_odd in (95, 121, 1001, 1019, 105):
        gb = sum(1 for m in range(2, N_odd // 2 + 1) if is_p[m] and is_p[N_odd - m])
        _, tr_o = enum_triples(N_odd, [p for p in primes if 3 <= p <= 19], mu, pmin, y_rough=2)
        assert gb == (1 if N_odd == 105 else 0) and len(tr_o) == 0
    print("  8.1 P_5#, P_6#, P_7# strict v=1/7 empty coprime-J support & odd controls "
          "{95,121,1001,1019} (r_P=0) + 105 (r_P/2=1) verified.")

    print("\n" + "=" * 82)
    print("ALL 8 AUDITED VERIFICATION SUITES PASSED CLEANLY (EXIT=0).")
    print("=" * 82)


if __name__ == "__main__":
    main()
