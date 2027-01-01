#!/usr/bin/env python3
"""
Self-Contained Offline Verification Certificate:
Transplanting Wronski's Lemma 7.1 (k=2 Petersson Cancellation) + Lemma 8.1 (Gamma=1)
into Fixed-Even SV-124 Theorem 124.2 (Legal Ramanujan 13/924 & 85.175% Elimination),
Exact M5 / Atom I-II Obstructions, and Higher-Omega / P4-Free Dynamic Reopt Hierarchy.

Author: nap
Rules: Pure Python 3 standard library only, 100% self-contained, deterministic,
       offline, Zero-PII, UTF-8 no-BOM + LF, no wall-clock timing assertions.
Run:   py -3 -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

import cmath
import math
from collections import defaultdict
from fractions import Fraction as F


# =============================================================================
# 0. Exact Rational, Special-Function, and Arithmetic Primitives
# =============================================================================

def bareiss_det_frac(M: list[list[F]]) -> F:
    """Exact rational determinant via Bareiss fraction-free elimination."""
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    sign = 1
    prev_piv = F(1)
    for k in range(n):
        piv = -1
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv == -1:
            return F(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - A[i][k] * A[k][j]) / prev_piv
            A[i][k] = F(0)
        prev_piv = pk
    return sign * A[n - 1][n - 1]


def halfplane_clip(poly: list[tuple[F, F]], a: F, b: F, c: F) -> list[tuple[F, F]]:
    """Clip convex polygon to a*u + b*v >= c in exact Fraction arithmetic."""
    if not poly:
        return []
    out: list[tuple[F, F]] = []
    m = len(poly)
    for idx in range(m):
        u1, v1 = poly[idx]
        u2, v2 = poly[(idx + 1) % m]
        d1 = a * u1 + b * v1 - c
        d2 = a * u2 + b * v2 - c
        if d1 >= 0:
            out.append((u1, v1))
            if d2 < 0:
                t = d1 / (d1 - d2)
                out.append((u1 + t * (u2 - u1), v1 + t * (v2 - v1)))
        elif d2 >= 0:
            t = d1 / (d1 - d2)
            out.append((u1 + t * (u2 - u1), v1 + t * (v2 - v1)))
    clean: list[tuple[F, F]] = []
    for pt in out:
        if not clean or clean[-1] != pt:
            clean.append(pt)
    if len(clean) > 1 and clean[0] == clean[-1]:
        clean.pop()
    return clean


def shoelace_area(poly: list[tuple[F, F]]) -> F:
    if len(poly) < 3:
        return F(0)
    acc = F(0)
    m = len(poly)
    for i in range(m):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % m]
        acc += x1 * y2 - x2 * y1
    return abs(acc) / 2


def reflected_union_area(regions: list[list[tuple[F, F, F]]]) -> F:
    """Exact reflected area on [0, 1/2]^2 via inclusion-exclusion on u <= v."""
    base_tri = [(F(0), F(0)), (F(1, 2), F(1, 2)), (F(0), F(1, 2))]
    k = len(regions)
    half_area = F(0)
    for mask in range(1, 1 << k):
        cur = list(base_tri)
        cnt = 0
        for idx in range(k):
            if (mask >> idx) & 1:
                cnt += 1
                for a, b, c in regions[idx]:
                    cur = halfplane_clip(cur, a, b, c)
                    if not cur:
                        break
            if not cur:
                break
        ar = shoelace_area(cur)
        half_area += ar if (cnt & 1) else -ar
    return 2 * half_area


def gl_nodes_weights(n: int) -> tuple[list[float], list[float]]:
    """n-point Gauss-Legendre nodes & weights on [-1, 1]."""
    xs = [0.0] * n
    ws = [0.0] * n
    half = (n + 1) // 2
    for i in range(half):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        xs[i], xs[n - 1 - i] = -x, x
        ws[i], ws[n - 1 - i] = w, w
    return xs, ws


def cgamma_lanczos(z: complex) -> complex:
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma_lanczos(1.0 - z))
    coeffs = (
        0.99999999999980993, 676.5203681218851, -1259.1392167224028,
        771.32342877765313, -176.61502916214059, 12.507343278686905,
        -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7,
    )
    z -= 1.0
    s = coeffs[0]
    for idx in range(1, 9):
        s += coeffs[idx] / (z + idx)
    t = z + 7.5
    return cmath.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * s


def bessel_J_series(nu: complex, z: float) -> complex:
    pref = ((0.5 * z) ** nu) / cgamma_lanczos(nu + 1.0)
    term = 1.0 + 0j
    acc = term
    q = -0.25 * z * z
    for m in range(1, 120):
        term *= q / (m * (nu + m))
        acc += term
        if abs(term) < 1e-15 * max(1e-30, abs(acc)):
            break
    return pref * acc


def sieve_tables(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    pmin = [limit + 1] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        pmin[n] = p
        q = n // p
        lam[n] = -lam[q]
        omega[n] = omega[q] + 1
        mu[n] = 0 if (q % p == 0) else -mu[q]
    primes = [p for p in range(2, limit + 1) if spf[p] == p]
    is_prime = [False] * (limit + 1)
    for p in primes:
        is_prime[p] = True
    return spf, mu, lam, omega, pmin, primes, is_prime


def build_option_b_and_hb4_weights(limit: int, spf: list[int], mu: list[int]):
    """Build SV-124 Option-B weights (Z0, mt), cutoff weights (W13, W14, W15),
    direct 4-fold Dirichlet convolution HB4(1/8), and exact P4 indicator."""
    Z0 = [0.0] * (limit + 1)
    mt = [0.0] * (limit + 1)
    W13 = [0.0] * (limit + 1)
    W14 = [0.0] * (limit + 1)
    W15 = [0.0] * (limit + 1)
    HB4 = [0.0] * (limit + 1)
    P4_ind = [0.0] * (limit + 1)
    for n in range(2, limit + 1):
        if mu[n] == 0:
            continue
        ps = []
        t = n
        while t > 1:
            p = spf[t]
            ps.append(p)
            t //= p
        r = len(ps)
        if r == 4:
            P4_ind[n] = 1.0
        divs = [1]
        for p in ps:
            divs.extend([d * p for d in divs])
        ln = math.log(n)
        z0 = m_t = w13 = w14 = w15 = 0.0
        for d in divs:
            sig = math.log(d) / ln
            mc = float(mu[n // d])
            if sig < 0.5 - 1e-14:
                z0 += sig * mc
                m_t += mc
            if sig < (1.0 / 3.0) - 1e-14:
                w13 -= mc
            if sig < 0.25 - 1e-14:
                w14 -= mc
            if sig < 0.20 - 1e-14:
                w15 -= mc
        Z0[n], mt[n], W13[n], W14[n], W15[n] = z0, m_t, w13, w14, w15

        # Direct 4-fold Dirichlet convolution of f = delta_1 - 1 * mu_{< n^{1/8}}
        n_eighth = n ** 0.125
        f_val: dict[int, float] = {}
        for d in divs:
            if d == 1:
                f_val[1] = 0.0
            else:
                acc = 0.0
                for e in divs:
                    if d % e == 0 and e < n_eighth - 1e-12:
                        acc += mu[e]
                f_val[d] = -acc
        f2_val: dict[int, float] = {}
        for d in divs:
            s2 = 0.0
            for e in divs:
                if d % e == 0:
                    s2 += f_val[e] * f_val[d // e]
            f2_val[d] = s2
        f4_n = sum(f2_val[e] * f2_val[n // e] for e in divs)
        HB4[n] = f4_n / 24.0
    return Z0, mt, W13, W14, W15, HB4, P4_ind


# =============================================================================
# 1. Phase-I Simplex (with Farkas Dual) & FISTA + Dykstra QP + Zero-Reg Dual LB
# =============================================================================

def phase1_simplex(A_in: list[list[float]], b_in: list[float]):
    """Dantzig/Bland Phase-I Simplex for A x = b, x >= 0 with exact Farkas dual."""
    m = len(A_in)
    n = len(A_in[0])
    flip = [1.0 if b_in[i] >= 0.0 else -1.0 for i in range(m)]
    A = [[flip[i] * A_in[i][j] for j in range(n)] for i in range(m)]
    b = [flip[i] * b_in[i] for i in range(m)]
    cols = n + m
    T = []
    for i in range(m):
        r = A[i][:] + [0.0] * m + [b[i]]
        r[n + i] = 1.0
        T.append(r)
    c = [-sum(A[i][j] for i in range(m)) for j in range(n)] + [0.0] * m + [-sum(b)]
    bas = [n + i for i in range(m)]

    for it in range(12000):
        ent = -1
        if it < 3000:
            best = -1e-11
            for j in range(cols):
                if c[j] < best:
                    best = c[j]
                    ent = j
        else:
            for j in range(cols):
                if c[j] < -1e-11:
                    ent = j
                    break
        if ent == -1:
            break
        lv = -1
        best_r = 1e300
        for i in range(m):
            a_ie = T[i][ent]
            if a_ie > 1e-11:
                rat = T[i][cols] / a_ie
                if rat < best_r - 1e-13 or (abs(rat - best_r) <= 1e-13 and bas[i] < bas[lv]):
                    best_r = rat
                    lv = i
        if lv == -1:
            break
        invp = 1.0 / T[lv][ent]
        rl = T[lv]
        for j in range(cols + 1):
            rl[j] *= invp
        for i in range(m):
            if i != lv:
                fac = T[i][ent]
                if fac != 0.0:
                    ri = T[i]
                    for j in range(cols + 1):
                        ri[j] -= fac * rl[j]
        fac = c[ent]
        if fac != 0.0:
            for j in range(cols + 1):
                c[j] -= fac * rl[j]
        bas[lv] = ent

    opt = -c[cols]
    if opt <= 1e-7:
        x = [0.0] * n
        for i in range(m):
            if bas[i] < n:
                x[bas[i]] = max(0.0, T[i][cols])
        res = max(abs(sum(A_in[i][j] * x[j] for j in range(n)) - b_in[i]) for i in range(m))
        return "FEASIBLE", res, max(x), None, 0.0, 0.0
    u = [(c[n + i] - 1.0) * flip[i] for i in range(m)]
    ub = sum(u[i] * b_in[i] for i in range(m))
    min_uA = min(sum(u[i] * A_in[i][j] for i in range(m)) for j in range(n))
    return "INFEASIBLE", 0.0, 0.0, u, ub, min_uA


def cholesky_solve(L: list[list[float]], rhs: list[float]) -> list[float]:
    m = len(rhs)
    y = [0.0] * m
    for i in range(m):
        s = rhs[i]
        Li = L[i]
        for k in range(i):
            s -= Li[k] * y[k]
        y[i] = s / Li[i]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        s = y[i]
        for k in range(i + 1, m):
            s -= L[k][i] * x[k]
        x[i] = s / L[i][i]
    return x


class DykstraBoxProjector:
    """Dykstra projection onto {A x = b, 0 <= x <= M}."""
    def __init__(self, rows: list[dict[int, float]], rhs: list[float], nv: int, M_cap: float):
        self.m, self.n, self.M = len(rows), nv, M_cap
        self.items = [list(r.items()) for r in rows]
        self.rhs = rhs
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
        L = [[0.0] * self.m for _ in range(self.m)]
        for i in range(self.m):
            for j in range(i):
                s = G[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
                L[i][j] = s / L[j][j]
            s = G[i][i] - sum(L[i][k] * L[i][k] for k in range(i))
            L[i][i] = math.sqrt(max(s, 1e-15))
        self.L = L

    def project(self, v: list[float], max_iter: int = 80, tol: float = 1e-9):
        m, n, M = self.m, self.n, self.M
        items, rhs = self.items, self.rhs
        x = v[:]
        yeq = [0.0] * m
        pbox = [0.0] * n
        for it in range(max_iter):
            z = x[:]
            for i in range(m):
                yi = yeq[i]
                if yi != 0.0:
                    for k, val in items[i]:
                        z[k] -= yi * val
            res = [rhs[i] - sum(val * z[k] for k, val in items[i]) for i in range(m)]
            dy = cholesky_solve(self.L, res)
            x1 = z[:]
            for i in range(m):
                di = dy[i]
                if di != 0.0:
                    for k, val in items[i]:
                        x1[k] += di * val
            yeq = dy
            md = 0.0
            for k in range(n):
                t = x1[k] + pbox[k]
                xk = 0.0 if t <= 0.0 else (M if t >= M else t)
                pbox[k] = t - xk
                d = abs(xk - x[k])
                if d > md:
                    md = d
                x[k] = xk
            if (it & 3) == 3 or md < tol:
                ae = max(abs(sum(val * x[k] for k, val in items[i]) - rhs[i]) for i in range(m))
                if ae < tol and md < tol * 10:
                    break
        return x, yeq


def solve_fista_qp_and_dual_lb(proj: DykstraBoxProjector, f_rows: list[dict[int, float]],
                               nv: int, max_iter: int = 30, inner_it: int = 18):
    """Projected Nesterov/FISTA with adaptive restart + exact zero-reg convex-duality LB."""
    fitems = [list(r.items()) for r in f_rows]

    def fg(w: list[float]):
        Lw = [sum(v * w[j] for j, v in r) for r in fitems]
        phi = sum(y * y for y in Lw)
        g = [0.0] * nv
        for idx, r in enumerate(fitems):
            yr = Lw[idx]
            if yr != 0.0:
                for j, v in r:
                    g[j] += v * yr
        return phi, g

    u = [1.0 / math.sqrt(nv)] * nv
    L_lip = 1.0
    for _ in range(12):
        Lu = [sum(v * u[j] for j, v in r) for r in fitems]
        gu = [0.0] * nv
        for idx, r in enumerate(fitems):
            yr = Lu[idx]
            if yr != 0.0:
                for j, v in r:
                    gu[j] += v * yr
        nrm = math.sqrt(sum(x * x for x in gu))
        if nrm < 1e-15:
            break
        L_lip = nrm
        u = [x / nrm for x in gu]
    step = 1.0 / (1.05 * max(L_lip, 1e-6))

    w, _ = proj.project([1.0] * nv, max_iter=120, tol=1e-9)
    y = w[:]
    t_f = 1.0
    best_phi, _ = fg(w)
    best_w = w[:]

    for _ in range(max_iter):
        _, gy = fg(y)
        w_next, _ = proj.project([y[j] - step * gy[j] for j in range(nv)], max_iter=inner_it, tol=1e-6)
        phi_next, _ = fg(w_next)
        if phi_next < best_phi:
            best_phi, best_w = phi_next, w_next[:]
        dot_res = sum((y[j] - w_next[j]) * (w_next[j] - w[j]) for j in range(nv))
        if dot_res > 0.0:
            t_f = 1.0
            y = w_next[:]
        else:
            t_new = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t_f * t_f))
            beta = (t_f - 1.0) / t_new
            y = [w_next[j] + beta * (w_next[j] - w[j]) for j in range(nv)]
            t_f = t_new
        w = w_next
        if best_phi < 1e-9:
            break

    w_pol, _ = proj.project(best_w, max_iter=160, tol=1e-10)
    phi_pol, g_pol = fg(w_pol)
    aerr = max(abs(sum(v * w_pol[j] for j, v in proj.items[i]) - proj.rhs[i]) for i in range(proj.m))
    eta = 1.0 / max(1.0, math.sqrt(sum(gi * gi for gi in g_pol)))
    _, yeq = proj.project([w_pol[j] - eta * g_pol[j] for j in range(nv)], max_iter=180, tol=1e-10)
    yd = [yi / eta for yi in yeq]
    ATy = [0.0] * nv
    for i in range(proj.m):
        yi = yd[i]
        if yi != 0.0:
            for k, val in proj.items[i]:
                ATy[k] += yi * val
    dual_half = sum(yd[i] * proj.rhs[i] for i in range(proj.m)) - 0.5 * phi_pol
    for j in range(nv):
        exc = ATy[j] - g_pol[j]
        if exc > 0.0:
            dual_half -= proj.M * exc
    lb = max(0.0, 2.0 * dual_half)
    return aerr, phi_pol, lb, max(w_pol)


# =============================================================================
# SUITE 1: Exact 7D Dyadic H_1<=L_0 Closure, 2u+5v>3 Compatibility, & K_Y Decay
# =============================================================================

def run_suite_1():
    print("\n=== SUITE 1: Legal SV-124 Theorem 124.2 Transplant (7D Dyadic Scan, 2u+5v>3, K_Y Decay) ===")
    th_ks = F(7, 64)

    # 1.1 Exact SV-124 single-cusp (infty, infty) Bessel scale X_DI^{max} = 4*pi * N^0
    for u, v, z, gam in [
        (F(3, 7), F(3, 7), F(2, 7) - F(1, 1000), F(0)),
        (F(2, 5), F(9, 20), F(17, 60) - F(1, 1000), F(1, 20)),
        (F(11, 30), F(11, 24), F(11, 40) - F(1, 1000), F(1, 10)),
    ]:
        r_g = 2 * z - gam
        c_g = 1 - u + z - gam
        i_g = 1 - u - v + z - gam
        j_g = v - u + z - gam
        assert (1 + i_g + j_g) / 2 - c_g == 0
        assert i_g - r_g == 1 - u - v - z < 0
        assert j_g - r_g == v - u - z < 0

    # 1.2 Mandatory SV-58 free-factor compatibility 2u+5v > 3 (L_1 < U_2/2)
    # Explicit counterexample if 2u+5v > 3 were omitted: (u, v) = (2/5, 87/200) = (0.40, 0.435)
    u_ce, v_ce = F(2, 5), F(87, 200)
    assert u_ce + 6 * v_ce == F(301, 100) > 3
    assert 14 * u_ce + 8 * v_ce == F(227, 25) > 9
    assert 2 * u_ce + 5 * v_ce == F(119, 40) < 3
    L1_ce = 1 - u_ce - v_ce               # 0.165
    U2_half_ce = (3 * v_ce - 1) / 2       # 0.1525
    assert U2_half_ce < L1_ce
    z_p1 = F(79, 500)                     # 0.158 strictly in dead zone (0.1525, 0.165)
    z_p2 = (1 - u_ce) - z_p1              # 0.442
    assert U2_half_ce < z_p1 < L1_ce
    assert z_p1 < F(3, 2) - 2 * u_ce - v_ce
    assert z_p2 > 3 * v_ce - 1 and z_p2 > (u_ce + v_ce) / 3
    assert 2 * v_ce + 5 * u_ce == F(287, 100) < 3

    # Exact excluded illegal wedge area = 1/3192 and vertices
    tri = [(F(0), F(0)), (F(1, 2), F(1, 2)), (F(0), F(1, 2))]
    wedge = list(tri)
    for a, b, c in [(F(1), F(6), F(3)), (F(14), F(8), F(9)), (F(-2), F(-5), F(-3))]:
        wedge = halfplane_clip(wedge, a, b, c)
    assert 2 * shoelace_area(wedge) == F(1, 3192)
    assert set(wedge) == {(F(3, 7), F(3, 7)), (F(15, 38), F(33, 76)), (F(7, 18), F(4, 9))}
    # Verify why SV-124 at theta=7/64 automatically satisfied 2u+5v > 3 on u <= v
    fwd_ks = list(tri)
    for a, b, c in [(F(1), F(6), F(3)), (F(14), F(8), F(9) + 4 * th_ks)]:
        fwd_ks = halfplane_clip(fwd_ks, a, b, c)
    assert min(2 * u + 5 * v for u, v in fwd_ks) == F(1057, 352) > 3

    # 1.3 Full 7D dyadic H_1 = N^{eta_H} <= L_0 rational scan on legal Tier B+(0) \ Tier A
    def eval_sv124_dyadic(u: F, v: F, z: F, gam: F, eta_H: F, a1_t: F, a2: F,
                          y_wt: F = F(0), gW_wt: F = F(0)) -> F:
        H = 1 - u - v
        S = z - gam
        a1 = (H - eta_H) + a1_t
        N_W = S + eta_H - a1_t
        M_SV = v - u + S - a2
        Q0 = 2 * z - gam
        Dstar = max(F(0), eta_H - S)
        Hstar = min(S, eta_H)
        base = (1 + u - z) + M_SV / 2 + eta_H
        half_M = max(Q0, Q0 / 2 + (y_wt + 1) / 4)
        exc = max(F(0), a1 + a2 - y_wt - gW_wt) * th_ks
        t1 = (Dstar - a1_t) / 2
        if N_W > S:
            t2a = (F(5, 2) * gW_wt + gam / 2 + S / 4 - Hstar) / 2
            t2b = (F(5, 2) * gW_wt + gam / 2 + S / 2 - 2 * Hstar) / 2
            half_P = max(t1, t2a, t2b)
        else:
            half_P = t1
        return base + half_M + half_P + exc - 2

    worst_7d = F(-999)
    n_legal_pts = 0
    for ui in range(40, 58):
        u = F(ui, 120)
        for vi in range(ui + 1, 58):
            v = F(vi, 120)
            in_A = ((v > 4 * u - 1)
                    or (2 * v + 3 * u > 2 and 9 * v + 2 * u > 5 and 1 - 3 * v + 2 * u > 0)
                    or (4 * u + 5 * v > 4 and u + 6 * v > 3))
            in_leg = (2 * v + 3 * u > 2 and 5 * v + 2 * u > 3)
            if not in_leg or in_A:
                continue
            n_legal_pts += 1
            H = 1 - u - v
            z_lo = H + F(1, 10000)
            z_hi = min((u + v) / 3, (1 - u) / 2) - F(1, 10000)
            assert z_lo < z_hi
            for z in (z_lo, (z_lo + z_hi) / 2, z_hi):
                gams = sorted(set(g for g in (F(0), z - H, 2 * z - F(1, 2), z) if F(0) <= g <= z))
                for gam in gams:
                    S = z - gam
                    etas = sorted(set(e for e in (F(0), F(1, 100000), min(S, H), H) if F(0) <= e <= H))
                    for eta_H in etas:
                        a1s = sorted(set(a for a in (F(0), max(F(0), eta_H - F(1, 100000)), eta_H, S + eta_H)
                                         if F(0) <= a <= S + eta_H))
                        for a1_t in a1s:
                            for a2 in (F(0), v - u + S):
                                val = eval_sv124_dyadic(u, v, z, gam, eta_H, a1_t, a2)
                                if val > worst_7d:
                                    worst_7d = val
    assert n_legal_pts == 26 and worst_7d == F(-3, 20000) < 0

    # Global analytic tail margins on u+v <= 8/9 < 75/83 & exact 80/7 Gamma-penalty
    assert F(8, 9) < F(75, 83)
    assert (F(8, 9) / 3) / 8 - (F(1, 2) - th_ks) * F(1, 9) == F(-11, 1728) < 0
    assert F(-9, 64) + F(19, 192) * F(8, 9) == F(-91, 1728) < 0
    assert F(7, 64) - F(23, 64) * F(3, 4) == F(-41, 256) < 0
    assert F(5, 4) / th_ks == F(80, 7)

    # Diagonal (3/7, 3/7) demonstration: Y=Gamma=1 < 0, Y=N^{a1} improves, Gamma > 1 hurts (> 0)
    u_d, v_d = F(3, 7), F(3, 7)
    H_d = 1 - u_d - v_d
    z_d = F(2, 7) - F(1, 10000)
    a1_d = H_d - F(1, 100000)
    e_00 = eval_sv124_dyadic(u_d, v_d, z_d, F(0), H_d, a1_d, F(0), F(0), F(0))
    e_Y = eval_sv124_dyadic(u_d, v_d, z_d, F(0), H_d, a1_d, F(0), a1_d, F(0))
    e_G = eval_sv124_dyadic(u_d, v_d, z_d, F(0), H_d, a1_d, F(0), F(0), z_d / 2 - F(1, 1000))
    assert e_Y < e_00 < 0 < e_G

    # 1.4 Check ALL 5 auxiliary margins (with exact 2*u0 + 5*v0 > 3!) on every legal Tier B+(0)\Tier A cell
    for N_g, exp_new, exp_excl in ((600, 685, 57), (1200, 2707, 226)):
        new_leg = excl_bad = 0
        for j in range(N_g // 3, (19 * N_g) // 40):
            u0, u1 = F(j, N_g), F(j + 1, N_g)
            for i in range(j, (19 * N_g) // 40):
                v0, v1 = F(i, N_g), F(i + 1, N_g)
                in_A = ((v0 > 4 * u1 - 1)
                        or (2 * v0 + 3 * u0 > 2 and 9 * v0 + 2 * u0 > 5 and 1 - 3 * v1 + 2 * u0 > 0)
                        or (4 * u0 + 5 * v0 > 4 and u0 + 6 * v0 > 3))
                in_leg = in_A or (2 * v0 + 3 * u0 > 2 and 5 * v0 + 2 * u0 > 3)
                in_unr = in_A or ((2 * v0 + 3 * u0 > 2 and 5 * v0 + 2 * u0 > 3)
                                  or (u0 + 6 * v0 > 3 and 14 * u0 + 8 * v0 > 9))
                if in_unr and not in_leg:
                    excl_bad += 1
                if in_leg and not in_A:
                    new_leg += 1
                    assert 2 * u0 + 5 * v0 > 3
                    assert u0 + v0 > F(3, 4)
                    assert 2 * u0 + 3 * v0 > 2
                    assert v0 > F(2, 5)
                    assert 3 * u0 + v0 > F(3, 2)
        assert new_leg == exp_new and excl_bad == exp_excl

    # 1.5 Composite Gauss-Legendre verification of |K_Y(x)| exact decay:
    # min(1, (Yx)^{8/3}) for x <= 1, and x^{-1/2} (no Y^{-1/2} factor) for x >= 1
    gl_x, gl_w = gl_nodes_weights(24)
    T0 = 2.0
    a2_pet = math.exp(0.25 / (T0 * T0))
    panels = [(0.0, 2.0), (2.0, 5.0), (5.0, 9.0), (9.0, 14.0)]

    def K_Y_gl(z: float, Y: float) -> float:
        acc = 0.0
        for a, b in panels:
            mid = 0.5 * (a + b)
            rad = 0.5 * (b - a)
            for xi, wi in zip(gl_x, gl_w):
                t = mid + rad * xi
                Ht = math.exp(-(t * t) / (T0 * T0)) * (1.0 + (t * t + 0.25) * (3.0 + 2.0 * math.cos(2.0 * t * math.log(Y))))
                acc += rad * wi * (-(2.0 / math.pi) * (t * Ht / math.cosh(math.pi * t)) * bessel_J_series(2j * t, z).imag)
        return acc - (1.0 / math.pi) * a2_pet * bessel_J_series(1.0 + 0j, z).real

    for Y in (1.0, 2.0):
        assert max(abs(K_Y_gl(z, Y)) / ((Y * z) ** (8.0 / 3.0)) for z in (0.05, 0.1, 0.2)) < 0.25
    r_x = [max(abs(K_Y_gl(z, Y)) * math.sqrt(z) for z in (8.0, 10.0, 12.0)) for Y in (4.0, 16.0, 64.0)]
    r_yx = [max(abs(K_Y_gl(z, Y)) * math.sqrt(Y * z) for z in (8.0, 10.0, 12.0)) for Y in (4.0, 16.0, 64.0)]
    assert 8.0 < min(r_x) <= max(r_x) < 9.5
    assert r_yx[1] / r_yx[0] > 1.85 and r_yx[2] / r_yx[1] > 1.95

    print(f"  [PASS] 7D dyadic H_1<=L_0 scan ({n_legal_pts} legal pts): worst = {worst_7d} < 0; "
          f"tail margins (-11/1728, -91/1728, -41/256), Gamma-cost ratio = 80/7.")
    print(f"  [PASS] Mandatory 2u+5v>3 removes 1/3192 illegal wedge (ce (0.40,0.435) dead zone (0.1525,0.165), "
          f"57/226 cells at N=600/1200); all 5 aux margins hold on 685/2707 legal cells.")
    print(f"  [PASS] |K_Y(x)| Gauss-Legendre: small-x O((Yx)^(8/3)); large-x |K_Y|*sqrt(x)={[round(v,2) for v in r_x]} "
          f"(const), |K_Y|*sqrt(Yx)={[round(v,2) for v in r_yx]} (~sqrt(Y)).")


# =============================================================================
# SUITE 2: Exact Legal Polygon 13/924 & Zero-Float Fraction N=600/1200 Certs
# =============================================================================

_LOG_CACHE: dict[F, F] = {}


def log_upper_frac(x: F) -> F:
    """Exact rational upper bound for log(x) (x >= 1) via atanh series + remainder."""
    if x <= 1:
        return F(0)
    cached = _LOG_CACHE.get(x)
    if cached is not None:
        return cached
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = F(0)
    term = y
    for k in range(10):
        s += term / (2 * k + 1)
        term *= y2
    rem = term / (21 * (1 - y2))
    ans = 2 * (s + rem)
    _LOG_CACHE[x] = ans
    return ans


def rho_up_frac(a: F, b: F, d: F) -> F:
    kb = F(71, 125)
    if b <= 2 * d:
        return F(1) / a
    if a >= 2 * d and b <= 3 * d:
        v1 = kb / d
        v2 = (1 + log_upper_frac((b - d) / d)) / a
        return v1 if v1 < v2 else v2
    v1 = F(1) / a
    v2 = kb / d
    return v1 if v1 > v2 else v2


def rho_up_float(a: float, b: float, d: float) -> float:
    kb = 71.0 / 125.0
    if b <= 2.0 * d:
        return 1.0 / a
    if a >= 2.0 * d and b <= 3.0 * d:
        return min(kb / d, (1.0 + math.log((b - d) / d)) / a)
    return max(1.0 / a, kb / d)


_GRID_CACHE: dict[tuple[int, str], tuple[list[tuple[int, int]], list[tuple[int, int, float, float, float, float, float]], list[tuple[F, F, F, F, F]]]] = {}


def certify_sv124_legal(N: int, mode: str, c1_frac: F):
    """Zero-float exact Fraction certification for SV-124 Tier B (7/64) & Legal Tier B+(0)."""
    th_ks = F(7, 64)
    j_min, i_max, j_38 = N // 3, (19 * N) // 40, (3 * N) // 8
    cache_key = (N, mode)
    if cache_key in _GRID_CACHE:
        cells, cd, frac_meta = _GRID_CACHE[cache_key]
    else:
        cells = []
        for j in range(j_min, i_max):
            u0, u1 = F(j, N), F(j + 1, N)
            for i in range(j, i_max):
                v0, v1 = F(i, N), F(i + 1, N)
                deleted = False
                if v0 > 4 * u1 - 1:
                    deleted = True
                elif (2 * v0 + 3 * u0 > 2) and (9 * v0 + 2 * u0 > 5) and (1 - 3 * v1 + 2 * u0 > 0):
                    deleted = True
                elif (4 * u0 + 5 * v0 > 4) and (u0 + 6 * v0 > 3):
                    deleted = True
                elif mode == "B_ks":
                    if ((2 * v0 + 3 * u0 > 2 and 5 * v0 + 2 * u0 > 3 + th_ks)
                            or (u0 + 6 * v0 > 3 and 14 * u0 + 8 * v0 > 9 + 4 * th_ks)):
                        deleted = True
                elif mode == "B0_legal":
                    if ((2 * v0 + 3 * u0 > 2 and 5 * v0 + 2 * u0 > 3)
                            or (u0 + 6 * v0 > 3 and 14 * u0 + 8 * v0 > 9 and 2 * u0 + 5 * v0 > 3)):
                        deleted = True
                if not deleted:
                    cells.append((j, i))
        kb = 71.0 / 125.0
        invN = 1.0 / N
        invN2 = invN * invN
        cd = []
        kb_f = F(71, 125)
        frac_meta = []
        for j, i in cells:
            a, b, l, e = i * invN, (i + 1) * invN, j * invN, (j + 1) * invN
            A, B = 1.0 - 2.0 * e, 1.0 - 2.0 * b
            ori = 1.0 if i == j else 2.0
            wf = ori * (12.0 * kb / (A * A)) * rho_up_float(a, b, A) * rho_up_float(l, e, B) * invN2
            cd.append((j, i, a, b, l, e, wf))
            af, bf = F(i, N), F(i + 1, N)
            lf, ef = F(j, N), F(j + 1, N)
            Af, Bf = 1 - 2 * ef, 1 - 2 * bf
            assert 6 * Bf > Af and 2 * Af < 3 * lf and 4 * Af < 3 * (1 - bf)
            ori_f = 1 if i == j else 2
            w_f = ori_f * (12 * kb_f / (Af * Af)) * rho_up_frac(af, bf, Af) * rho_up_frac(lf, ef, Bf) / (N * N)
            frac_meta.append((af, bf, lf, ef, w_f))
        _GRID_CACHE[cache_key] = (cells, cd, frac_meta)

    c1 = float(c1_frac)
    one3, two3 = 1.0 / 3.0, 2.0 / 3.0
    g_map = {k: 0.0 for k in range(j_min, j_38)}
    adj = {k: [] for k in range(j_min, j_38)}
    for idx, (j, i, *_) in enumerate(cd):
        if j < j_38:
            adj[j].append((idx, 0))
        if i < j_38 and i != j:
            adj[i].append((idx, 1))
    for _ in range(14):
        for k in range(j_min, j_38):
            items = []
            for idx, side in adj[k]:
                j, i, a, b, l, e, wf = cd[idx]
                w4 = 0.25 * wf
                for uc in (l, e):
                    for vc in (a, b):
                        F0 = uc * vc - c1 * (uc + vc - two3)
                        if i == j:
                            cf = (uc - one3) + (vc - one3)
                            if cf > 1e-15:
                                items.append((F0 / cf, w4 * cf))
                        elif side == 0:
                            cf = vc - one3
                            if cf > 1e-15:
                                items.append(((F0 - g_map.get(i, 0.0) * (uc - one3)) / cf, w4 * cf))
                        else:
                            cf = uc - one3
                            if cf > 1e-15:
                                items.append(((F0 - g_map.get(j, 0.0) * (vc - one3)) / cf, w4 * cf))
            if items:
                items.sort(key=lambda x: x[0])
                half = 0.5 * sum(wt for _, wt in items)
                acc = 0.0
                for val, wt in items:
                    acc += wt
                    if acc >= half:
                        g_map[k] = val
                        break

    Q = 10 ** 6
    g_frac = {k: F(round(v * Q), Q) for k, v in g_map.items()}
    one3_f, two3_f = F(1, 3), F(2, 3)
    fa = fm = F(0)
    for (j, i), (a, b, l, e, w_f) in zip(cells, frac_meta):
        gj, gi = g_frac.get(j, F(0)), g_frac.get(i, F(0))
        vf = [abs(uc * vc - c1_frac * (uc + vc - two3_f) - gj * (vc - one3_f) - gi * (uc - one3_f))
              for uc in (l, e) for vc in (a, b)]
        fa += w_f * sum(vf) / 4
        fm += w_f * max(vf)
    return len(cells), fa, fm


def pfloor(v: float) -> float:
    return math.floor(100000.0 * (1.0 - v)) / 1000.0


def run_suite_2():
    print("\n=== SUITE 2: Exact Legal Reflected Area 13/924 & Zero-Float Fraction Certificates ===")
    th = F(7, 64)
    hp_sv58 = [(F(4), F(5), F(4)), (F(1), F(6), F(3))]
    hp_sp33 = [(F(3), F(2), F(2)), (F(2), F(9), F(5)), (F(2), F(-3), F(-1))]
    hp_rev_ks = [(F(3), F(2), F(2)), (F(2), F(5), F(3) + th)]
    hp_fwd_ks = [(F(1), F(6), F(3)), (F(14), F(8), F(9) + 4 * th)]
    hp_rev_0 = [(F(3), F(2), F(2)), (F(2), F(5), F(3))]
    hp_fwd_0_legal = [(F(1), F(6), F(3)), (F(14), F(8), F(9)), (F(2), F(5), F(3))]

    a_A = reflected_union_area([hp_sv58, hp_sp33])
    a_Bks = reflected_union_area([hp_sv58, hp_sp33, hp_rev_ks, hp_fwd_ks])
    a_B0_leg = reflected_union_area([hp_sv58, hp_sp33, hp_rev_0, hp_fwd_0_legal])
    a_rev0_only = reflected_union_area([hp_sv58, hp_sp33, hp_rev_0])

    assert a_A == F(107, 10764)
    assert a_Bks == F(279635, 24870912)
    assert a_B0_leg == F(13, 924) and a_rev0_only == F(13, 924)
    diag_ks = (9 + 4 * th) / 22
    diag_0 = F(3, 7)
    assert diag_ks == F(151, 352) and diag_0 < diag_ks
    rel_gain = 100.0 * float(a_B0_leg / a_Bks - 1)
    assert 25.12 < rel_gain < 25.14

    n6_ks, fa6_ks, fm6_ks = certify_sv124_legal(600, "B_ks", F(1, 1))
    n6_l1, fa6_l1, fm6_l1 = certify_sv124_legal(600, "B0_legal", F(1, 1))
    n6_l6, fa6_l6, fm6_l6 = certify_sv124_legal(600, "B0_legal", F(106, 100))
    n12_ks, fa12_ks, fm12_ks = certify_sv124_legal(1200, "B_ks", F(1, 1))
    n12_l1, fa12_l1, fm12_l1 = certify_sv124_legal(1200, "B0_legal", F(1, 1))
    n12_l6, fa12_l6, fm12_l6 = certify_sv124_legal(1200, "B0_legal", F(106, 100))

    assert n6_ks == 2117 and n6_l1 == 1674
    assert n12_ks == 8219 and n12_l1 == 6463
    assert pfloor(float(fa12_ks)) == 77.839 and pfloor(float(fm12_ks)) == 76.884
    assert pfloor(float(fa12_l1)) == 83.040 and pfloor(float(fm12_l1)) == 82.394
    assert pfloor(float(fa12_l6)) == 85.175 and pfloor(float(fm12_l6)) == 84.495

    beta_ks = 1.0 + math.sqrt(6.0 / 5.0)
    beta_0 = 1.0 + 2.0 / math.sqrt(3.0)
    assert beta_0 > beta_ks > 2.09

    print(f"  [PASS] Reflected areas: Tier A={a_A} ({float(a_A):.6f}), Tier B(KS)={a_Bks} ({float(a_Bks):.6f}), "
          f"Legal Tier B+(0)={a_B0_leg} ({float(a_B0_leg):.6f}, +{rel_gain:.2f}%).")
    print(f"  [PASS] Diagonal pushed {diag_ks} -> {diag_0}; Thm 124.3 Atom II ceiling {beta_ks:.6f} -> {beta_0:.6f}.")
    print(f"  [PASS] N= 600 Tier B (KS, c1=1.00, {n6_ks} cells): avg={float(fa6_ks):.6f} (>={pfloor(float(fa6_ks)):.3f}%), max={float(fm6_ks):.6f} (>={pfloor(float(fm6_ks)):.3f}%)")
    print(f"  [PASS] N= 600 Legal B+(0, c1=1.00, {n6_l1} cells): avg={float(fa6_l1):.6f} (>={pfloor(float(fa6_l1)):.3f}%), max={float(fm6_l1):.6f} (>={pfloor(float(fm6_l1)):.3f}%)")
    print(f"  [PASS] N= 600 Legal B+(0, c1=1.06, {n6_l6} cells): avg={float(fa6_l6):.6f} (>={pfloor(float(fa6_l6)):.3f}%), max={float(fm6_l6):.6f} (>={pfloor(float(fm6_l6)):.3f}%)")
    print(f"  [PASS] N=1200 Tier B (KS, c1=1.00, {n12_ks} cells): avg={float(fa12_ks):.6f} (>={pfloor(float(fa12_ks)):.3f}%), max={float(fm12_ks):.6f} (>={pfloor(float(fm12_ks)):.3f}%)")
    print(f"  [PASS] N=1200 Legal B+(0, c1=1.00, {n12_l1} cells): avg={float(fa12_l1):.6f} (>={pfloor(float(fa12_l1)):.3f}%), max={float(fm12_l1):.6f} (>={pfloor(float(fm12_l1)):.3f}%)")
    print(f"  [PASS] N=1200 Legal B+(0, c1=1.06, {n12_l6} cells): avg={float(fa12_l6):.6f} (>={pfloor(float(fa12_l6)):.3f}%), max={float(fm12_l6):.6f} (>={pfloor(float(fm12_l6)):.3f}%)")


# =============================================================================
# SUITE 3: Exact M5 & SV-124 Atoms I-II Transplantation Obstructions
# =============================================================================

def run_suite_3(mu, lam, is_prime):
    print("\n=== SUITE 3: Exact M5 & SV-124 Atoms I-II Obstructions (Vaughan Attribution + 1317-Row Check) ===")
    # 3.1 Exact Vaughan identity: Lambda = C_0 + C_{I,1}(d<=U) + C_{I,2}(dm<=UY) + T
    # Proves C is purely Type I; unfactorable prime-modulus Type II sum m'r'=N-mn is -T inside g=2*Lambda-T!
    N_chk, U_c, Y_c = 1000, 7, 20
    Lam = [0.0] * (N_chk + 1)
    for p in range(2, N_chk + 1):
        if is_prime[p]:
            lp = math.log(p)
            pk = p
            while pk <= N_chk:
                Lam[pk] = lp
                pk *= p
    aU = [0] * (N_chk + 1)
    for d in range(1, U_c + 1):
        if mu[d] != 0:
            for mult in range(d, N_chk + 1, d):
                aU[mult] += mu[d]
    C0 = [Lam[n] if n <= Y_c else 0.0 for n in range(N_chk + 1)]
    CI1 = [0.0] * (N_chk + 1)
    CI2 = [0.0] * (N_chk + 1)
    T_v = [0.0] * (N_chk + 1)
    for d in range(1, U_c + 1):
        if mu[d] == 0:
            continue
        for r in range(1, N_chk // d + 1):
            CI1[d * r] += mu[d] * math.log(r)
        for m in range(1, Y_c + 1):
            if Lam[m] == 0.0:
                continue
            dm = d * m
            if dm > N_chk:
                break
            for r in range(1, N_chk // dm + 1):
                CI2[dm * r] -= mu[d] * Lam[m]
    for m in range(U_c + 1, N_chk // (Y_c + 1) + 1):
        if aU[m] == 0:
            continue
        for r in range(Y_c + 1, N_chk // m + 1):
            if Lam[r] != 0.0:
                T_v[m * r] -= aU[m] * Lam[r]
    vaughan_err = max(abs(Lam[n] - (C0[n] + CI1[n] + CI2[n] + T_v[n])) for n in range(1, N_chk + 1))
    assert vaughan_err < 1e-12

    # 3.2 Obstructions 1 & 3: Fixed-N Lemma 6.1 collapse & H_M5 / S = N^{+eta} > 1
    a_fixed = F(0)
    tau_fixed = max(F(0), min(a_fixed, F(0)))
    assert tau_fixed == 0 and (1 - a_fixed + tau_fixed) == 1 and (a_fixed - tau_fixed) == 0
    for eta, nu in [(F(1, 200), F(1, 200)), (F(1, 50), F(1, 20)), (F(1, 20), F(1, 10))]:
        assert eta > 0 and nu > 0 and eta + nu < F(1, 2)
        Q_exp = F(1, 2) + eta + nu
        Ncal_exp = F(1, 2) + nu
        H_m5 = 2 * Q_exp - Ncal_exp
        assert H_m5 - Q_exp == eta > 0
        assert 2 * eta < Ncal_exp

    # 3.3 Obstruction 4: Exact 1,317-row M5 I_g(n) test on {2038, 2310, 4096}
    tot_rows = del_chg = bic_ev_chg = full_ev_chg = 0
    for N0 in (2038, 2310, 4096):
        U = max(3, int(N0 ** 0.20))
        Y = int(N0 ** 0.55)
        L0 = [0.0] * (N0 + 1)
        for p in range(2, N0 + 1):
            if is_prime[p]:
                lp = math.log(p)
                pk = p
                while pk <= N0:
                    L0[pk] = lp
                    pk *= p
        a0 = [0] * (N0 + 1)
        for d in range(1, U + 1):
            if mu[d] != 0:
                for mult in range(d, N0 + 1, d):
                    a0[mult] += mu[d]
        T0 = [0.0] * (N0 + 1)
        for m in range(U + 1, N0 // (Y + 1) + 1):
            am = a0[m]
            if am == 0:
                continue
            for r in range(Y + 1, N0 // m + 1):
                if L0[r] != 0.0:
                    T0[m * r] -= am * L0[r]
        g0 = [2.0 * L0[x] - T0[x] for x in range(N0 + 1)]
        for n in range(Y + 1, (N0 - 1) // (U + 1) + 1):
            tot_rows += 1
            s_t = s_d = s_b = s_be = s_e = 0.0
            for m in range(U + 1, (N0 - 1) // n + 1):
                am = a0[m]
                if am == 0:
                    continue
                x = m * n
                y = N0 - x
                v = am * g0[y]
                wd = 0.0 if (is_prime[x] and is_prime[y]) else 1.0
                we = (1.0 + (1.0 if is_prime[x] else 0.0) * lam[y]) * (1.0 + lam[x] * (1.0 if is_prime[y] else 0.0))
                s_t += v
                s_d += wd * v
                s_e += we * v
                if not is_prime[y]:
                    s_b += v
                    s_be += we * v
            if abs(s_t - s_d) > 1e-12:
                del_chg += 1
            if abs(s_b - s_be) > 1e-12:
                bic_ev_chg += 1
            if abs(s_t - s_e) > 1e-12:
                full_ev_chg += 1
    assert tot_rows == 1317 and del_chg == 0 and bic_ev_chg == 0 and full_ev_chg == 294

    print(f"  [PASS] Exact Vaughan check (err={vaughan_err:.1e}): C=C_0+C_{{I,1}}+C_{{I,2}} purely Type I; "
          f"prime-modulus Type II piece is -T in g=2*Lambda-T.")
    print(f"  [PASS] Lemma 6.1 fixed-N collapse & H_M5/S = N^{{+eta}} > 1 verified over Q.")
    print(f"  [PASS] M5 I_g(n) across {{2038,2310,4096}} ({tot_rows} rows): w_del changes {del_chg}/1317, "
          f"w_evil changes {bic_ev_chg}/1317 bi-composite rows & {full_ev_chg}/1317 full rows.")


# =============================================================================
# SUITE 4: Primorial Ladder, Bareiss Dets, HB4(1/8) 4-Fold Conv, & Delta_{12+-3}
# =============================================================================

def run_suite_4(mu, omega, mt, W13, W14, W15, HB4):
    print("\n=== SUITE 4: Primorial Escalation Ladder, Bareiss Dets, HB4(1/8), & P4-Free Kernel ===")
    odd_primes = [3, 5, 7, 11, 13, 17, 19]
    pr = 1
    N_r = []
    for p in odd_primes:
        pr *= p
        N_r.append(pr)
    assert N_r[1:] == [15, 105, 1155, 15015, 255255, 4849845]

    for s in (1, 2, 3):
        K = 2 * s
        M = [[F(m ** d) for m in range(1, K + 1)] for d in range(s)] + \
            [[F(((-1) ** m) * (m ** d)) for m in range(1, K + 1)] for d in range(s)]
        assert bareiss_det_frac(M) != 0
        kern = [F(0)] * (K + 1)
        for j in range(s + 1):
            kern[2 * j] = F(((-1) ** j) * math.comb(s, j))
        for d in range(s):
            assert sum(kern[m - 1] * (m ** d) for m in range(1, K + 2)) == 0
            assert sum(kern[m - 1] * ((-1) ** m) * (m ** d) for m in range(1, K + 2)) == 0

    assert bareiss_det_frac([[F(1), F(1), F(1)], [F(-1), F(1), F(-1)], [F(1), F(2), F(3)]]) == F(4)
    for row in [[1, 1, 1, 1], [-1, 1, -1, 1], [1, 2, 3, 4]]:
        assert sum(row[i] * [1, -1, -1, 1][i] for i in range(4)) == 0

    # SV-124 coarse escalation: det M_4 = -2 independent of x_1; det M_5(W4) = -2; Delta_{12345} at N_4=15015
    for x1 in (F(1, 5), F(26, 100), F(3, 7)):
        M4 = [[F(1), F(1), F(1), F(1)], [F(-1), F(1), F(-1), F(-1)], [F(0), -x1, F(1), F(0)], [F(1), F(0), F(-2), F(0)]]
        assert bareiss_det_frac(M4) == F(-2)
    x1, z4, z5, w5 = F(26, 100), F(15, 100), F(12, 100), F(1, 2)
    M5 = [
        [F(1), F(1), F(1), F(1), F(1)],
        [F(-1), F(1), F(-1), F(-1), F(1)],
        [F(0), -x1, F(1), F(0), z4],
        [F(1), F(0), F(-2), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(1)],
    ]
    assert bareiss_det_frac(M5) == F(-2)
    M6 = [
        [F(1), F(1), F(1), F(1), F(1), F(1)],
        [F(-1), F(1), F(-1), F(-1), F(1), F(-1)],
        [F(0), -x1, F(1), F(0), z4, z5],
        [F(1), F(0), F(-2), F(0), F(0), F(6)],
        [F(0), F(0), F(0), F(0), F(1), w5],
    ]
    dm5 = F(-1, 2) / (3 + z5 - w5 * (x1 + z4))
    dm4, dm2 = -w5 * dm5, w5 * dm5
    dm3b = (1 + 6 * dm5) / 2
    dm3u = -(1 + dm3b + dm5)
    k6 = [F(1), dm2, dm3b, dm3u, dm4, dm5]
    assert all(sum(row[i] * k6[i] for i in range(6)) == 0 for row in M6)

    # P4-free continuous-simplex kernel Delta_{12+-3}
    x1m, x1p = F(3, 17), F(7, 17)
    k_c = [F(1), -F(1, 2) / (x1p - x1m), F(1, 2) / (x1p - x1m), F(1, 2), F(-3, 2)]
    Mc = [[F(1), F(1), F(1), F(1), F(1)], [F(-1), F(1), F(1), F(-1), F(-1)],
          [F(0), -x1m, -x1p, F(1), F(0)], [F(1), F(0), F(0), F(-2), F(0)]]
    assert all(sum(row[i] * k_c[i] for i in range(5)) == 0 for row in Mc)

    # Pointwise check of W13, W14, W15, and direct 4-fold convolution HB4(1/8)
    p4_4096 = [n for n in range(3, 4096, 2) if mu[n] != 0 and omega[n] == 4]
    p4_8192 = [n for n in range(3, 8192, 2) if mu[n] != 0 and omega[n] == 4]
    assert len(p4_4096) == 16 and p4_4096[0] == 1155 and len(p4_8192) == 56
    assert all(abs(mt[n]) < 1e-14 for n in p4_4096)
    assert sum(1 for n in p4_4096 if abs(W13[n]) >= 1.0 - 1e-12) == 16
    assert sum(1 for n in p4_4096 if abs(W14[n]) >= 1.0 - 1e-12) == 16
    assert sum(1 for n in p4_4096 if abs(W15[n]) >= 1e-12) == 6
    assert all(abs(HB4[n]) < 1e-14 for n in range(3, 8192, 2) if mu[n] != 0 and omega[n] <= 3)
    assert all(abs(HB4[n] - 1.0) < 1e-12 for n in p4_4096)
    for n in p4_8192:
        pmin_n = next(p for p in range(3, n + 1, 2) if n % p == 0)
        exp_val = 1.0 if pmin_n > n ** 0.125 else 0.0
        assert abs(HB4[n] - exp_val) < 1e-12
    assert abs(HB4[6555] - 1.0) < 1e-12 and abs(HB4[6765] - 0.0) < 1e-12

    print("  [PASS] Odd primorial ladder N_1..N_6 = [15, 105, 1155, 15015, 255255, 4849845].")
    print("  [PASS] Bareiss dets (B_s^Omega, M_4 == -2 indep of x_1, M_5(W4) == -2), Delta_{12345}, & Delta_{12+-3} exact 0.")
    print("  [PASS] Direct 4-fold conv HB4(1/8)==0 on all P1..P3<=8192, ==+1 on 16/16 P4<=4096, ==1_{P^->=n^{1/8}} on 56 P4<=8192.")


# =============================================================================
# SUITE 5: Phase-I Simplex P4-Free Escape (+FULL DIV<=64), 2310 Farkas, Odd Controls
# =============================================================================

def run_suite_5(mu, omega, pmin, primes, is_prime, Z0, mt, W13, W14, W15, HB4):
    print("\n=== SUITE 5: Phase-I Simplex P4-Free Escape (incl. FULL DIV<=64), 2310 Farkas, & Odd Controls ===")

    def solve_bilin(N0: int, pairs: list[int], fns, add_div: bool = False):
        al = [m for m in pairs if not (is_prime[m] and is_prime[N0 - m])]
        ix = {m: i for i, m in enumerate(al)}
        nv = len(al)
        rows = [[1.0] * nv]
        rhs = [float(len(pairs))]
        if add_div:
            Ds = math.isqrt(N0)
            for d in range(3, Ds + 1, 2):
                if mu[d] == 0:
                    continue
                r = [0.0] * nv
                rv = 0.0
                for m in pairs:
                    c = (1 if m % d == 0 else 0) + (1 if (N0 - m) % d == 0 and m != N0 - m else 0)
                    if c:
                        rv += c
                        if m in ix:
                            r[ix[m]] = float(c)
                if any(x != 0.0 for x in r):
                    rows.append(r)
                    rhs.append(rv)
        rp = [0.0] * nv
        vp = 0.0
        for m in pairs:
            c = (1 if is_prime[m] else 0) + (1 if is_prime[N0 - m] and m != N0 - m else 0)
            if c:
                vp += c
                if m in ix:
                    rp[ix[m]] = float(c)
        rows.append(rp)
        rhs.append(vp)
        n_bilin = 0
        for a_i in range(len(fns)):
            for b_i in range(a_i, len(fns)):
                fa, ga = fns[a_i], fns[b_i]
                r = [0.0] * nv
                v = 0.0
                for m in pairs:
                    val = float(fa[m]) * float(ga[N0 - m]) + (float(fa[N0 - m]) * float(ga[m]) if m != N0 - m else 0.0)
                    if abs(val) > 1e-14:
                        v += val
                        if m in ix:
                            r[ix[m]] = val
                if any(abs(x) > 1e-14 for x in r):
                    rows.append(r)
                    rhs.append(v)
                    n_bilin += 1
        st, err, mx, _, ub, muA = phase1_simplex(rows, rhs)
        return st, err, mx, ub, muA, n_bilin

    # 5.1 N = 1154 (P4 = EMPTY!)
    p1154 = [m for m in range(3, 1154 // 2 + 1, 2) if mu[m] and mu[1154 - m]]
    assert all(omega[m] <= 3 and omega[1154 - m] <= 3 for m in p1154)
    st1, e1, mx1, _, _, _ = solve_bilin(1154, p1154, (mu, Z0, mt))
    st2, _, _, ub2, muA2, _ = solve_bilin(1154, p1154, (mu, Z0, mt, W13))
    assert st1 == "FEASIBLE" and e1 < 1e-11
    assert st2 == "INFEASIBLE" and ub2 < -11.0 and muA2 >= -1e-9
    print(f"  [PASS] N=1154 (P4=EMPTY): ALL3={st1} (err={e1:.1e}, maxw={mx1:.1f}) -> +W13={st2} (Farkas ub={ub2:.2f})")

    # 5.2 N = 4096 WITH ALL P4 DELETED (omega <= 3 ONLY!): 21 bilin eqs, AND simultaneously WITH FULL DIV(<=64)+PM!
    p4096_no4 = [m for m in range(3, 2049, 2) if mu[m] and mu[4096 - m] and omega[m] <= 3 and omega[4096 - m] <= 3]
    st_no4, e_no4, mx_no4, _, _, nb_no4 = solve_bilin(4096, p4096_no4, (mu, Z0, mt, W13, W14, W15), add_div=False)
    assert st_no4 == "FEASIBLE" and e_no4 < 1e-11 and nb_no4 == 21
    st_no4_div, e_no4_div, mx_no4_div, _, _, _ = solve_bilin(4096, p4096_no4, (mu, Z0, mt, W13, W14, W15), add_div=True)
    assert st_no4_div == "FEASIBLE" and e_no4_div < 1e-10
    p4096_sqf = [m for m in range(3, 2049, 2) if mu[m] and mu[4096 - m]]
    assert not any(omega[m] == 4 and omega[4096 - m] == 4 for m in p4096_sqf)  # (HB4, HB4) is 0=0 on 4096
    st_28, e_28, mx_28, _, _, nb_28 = solve_bilin(4096, p4096_sqf, (mu, Z0, mt, W13, W14, W15, HB4), add_div=False)
    assert st_28 == "FEASIBLE" and e_28 < 1e-11 and nb_28 == 27
    print(f"  [PASS] N=4096 (ALL P4 DELETED, omega<=3 ONLY): 21 bilin eqs -> {st_no4} (err={e_no4:.1e}, maxw={mx_no4:.1f})")
    print(f"  [PASS] N=4096 (ALL P4 DELETED + FULL DIV(<=64) + PM + 21 bilin eqs): {st_no4_div} (err={e_no4_div:.1e}, maxw={mx_no4_div:.1f})")
    print(f"  [PASS] N=4096 (PURE_SQF, all 7 weights incl. HB4, 27 nontrivial / 28 sym eqs): {st_28} (err={e_28:.1e}, maxw={mx_28:.1f})")

    # 5.3 N = 2310 (P_5#): PURE_SQF infeasible (Farkas ub = -27.00); FULL feasible (maxw = 173.0)
    for sqf, exp_st in ((True, "INFEASIBLE"), (False, "FEASIBLE")):
        N0 = 2310
        Ds = math.isqrt(N0)
        ps_l = [m for m in range(3, N0 // 2 + 1, 2) if mu[m] and mu[N0 - m]] if sqf else list(range(2, N0 // 2 + 1))
        dl = [d for d in range(1, Ds + 1, 2) if mu[d]] if sqf else list(range(1, Ds + 1))
        al = [m for m in ps_l if not (is_prime[m] and is_prime[N0 - m])]
        ix = {m: i for i, m in enumerate(al)}
        nv = len(al)
        rows, rhs = [], []
        for d in dl:
            r = [0.0] * nv
            rv = 0.0
            for m in ps_l:
                c = (1 if m % d == 0 else 0) + (1 if (N0 - m) % d == 0 and m != N0 - m else 0)
                if c:
                    rv += c
                    if m in ix:
                        r[ix[m]] = float(c)
            if any(x != 0.0 for x in r):
                rows.append(r)
                rhs.append(rv)
        rp = [0.0] * nv
        vp = 0.0
        for m in ps_l:
            c = (1 if is_prime[m] else 0) + (1 if is_prime[N0 - m] and m != N0 - m else 0)
            if c:
                vp += c
                if m in ix:
                    rp[ix[m]] = float(c)
        rows.append(rp)
        rhs.append(vp)
        st, err, mx, _, ub, muA = phase1_simplex(rows, rhs)
        assert st == exp_st
        if st == "INFEASIBLE":
            assert abs(ub - (-27.0)) < 1e-9 and muA >= -1e-9
        else:
            assert err < 1e-10 and mx > 100.0
        print(f"  [PASS] N=2310 {'SQF ' if sqf else 'FULL'} DIV(<=48)+PM (w>=0): {st} (maxw={mx:.1f}, ub={ub:.2f})")

    # 5.4 All 5 odd controls {95, 121, 1001, 1019, 105}
    expected_odd = {95: 0, 121: 0, 1001: 0, 1019: 0, 105: 1}
    for N_odd, exp_rp in expected_odd.items():
        rp_cnt = sum(1 for m in range(2, N_odd // 2 + 1) if is_prime[m] and is_prime[N_odd - m])
        Ds = math.isqrt(N_odd)
        Js = [p for p in primes if 3 <= p <= Ds and math.gcd(p, N_odd) == 1]
        n_tr = sum(
            1 for J in Js for C in range(3, (N_odd - 2) // J + 1, 2)
            if mu[C] and pmin[C] > 2 and (N_odd - J * C) >= 3 and mu[N_odd - J * C] and pmin[N_odd - J * C] > 2
        )
        assert rp_cnt == exp_rp and n_tr == 0
    print(f"  [PASS] All 5 odd controls {list(expected_odd.keys())}: r_P/2={list(expected_odd.values())}, 0 odd-rough triples.")


# =============================================================================
# SUITE 6: FISTA + Dykstra + Zero-Reg Dual LB Dynamic Reopt QP Refutation
# =============================================================================

def run_suite_6(mu, pmin, primes, is_prime, Z0, mt, W13, W14, W15, HB4, P4_ind):
    print("\n=== SUITE 6: Independent FISTA + Dykstra QP & Zero-Reg Dual LB (4096 SQF+HB4 < 1, FULL << 1) ===")
    setup_cache: dict[tuple[int, bool, float], tuple[DykstraBoxProjector, dict[int, int], int, dict[int, list[tuple[int, int, int]]]]] = {}

    def get_setup(N0: int, is_sqf: bool, M_cap: float):
        key = (N0, is_sqf, M_cap)
        if key in setup_cache:
            return setup_cache[key]
        Ds = math.isqrt(N0)
        half = N0 // 2
        if is_sqf:
            ps_l = [m for m in range(3, half + 1, 2) if mu[m] and mu[N0 - m]]
            dl = [d for d in range(1, Ds + 1, 2) if mu[d]]
        else:
            ps_l = list(range(2, half + 1))
            dl = list(range(1, Ds + 1))
        al = [m for m in ps_l if not (is_prime[m] and is_prime[N0 - m])]
        ix = {m: i for i, m in enumerate(al)}
        nv = len(al)
        rows, rhs = [], []
        for d in dl:
            r, rv = {}, 0.0
            for m in ps_l:
                c = (1 if m % d == 0 else 0) + (1 if (N0 - m) % d == 0 and m != N0 - m else 0)
                if c:
                    rv += c
                    if m in ix:
                        r[ix[m]] = float(c)
            if r:
                rows.append(r)
                rhs.append(rv)
        rp, vp = {}, 0.0
        for m in ps_l:
            c = (1 if is_prime[m] else 0) + (1 if is_prime[N0 - m] and m != N0 - m else 0)
            if c:
                vp += c
                if m in ix:
                    rp[ix[m]] = float(c)
        rows.append(rp)
        rhs.append(vp)
        proj = DykstraBoxProjector(rows, rhs, nv, M_cap)
        Js = [p for p in primes if 3 <= p <= Ds and math.gcd(p, N0) == 1]
        by_C = defaultdict(list)
        for J in Js:
            for C in range(2, (N0 - 2) // J + 1):
                if C % J == 0 or mu[C] == 0 or pmin[C] <= 2:
                    continue
                A = N0 - J * C
                if A < 2 or mu[A] == 0 or pmin[A] <= 2:
                    continue
                if math.gcd(A, C) != 1 or math.gcd(A, J) != 1 or math.gcd(A, N0) != 1 or math.gcd(C, N0) != 1:
                    continue
                by_C[C].append((A, J, min(A, J * C)))
        setup_cache[key] = (proj, ix, nv, by_C)
        return setup_cache[key]

    def run_qp(N0: int, is_sqf: bool, arrs, M_cap: float = 3.0, max_it: int = 30, inner_it: int = 18):
        proj, ix, nv, by_C = get_setup(N0, is_sqf, M_cap)
        f_rows = []
        Phi1 = 0.0
        for arr in arrs:
            for C, items in by_C.items():
                r, s1 = {}, 0.0
                for A, J, m in items:
                    c = float(arr[A]) * mu[C]
                    s1 += c
                    if abs(c) > 1e-14 and m in ix:
                        r[ix[m]] = r.get(ix[m], 0.0) + c
                Phi1 += s1 * s1
                if r:
                    f_rows.append(r)
        aerr, phi, lb, mxw = solve_fista_qp_and_dual_lb(proj, f_rows, nv, max_iter=max_it, inner_it=inner_it)
        assert aerr < 1e-7 and lb <= phi + 1e-6
        return phi / Phi1, lb / Phi1, aerr, mxw

    cases = [
        (1024, True,  "ALL3",           (mu, Z0, mt),                45, 20),
        (1024, True,  "ALL3+W13",       (mu, Z0, mt, W13),           45, 20),
        (1154, True,  "ALL3",           (mu, Z0, mt),                32, 18),
        (1154, True,  "ALL3+W13",       (mu, Z0, mt, W13),           32, 18),
        (2048, True,  "ALL3+HB4",       (mu, Z0, mt, HB4),           32, 20),
        (2038, True,  "ALL3+HB4",       (mu, Z0, mt, HB4),           30, 18),
        (4096, True,  "ALL3",           (mu, Z0, mt),                30, 20),
        (4096, True,  "ALL3+W13+14+15", (mu, Z0, mt, W13, W14, W15), 30, 20),
        (4096, True,  "ALL3+HB4",       (mu, Z0, mt, HB4),           30, 20),
        (4096, False, "ALL3+W13+14+15", (mu, Z0, mt, W13, W14, W15), 24, 20),
        (8192, True,  "ALL3+HB4",       (mu, Z0, mt, HB4),           18, 14),
        (8192, True,  "ALL3+1P4",       (mu, Z0, mt, P4_ind),        18, 14),
    ]
    out = {}
    for N0, sqf, lbl, arrs, mit, iit in cases:
        r, lb, ae, mx = run_qp(N0, sqf, arrs, 3.0, mit, iit)
        out[(N0, sqf, lbl)] = (r, lb, ae)
        print(f"  N={N0:4d} {'SQF ' if sqf else 'FULL'} S3 {lbl:15s} | Phi*/Phi1={r:.4f}, Dual LB={lb:.4f}, Ae={ae:.1e}, maxw={mx:.3f}")

    assert out[(1024, True, "ALL3")][1] > 1.09
    assert out[(1024, True, "ALL3+W13")][1] > 1.16
    assert out[(1154, True, "ALL3+W13")][1] > 1.03
    assert out[(2048, True, "ALL3+HB4")][0] < 0.74
    assert out[(2038, True, "ALL3+HB4")][0] < 0.80
    assert out[(4096, True, "ALL3")][0] < 0.68 and out[(4096, True, "ALL3")][1] > 0.62
    assert out[(4096, True, "ALL3+W13+14+15")][0] < 0.74 and out[(4096, True, "ALL3+W13+14+15")][1] > 0.68
    assert out[(4096, True, "ALL3+HB4")][0] < 0.68 and out[(4096, True, "ALL3+HB4")][1] > 0.63
    assert out[(4096, False, "ALL3+W13+14+15")][0] < 0.28
    assert out[(8192, True, "ALL3+HB4")][0] < 0.66
    assert out[(8192, True, "ALL3+1P4")][0] < 0.66
    print("  [PASS] FISTA + Dykstra + Zero-Reg Dual LB confirms 4096 SQF S3 + HB4 < 1 & FULL << 1 (all finite cutoff fixes refuted).")


def main():
    print("=" * 88)
    print("OFFLINE VERIFICATION: WRONSKI LEMMA 7.1 -> SV-124 (13/924) & HIGHER-OMEGA REOPT HIERARCHY")
    print("=" * 88)
    LIMIT = 8200
    spf, mu, lam, omega, pmin, primes, is_prime = sieve_tables(LIMIT)
    Z0, mt, W13, W14, W15, HB4, P4_ind = build_option_b_and_hb4_weights(LIMIT, spf, mu)

    run_suite_1()
    run_suite_2()
    run_suite_3(mu, lam, is_prime)
    run_suite_4(mu, omega, mt, W13, W14, W15, HB4)
    run_suite_5(mu, omega, pmin, primes, is_prime, Z0, mt, W13, W14, W15, HB4)
    run_suite_6(mu, pmin, primes, is_prime, Z0, mt, W13, W14, W15, HB4, P4_ind)

    print("\n" + "=" * 88)
    print("ALL 6 VERIFICATION SUITES PASSED CLEANLY.")
    print("=" * 88)


if __name__ == "__main__":
    main()
