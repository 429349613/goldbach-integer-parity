#!/usr/bin/env python3
"""
Independent offline verification suite for SV-96:
  Suite 1: Optimal weighted short-divisor spectral operators Z_w, exact 1/omega_max(N)
           non-negative ceiling, exact Boolean-lattice Chebyshev obstruction & exponential
           l^1 blowup (Theorems G1.1 & G1.2), explicit high-conductor matrix comparison
           B_unif vs B on N in {60, 100, 101, 120, 121, 139}, and W_h^{unif} variance /
           growing-H linear prediction phase transition.
  Suite 2: Unconditional elementary multivariate degree-D polynomial floor for truncated
           divisors W_h^{(alpha)} (alpha < 1/(2D), Theorem G2.1) and exact logarithmic-scale
           closure to (log 2)/8 via Teravainen 2018 (Theorem G2.2).
  Suite 3: SV-89 V9 [J, R] audit: unconditional BV de-GRH'ing of V9's Type I region,
           SV-91 Theorem 1.2 elimination of the S_Q part up to A = N^{1/2} (exact Fraction
           main-term identity incl. ak > Q), and exact w_- parity localization in A >= B.

Pure Python 3.12+ standard library only. Target runtime: < 10s, exit code 0.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from operator import mul


# ---------------------------------------------------------------------------
# Basic arithmetic & linear algebra helpers (stdlib only)
# ---------------------------------------------------------------------------

def sieve_primes(n: int) -> tuple[list[int], list[bool]]:
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, math.isqrt(n) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [i for i in range(2, n + 1) if is_p[i]], is_p


def next_prime_gt(x: int) -> int:
    q = x + 1
    while True:
        ok = True
        for d in range(2, math.isqrt(q) + 1):
            if q % d == 0:
                ok = False
                break
        if ok:
            return q
        q += 1


def omega_max_and_primorial(N: int, primes: list[int]) -> tuple[int, int]:
    prod = 1
    k = 0
    for p in primes:
        if prod * p < N:
            prod *= p
            k += 1
        else:
            break
    return k, prod


def m_star_and_witness(N: int, primes: list[int]) -> tuple[int, int, int]:
    qp = next_prime_gt(math.isqrt(N))
    prod = 1
    m = 0
    for p in primes:
        if prod * p * qp < N:
            prod *= p
            m += 1
        else:
            break
    return m, prod, qp


def chebyshev_T_frac(r: int, x: Fraction) -> Fraction:
    if r == 0:
        return Fraction(1)
    if r == 1:
        return x
    t0, t1 = Fraction(1), x
    for _ in range(2, r + 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[piv] = M[piv], M[i]
        d = M[i][i]
        for j in range(i + 1, n):
            fac = M[j][i] / d
            for c in range(i, n + 1):
                M[j][c] -= fac * M[i][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))) / M[i][i]
    return x


def solve_ols(cols: list[list[float]], y: list[float]) -> tuple[float, list[float]]:
    k = len(cols)
    n = len(y)
    G = [[0.0] * k for _ in range(k)]
    rhs = [0.0] * k
    for i in range(k):
        ci = cols[i]
        rhs[i] = sum(map(mul, ci, y)) / n
        for j in range(i, k):
            v = sum(map(mul, ci, cols[j])) / n
            G[i][j] = G[j][i] = v
    coef = solve_linear_system(G, rhs)
    ey2 = sum(map(mul, y, y)) / n
    mse = ey2 - sum(c * r for c, r in zip(coef, rhs))
    return mse, coef


def simplex_min_lp(c: list[float], A_ub: list[list[float]], b_ub: list[float]) -> tuple[float, list[float]]:
    """
    Two-phase simplex minimizing c^T x subject to A_ub x <= b_ub, x >= 0.
    Small exact-ish LP solver (pure stdlib) for n, m <= 40.
    """
    m = len(b_ub)
    n = len(c)
    # Build standard form: A x + s = b with b >= 0 (flip negative rows & add artificials)
    rows: list[list[float]] = []
    art_cols: list[int] = []
    # Variables: x (0..n-1), slacks (n..n+m-1), artificials (n+m..)
    for i in range(m):
        if b_ub[i] >= 0.0:
            row = A_ub[i][:] + [0.0] * m
            row[n + i] = 1.0
            rows.append(row + [b_ub[i]])
        else:
            row = [-v for v in A_ub[i]] + [0.0] * m
            row[n + i] = -1.0
            art_cols.append(i)
            rows.append(row + [-b_ub[i]])
    n_art = len(art_cols)
    tot_vars = n + m + n_art
    tab = []
    basis = []
    art_idx = 0
    for i in range(m):
        base = rows[i][:-1] + [0.0] * n_art + [rows[i][-1]]
        if i in art_cols:
            col_a = n + m + art_idx
            base[col_a] = 1.0
            basis.append(col_a)
            art_idx += 1
        else:
            basis.append(n + i)
        tab.append(base)

    def pivot(T: list[list[float]], B: list[int], r: int, col: int) -> None:
        p = T[r][col]
        inv_p = 1.0 / p
        T[r] = [v * inv_p for v in T[r]]
        for i in range(len(T)):
            if i == r:
                continue
            f = T[i][col]
            if abs(f) > 1e-15:
                row_r = T[r]
                row_i = T[i]
                for j in range(len(row_i)):
                    row_i[j] -= f * row_r[j]
        B[r] = col

    def run_simplex(T: list[list[float]], B: list[int], nvars: int) -> None:
        obj = T[-1]
        for _ in range(5000):
            # Bland / most-negative reduced cost
            enter = -1
            best = -1e-11
            for j in range(nvars):
                if obj[j] < best:
                    best = obj[j]
                    enter = j
            if enter == -1:
                break
            leave = -1
            best_ratio = float("inf")
            for i in range(len(B)):
                a = T[i][enter]
                if a > 1e-12:
                    ratio = T[i][-1] / a
                    if ratio < best_ratio - 1e-13 or (abs(ratio - best_ratio) <= 1e-13 and B[i] < B[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                raise RuntimeError("LP unbounded")
            pivot(T, B, leave, enter)

    # Phase 1 if artificial variables exist
    if n_art > 0:
        obj1 = [0.0] * (tot_vars + 1)
        for j in range(n + m, tot_vars):
            obj1[j] = 1.0
        tab.append(obj1)
        for i, bcol in enumerate(basis):
            if bcol >= n + m:
                for j in range(tot_vars + 1):
                    tab[-1][j] -= tab[i][j]
        run_simplex(tab, basis, tot_vars)
        assert abs(tab[-1][-1]) < 1e-7, f"Phase 1 infeasible: {tab[-1][-1]}"
        # Pivot out any remaining artificials in basis
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if abs(tab[i][j]) > 1e-9:
                        pivot(tab, basis, i, j)
                        break
        # Drop artificial columns and Phase 1 objective
        tab = [row[: n + m] + [row[-1]] for row in tab[:-1]]

    # Phase 2
    nvars2 = n + m
    obj2 = c[:] + [0.0] * m + [0.0]
    tab.append(obj2)
    for i, bcol in enumerate(basis):
        f = tab[-1][bcol]
        if abs(f) > 1e-15:
            for j in range(nvars2 + 1):
                tab[-1][j] -= f * tab[i][j]
    run_simplex(tab, basis, nvars2)
    x = [0.0] * n
    for i, bcol in enumerate(basis):
        if bcol < n:
            x[bcol] = tab[i][-1]
    val = sum(ci * xi for ci, xi in zip(c, x))
    return val, x


# ---------------------------------------------------------------------------
# High-conductor matrix builders (matching SV-93 Suite 2A conventions exactly)
# ---------------------------------------------------------------------------

def phi_star(n: int) -> int:
    res = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            res *= (p - 2) if k == 1 else (p ** (k - 2)) * (p - 1) ** 2
        p += 1
    if x > 1:
        res *= x - 2
    return res


def build_H_projector(N: int, Q: int | None = None) -> tuple[list[list[float]], int]:
    if Q is None:
        Q = math.isqrt(N)
    dim = N - 1
    H = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
    total_low = 0
    for a in range(1, N):
        if N % a != 0:
            continue
        M = N // a
        if M == 1:
            continue
        units = [u for u in range(1, M) if math.gcd(u, M) == 1]
        idx = [a * u - 1 for u in units]
        k = len(units)
        divs = [d for d in range(1, M + 1) if M % d == 0 and d <= Q]
        exp_dim = sum(phi_star(d) for d in divs)
        basis: list[list[float]] = []
        for d in divs:
            for r in range(d):
                if math.gcd(r, d) != 1:
                    continue
                v = [1.0 if (u % d == r) else 0.0 for u in units]
                for _ in range(2):
                    for b in basis:
                        dot = sum(x * y for x, y in zip(v, b))
                        for i in range(k):
                            v[i] -= dot * b[i]
                nrm = math.sqrt(sum(x * x for x in v))
                if nrm > 1e-9:
                    basis.append([x / nrm for x in v])
        assert len(basis) == exp_dim
        total_low += len(basis)
        for b in basis:
            for i_pos, ii in enumerate(idx):
                bi = b[i_pos]
                if bi == 0.0:
                    continue
                row = H[ii]
                for j_pos, jj in enumerate(idx):
                    row[jj] -= bi * b[j_pos]
    return H, total_low


def build_major_arc_matrix(N: int, Q_maj: int, eta: float) -> list[list[float]]:
    raw = []
    for q in range(1, Q_maj + 1):
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            c = a / q
            if c > 0.5:
                c -= 1.0
            lo, hi = c - eta, c + eta
            if lo < -0.5:
                raw.append((-0.5, hi))
                raw.append((lo + 1.0, 0.5))
            elif hi > 0.5:
                raw.append((lo, 0.5))
                raw.append((-0.5, hi - 1.0))
            else:
                raw.append((lo, hi))
    raw.sort()
    ivs: list[list[float]] = [list(raw[0])]
    for a, b in raw[1:]:
        if a <= ivs[-1][1] + 1e-15:
            ivs[-1][1] = max(ivs[-1][1], b)
        else:
            ivs.append([a, b])
    meas = sum(b - a for a, b in ivs)
    dim = N - 1
    c_arr = [0.0] * dim
    c_arr[0] = meas
    for d in range(1, dim):
        twopid = 2.0 * math.pi * d
        c_arr[d] = sum((math.sin(twopid * b) - math.sin(twopid * a)) / twopid for a, b in ivs)
    return [[c_arr[abs(i - j)] for j in range(dim)] for i in range(dim)]


def jacobi_eig(A: list[list[float]], tol: float = 1e-11, max_sweeps: int = 35, need_vecs: bool = True):
    n = len(A)
    M = [row[:] for row in A]
    VT = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)] if need_vecs else []
    inv_n2 = 0.2 / (n * n)
    tiny = tol * 0.1
    for sweep in range(max_sweeps):
        s_off = 0.0
        max_off = 0.0
        for p in range(n - 1):
            row_p = M[p]
            for q in range(p + 1, n):
                v = abs(row_p[q])
                s_off += v
                if v > max_off:
                    max_off = v
        if max_off < tol or s_off < tol * n:
            break
        thresh = (s_off * inv_n2) if sweep < 3 else 0.0
        for p in range(n - 1):
            row_p = M[p]
            for q in range(p + 1, n):
                apq = row_p[q]
                if abs(apq) <= thresh or abs(apq) < tiny:
                    continue
                app = row_p[p]
                row_q = M[q]
                aqq = row_q[q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                row_p[p] = app - t * apq
                row_q[q] = aqq + t * apq
                row_p[q] = row_q[p] = 0.0
                for k in range(p):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                for k in range(p + 1, q):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                for k in range(q + 1, n):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                if need_vecs:
                    vp, vq = VT[p], VT[q]
                    for k in range(n):
                        vkp, vkq = vp[k], vq[k]
                        vp[k] = c * vkp - s * vkq
                        vq[k] = s * vkp + c * vkq
    eigs = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i])
    vecs = [[VT[i][r] for i in order] for r in range(n)] if need_vecs else []
    return [eigs[i] for i in order], vecs


def matmul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    k = len(B)
    m = len(B[0])
    BT = [[B[r][c] for r in range(k)] for c in range(m)]
    return [[sum(map(mul, row, col)) for col in BT] for row in A]


# ---------------------------------------------------------------------------
# SUITE 1: Theorems G1.1 & G1.2 + High-Conductor B_unif vs B + W_unif Phase
# ---------------------------------------------------------------------------

def suite1_weighted_short_divisor_operators() -> None:
    print("=== SUITE 1: Optimal Weighted Short-Divisor Operators Z_w (Theorems G1.1 & G1.2) ===")
    primes, is_p = sieve_primes(100_050)

    # 1A. Small-N sharp threshold N >= 10 for Theorem G1.1 & exact Fraction Taylor inequality for G1.2(a)
    # Check edge cases N in {7, 8, 9}: for N=7,8,9, all composites < N are divisible by 2 (4,6,8), so w(2)=1 gives g=1 > 1/omega_max(N)=1/2!
    for N_edge in (7, 8, 9):
        comps = [n for n in range(2, N_edge) if not is_p[n]]
        assert all(n % 2 == 0 for n in comps), f"Expected all composites < {N_edge} even"
        k_e, _ = omega_max_and_primorial(N_edge, primes)
        assert k_e == 2  # P_2 = 6 < N_edge, yet 3^2 = 9 >= N_edge!
    # For ALL N in [10, 500], verify p_{omega_max(N)}^2 < N!
    for N_chk in range(10, 501):
        k_c, P_c = omega_max_and_primorial(N_chk, primes)
        assert primes[k_c - 1] ** 2 < N_chk, f"Failed p_k^2 < N at N={N_chk}"
    # Exact threshold N >= 67 for m*(N) >= 2
    m66, _, _ = m_star_and_witness(66, primes)
    assert m66 == 1
    for N_chk in range(67, 501):
        m_c, _, _ = m_star_and_witness(N_chk, primes)
        assert m_c >= 2, f"Failed m*(N) >= 2 at N={N_chk}"
    print("  [PASS] Exact finite thresholds: N>=10 for G1.1 (p_k^2 < N, edge N=7,8,9 verified), N>=67 for m*(N)>=2.")

    # Exact Fraction proof of cosh(2u)*(1 - u^2) <= (1 - u^4/2)*(1 + u^2) on u in [0, 1]:
    # Coefficient of u^{2k} in cosh(2u)*(1 - u^2) is 4^k/(2k)! - 4^{k-1}/(2k-2)! = (4^{k-1}/(2k-2)!) * (4/(2k(2k-1)) - 1) < 0 for ALL k >= 2!
    for k_pow in range(2, 15):
        c_k = Fraction(4 ** k_pow, math.factorial(2 * k_pow)) - Fraction(4 ** (k_pow - 1), math.factorial(2 * k_pow - 2))
        assert c_k < 0
    c2 = Fraction(16, 24) - Fraction(4, 2)
    c3 = Fraction(64, 720) - Fraction(16, 24)
    assert c2 == Fraction(-4, 3) < Fraction(-1, 2)
    assert c3 == Fraction(-26, 45) < Fraction(-1, 2)
    print(f"  [PASS] Exact Fraction power-series certificate for G1.2(a): c2={c2} < -1/2, c3={c3} < -1/2, all c_k < 0 (k>=2) => g <= min(1, r^2/(m-1)).")

    # 1B. Exact discrete LP vs Chebyshev lower bound vs iterated-Markov upper bound (G1.2(a))
    # Maximize g s.t. P(x) = sum_{t=1}^r a_t C(x, t), g <= P(j) <= 1 for j=1..m.
    # Variables: g >= 0, a_t^+ >= 0, a_t^- >= 0 (t=1..r). Minimize -g.
    print("  -- Discrete LP verification of Theorem G1.2(a) (max degree-r gap on {0..m}):")
    for m, r in ((8, 2), (10, 2), (10, 3), (12, 2), (12, 3), (16, 3)):
        # vars: [g, a1+, a1-, ..., ar+, ar-]
        nvars = 1 + 2 * r
        c_obj = [-1.0] + [0.0] * (2 * r)
        A_ub, b_ub = [], []
        for j in range(1, m + 1):
            # P(j) <= 1
            row1 = [0.0]
            # g - P(j) <= 0
            row2 = [1.0]
            for t in range(1, r + 1):
                bjt = float(math.comb(j, t))
                row1.extend([bjt, -bjt])
                row2.extend([-bjt, bjt])
            A_ub.append(row1)
            b_ub.append(1.0)
            A_ub.append(row2)
            b_ub.append(0.0)
        val, sol = simplex_min_lp(c_obj, A_ub, b_ub)
        g_lp = -val
        x0 = Fraction(m + 1, m - 1)
        T0 = chebyshev_T_frac(r, x0)
        g_cheb = float((T0 - 1) / (T0 + 1))
        ov = Fraction(1, 1) - Fraction(r * r * (r - 1) * (r - 1), 2 * (m - 1) * (m - 1))
        A_bound = T0 / ov
        g_up = float((A_bound - 1) / (A_bound + 1))
        g_univ = min(1.0, (r * r) / (m - 1))
        assert g_cheb - 1e-9 <= g_lp <= g_up + 1e-9 <= g_univ + 1e-9, (g_cheb, g_lp, g_up, g_univ)
        print(f"    (m={m:2d}, r={r}): g_Cheb={g_cheb:.5f} <= g_LP={g_lp:.5f} <= g_iterA={g_up:.5f} <= r^2/(m-1)={g_univ:.5f}")

    # Exact LP verification of Theorem G1.2(b): min_{P(1..m) in [g,1]} sum_{t=1}^m C(m,t) |a_t|
    # Note: a_t = sum_{j=1}^t (-1)^{t-j} C(t, j) P(j), variables: P_1..P_m in [g, 1], u_1..u_m >= |a_t|.
    print("  -- Discrete LP verification of Theorem G1.2(b) (min symmetrized l^1 norm L_1(P)):")
    for m in (6, 8, 10, 12):
        res_line = []
        for g_val in (0.25, 0.5, 0.75, 1.0):
            # vars: P_1..P_m (shifted: y_j = P_j - g in [0, 1-g]), u_1..u_m >= 0
            # a_t = sum_{j=1}^t (-1)^{t-j} C(t,j) (y_j + g) = (-1)^{t-1} g + sum_{j=1}^t (-1)^{t-j} C(t,j) y_j
            c_obj = [0.0] * m + [float(math.comb(m, t)) for t in range(1, m + 1)]
            A_ub, b_ub = [], []
            for j in range(m):
                row = [0.0] * (2 * m)
                row[j] = 1.0
                A_ub.append(row)
                b_ub.append(1.0 - g_val)
            for t in range(1, m + 1):
                const_t = ((-1) ** (t - 1)) * g_val
                # a_t - u_t <= 0  and  -a_t - u_t <= 0
                r_pos = [0.0] * (2 * m)
                r_neg = [0.0] * (2 * m)
                for j in range(1, t + 1):
                    coeff = float(((-1) ** (t - j)) * math.comb(t, j))
                    r_pos[j - 1] = coeff
                    r_neg[j - 1] = -coeff
                r_pos[m + t - 1] = -1.0
                r_neg[m + t - 1] = -1.0
                A_ub.append(r_pos)
                b_ub.append(-const_t)
                A_ub.append(r_neg)
                b_ub.append(const_t)
            l1_min, _ = simplex_min_lp(c_obj, A_ub, b_ub)
            # Check exact 2^m - 1 at g = 1.0
            if g_val == 1.0:
                assert abs(l1_min - (2 ** m - 1)) < 1e-6
            # Check our explicit analytic lower bound (valid whenever floor(theta*m) >= 2):
            # Optimize over a small finite grid of (theta, eta) with floor(theta*m) >= 2:
            best_lb = 0.0
            for th_num in range(2, m):
                ell = th_num
                theta = ell / m
                if theta >= 0.99:
                    continue
                for eta in (0.1, 0.2, 0.3):
                    lb = eta * g_val * math.exp(math.log(1.0 / theta) * math.sqrt(((1.0 - eta) / (1.0 + eta)) * g_val * (ell - 1)))
                    if lb > best_lb:
                        best_lb = lb
            assert l1_min + 1e-6 >= best_lb, f"LB violation at m={m}, g={g_val}: {l1_min} < {best_lb}"
            res_line.append(f"g={g_val:.2f}:minL1={l1_min:.2f}>=LB({best_lb:.2f})")
        print(f"    m={m:2d}: " + " | ".join(res_line))

    # 1C. Construct explicit Z_unif and signed degree-2 Chebyshev Z_{w2} on real integers N = 50,000
    # plus check Mobius failure Z_{-mu}(210) = 0 at N = 225!
    N_mob = 225
    z_mob_210 = sum(-((-1) ** (bin(mask).count("1"))) for mask in range(1, 16)
                    if (d := (2 if mask & 1 else 1) * (3 if mask & 2 else 1) * (5 if mask & 4 else 1) * (7 if mask & 8 else 1)) <= 15)
    assert z_mob_210 == 0, f"Expected Z_{{-mu}}(210) = 0 at N=225, got {z_mob_210}"

    N_real = 50_000
    sN = math.isqrt(N_real)
    k_real, Pk_real = omega_max_and_primorial(N_real, primes)
    L_real = math.log(N_real)
    # Z_unif
    Z_unif = [0.0] * N_real
    Z_unif[1] = 1.0
    for p in primes:
        if p > sN:
            break
        for n in range(2 * p, N_real, p):
            Z_unif[n] += 1.0 / k_real
    assert max(abs(Z_unif[p]) for p in primes if p < N_real) == 0.0
    comp_unif = [Z_unif[n] for n in range(2, N_real) if not is_p[n]]
    assert abs(min(comp_unif) - 1.0 / k_real) < 1e-12
    assert abs(max(comp_unif) - 1.0) < 1e-12

    # Balanced 2-band hybrid degree-2 Chebyshev operator Z_{w2^hyb} on N = 50,000
    cut = int(N_real ** 0.25)
    x0 = Fraction(k_real + 1, k_real - 1)
    T0 = chebyshev_T_frac(2, x0)
    P2_1 = (T0 - chebyshev_T_frac(2, Fraction(k_real - 1, k_real - 1))) / (T0 + 1)
    P2_2 = (T0 - chebyshev_T_frac(2, Fraction(k_real - 3, k_real - 1))) / (T0 + 1)
    a1_f, a2_f = float(P2_1), float(P2_2 - 2 * P2_1)
    lam_bal = 1.0 / (1.0 + 3.0 * float(P2_1))
    Z_hyb2 = [0.0] * N_real
    Z_hyb2[1] = 1.0
    small_ps = [p for p in primes if p <= cut]
    med_ps = [p for p in primes if cut < p <= sN]
    l1_hyb2 = 0.0
    for p in small_ps:
        w = lam_bal * a1_f
        l1_hyb2 += abs(w)
        for n in range(2 * p, N_real, p):
            Z_hyb2[n] += w
    for i in range(len(small_ps)):
        for j in range(i + 1, len(small_ps)):
            d = small_ps[i] * small_ps[j]
            if d <= sN:
                w = lam_bal * a2_f
                l1_hyb2 += abs(w)
                for n in range(2 * d, N_real, d):
                    Z_hyb2[n] += w
    for p in med_ps:
        w = (1.0 - lam_bal) / 3.0
        l1_hyb2 += abs(w)
        for n in range(2 * p, N_real, p):
            Z_hyb2[n] += w
    assert max(abs(Z_hyb2[p]) for p in primes if p < N_real) == 0.0
    min_h2 = min(Z_hyb2[n] for n in range(2, N_real) if not is_p[n])
    max_h2 = max(Z_hyb2[n] for n in range(2, N_real) if not is_p[n])
    assert 1.0 / k_real < min_h2 and max_h2 <= 1.0 + 1e-12
    # [G1] Verify exact corrected indicator formula (P^+(n) <= N^{1/4}, NOT s_2(n)=0) on ALL 2<=n<N_real,
    # explicitly checking n = 2*3*227 = 1362 (sqfree, s1=2, s2=0, P^+=227 > 14)!
    s1_cnt = [0] * N_real
    s2_cnt = [0] * N_real
    sqf_flag = [True] * N_real
    pplus_real = [1] * N_real
    for p in primes:
        if p >= N_real:
            break
        for m in range(p, N_real, p):
            pplus_real[m] = p
            if p <= cut:
                s1_cnt[m] += 1
            elif p <= sN:
                s2_cnt[m] += 1
        p2 = p * p
        if p2 < N_real:
            for m in range(p2, N_real, p2):
                sqf_flag[m] = False
    for n in range(2, N_real):
        if is_p[n]:
            continue
        s1 = s1_cnt[n]
        s2 = s2_cnt[n]
        p2_val = a1_f * s1 + a2_f * (s1 * (s1 - 1) // 2)
        excl = a2_f if (sqf_flag[n] and pplus_real[n] <= cut and s1 == 2) else 0.0
        formula_val = lam_bal * (p2_val - excl) + (1.0 - lam_bal) * (s2 / 3.0)
        assert abs(Z_hyb2[n] - formula_val) < 1e-12, (n, Z_hyb2[n], formula_val)
    # Explicit witness n = 1362 = 2 * 3 * 227:
    assert sqf_flag[1362] and s1_cnt[1362] == 2 and s2_cnt[1362] == 0 and pplus_real[1362] == 227 > cut
    assert abs(Z_hyb2[1362] - lam_bal * (2 * a1_f + a2_f)) < 1e-12
    print(
        f"  [PASS] Real N={N_real} (k={k_real}): g(Z)={math.log(2)/L_real:.5f} < g(Z_unif)={1/k_real:.5f} "
        f"< g(Z_hyb2)={min_h2:.5f} (max={max_h2:.5f} <= 1, beats non-neg ceiling by {min_h2*k_real:.3f}x); "
        f"corrected P^+(n)<=N^(1/4) formula exact on all n<{N_real} incl. n=1362 ({Z_hyb2[1362]:.5f}); Z_{{-mu}}(210)=0 verified."
    )

    # 1D. High-conductor matrix comparison: B_unif vs B on N in {60, 100, 101, 120, 121, 139}
    print("  -- High-conductor matrix comparison B_unif vs B (SV-93 Suite 2A exact setup):")
    for N in (60, 100, 101, 120, 121, 139):
        L = math.log(N)
        sN_m = math.isqrt(N)
        k_m, _ = omega_max_and_primorial(N, primes)
        # Build Z (IP-40) and Z_unif
        Z_ip = [0.0] * N
        Z_ip[1] = 1.0
        Z_un = [0.0] * N
        Z_un[1] = 1.0
        for p in primes:
            if p > sN_m:
                break
            lp = math.log(p) / L
            for n in range(2 * p, N, p):
                Z_un[n] += 1.0 / k_m
            pk = p
            while pk <= sN_m:
                for n in range(2 * pk, N, pk):
                    Z_ip[n] += lp
                pk *= p
        H, _ = build_H_projector(N)
        M_maj = build_major_arc_matrix(N, Q_maj=3, eta=0.004)
        dim = N - 1
        ImM = [[(1.0 if i == j else 0.0) - M_maj[i][j] for j in range(dim)] for i in range(dim)]
        m_plus = N // 2

        def restrict_plus(A: list[list[float]]) -> list[list[float]]:
            out = [[0.0] * m_plus for _ in range(m_plus)]
            for i in range(m_plus):
                k1 = i + 1
                if 2 * k1 == N:
                    ri = A[k1 - 1]
                    for j in range(m_plus):
                        k2 = j + 1
                        out[i][j] = ri[k2 - 1] if 2 * k2 == N else (ri[k2 - 1] + ri[N - 1 - k2]) / math.sqrt(2.0)
                else:
                    r1, r2 = A[k1 - 1], A[N - 1 - k1]
                    for j in range(m_plus):
                        k2 = j + 1
                        out[i][j] = (r1[k2 - 1] + r2[k2 - 1]) / math.sqrt(2.0) if 2 * k2 == N else 0.5 * (
                            r1[k2 - 1] + r1[N - 1 - k2] + r2[k2 - 1] + r2[N - 1 - k2]
                        )
            return out

        Hp = restrict_plus(H)
        ImMp = restrict_plus(ImM)
        Sp = matmul(matmul(Hp, ImMp), Hp)
        s_eigs, s_vecs = jacobi_eig(Sp)
        thresh_P = 1.0 - L ** (-4)
        keep = [i for i, e in enumerate(s_eigs) if e >= thresh_P]
        rk = len(keep)
        Qp = [[s_vecs[r][i] for i in keep] for r in range(m_plus)]

        def spec_B(Z_vec: list[float]) -> list[float]:
            # B0 on V_+ is diagonal with entries (Z[k]+Z[N-k])/2 (and Z[N/2] at midpoint)
            b0 = [Z_vec[k] if 2 * k == N else 0.5 * (Z_vec[k] + Z_vec[N - k]) for k in range(1, m_plus + 1)]
            # Qp^T diag(b0) Qp
            B_mat = [[sum(Qp[r][i] * b0[r] * Qp[r][j] for r in range(m_plus)) for j in range(rk)] for i in range(rk)]
            eigs, _ = jacobi_eig(B_mat, need_vecs=False)
            return eigs

        e_ip = spec_B(Z_ip)
        e_un = spec_B(Z_un)
        ker_ip = sum(1 for e in e_ip if e < 1e-9)
        ker_un = sum(1 for e in e_un if e < 1e-9)
        assert ker_ip == ker_un, f"Kernel mismatch at N={N}: {ker_ip} vs {ker_un}"
        g_ip = math.log(2) / (2 * L)
        g_un = 1.0 / (2 * k_m)
        if N in (101, 121):  # u_N = 0
            assert e_un[0] >= g_un - 1e-9 and e_un[0] > 1.9 * e_ip[0], (N, e_un[0], e_ip[0])
        if N == 139:  # u_N = 1 (2 + 137)
            assert e_un[0] < g_un and e_un[1] > e_ip[1]
        print(
            f"    N={N:3d} (rk={rk:2d}, ker={ker_un}): "
            f"lam1(B)={e_ip[0]:.5f} [g={g_ip:.5f}] | lam1(B_unif)={e_un[0]:.5f} [g={g_un:.5f}] | "
            f"mean(B)={sum(e_ip)/rk:.4f}, mean(B_unif)={sum(e_un)/rk:.4f}"
        )

    # 1E. Relative HS perturbation comparison & W_h^{unif} variance / linear phase transition
    N_hs = 100_000
    sN_hs = math.isqrt(N_hs)
    L_hs = math.log(N_hs)
    k_hs, _ = omega_max_and_primorial(N_hs, primes)
    Z_ip_hs = [0.0] * N_hs
    Z_un_hs = [0.0] * N_hs
    Z_ip_hs[1] = Z_un_hs[1] = 1.0
    for p in primes:
        if p > sN_hs:
            break
        lp = math.log(p) / L_hs
        for n in range(2 * p, N_hs, p):
            Z_un_hs[n] += 1.0 / k_hs
        pk = p
        while pk <= sN_hs:
            for n in range(2 * pk, N_hs, pk):
                Z_ip_hs[n] += lp
            pk *= p
    u_N_hs = sum(1 for p in primes if p <= N_hs // 2 and is_p[N_hs - p])
    rel_ip = (math.log(2) / L_hs) * math.sqrt(u_N_hs) / math.sqrt(sum(x * x for x in Z_ip_hs[1:]))
    rel_un = (1.0 / k_hs) * math.sqrt(u_N_hs) / math.sqrt(sum(x * x for x in Z_un_hs[1:]))
    assert rel_un > 3.5 * rel_ip, f"Expected large relative HS amplification, got {rel_un/rel_ip}"
    print(
        f"  [PASS] Relative HS mutation at N={N_hs} (u_N={u_N_hs}): "
        f"Z={rel_ip:.5f} vs Z_unif={rel_un:.5f} (amplification {rel_un/rel_ip:.2f}x; "
        f"asymptotic (sqrt(3/8)/log2)*(L/log L) = {(math.sqrt(3/8)/math.log(2))*(L_hs/math.log(L_hs)):.2f}x)."
    )

    # W_h^{unif} variance, adjacent MSE ratio ~ 2, and explicit large-sieve linear predictor across growing H
    lo, hi = N_hs // 3 + 1, (2 * N_hs - 1) // 3
    J = hi - lo + 1
    w0_u = [Z_un_hs[N_hs - n] for n in range(lo, hi + 1)]
    w1_u = [Z_un_hs[N_hs + 2 - n] for n in range(lo, hi + 1)]
    m0 = sum(w0_u) / J
    var0 = sum((x - m0) ** 2 for x in w0_u) / J
    adj_mse = sum((a - b) ** 2 for a, b in zip(w1_u, w0_u)) / J
    ratio_adj = adj_mse / var0
    # Theoretical CRT variance: (1/k_hs)^2 * sum_{p <= sqrt(N)} (1/p)*(1 - 1/p)
    crt_var = (1.0 / (k_hs ** 2)) * sum((1.0 / p) * (1.0 - 1.0 / p) for p in primes if p <= sN_hs)
    assert abs(var0 / crt_var - 1.0) < 0.03, (var0, crt_var)
    # Note: for even shift 2h=2, p=2 is shared (so p=2 cancels in W_1 - W_0!), giving theoretical ratio:
    crt_adj = 2.0 * (1.0 / (k_hs ** 2)) * sum(1.0 / p for p in primes if 3 <= p <= sN_hs)
    assert abs(adj_mse / crt_adj - 1.0) < 0.03, (adj_mse, crt_adj)
    # Test explicit linear predictor \hat{W}_0 = beta + sum_{3<=p<=P_cut} (avg_{k<=H/p} W_{kp} - avg_{h<=H} W_h)
    pred_ratios = []
    for H_val, P_cut in ((60, 5), (300, 11), (1200, 19)):
        # Compute c_h = sum_{3<=p<=P_cut, p|h} 1/floor(H/p) - #{3<=p<=P_cut}/H
        ps_cut = [p for p in primes if 3 <= p <= P_cut]
        c_h = [0.0] * (H_val + 1)
        for p in ps_cut:
            Kp = H_val // p
            inv_Kp = 1.0 / Kp
            for h in range(p, H_val + 1, p):
                c_h[h] += inv_Kp
        sub_mean = len(ps_cut) / H_val
        for h in range(1, H_val + 1):
            c_h[h] -= sub_mean
        # Evaluate predictor on a stride-5 subsample (fast, exact enough for diagnostic)
        # Actually use full window via prefix-independent loop? Subsample 4000 points for <0.2s!
        idxs = range(lo, hi - 2 * H_val, 8)
        errs = []
        y_sub = []
        for n in idxs:
            pred = 0.0
            base = N_hs - n
            for h in range(1, H_val + 1):
                ch = c_h[h]
                if ch != 0.0:
                    pred += ch * Z_un_hs[base + 2 * h]
            y_sub.append(Z_un_hs[base])
            errs.append(Z_un_hs[base] - pred)
        my = sum(y_sub) / len(y_sub)
        vy = sum((v - my) ** 2 for v in y_sub) / len(y_sub)
        me = sum(errs) / len(errs)
        ve = sum((v - me) ** 2 for v in errs) / len(errs)
        pred_ratios.append((H_val, P_cut, ve / vy))
    # Verify monotonic reduction below 1 as H & P_cut grow!
    assert pred_ratios[0][2] < 0.90 and pred_ratios[2][2] < pred_ratios[0][2]
    print(
        f"  [PASS] W_unif at N={N_hs}: Var={var0:.6f} (CRT={crt_var:.6f}), AdjMSE={adj_mse:.6f} (CRT={crt_adj:.6f}, ratio={ratio_adj:.3f}); "
        f"explicit linear-predictor relMSE: " + ", ".join(f"(H={H},P<={P}):{r:.3f}" for H, P, r in pred_ratios)
    )


# ---------------------------------------------------------------------------
# SUITE 2: Theorems G2.1 & G2.2 (Multivariate Sub-Threshold Floor & Log Closure)
# ---------------------------------------------------------------------------

def suite2_multivariate_and_log_density() -> None:
    print("\n=== SUITE 2: Multivariate Sub-Threshold Floor (G2.1) & Log-Density Closure (G2.2) ===")
    primes, is_p = sieve_primes(250_050)

    # 2A. Theorem G2.1: Multivariate degree-D OLS on W_h^{(alpha)} (alpha < 1/(2D)) predicting FULL W_0
    prev_d2 = 0.0
    prev_d3 = 0.0
    for N in (30_000, 100_000, 250_000):
        L = math.log(N)
        Y = math.isqrt(N + 10)
        Y_a2 = int(N ** 0.20)  # alpha = 0.20 < 1/4 for D = 2
        Y_a3 = int(N ** 0.14)  # alpha = 0.14 < 1/6 for D = 3
        Z_full = [0.0] * (N + 10)
        Z_a2 = [0.0] * (N + 10)
        Z_a3 = [0.0] * (N + 10)
        for p in primes:
            if p > Y:
                break
            lp = math.log(p) / L
            pk = p
            while pk <= Y:
                for m in range(2 * pk, N + 10, pk):
                    Z_full[m] += lp
                if pk <= Y_a2:
                    for m in range(2 * pk, N + 10, pk):
                        Z_a2[m] += lp
                if pk <= Y_a3:
                    for m in range(2 * pk, N + 10, pk):
                        Z_a3[m] += lp
                pk *= p
        lo, hi = N // 3 + 1, (2 * N - 1) // 3
        J = hi - lo + 1
        ones = [1.0] * J
        w0 = [Z_full[N - n] for n in range(lo, hi + 1)]
        # D=2, alpha=0.20: bivariate deg-2 in (W_{-1}^{(0.20)}, W_1^{(0.20)}) + 4-var deg-2 in (W_{-2}, W_{-1}, W_1, W_2)
        wm1_2 = [Z_a2[N - 2 - n] for n in range(lo, hi + 1)]
        wp1_2 = [Z_a2[N + 2 - n] for n in range(lo, hi + 1)]
        cols_d2 = [
            ones, wm1_2, wp1_2,
            [x * x for x in wm1_2],
            [a * b for a, b in zip(wm1_2, wp1_2)],
            [x * x for x in wp1_2],
        ]
        mse_d2, _ = solve_ols(cols_d2, w0)
        # 4-variable degree-2 (15 monomials)
        wm2_2 = [Z_a2[N - 4 - n] for n in range(lo, hi + 1)]
        wp2_2 = [Z_a2[N + 4 - n] for n in range(lo, hi + 1)]
        vs = [wm2_2, wm1_2, wp1_2, wp2_2]
        cols_4v2 = [ones] + vs + [
            [a * b for a, b in zip(vs[i], vs[j])] for i in range(4) for j in range(i, 4)
        ]
        mse_4v2, _ = solve_ols(cols_4v2, w0)

        # D=3, alpha=0.14: bivariate deg-3 (10 monomials)
        wm1_3 = [Z_a3[N - 2 - n] for n in range(lo, hi + 1)]
        wp1_3 = [Z_a3[N + 2 - n] for n in range(lo, hi + 1)]
        cols_d3 = [ones]
        for deg in range(1, 4):
            for e1 in range(deg, -1, -1):
                e2 = deg - e1
                cols_d3.append([(a ** e1) * (b ** e2) for a, b in zip(wm1_3, wp1_3)])
        mse_d3, _ = solve_ols(cols_d3, w0)

        # Contrast: self-predictor W_0^{(0.20)} captures alpha^2 / 2 = 0.02 -> MSE ~ 0.105
        w0_self = [Z_a2[N - n] for n in range(lo, hi + 1)]
        mse_self, _ = solve_ols([ones, w0_self], w0)
        assert mse_d2 > prev_d2 and mse_d3 > prev_d3
        assert mse_self < mse_d2 - 0.008 and mse_d2 > 0.118 and mse_d3 > 0.108, (N, mse_self, mse_d2, mse_d3)
        if N >= 100_000:
            assert mse_d3 > 0.117, (N, mse_d3)
        prev_d2, prev_d3 = mse_d2, mse_d3
        print(
            f"  [PASS] G2.1 N={N:6d}: biv-deg2(a=0.20)={mse_d2:.5f}, 4var-deg2(a=0.20)={mse_4v2:.5f}, "
            f"biv-deg3(a=0.14)={mse_d3:.5f} -> 0.125 | self(a=0.20)={mse_self:.5f}"
        )

    # 2B. Theorem G2.2: Exact Fraction certification of (log 2)/8 & weight-exchange identity & log-density check
    # Certify log(2) = log((1+1/3)/(1-1/3)) = (2/3) * sum_{k=0}^{infty} 1/((2k+1)*9^k)
    s_lo = Fraction(0)
    for k in range(12):
        s_lo += Fraction(2, 3 * (2 * k + 1) * (9 ** k))
    # Remainder < (2 / (3 * 25 * 9^12)) * (9/8)
    s_hi = s_lo + Fraction(2, 3 * 25 * (9 ** 12)) * Fraction(9, 8)
    l2_8_lo, l2_8_hi = s_lo / 8, s_hi / 8
    sv93_lo = (s_lo * s_lo) / 8
    sv93_hi = (s_hi * (2 - s_lo)) / 8
    assert Fraction(60056, 1000000) < sv93_lo < l2_8_lo < l2_8_hi < sv93_hi < Fraction(113231, 1000000)
    assert Fraction(866433, 10000000) < l2_8_lo < l2_8_hi < Fraction(866435, 10000000)

    # Verify exact weight-exchange identity: sum_{2|N, b in I_N} 2/(N * J_N) = 1/b + O(b^{-2})
    for b_val in (100, 1000, 10_000):
        # b in (floor(N/3), floor((2N-1)/3)]
        w_sum = 0.0
        for N in range((3 * b_val) // 2 - 4, 3 * b_val + 6):
            if N % 2 != 0:
                continue
            lo_n, hi_n = N // 3 + 1, (2 * N - 1) // 3
            if lo_n <= b_val <= hi_n:
                J_n = hi_n - lo_n + 1
                w_sum += 2.0 / (N * J_n)
        rel_err = abs(w_sum * b_val - 1.0)
        assert rel_err < 15.0 / b_val, (b_val, w_sum * b_val)
    print(
        f"  [PASS] G2.2 exact Fraction: (log 2)/8 in [{float(l2_8_lo):.7f}, {float(l2_8_hi):.7f}] "
        f"inside SV-93 [{float(sv93_lo):.6f}, {float(sv93_hi):.6f}]; weight-exchange sum = 1/b + O(b^-2) verified."
    )

    # Empirical check of V_rough^loc on [50000, 200000]
    X_log = 200_000
    Pplus = [1] * (X_log + 10)
    for p in primes:
        if p > X_log + 5:
            break
        for m in range(p, X_log + 10, p):
            Pplus[m] = p
    acc, harm = 0.0, 0.0
    for b in range(50_000, X_log + 1):
        harm += 1.0 / b
        if Pplus[b + 2] * Pplus[b + 2] > b + 2:
            xloc = (math.log(Pplus[b]) / math.log(b)) if Pplus[b] * Pplus[b] > b else 0.0
            acc += ((0.5 - xloc) ** 2) / b
    v_emp = acc / harm
    assert 0.085 < v_emp < 0.098
    print(f"  [PASS] G2.2 empirical V_rough^loc on [50000, {X_log}]: {v_emp:.6f} (asymptotic limit (log 2)/8 = {math.log(2)/8:.6f}).")


# ---------------------------------------------------------------------------
# SUITE 3: SV-89 V9 Audit, SV-91 S_Q Elimination & w_- Parity Localization
# ---------------------------------------------------------------------------

def suite3_v9_sv91_and_parity() -> None:
    print("\n=== SUITE 3: SV-89 V9 Audit, SV-91 S_Q Elimination & w_- Parity Localization ===")

    # 3A. Exact Fraction check of SV-91 Theorem 1.2 exponents at v = 12/25
    v = Fraction(12, 25)
    # Four exponent margins:
    # M1 = 1 - 2v, M2 = 1 - a0 - v, M3 = 2 - a0 - 2k0 - 2v, M4 = 2 - 2(a0 + k0) - v
    # Check ALL corners of V9 B > A: a0 in [6/25, 1/2], k0 in [0, 6/25]
    min_margin_BA = Fraction(10)
    for a0 in (Fraction(6, 25), Fraction(1, 2)):
        for k0 in (Fraction(0), Fraction(6, 25)):
            ms = [1 - 2 * v, 1 - a0 - v, 2 - a0 - 2 * k0 - 2 * v, 2 - 2 * (a0 + k0) - v]
            assert all(m > 0 for m in ms), (a0, k0, ms)
            min_margin_BA = min(min_margin_BA, min(ms))
    assert min_margin_BA == Fraction(1, 50)
    # Check V9 A >= B max k0 = min(13/25 - b0/2, 19/25 - b0)
    k0_at_z = min(Fraction(13, 25) - Fraction(6, 25) / 2, Fraction(19, 25) - Fraction(6, 25))
    k0_at_half = min(Fraction(13, 25) - Fraction(1, 4), Fraction(19, 25) - Fraction(1, 2))
    assert k0_at_z == Fraction(2, 5) and k0_at_half == Fraction(13, 50)
    print(
        f"  [PASS] SV-91 Thm 1.2 at Q=N^{v}: B>A all corners strictly positive (min margin = {min_margin_BA}); "
        f"A>=B Type I S_Q ceiling k0 < {k0_at_z} (at b0=6/25) and k0 < {k0_at_half} (at b0=1/2)."
    )

    # 3B. Exact Fraction check of S_Q main-term identity (incl. ak > Q!):
    # sum_{l <= Q, (l, akN)=1} (mu(l)/phi(l)) * sum_{r <= Q/l, (r, lN)=1} mu^2(r)/phi(r) == sum_{q | ak, q <= Q} mu^2(q)/phi(q)
    def mu_phi(x: int) -> tuple[int, int]:
        m_val = 1
        ph = x
        t = x
        p = 2
        while p * p <= t:
            if t % p == 0:
                cnt = 0
                while t % p == 0:
                    t //= p
                    cnt += 1
                if cnt >= 2:
                    m_val = 0
                else:
                    m_val = -m_val
                ph = ph // p * (p - 1)
            p += 1
        if t > 1:
            m_val = -m_val
            ph = ph // t * (t - 1)
        return m_val, ph

    for N_t, Q_t, ak_list in ((60, 7, [1, 7, 11, 77]), (210, 15, [1, 11, 13, 143, 221])):
        for ak in ak_list:
            assert math.gcd(ak, N_t) == 1
            lhs = Fraction(0)
            for l in range(1, Q_t + 1):
                if math.gcd(l, ak * N_t) != 1:
                    continue
                ml, pl = mu_phi(l)
                if ml == 0:
                    continue
                inner = Fraction(0)
                for r in range(1, Q_t // l + 1):
                    if math.gcd(r, l * N_t) != 1:
                        continue
                    mr, pr = mu_phi(r)
                    if mr != 0:
                        inner += Fraction(1, pr)
                lhs += Fraction(ml, pl) * inner
            rhs = Fraction(0)
            for q in range(1, Q_t + 1):
                if ak % q == 0:
                    mq, pq = mu_phi(q)
                    if mq != 0:
                        rhs += Fraction(1, pq)
            assert lhs == rhs, f"Mismatch at N={N_t}, Q={Q_t}, ak={ak}: {lhs} != {rhs}"
    print("  [PASS] Exact Fraction S_Q main-term identity (SV-91 -> SV-89 eq.(13)) verified incl. ak > Q (77 > 7, 143 > 15, 221 > 15).")

    # 3C. [M1] Exact Fraction prime-by-prime local cancellation identity + primorial checks (N = 30030, 510510)
    odd_ps, _ = sieve_primes(500)
    for p in odd_ps:
        if p == 2:
            continue
        loc_avg = Fraction(1, p) * Fraction(p, p - 1) * (1 - Fraction(1, p * p)) + (1 - Fraction(1, p)) * (1 - Fraction(1, p * (p - 1)))
        assert loc_avg == 1, (p, loc_avg)
    # Primorial empirical verification of Theorem G3.3(2): sum_{(ab,N)=1, a in [A,2A], b in [B,2B]} mu^2(a) Lam*(N-ab) / (A*B) ~ phi(N)/N
    prim_reports = []
    for N_pr, B_lo, B_hi, A_lo, A_hi in (
        (30_030, 12, 24, 500, 1000),
        (510_510, 20, 40, 5000, 10000),
    ):
        _, phi_pr = mu_phi(N_pr)
        phi_rat = phi_pr / N_pr
        # Sieve Lam on [N_pr - B_hi*A_hi - 5, N_pr] and mu^2 on [1, A_hi]
        ps_pr, is_p_pr = sieve_primes(N_pr)
        sqf_a = [True] * (A_hi + 1)
        for p in ps_pr:
            p2 = p * p
            if p2 > A_hi:
                break
            for m in range(p2, A_hi + 1, p2):
                sqf_a[m] = False
        Lam_pr = [0.0] * (N_pr + 1)
        for p in ps_pr:
            lp = math.log(p)
            pk = p
            while pk <= N_pr:
                Lam_pr[pk] = lp
                pk *= p
        s_pr = 0.0
        for b in range(B_lo, B_hi + 1):
            if math.gcd(b, N_pr) != 1:
                continue
            for a in range(A_lo, A_hi + 1):
                if sqf_a[a] and math.gcd(a, N_pr) == 1:
                    m = N_pr - a * b
                    if m > 1 and Lam_pr[m] > 0.0 and math.gcd(m, N_pr) == 1:
                        s_pr += Lam_pr[m]
        area_pr = (B_hi - B_lo + 1) * (A_hi - A_lo + 1)
        emp_rat = s_pr / area_pr
        assert abs(emp_rat / phi_rat - 1.0) < 0.30, (N_pr, emp_rat, phi_rat)
        prim_reports.append(f"N={N_pr}: emp={emp_rat:.4f} vs phi(N)/N={phi_rat:.4f}")
    print("  [PASS] [M1] Exact Fraction local identity == 1 for all odd p<=500; primorial checks: " + "; ".join(prim_reports))

    # 3D. Parity-model w_- exact shell localization & row-sum violation on V9 at N = 100,000
    N = 100_000
    z = int(N ** (6 / 25))  # 15
    spf = list(range(N + 1))
    Lam = [0.0] * (N + 1)
    for i in range(2, N + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
            lp = math.log(i)
            pk = i
            while pk <= N:
                Lam[pk] = lp
                pk *= i
    mu = [0] * (N + 1)
    lam = [0] * (N + 1)
    mu[1] = lam[1] = 1
    for i in range(2, N + 1):
        p = spf[i]
        m = i // p
        lam[i] = -lam[m]
        mu[i] = 0 if m % p == 0 else -mu[m]
    beta = [0.0] * (N + 1)
    for b in range(2, N + 1):
        beta[b] = math.log(b)
    for k in range(2, z + 1):
        if Lam[k] > 0:
            lk = Lam[k]
            for b in range(k, N + 1, k):
                beta[b] -= lk

    # Shell breakdown of [J*lam, Lam*] / N (parity perturbation of [J, R])
    by_shell: dict[int, float] = {}
    tot_par = 0.0
    # Track row-sum L_mu(R_par - R) on shell k=0 (ALL b in [z+1, 2z] in area AB_k0, fixing M1 normalization!)
    L_mu_k0 = 0.0
    AB_k0 = 0.0
    for b in range(z + 1, N // (z + 1) + 1):
        k = int(math.floor(math.log2(b / z)))
        amax = (N - 1) // b
        if k == 0:
            AB_k0 += amax - z
        if math.gcd(b, N) != 1:
            continue
        lb = lam[b] * beta[b]
        if lb == 0.0:
            continue
        s = 0.0
        for a in range(z + 1, amax + 1):
            if mu[a] != 0 and math.gcd(a, N) == 1:
                m = N - a * b
                if Lam[m] > 0 and math.gcd(m, N) == 1:
                    s += Lam[m]
        contrib = lb * s
        tot_par += contrib
        by_shell[k] = by_shell.get(k, 0.0) + contrib
        if k == 0:
            # H_b(R_par - R) = lam(b) * sum_a mu^2(a) Lam*(N - ab) = lam(b) * s
            L_mu_k0 += abs(s)

    # Compute row-sum |H'_a(R_par - R)| on B > A shell a in [z+1, 2z], b in [N/(4z), N/(2z)] (ALL a in AB_hi!)
    L_beta_hi = 0.0
    AB_hi = 0.0
    b_lo_hi, b_hi_hi = N // (4 * z), N // (2 * z)
    for a in range(z + 1, 2 * z + 1):
        b_top = min(b_hi_hi, (N - 1) // a)
        AB_hi += max(0, b_top - b_lo_hi)
        if math.gcd(a, N) != 1:
            continue
        s_a = 0.0
        for b in range(b_lo_hi, b_top + 1):
            if math.gcd(b, N) == 1:
                m = N - a * b
                if Lam[m] > 0 and math.gcd(m, N) == 1:
                    s_a += lam[b] * beta[b] * Lam[m]
        L_beta_hi += abs(s_a)

    low_frac = sum(by_shell.get(k, 0.0) for k in range(5)) / tot_par  # B < 32*z (~1.5*sqrt(N))
    high_frac = sum(by_shell.get(k, 0.0) for k in by_shell if z * (2 ** k) > math.isqrt(N)) / tot_par
    far_frac = sum(by_shell.get(k, 0.0) for k in by_shell if z * (2 ** k) > 4 * math.isqrt(N)) / tot_par
    assert low_frac > 0.85, f"Expected >85% of parity mass in B < 32z, got {low_frac}"
    assert abs(high_frac) < 0.15 and abs(far_frac) < 0.05, (high_frac, far_frac)
    L_N = math.log(N)
    _, phi_N = mu_phi(N)
    phi_N_rat = phi_N / N  # 0.40 for N = 100,000
    assert abs((L_mu_k0 / AB_k0) / phi_N_rat - 1.0) < 0.25, (L_mu_k0 / AB_k0, phi_N_rat)
    assert L_beta_hi / (AB_hi * L_N) < 0.02, f"Expected tiny L_beta/(AB*L) on B>A, got {L_beta_hi/(AB_hi*L_N)}"
    print(
        f"  [PASS] V9 w_- parity audit at N={N} (z={z}, phi(N)/N={phi_N_rat:.2f}): [J*lam,Lam*]/N={tot_par/N:+.4f} "
        f"(B<32z holds {100*low_frac:.1f}%, B>sqrt(N) holds {100*high_frac:.1f}%, B>4*sqrt(N) holds {100*far_frac:.2f}%); "
        f"A>=B corner L_mu/(AB)={L_mu_k0/AB_k0:.3f} (~phi(N)/N={phi_N_rat:.2f}!) vs B>A L_beta/(AB*L)={L_beta_hi/(AB_hi*L_N):.4f}."
    )


def main() -> None:
    t0 = time.perf_counter()
    suite1_weighted_short_divisor_operators()
    suite2_multivariate_and_log_density()
    suite3_v9_sv91_and_parity()
    dt = time.perf_counter() - t0
    print(f"\nALL SV-96 CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
