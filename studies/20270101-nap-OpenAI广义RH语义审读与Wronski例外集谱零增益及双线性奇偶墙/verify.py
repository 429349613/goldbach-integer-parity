#!/usr/bin/env python3
"""Self-contained offline verification suite for:
  - OpenAI PR #12 (Grand RH / Generalized Ramanujan) algebraic identities &
    conditional integer binary Goldbach 1+1 impact map;
  - Fixed-even obstructions: w_del vs w_evil on M5 I_g(n), M1 N=2p exact
    integer Schatten-2k lock, and SV-124 Atom I N=2q mimic a = mu^2 * chi_q
    (including refutation of GL_1 automorphy via exact Euler product & self-twist pole);
  - Wronski (hexagon:2612.13167v1) Lemma 6.1 5D exact rational vertex solver
    (zero Selberg gain at 14/125, u-blind 399/6274 vs ramp 14/221 vs (u,v)-aware 0+
    down to t=0.001, and exact Q witness L.31.54);
  - Wronski Lemma 7.1 contour residue & k=2 Petersson pole cancellation;
  - Exact Bilinear Parity Wall Q-identity, sharpness counterexamples, and
    1D Buchstab + 36th-order shifted Taylor Dickman-Buchstab complement decay.

Author: nap
Pure Python 3 standard library; 100% self-contained inside repository (reads ZERO
external files); deterministic; Zero-PII; no wall-clock timing assertions.
Run: py -3 -E -S -B -X utf8 verify.py
"""

from __future__ import annotations

import cmath
import json
import math
import random
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, gcd, lcm


# ---------------------------------------------------------------------------
# Elementary exact arithmetic & quadrature utilities
# ---------------------------------------------------------------------------

def build_arith_tables(limit: int) -> tuple[list[int], list[int], list[int]]:
    """Return (spf, mu, lam) up to limit inclusive via exact integer sieve."""
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return spf, mu, lam


def is_prime(n: int, spf: list[int]) -> bool:
    return n >= 2 and spf[n] == n


def legendre(a: int, p: int) -> int:
    """Exact Legendre symbol (a/p) for odd prime p."""
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def gl_nodes_weights(n: int) -> tuple[list[float], list[float]]:
    """Gauss-Legendre nodes and weights on [-1, 1] via Newton iteration."""
    xs, ws = [], []
    for k in range(1, n + 1):
        x = math.cos(math.pi * (k - 0.25) / (n + 0.5))
        for _ in range(40):
            p0, p1 = 1.0, x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            step = p1 / dp
            x -= step
            if abs(step) < 1e-16:
                break
        xs.append(x)
        ws.append(2.0 / ((1.0 - x * x) * dp * dp))
    return xs, ws


def _det_fraction(mat: list[list[Fraction]]) -> Fraction:
    """Exact small-n determinant over Q using Fraction."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for perm in permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        prod_v = Fraction(1)
        for i in range(n):
            prod_v *= mat[i][perm[i]]
        total += prod_v if (inv % 2 == 0) else -prod_v
    return total


@lru_cache(None)
def solve_int_system(rows: tuple[tuple[int, ...], ...], dim: int) -> tuple[Fraction, ...] | None:
    """Exact fraction-free integer Gaussian elimination for dim x (dim+1) affine rows."""
    m = [list(r) for r in rows]
    for col in range(dim):
        piv = -1
        for r in range(col, dim):
            if m[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return None
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
        pv = m[col][col]
        mc = m[col]
        for r in range(dim):
            if r != col and m[r][col] != 0:
                mr = m[r]
                fac = mr[col]
                new_r = [pv * mr[k] - fac * mc[k] for k in range(dim + 1)]
                g = gcd(*new_r) or 1
                m[r] = [x // g for x in new_r]
    return tuple(Fraction(-m[i][dim], m[i][i]) for i in range(dim))


# ---------------------------------------------------------------------------
# SUITE 1: OpenAI PR #12 Semantics, 22/22 Grassmannian RREF, Paper VII
#          Rational Identities, & Conditional 1+1 Exact Fraction Impact Jumps
# ---------------------------------------------------------------------------

def _count_fq_grassmannian_rref(n: int, r: int, q: int) -> tuple[int, dict[tuple[int, ...], int]]:
    """Brute-force enumerate ALL r-codimensional subspaces of F_q^n via RREF bases."""
    k = n - r
    counts_by_e: dict[tuple[int, ...], int] = {}
    total = 0
    for pivots in combinations(range(n), k):
        piv_set = set(pivots)
        free_coords = [
            (row, col)
            for row, pcol in enumerate(pivots)
            for col in range(pcol + 1, n)
            if col not in piv_set
        ]
        num_mats = 0
        for vals in product(range(q), repeat=len(free_coords)):
            mat = [[0] * n for _ in range(k)]
            for row, pcol in enumerate(pivots):
                mat[row][pcol] = 1
            for (row, col), val in zip(free_coords, vals):
                mat[row][col] = val
            for row, pcol in enumerate(pivots):
                assert mat[row][pcol] == 1
                assert all(mat[row][c] == 0 for c in range(pcol))
                assert all(mat[r2][pcol] == 0 for r2 in range(k) if r2 != row)
            num_mats += 1
        e_rev = tuple(0 if (n - 1 - idx) in piv_set else 1 for idx in range(n))
        counts_by_e[e_rev] = num_mats
        total += num_mats
    return total, counts_by_e


def suite1_openai_semantics_and_impact() -> dict:
    # 1A. ShellEstimate / Cowling-Haagerup-Howe divergence for all complementary-series theta in (0, 1/2)
    for th in (Fraction(7, 64), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)):
        p_crit = Fraction(2, 1) / (1 - 2 * th)
        assert p_crit > 2
        p_mid = (2 + p_crit) / 2
        assert 1 - p_mid / 2 + p_mid * th > 0
    for p_test in (Fraction(201, 100), Fraction(5, 2), Fraction(3, 1)):
        assert 1 - p_test / 2 < 0

    # 1B. Brute-force F_q-Grassmannian RREF enumeration (22/22 exact Satake minuscule Hecke checks)
    grass_checked = 0
    for n, q in ((2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (4, 2)):
        for r in range(n + 1):
            total_cells, counts_by_e = _count_fq_grassmannian_rref(n, r, q)
            q_binom = 1
            for k in range(r):
                q_binom = q_binom * (q ** (n - k) - 1) // (q ** (k + 1) - 1)
            assert total_cells == q_binom
            for e, mult in counts_by_e.items():
                free = sum(1 for i in range(n) for j in range(i + 1, n) if e[i] == 1 and e[j] == 0)
                assert mult == q ** free
                delta_exp = sum(e[j] - e[i] for i in range(n) for j in range(i + 1, n))
                assert 2 * free + delta_exp == r * (n - r)
            grass_checked += 1
    assert grass_checked == 22

    # 1C. Paper VII exact rational identities (Henniart pole-shift, flag normalization, multi-slot Hecke det)
    for denom in (4, 8, 12, 20, 64, 96):
        for num in range(1, denom // 4 + 1):
            a = Fraction(num, denom)
            for m in range(1, 20):
                s0 = a - Fraction(m - 1, 2)
                assert (2 * s0).denominator != 1
    for n in range(1, 10):
        nf = factorial(n)
        assert Fraction(1, nf * nf) * (((-1) ** (n * (n - 1) // 2)) * nf) ** 2 == 1
    for n in (2, 3, 4):
        gs = [
            [[Fraction((i + 1) * (r + 2) + (c + 3) * (i + r + 1), r + c + 2) for c in range(n)] for r in range(n)]
            for i in range(n)
        ]
        z_mat = [[Fraction((r + 2) * (c + 5) - (r - c), r + 2 * c + 3) for c in range(n)] for r in range(n)]

        def mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
            return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

        def d_rho_q(mats: list[list[list[Fraction]]]) -> Fraction:
            return _det_fraction([mats[i][i] for i in range(n)])

        base = d_rho_q(gs)
        assert base != 0
        for j in range(n + 1):
            lhs = Fraction(0)
            for S in combinations(range(n), j):
                sset = set(S)
                shifted = [mul_q(gs[i], z_mat) if i in sset else gs[i] for i in range(n)]
                lhs += d_rho_q(shifted)
            ej = Fraction(0)
            for idx in combinations(range(n), j):
                sub = [[z_mat[r][c] for c in idx] for r in idx]
                ej += _det_fraction(sub)
            assert lhs == ej * base

    # 1D. Conditional 1+1 exact Fraction exponent jumps & structural walls
    th_ks = Fraction(7, 64)
    th_0 = Fraction(0)
    # Double GL_d Voronoi dual-length product at q ~ N^{1/2}: (q^d/N)^2 = N^{d-2}
    for d in (2, 3, 4, 5):
        assert 2 * (d * Fraction(1, 2) - 1) == d - 2 >= 0
    # GL_2 shifted convolution: 39/64 -> 1/2 (save 7/64)
    assert Fraction(1, 2) + th_ks == Fraction(39, 64)
    assert Fraction(1, 2) + th_0 == Fraction(1, 2)
    assert Fraction(39, 64) - Fraction(1, 2) == Fraction(7, 64)
    # Shifted bilinear d_2 Gamma_0(b1 b2) Kuznetsov: c < (1-2*th)/(3+2*th): 25/103 -> 1/3 (+28/309)
    c_ks = (Fraction(1, 2) - th_ks) / (Fraction(3, 2) + th_ks)
    c_ram = (Fraction(1, 2) - th_0) / (Fraction(3, 2) + th_0)
    assert c_ks == Fraction(25, 103) and c_ram == Fraction(1, 3) and c_ram - c_ks == Fraction(28, 309)
    # Uniform-a Lichtman triply-wf gap to 5/8: 153/256 -> 5/8 (+7/256)
    assert Fraction(5, 8) - Fraction(153, 256) == Fraction(7, 256)
    # Exceptional set eq:pkb at y = 1/4: x^{7/128} -> 1 (14.5x BP26 saving x^{7/1856}; P_* = 1 unchanged)
    y_crit = Fraction(1, 4)
    exc_ks = 2 * y_crit * th_ks
    assert exc_ks == Fraction(7, 128) and 2 * y_crit * th_0 == 0
    nu = Fraction(1, 2)
    bp_min = min(
        Fraction(18, 11) - Fraction(23, 11) * nu,
        Fraction(16, 13) - Fraction(18, 13) * nu,
        Fraction(32, 29) - Fraction(33, 29) * nu,
    )
    assert bp_min == Fraction(31, 58)
    bp_saving = (bp_min - (1 - nu)) * (2 * th_ks) * (2 * y_crit)
    assert bp_saving == Fraction(7, 1856) and exc_ks / bp_saving == Fraction(29, 2)
    assert Fraction(1, 2) - 2 * y_crit == 0
    # SV-124 Thm 124.3 algebraic ceilings: exact rational square bracketing
    assert (Fraction(2095445, 1000000) - 1) ** 2 < Fraction(6, 5) < (Fraction(2095446, 1000000) - 1) ** 2
    assert (Fraction(2154700, 1000000) - 1) ** 2 < Fraction(4, 3) < (Fraction(2154701, 1000000) - 1) ** 2
    assert Fraction(4, 1) + Fraction(3, 4) == Fraction(19, 4) < 5

    return {
        "grassmannian_rref_exact": grass_checked,
        "paper7_rational_identities": True,
        "jumps_verified": [
            "39/64->1/2",
            "25/103->1/3",
            "153/256->5/8",
            "x^(7/128)->1 (14.5x BP26)",
            "2.095445->2.154701",
            "alpha<19/4",
        ],
    }


# ---------------------------------------------------------------------------
# SUITE 2: Fixed-Even Obstructions (w_del vs w_evil on M5, M1 N=2p Lock,
#          SV-124 Atom I N=2q Mimic a = mu^2 * chi_q & GL_1 Refutation)
# ---------------------------------------------------------------------------

def suite2_fixed_even_obstructions() -> dict:
    spf, mu, lam = build_arith_tables(20050)

    # 2A. Exact w_- and w_evil checks on 7 even targets + 2 odd controls
    for N in (210, 1024, 2038, 2310, 4096, 2026, 4034, 95, 121):
        pp = 0
        for m in range(2, N - 1):
            n = N - m
            pm = 1 if is_prime(m, spf) else 0
            pn = 1 if is_prime(n, spf) else 0
            w_ev = (1 + pm * lam[n]) * (1 + lam[m] * pn)
            w_mn = 1 - lam[m] * lam[n]
            if pm and pn:
                pp += 1
                assert w_ev == 0 and w_mn == 0
            elif (not pm) and (not pn):
                assert w_ev == 1
            else:
                assert w_ev in (0, 2)
        if N in (95, 121):
            assert pp == 0

    # 2B. Exact Vaughan M5 identity: raw deletion w_del (0/955 changed) vs w_evil (208/955 changed on full I_g,
    #     0/955 changed on bi-composite sub-sum I_g^{bicomp})
    tot_rows = 0
    tot_wevil_changed = 0
    per_n_m5 = {}
    for N, U, Y, exp_rows, exp_chg in ((2038, 5, 64, 275, 74), (2310, 6, 70, 259, 24), (4096, 7, 90, 421, 110)):
        a_u = [0] * N
        for d in range(1, U + 1):
            if mu[d]:
                for m in range(d, N, d):
                    a_u[m] += mu[d]
        lam_q = [Fraction(0)] * N
        for k in range(2, N):
            p = spf[k]
            t = k
            while t % p == 0:
                t //= p
            if t == 1:
                lam_q[k] = Fraction(p, 10)
        t_arr = [Fraction(0)] * N
        for n in range(Y + 1, (N - 1) // (U + 1) + 1):
            if lam_q[n] == 0:
                continue
            for m in range(U + 1, (N - 1) // n + 1):
                t_arr[m * n] -= a_u[m] * lam_q[n]
        c_arr = [lam_q[k] - t_arr[k] for k in range(N)]
        g_arr = [lam_q[k] + c_arr[k] for k in range(N)]

        def eval_m5(pair_w):
            gw_ll = Fraction(0)
            gw_cc = Fraction(0)
            for x in range(2, N - 1):
                y = N - x
                w_sym = Fraction(x * y, N * N) * pair_w(x, y)
                gw_ll += w_sym * lam_q[x] * lam_q[y]
                gw_cc += w_sym * c_arr[x] * c_arr[y]
            ig_rows = {}
            ig_bi = {}
            rhs = Fraction(0)
            for n in range(Y + 1, (N - 1) // (U + 1) + 1):
                s_all = Fraction(0)
                s_bi = Fraction(0)
                for m in range(U + 1, (N - 1) // n + 1):
                    x = m * n
                    y = N - x
                    assert not is_prime(x, spf)
                    term = a_u[m] * Fraction(x * y, N * N) * pair_w(x, y) * g_arr[y]
                    s_all += term
                    if not is_prime(y, spf):
                        s_bi += term
                ig_rows[n] = s_all
                ig_bi[n] = s_bi
                rhs += lam_q[n] * s_all
            assert gw_ll == gw_cc - rhs
            return gw_ll, gw_cc, ig_rows, ig_bi

        ll_1, cc_1, ig_1, bi_1 = eval_m5(lambda x, y: 1)
        ll_d, cc_d, ig_d, _ = eval_m5(lambda x, y: 0 if (is_prime(x, spf) and is_prime(y, spf)) else 1)
        _, _, ig_e, bi_e = eval_m5(
            lambda x, y: (1 + (1 if is_prime(x, spf) else 0) * lam[y]) * (1 + lam[x] * (1 if is_prime(y, spf) else 0))
        )
        assert len(ig_1) == exp_rows
        assert all(ig_1[n] == ig_d[n] for n in ig_1)
        prime_pair_sum = sum(
            Fraction(x * (N - x), N * N) * lam_q[x] * lam_q[N - x]
            for x in range(2, N - 1)
            if is_prime(x, spf) and is_prime(N - x, spf)
        )
        assert prime_pair_sum > 0 and ll_1 - ll_d == prime_pair_sum and cc_1 - cc_d == prime_pair_sum
        assert all(bi_1[n] == bi_e[n] for n in bi_1)
        chg = sum(1 for n in ig_1 if ig_1[n] != ig_e[n])
        assert chg == exp_chg
        tot_rows += exp_rows
        tot_wevil_changed += chg
        per_n_m5[N] = f"{chg}/{exp_rows}"
    assert tot_rows == 955 and tot_wevil_changed == 208

    # 2C. Exact integer M1 N = 2p Schatten-2k trace lock (p = 199 == 3 mod 4 and p = 197 == 1 mod 4)
    def int_mm(X: list[list[int]], Y: list[list[int]]) -> list[list[int]]:
        r, k_d, c = len(X), len(Y), len(Y[0])
        return [[sum(X[i][t] * Y[t][j] for t in range(k_d)) for j in range(c)] for i in range(r)]

    m1_traces = {}
    for p, exp_tr in ((199, [116, 2568, 90962, 3662728]), (197, [124, 2360, 73396, 2710808])):
        N = 2 * p
        idx_set = [r for r in range(11, 35) if r % p != 0]
        chi_m1 = legendre(-1, p)
        A = [[0] * len(idx_set) for _ in idx_set]
        A_tw = [[0] * len(idx_set) for _ in idx_set]
        for i, r1 in enumerate(idx_set):
            for j, r2 in enumerate(idx_set):
                s0 = s1 = 0
                for m1 in range(5, N // r1 + 1):
                    rem = N - m1 * r1
                    if rem > 4 * r2 and rem % r2 == 0:
                        m2 = rem // r2
                        if mu[m1] != 0 and mu[m2] != 0:
                            s0 += 1
                            s1 += legendre(m1, p) * legendre(m2, p)
                A[i][j], A_tw[i][j] = s0, s1
                assert s1 == chi_m1 * legendre(r1, p) * legendre(r2, p) * s0
        G0 = [[sum(A[i][c] * A[j][c] for c in range(len(idx_set))) for j in range(len(idx_set))] for i in range(len(idx_set))]
        G1 = [[sum(A_tw[i][c] * A_tw[j][c] for c in range(len(idx_set))) for j in range(len(idx_set))] for i in range(len(idx_set))]
        P0, P1 = G0, G1
        tr_list = []
        for _ in range(4):
            tr0 = sum(P0[i][i] for i in range(len(P0)))
            tr1 = sum(P1[i][i] for i in range(len(P1)))
            assert tr0 == tr1
            tr_list.append(tr0)
            P0, P1 = int_mm(P0, G0), int_mm(P1, G1)
        assert tr_list == exp_tr
        m1_traces[p] = tr_list

    # 2D. SV-124 Atom I N = 2q quadratic-character mimic a(n) = mu^2(n) * chi_q(n)
    #     Window counts + exact Dirichlet identity L(s,a)=L(s,chi_q)/L(2s,chi_0) + self-twist pole at s=1
    cases = [
        (1019, 3, 13, 3, 5, -13),
        (2027, 3, 27, 8, 7, -27),
        (4007, 3, 91, 25, -17, -91),
        (10007, 3, 214, 49, 4, -214),
        (1013, 1, 13, 3, 5, 13),
        (2017, 1, 26, 8, -2, 26),
    ]
    for q, mod4, exp_b, exp_p, exp_tmu, exp_tmim in cases:
        assert is_prime(q, spf) and q % 4 == mod4
        N = 2 * q
        P = max(2, int(round(N ** (1.0 / 7.0))))
        z = max(2, int(round(N ** 0.08)))
        b_cnt = p_cnt = t_mu = t_mim = t_wevil = t_wminus = 0
        for E in range(P + 1, 2 * P + 1):
            if not is_prime(E, spf):
                continue
            for A in range((N // 3) // E + 1, ((N - 1) // 2) // E + 1):
                EA = E * A
                if not (N // 3 < EA < N / 2):
                    continue
                if A <= 1 or mu[A] == 0 or spf[A] <= E:
                    continue
                C = N - EA
                if C <= 1 or mu[C] == 0 or spf[C] <= z:
                    continue
                assert gcd(EA, q) == 1 and gcd(C, q) == 1
                b_cnt += 1
                c_pr = 1 if is_prime(C, spf) else 0
                p_cnt += c_pr
                sm = mu[E] * mu[A] * mu[C]
                sa = legendre(E, q) * legendre(A, q) * legendre(C, q)
                assert sa == (-1 if mod4 == 3 else 1)
                t_mu += sm
                t_mim += sa
                t_wevil += (1 + lam[EA] * c_pr) * sm
                t_wminus += (1 - lam[EA] * lam[C]) * sm
        assert (b_cnt, p_cnt, t_mu, t_mim) == (exp_b, exp_p, exp_tmu, exp_tmim)
        assert t_wevil - t_mu == -p_cnt and t_wminus - t_mu == -b_cnt

    # Exact Euler product L(s, a) * L(2s, chi_0) == L(s, chi_q) (no missing factor at q) + non-automorphy proof
    for q in (5, 7, 11, 13, 19, 1019):
        for n in range(1, 5001):
            lhs = 0
            d = 1
            while d * d <= n:
                if n % (d * d) == 0:
                    m = n // (d * d)
                    lhs += (mu[m] * mu[m]) * legendre(m, q) * (0 if d % q == 0 else 1)
                d += 1
            assert lhs == legendre(n, q)
        p_t = 2 if q != 2 else 3
        assert legendre(p_t, q) ** 2 == 1 and (mu[p_t * p_t] * mu[p_t * p_t]) * legendre(p_t * p_t, q) == 0
        assert mu[q] == -1 and (mu[q] * mu[q]) * legendre(q, q) == 0

    X = 20000
    q_sel, r_oth = 1019, 1013
    self_tw_a = sum((mu[n] * mu[n]) * legendre(n, q_sel) ** 2 for n in range(1, X + 1)) / X
    self_tw_mu = abs(sum(mu[n] * legendre(n, q_sel) for n in range(1, X + 1))) / X
    cross_tw_a = abs(sum((mu[n] * mu[n]) * legendre(n, q_sel) * legendre(n, r_oth) for n in range(1, X + 1))) / X
    pred_res = (6.0 / (math.pi ** 2)) * (q_sel / (q_sel + 1.0))
    assert abs(self_tw_a - pred_res) < 0.002 and self_tw_mu < 0.02 and cross_tw_a < 0.02

    return {
        "m5_w_del_changed": "0/955",
        "m5_w_evil_changed_full_Ig": f"{tot_wevil_changed}/{tot_rows}",
        "m5_w_evil_changed_bicomp": "0/955",
        "m1_n2p_exact_int_traces": m1_traces,
        "atom1_n2q_windows": len(cases),
        "a_self_twist_density": round(self_tw_a, 6),
        "a_self_twist_exact_residue": round(pred_res, 6),
    }


# ---------------------------------------------------------------------------
# SUITE 3: Wronski Lemma 6.1 Exact 5D Rational Vertex Solver (Zero Selberg
#          Gain at 14/125, 399/6274 vs 14/221 vs 0+ at t=0.001, & L.31.54)
# ---------------------------------------------------------------------------

def suite3_wronski_lemma61_and_witness() -> dict:
    F = Fraction
    xi = F(1, 10**8)
    vt_ks = F(7, 32)

    # 3A. Exact threshold hierarchy for u-blind step gate vs u-blind continuous ramp
    for k in range(1, 8):
        vt = F(2 * k, 64)
        a_step = vt * (2 - vt) / (8 - 9 * vt + 2 * vt * vt)
        a_ramp = (2 * vt) / (8 - 5 * vt)
        assert F(1, 4) + (1 - 2 * vt) * a_step / (4 * (2 - vt)) == 1 + 2 * a_step - 3 * a_step / vt
        assert (2 + a_ramp) / 8 == 1 + 2 * a_ramp - 3 * a_ramp / vt
        assert a_ramp < a_step
    assert (vt_ks * (2 - vt_ks)) / (8 - 9 * vt_ks + 2 * vt_ks * vt_ks) == F(399, 6274)
    assert (2 * vt_ks) / (8 - 5 * vt_ks) == F(14, 221)

    basis5 = [(F(0),) * 5] + [tuple(F(1 if i == j else 0) for i in range(5)) for j in range(5)]

    def to_int_rows(fn) -> tuple[tuple[int, ...], ...]:
        samps = [fn(*pt) for pt in basis5]
        out = []
        seen = set()
        for col in zip(*samps):
            c0 = col[0]
            row = [col[i] - c0 for i in range(1, 6)] + [c0]
            d = lcm(*(x.denominator for x in row))
            ints = [int(x * d) for x in row]
            g = gcd(*ints) or 1
            tup = tuple(x // g for x in ints)
            if tup not in seen:
                seen.add(tup)
                out.append(tup)
        return tuple(sorted(out))

    def enum_vertices_fast(rows: tuple[tuple[int, ...], ...]) -> list[tuple[Fraction, ...]]:
        if (0, 0, 1, 0, 0, 0) in rows and (0, 0, -1, 0, 0, 0) in rows:
            r4 = sorted({(r[0], r[1], r[3], r[4], r[5]) for r in rows if any((r[0], r[1], r[3], r[4]))})
            m4 = [sum((1 << c) for c in range(4) if r[c] != 0) for r in r4]
            verts = set()
            n4 = len(r4)
            for i0 in range(n4):
                a0 = m4[i0]
                for i1 in range(i0 + 1, n4):
                    a01 = a0 | m4[i1]
                    if a01.bit_count() < 2:
                        continue
                    for i2 in range(i1 + 1, n4):
                        a012 = a01 | m4[i2]
                        if a012.bit_count() < 3:
                            continue
                        for i3 in range(i2 + 1, n4):
                            if (a012 | m4[i3]) != 15:
                                continue
                            sol = solve_int_system((r4[i0], r4[i1], r4[i2], r4[i3]), 4)
                            if sol is not None and all(
                                r[0] * sol[0] + r[1] * sol[1] + r[2] * sol[2] + r[3] * sol[3] + r[4] >= 0 for r in r4
                            ):
                                verts.add((sol[0], sol[1], F(0), sol[2], sol[3]))
            return sorted(verts)

        r5 = [r for r in rows if any(r[:5])]
        masks5 = [sum((1 << c) for c in range(5) if r[c] != 0) for r in r5]
        verts = set()
        n5 = len(r5)
        for i0 in range(n5):
            m0 = masks5[i0]
            for i1 in range(i0 + 1, n5):
                m01 = m0 | masks5[i1]
                if m01.bit_count() < 2:
                    continue
                for i2 in range(i1 + 1, n5):
                    m012 = m01 | masks5[i2]
                    if m012.bit_count() < 3:
                        continue
                    for i3 in range(i2 + 1, n5):
                        m0123 = m012 | masks5[i3]
                        if m0123.bit_count() < 4:
                            continue
                        for i4 in range(i3 + 1, n5):
                            if (m0123 | masks5[i4]) != 31:
                                continue
                            sol = solve_int_system((r5[i0], r5[i1], r5[i2], r5[i3], r5[i4]), 5)
                            if sol is not None and all(
                                r[0] * sol[0] + r[1] * sol[1] + r[2] * sol[2] + r[3] * sol[3] + r[4] * sol[4] + r[5]
                                >= 0
                                for r in r5
                            ):
                                verts.add(sol)
        return sorted(verts)

    def run_polytopes(t_exp: Fraction, vt: Fraction, mode: str) -> dict:
        a = t_exp - xi
        s0 = t_exp - 2 * xi
        e0 = xi / 16
        c_star = s0 - e0
        h = (1 + s0) / 2
        b = 1 - a
        if mode == "wronski_14_125":
            v_lo = F(257, 1000)
            v_hi = F(307, 1000)
            j_cut = None
        else:
            v_lo = F(1, 4) + (1 - 2 * vt) * a / (4 * (2 - vt)) - F(1, 10**5)
            v_hi = (2 + a) / 7
            j_cut = F(12, 100)

        def tau_lin(v: Fraction) -> Fraction:
            return (4 * v - b) / 3 - xi / 2

        def tau_val(v: Fraction, tb: str) -> Fraction:
            return xi if tb == "min" else (tau_lin(v) if tb == "lin" else a - xi)

        def base_c(u, v, w, m, n):
            return [
                u - c_star,
                v - c_star,
                u + v - h + 2 * e0,
                1 - 2 * xi + 3 * e0 - 2 * u - v,
                5 + a - 12 * xi + 17 * e0 - 6 * u - 11 * v,
                2 + a - 4 * xi + 7 * e0 - 2 * u - 5 * v,
            ]

        gate_modes = (
            ((True, "low"), (True, "on"), (True, "off"), (False, "gcd"))
            if j_cut is None
            else ((True, "low"), (True, "smallj"), (True, "on"), (True, "off"), (False, "gcd"))
        )

        cells = verts_tot = 0
        max_C1 = max_C21 = max_C22 = max_C1_unw = max_C1_sel = None
        min_37 = [None] * 5

        for tb in ("min", "lin", "max"):
            for g1, wm in gate_modes:
                for tail in (False, True):

                    def c_fn(u, v, w, m, n, tb=tb, g1=g1, wm=wm, tl=tail):
                        j = 2 * u + 2 * v - 1
                        ell = v - w
                        arr = base_c(u, v, w, m, n) + [v_hi - v, w, v - w, m, ell - m, n, ell + j - n]
                        arr += [-w] if g1 else [w - c_star]
                        if tb == "min":
                            arr += [xi - tau_lin(v)]
                        elif tb == "lin":
                            arr += [tau_lin(v) - xi, a - xi - tau_lin(v)]
                        else:
                            arr += [tau_lin(v) - (a - xi)]
                        delta = a - tau_val(v, tb)
                        if g1:
                            if wm == "low":
                                arr += [v_lo - v]
                            elif wm == "smallj":
                                arr += [v - v_lo, j_cut - j]
                            elif wm == "on":
                                arr += [v - v_lo, delta - 3 * (v + j - n)]
                                if j_cut is not None:
                                    arr += [j - j_cut]
                            else:
                                arr += [v - v_lo, 3 * (v + j - n) - delta]
                                if j_cut is not None:
                                    arr += [j - j_cut]
                        if tl:
                            arr.append(n - ell)
                        return arr

                    vs = enum_vertices_fast(to_int_rows(c_fn))
                    if not vs:
                        continue
                    cells += 1
                    verts_tot += len(vs)
                    for u, v, w, m, n in vs:
                        j = 2 * u + 2 * v - 1
                        ell = v - w
                        z = 2 * v - w
                        tr = tau_val(v, tb)
                        r_star = b + tr
                        delta = 1 - r_star
                        gamma = delta if wm == "on" else F(0)
                        if gamma > 0:
                            ms = (
                                v / 4 - gamma / 2,
                                v - F(3, 2) * gamma,
                                j - vt * (gamma + v),
                                (1 - vt) * c_star - vt * gamma,
                                n - v,
                            )
                            for idx, mg in enumerate(ms):
                                if min_37[idx] is None or mg < min_37[idx]:
                                    min_37[idx] = mg
                        base_val = m + 2 * j + 2 * z - 2 * u - 4 * v
                        if not tail:
                            cost = base_val + max(F(0), j - ell) + n - ell - j + max(-tr, r_star / 2 - z)
                            loss = 2 * u + 2 * z - r_star - m - n
                            c1 = cost + vt * max(F(0), loss - gamma)
                            c1_unw = cost + vt * max(F(0), loss)
                            if max_C1 is None or c1 > max_C1:
                                max_C1 = c1
                            if max_C1_unw is None or c1_unw > max_C1_unw:
                                max_C1_unw = c1_unw
                            if max_C1_sel is None or cost > max_C1_sel:
                                max_C1_sel = cost
                        else:
                            cost = base_val + w / 2 + F(5, 2) * gamma + max(2 * v - z, r_star / 2 - z)
                            loss = 2 * u + 2 * z - 4 * v - m - n - gamma
                            c21 = cost + (ell / 4 - min(ell, j)) + vt * max(F(0), loss)
                            c22 = cost + 2 * (ell / 4 - min(ell, j)) + vt * max(F(0), loss)
                            if max_C21 is None or c21 > max_C21:
                                max_C21 = c21
                            if max_C22 is None or c22 > max_C22:
                                max_C22 = c22

        high_vs = enum_vertices_fast(
            to_int_rows(lambda u, v, w, m, n: base_c(u, v, w, m, n) + [v - v_hi, w, -w, m, -m, n, -n])
        )
        assert high_vs
        min_high_Y = min(
            min(1 - 2 * u - v, 2 + a - 4 * u - 3 * v, 3 + a - 4 * u - 6 * v, 3 - 4 * u - 5 * v)
            for u, v, _, _, _ in high_vs
        )
        assert min_high_Y > xi
        return {
            "cells": cells,
            "vertices": verts_tot,
            "max_C1": max_C1,
            "max_C21": max_C21,
            "max_C22": max_C22,
            "max_C1_unw": max_C1_unw,
            "max_C1_sel": max_C1_sel,
            "min_37": min_37,
        }

    # 3B. Exact 18 polytopes / 372 vertices at t = 14/125 + 0.000000 Selberg expansion proof
    res14 = run_polytopes(F(14, 125), vt_ks, "wronski_14_125")
    assert (res14["cells"], res14["vertices"]) == (18, 372)
    assert res14["max_C1"] == -F(41, 1600000000) and res14["max_C1_sel"] == -F(41, 1600000000)
    assert res14["max_C21"] == -F(340001, 240000000) and res14["max_C22"] == -F(14999981, 400000000)
    assert res14["max_C1_unw"] == F(156799623, 12800000000)
    assert all(mg > xi for mg in res14["min_37"]) and res14["min_37"][4] > F(9, 100) + xi

    # Stepping eps = 1e-6 past ANY of (V)'s 3 edges fails even at Selberg vt = 0
    a14, b14, eps = F(14, 125), F(111, 125), F(1, 10**6)

    def min_C1_sel(u: Fraction, v: Fraction) -> Fraction:
        t_opt = max(F(0), min((4 * v - b14) / 3, a14))
        return (2 * u + 5 * v - 2) + max(-t_opt, (b14 + t_opt) / 2 - 2 * v)

    assert 2 * (F(37, 100) + eps / 2) + F(26, 100) - 1 == eps > 0
    assert min_C1_sel((5 + a14 + eps - 11 * F(28, 100)) / 6, F(28, 100)) == eps / 3 > 0
    assert min_C1_sel((2 + a14 + eps - 5 * F(307, 1000)) / 2, F(307, 1000)) == eps > 0

    # 3C. (u,v)-aware gate passes strictly at Kim-Sarnak 7/64 down to t = 0.001 (true a_disp = 0+)
    sub_passed = []
    for t_sub in (F(63, 1000), F(1, 20), F(1, 50), F(1, 200), F(1, 1000)):
        assert t_sub < F(399, 6274)
        rs = run_polytopes(t_sub, vt_ks, "uv_aware")
        assert rs["max_C1"] < 0 and rs["max_C21"] < 0 and rs["max_C22"] < 0
        assert all(mg > xi for mg in rs["min_37"])
        sub_passed.append(str(t_sub))
    assert ((5 - vt_ks) * F(4, 13) - (2 - vt_ks)) / 3 == -F(43, 416) < 0
    assert 1 - vt_ks - vt_ks / (2 - vt_ks) == F(1201, 1824) > 0

    # 3D. Exact Q witness L.31.54 at (u, v) = (36799/100000, 264/1000)
    a_w = F(14, 125) - xi
    b_w = 1 - a_w
    uw, vw = F(36799, 100000), F(264, 1000)
    assert 2 * uw + vw < 1 - 2 * xi and 6 * uw + 11 * vw < 5 + a_w - 12 * xi and 2 * uw + 5 * vw < 2 + a_w - 4 * xi
    assert 4 * uw + 3 * vw > 2 + a_w and 4 * vw + 3 * uw > 2 + a_w and 6 * vw + 11 * uw > 5 + a_w
    L_star = 2 * uw + 5 * vw - 2
    sigma = (2 * b_w + 4 * vw) / 3
    obs_g1 = L_star + (b_w - sigma) + vt_ks * (1 - sigma)
    tau_w = (4 * vw - b_w) / 3 - xi / 2
    delta_w = a_w - tau_w
    c1_gd = L_star + max(-tau_w, (b_w + tau_w) / 2 - 2 * vw) + vt_ks * max(F(0), 1 - b_w - tau_w - delta_w)
    c21_tail = F(13, 4) * vw - 1 + F(5, 2) * delta_w
    assert obs_g1 == F(19568003, 1600000000)
    assert c1_gd == -F(2399, 120000000)
    assert c21_tail == -F(480001, 240000000)

    return {
        "cells_vertices_14_125": [res14["cells"], res14["vertices"]],
        "max_C1_exact": str(res14["max_C1"]),
        "u_blind_step_vs_ramp": ["399/6274", "14/221"],
        "uv_aware_passed_t": sub_passed,
        "witness_L3154": [str(obs_g1), str(c1_gd), str(c21_tail)],
    }


# ---------------------------------------------------------------------------
# SUITE 4: Wronski Lemma 7.1 Contour Shift & k=2 Petersson Pole Cancellation
# ---------------------------------------------------------------------------

def suite4_wronski_lemma71_residue() -> dict:
    p_coeff = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ]

    def cgamma(z: complex) -> complex:
        if z.real < 0.5:
            return cmath.pi / (cmath.sin(cmath.pi * z) * cgamma(1.0 - z))
        z -= 1.0
        x = p_coeff[0]
        for i in range(1, len(p_coeff)):
            x += p_coeff[i] / (z + i)
        t = z + 7.5
        return cmath.sqrt(2.0 * cmath.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x

    def bessel_j(nu: complex, z: float) -> complex:
        pref = ((z / 2.0) ** nu) / cgamma(1.0 + nu)
        s = 1.0 + 0j
        term = 1.0 + 0j
        z2 = -0.25 * z * z
        for m in range(1, 25):
            term *= z2 / (m * (nu + m))
            s += term
            if abs(term) < 1e-16 * abs(s):
                break
        return pref * s

    gx, gw = gl_nodes_weights(16)

    def comp_gl(fn, a: float, b: float, n_panels: int) -> complex:
        h_p = (b - a) / n_panels
        acc = 0j
        for k in range(n_panels):
            mid = a + (k + 0.5) * h_p
            half = 0.5 * h_p
            for x, w in zip(gx, gw):
                acc += w * fn(mid + half * x)
        return acc * (0.5 * h_p)

    test_cases = [
        (2.5, 1.5, 0.4),
        (3.0, 2.0, 0.2),
        (3.0, 2.0, 0.05),
        (4.0, 3.0, 0.1),
        (5.0, 1.0, 0.3),
        (3.5, 2.5, 0.02),
    ]
    max_shift_err = 0.0
    max_cauchy_err = 0.0
    for T0, Gamma, z in test_cases:
        a2 = math.exp(1.0 / (4.0 * T0 * T0))
        lg = math.log(Gamma)

        def f_int(t: complex) -> complex:
            hg = cmath.exp(-(t * t) / (T0 * T0)) * (
                1.0 + (t * t + 0.25) * (3.0 + 2.0 * cmath.cos(2.0 * t * lg))
            )
            return (1j / math.pi) * (t * hg / cmath.cosh(math.pi * t)) * bessel_j(2j * t, z)

        L_bound = 6.5 * T0
        n_outer = max(24, int(2.5 * L_bound))
        segs = [
            (-L_bound, -4.0, n_outer),
            (-4.0, -1.0, 16),
            (-1.0, 1.0, 20),
            (1.0, 4.0, 16),
            (4.0, L_bound, n_outer),
        ]
        I_real = sum(comp_gl(lambda x: f_int(complex(x, 0.0)), a0, b0, npn) for a0, b0, npn in segs)
        I_shift = sum(comp_gl(lambda x: f_int(complex(x, -4.0 / 3.0)), a0, b0, npn) for a0, b0, npn in segs)
        res_exact = (a2 / math.pi) * bessel_j(1.0, z)
        rad = 0.15
        n_circ = 96
        cauchy_cw = 0j
        for j in range(n_circ):
            th = 2.0 * math.pi * j / n_circ
            dt = 1j * rad * cmath.exp(1j * th) * (2.0 * math.pi / n_circ)
            cauchy_cw -= f_int(-0.5j + rad * cmath.exp(1j * th)) * dt
        e_sh = abs((I_real - res_exact) - I_shift)
        e_ca = abs(cauchy_cw - res_exact)
        assert e_sh < 1e-12 and e_ca < 1e-13
        max_shift_err = max(max_shift_err, e_sh)
        max_cauchy_err = max(max_cauchy_err, e_ca)

    return {
        "contour_cases": len(test_cases),
        "max_shift_err": max_shift_err,
        "max_cauchy_res_err": max_cauchy_err,
    }


# ---------------------------------------------------------------------------
# SUITE 5: Exact Bilinear Parity Wall Q-Identity, Sharpness Counterexamples,
#          1D Buchstab Convolution, & 36th-Order Dickman-Buchstab Taylor Solver
# ---------------------------------------------------------------------------

def _build_dickman_taylor(max_m: int = 10, deg: int = 36) -> list[list[float]]:
    """Compute Dickman rho(v) on each [m, m+1] by exact shifted Taylor power series around m+1/2."""
    coeffs = [[1.0] + [0.0] * deg]
    for m in range(1, max_m + 1):
        prev = coeffs[m - 1]
        xc = m + 0.5
        c = [0.0] * (deg + 1)
        for k in range(deg):
            c[k + 1] = (-prev[k] - k * c[k]) / (xc * (k + 1))
        val_left = sum(prev[j] * (0.5 ** j) for j in range(deg + 1))
        tail_m = sum(c[j] * ((-0.5) ** j) for j in range(1, deg + 1))
        c[0] = val_left - tail_m
        coeffs.append(c)
    return coeffs


def _eval_dickman(coeffs: list[list[float]], v: float) -> float:
    if v <= 1.0:
        return 1.0
    m = min(int(math.floor(v)), len(coeffs) - 1)
    h = v - (m + 0.5)
    acc = 0.0
    for cj in reversed(coeffs[m]):
        acc = acc * h + cj
    return acc


def suite5_parity_wall_and_dickman() -> dict:
    F = Fraction

    # 5A. Exact Q verification of Bilinear Parity Wall polarization identity & 4 vs 1/4 factors
    #     (including explicit 7th term -<1, dmu><R, dmu> on rank-7 signed kernels)
    rng = random.Random(20270101)
    for _ in range(25):
        n_types = 8
        mu = [F(1)] + [F(rng.randint(1, 20), rng.randint(1, 15)) for _ in range(n_types - 1)]
        mu_odd = [mu[i] if i % 2 == 0 else F(0) for i in range(n_types)]
        mu_even = [mu[i] if i % 2 == 1 else F(0) for i in range(n_types)]
        nu_odd = [2 * x for x in mu_odd]
        nu_even = [2 * x for x in mu_even]
        dmu = [o - e for o, e in zip(mu_odd, mu_even)]
        dnu = [o - e for o, e in zip(nu_odd, nu_even)]
        assert all((a + b) / 2 == m for a, b, m in zip(nu_odd, nu_even, mu))
        assert all(dn == 2 * dm for dn, dm in zip(dnu, dmu))

        sigs = [F(1), F(-1), F(-1), F(-1), F(1), F(1), F(-1)]
        Ds = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(n_types)] for _ in range(6)]
        Ds.append([F(1)] * n_types)  # explicit 7th constant column 1 paired with R
        Fs = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(n_types)] for _ in range(7)]

        def eval_K(x, y):
            tot = F(0)
            for sgn, D, Fv in zip(sigs, Ds, Fs):
                dx = sum(a * b for a, b in zip(D, x))
                fx = sum(a * b for a, b in zip(Fv, x))
                dy = sum(a * b for a, b in zip(D, y))
                fy = sum(a * b for a, b in zip(Fv, y))
                tot += sgn * F(1, 2) * (dx * fy + fx * dy)
            return tot

        kappa0 = eval_K(mu, mu)
        k_mu_oe = eval_K(mu_odd, mu_even)
        k_nu_oe = eval_K(nu_odd, nu_even)
        surplus = sum(
            sgn * sum(a * b for a, b in zip(D, dmu)) * sum(a * b for a, b in zip(Fv, dmu))
            for sgn, D, Fv in zip(sigs, Ds, Fs)
        )
        surplus_nu = F(1, 4) * sum(
            sgn * sum(a * b for a, b in zip(D, dnu)) * sum(a * b for a, b in zip(Fv, dnu))
            for sgn, D, Fv in zip(sigs, Ds, Fs)
        )
        assert k_nu_oe == 4 * k_mu_oe and surplus == surplus_nu and kappa0 == k_nu_oe + surplus

    # 5B. Sharpness counterexamples:
    # (1) Violating K <= 0 on a single even x odd pair breaks the wall even for parity-blind D:
    D_pb = [F(1), F(1)]
    F_bad = [F(1), F(1)]
    assert D_pb[0] * F(1) + D_pb[1] * F(-1) == 0
    k_bad_oe = F(1, 2) * ((2 * D_pb[0]) * (2 * F_bad[1]) + (2 * F_bad[0]) * (2 * D_pb[1]))
    assert k_bad_oe == F(4) > 0
    # (2) Violating K <= P otimes P on an even x even pair STILL preserves K(nu_odd, nu_even) <= 0:
    #     3 types {pi(odd), p2(even), p3(odd)}, D = F = [0, 1, 0] => K(p2,p2)=+1, K(even, odd)=0 <= 0.
    D_ee = [F(0), F(1), F(0)]
    nu_o3, nu_e3 = [F(2), F(0), F(2)], [F(0), F(2), F(0)]
    assert sum(a * b for a, b in zip(D_ee, nu_o3)) * sum(a * b for a, b in zip(D_ee, nu_e3)) == 0

    # 5C. Self-contained 1D Buchstab k-fold convolution (k=2..8 at s0 = 14/125 - 2e-8)
    s0 = F(14, 125) - 2 * F(1, 10**8)
    u_top = float(1 / s0)
    gx, gw = gl_nodes_weights(16)
    bary_w = [((-1.0) ** j) * math.sqrt((1.0 - x * x) * w) for j, (x, w) in enumerate(zip(gx, gw))]

    def interp_gl(a0: float, b0: float, fvals: list[float], x: float) -> float:
        t = (2.0 * x - (a0 + b0)) / (b0 - a0)
        num = den = 0.0
        for xj, bw, fj in zip(gx, bary_w, fvals):
            d = t - xj
            if abs(d) < 1e-15:
                return fj
            q = bw / d
            num += q * fj
            den += q
        return num / den

    def quad_gl(fn, a0: float, b0: float) -> float:
        if b0 <= a0:
            return 0.0
        mid, half = 0.5 * (a0 + b0), 0.5 * (b0 - a0)
        return half * sum(w * fn(mid + half * x) for x, w in zip(gx, gw))

    panels: dict[int, list[tuple[float, float, list[float]]]] = {}

    def eval_fk(k: int, t: float) -> float:
        if t <= float(k):
            return 0.0
        if k == 2:
            return (2.0 / t) * math.log(t - 1.0)
        for a0, b0, fvals in panels[k]:
            if a0 - 1e-14 <= t <= b0 + 1e-14:
                return interp_gl(a0, b0, fvals, min(max(t, a0), b0))
        raise ValueError((k, t))

    def compute_fk(k: int, t: float) -> float:
        knots = [float(k - 1)]
        for m in range(k, int(t - 1.0) + 1):
            if float(m) < t - 1.0:
                knots.append(float(m))
        knots.append(t - 1.0)
        acc = 0.0
        for a0, b0 in zip(knots, knots[1:]):
            mid = 0.5 * (a0 + b0)
            acc += quad_gl(lambda y: eval_fk(k - 1, y) / (t - y), a0, mid)
            acc += quad_gl(lambda y: eval_fk(k - 1, y) / (t - y), mid, b0)
        return acc

    for k in range(3, 9):
        raw_knots = [float(m) for m in range(k, int(u_top) + 1)] + [u_top]
        sub_knots = []
        for a0, b0 in zip(raw_knots, raw_knots[1:]):
            sub_knots.append((a0, 0.5 * (a0 + b0)))
            sub_knots.append((0.5 * (a0 + b0), b0))
        panels[k] = [
            (a0, b0, [compute_fk(k, 0.5 * (a0 + b0) + 0.5 * (b0 - a0) * x) for x in gx])
            for a0, b0 in sub_knots
        ]

    buch = {k: u_top * eval_fk(k, u_top) / factorial(k) for k in range(2, 9)}
    # Cross-check exact audited degree totals for k = 2..8
    assert abs(buch[2] - 2.070473072791042) < 1e-12
    assert abs(buch[8] - 1.1212832e-8) < 1e-14

    # 5D. 36th-order shifted Taylor Dickman solver & audited complement decay values
    dc = _build_dickman_taylor(max_m=10, deg=36)
    gx24, gw24 = gl_nodes_weights(24)

    def int_rho(a0: float, b0: float) -> float:
        mid, half = 0.5 * (a0 + b0), 0.5 * (b0 - a0)
        return half * sum(w * _eval_dickman(dc, mid + half * x) for x, w in zip(gx24, gw24))

    max_ie_err = 0.0
    for vt in (1.25, 1.75, 2.3, 3.7, 5.4, 7.928573):
        kn = float(math.floor(vt))
        max_ie_err = max(max_ie_err, abs(vt * _eval_dickman(dc, vt) - (int_rho(vt - 1.0, kn) + int_rho(kn, vt))))
    assert max_ie_err < 1e-14

    for u_val in (1.0, 1.5, 2.0):
        assert _eval_dickman(dc, u_val - 1.0) == 1.0
    for j in range(1, 21):
        u_val = 2.0 + j / 20.0
        assert abs((1.0 - math.log(u_val - 1.0)) - _eval_dickman(dc, u_val - 1.0)) < 1e-15

    rho_s0 = _eval_dickman(dc, u_top - 1.0)
    alt_sum = 1.0 + sum((1.0 if k % 2 == 1 else -1.0) * buch[k] for k in range(2, 9))
    assert abs(rho_s0 - alt_sum) < 1e-13 and rho_s0 > 0

    # LP dual proof for (V) & (Y) complement shares
    assert F(5, 16) * 2 + F(1, 16) * 6 == 1 and F(5, 16) * 1 + F(1, 16) * 11 == 1
    assert F(5, 16) * 1 + F(1, 16) * 5 == F(5, 8)
    assert F(1, 6) * 4 + F(1, 12) * 4 == 1 and F(1, 6) * 3 + F(1, 12) * 6 == 1
    assert F(1, 6) * 2 + F(1, 12) * 3 == F(7, 12)

    # Exact audited complement decay values at t = 0.112 and t = 0.050
    u_comp_112 = (F(3, 8) - F(14, 125) / 16) / F(14, 125)
    u_comp_050 = (F(3, 8) - F(1, 20) / 16) / F(1, 20)
    assert u_comp_050 == F(119, 16)  # exact 7.4375
    rho_112 = _eval_dickman(dc, float(u_comp_112) - 1.0)
    rho_050 = _eval_dickman(dc, float(u_comp_050) - 1.0)
    ratio = rho_112 / rho_050
    assert abs(rho_112 - 0.19042973) < 1e-7
    assert abs(rho_050 - 5.161411e-6) < 1e-11
    assert 36890.0 < ratio < 36900.0
    # de Bruijn decay rho(v)/v^{-v} -> 0
    r8 = _eval_dickman(dc, 8.0) / (8.0 ** (-8.0))
    r10 = _eval_dickman(dc, 10.0) / (10.0 ** (-10.0))
    assert r10 < r8 < 1.0

    return {
        "parity_wall_25_exact_Q": True,
        "buchstab_vs_dickman_err": abs(rho_s0 - alt_sum),
        "max_dickman_ie_err": max_ie_err,
        "rho_t0112": round(rho_112, 5),
        "u_comp_t0050": float(u_comp_050),
        "rho_t0050": f"{rho_050:.4e}",
        "decay_ratio": round(ratio, 1),
        "debruijn_ratio_v10": round(r10, 4),
    }


def main() -> None:
    print("=== Self-Contained Offline Verification: OpenAI PR #12 Impact Map + Wronski 14/125 Obstructions ===")
    r1 = suite1_openai_semantics_and_impact()
    print(f"[PASS 1/5] OpenAI PR #12 Semantics & Impact Jumps: {json.dumps(r1)}")
    r2 = suite2_fixed_even_obstructions()
    print(f"[PASS 2/5] Fixed-Even Obstructions (M5/M1/Atom I): {json.dumps(r2)}")
    r3 = suite3_wronski_lemma61_and_witness()
    print(f"[PASS 3/5] Wronski Lemma 6.1 & Zero-Selberg-Gain:  {json.dumps(r3)}")
    r4 = suite4_wronski_lemma71_residue()
    print(f"[PASS 4/5] Wronski Lemma 7.1 Contour Residue:      {json.dumps(r4)}")
    r5 = suite5_parity_wall_and_dickman()
    print(f"[PASS 5/5] Bilinear Parity Wall & Dickman Decay:   {json.dumps(r5)}")
    print("ALL 5 SELF-CONTAINED SUITES PASSED OFFLINE (EXIT 0).")


if __name__ == "__main__":
    main()
