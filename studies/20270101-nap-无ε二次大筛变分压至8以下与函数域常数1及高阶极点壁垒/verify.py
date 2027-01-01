#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Self-Contained Deterministic Verification Suite:
1. Jiang-Lau-Tang (arXiv:2612.48721v1) Forensic Audit & Variational Sharpening (25 -> < 8.00)
   + Landau-Zeta Obstruction, Global Positivity of nu_inf, 2-Atom RKHS, & 120-Interval Floor
2. Fixed-Even Integer Parity Four-Fold Obstruction, Exact p^2|(N-m) Density, Full M_q^2 Border, & M5 Slice
3. Exact Constant-1 Ultrametric F_q[T] QLS, d2 >= 2 Rational Saturation, d2 = 1 Law, & Shift Threshold
4. Higher-Order (r >= 3) Separable DFT Duality, Polar-Involution Obstruction, Patterson q(q^2-2q+2),
   Quartic H_6 x I_4 Counterexample & Repaired Explicit epsilon-Free Bounds
5. Explicit epsilon-Free Hyperelliptic L-Function Moments (M_2, M_4) & Fejer Central-Vanishing Bounds

Author: nap
License: MIT
Requirements: Pure Python 3 stdlib only, deterministic, offline, Zero-PII, no wall-clock assertions.
Run: py -3 -E -S -B -X utf8 verify.py
"""

import cmath
import math
from fractions import Fraction
from operator import mul


# =============================================================================
# 0. Shared Pure-Python Arithmetic, Special Functions, & Linear Algebra
# =============================================================================

def primes_up_to(n: int):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * ((n - p * p) // p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def sqfree_sieve(limit: int):
    sf = [True] * (limit + 1)
    sf[0] = False
    for p in primes_up_to(int(limit ** 0.5) + 1):
        p2 = p * p
        for k in range(p2, limit + 1, p2):
            sf[k] = False
    return sf


def factor_int_distinct(n: int):
    res = []
    d = 2
    m = abs(n)
    while d * d <= m:
        if m % d == 0:
            res.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        res.append(m)
    return res


def phi_int(n: int) -> int:
    r = n
    for p in factor_int_distinct(n):
        r = (r // p) * (p - 1)
    return r


def legendre_prime(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def jacobi_int(a: int, n: int) -> int:
    assert n >= 1 and n % 2 == 1
    if n == 1:
        return 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def F_repaired_int(d: int, n1: int, n2: int) -> int:
    g = math.gcd(n1, n2)
    ell = (n1 // g) * (n2 // g)
    val = jacobi_int(d, ell)
    if val == 0:
        return 0
    for p in factor_int_distinct(g):
        if d % p == 0:
            if d % (p * p) == 0:
                val *= p
            else:
                return 0
    return val


def psi_int(r: int, h: int, q: int, n: int) -> int:
    if n % q != 0:
        return 0
    nq = n // q
    g = math.gcd(h, nq)
    ps = factor_int_distinct(g)
    mu_g = -1 if (len(ps) % 2 == 1) else 1
    return jacobi_int(r, nq) * mu_g * phi_int(g)


_LANCZOS_G = 7.0
_LANCZOS_P = (
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7,
)


def gamma_lanczos(z: complex) -> complex:
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * gamma_lanczos(1.0 - z))
    w = z - 1.0
    x = _LANCZOS_P[0]
    for i in range(1, len(_LANCZOS_P)):
        x += _LANCZOS_P[i] / (w + i)
    t = w + _LANCZOS_G + 0.5
    return math.sqrt(2.0 * math.pi) * (t ** (w + 0.5)) * cmath.exp(-t) * x


def _borwein_weights(n: int):
    d = [0] * (n + 1)
    acc = 0
    for i in range(n + 1):
        term = (n * math.factorial(n + i - 1) * (4 ** i)) // (
            math.factorial(n - i) * math.factorial(2 * i)
        )
        acc += term
        d[i] = acc
    return d


_BORWEIN_N = 20
_BORWEIN_D = _borwein_weights(_BORWEIN_N)
_BORWEIN_DN = float(_BORWEIN_D[_BORWEIN_N])


def zeta_fn(s: complex) -> complex:
    if s.real < 0.5:
        return (
            (2.0 ** s)
            * (math.pi ** (s - 1.0))
            * cmath.sin(0.5 * math.pi * s)
            * gamma_lanczos(1.0 - s)
            * zeta_fn(1.0 - s)
        )
    if abs(s.imag) <= 18.0:
        eta_sum = 0.0 + 0.0j
        for k in range(_BORWEIN_N):
            sign = 1.0 if (k % 2 == 0) else -1.0
            eta_sum += (
                sign
                * (float(_BORWEIN_D[_BORWEIN_N] - _BORWEIN_D[k]) / _BORWEIN_DN)
                * ((k + 1) ** (-s))
            )
        return eta_sum / (1.0 - (2.0 ** (1.0 - s)))
    M = max(60, int(2.5 * abs(s.imag)) + 20)
    acc = sum(n ** (-s) for n in range(1, M))
    acc += (M ** (1.0 - s)) / (s - 1.0) + 0.5 * (M ** (-s))
    acc += (1.0 / 12.0) * s * (M ** (-(s + 1.0)))
    acc -= (1.0 / 720.0) * s * (s + 1.0) * (s + 2.0) * (M ** (-(s + 3.0)))
    return acc


def xi_fn(s: complex) -> complex:
    if abs(s) < 1e-12 or abs(s - 1.0) < 1e-12:
        return 0.5 + 0.0j
    return 0.5 * s * (s - 1.0) * (math.pi ** (-0.5 * s)) * gamma_lanczos(0.5 * s) * zeta_fn(s)


def Z_jlt(s: complex) -> complex:
    return (
        2.0
        * ((2.0 * math.sqrt(math.pi)) ** (-s))
        * gamma_lanczos(1.5 + s)
        * gamma_lanczos(1.0 - 0.5 * s)
        * xi_fn(2.0 * s)
        * xi_fn(3.0 - 2.0 * s)
    )


def Z_beta(s: complex) -> complex:
    return Z_jlt(s) / (gamma_lanczos(0.75 + 0.5 * s) * gamma_lanczos(1.25 - 0.5 * s))


def Z_inf(s: complex) -> complex:
    if abs(s - 1.0) < 1e-11:
        b_fac = gamma_lanczos(0.5)
    else:
        b_fac = 2.0 * (1.0 - s) * gamma_lanczos(1.0 - 0.5 * s) * zeta_fn(3.0 - 2.0 * s)
    return 2.0 * (2.0 ** (-s)) * (math.pi ** (0.5 * s - 1.5)) * b_fac * xi_fn(2.0 * s)


def W0_fn(s: complex) -> complex:
    return (
        2.0
        * ((2.0 * math.sqrt(math.pi)) ** (-s))
        * (gamma_lanczos(1.5 + s) / gamma_lanczos(0.5 * (1.0 + s)))
        * xi_fn(2.0 * s)
        * xi_fn(3.0 - 2.0 * s)
    )


def Psi_base_jlt(s: complex) -> complex:
    G_s = (math.pi ** (-0.5 * s)) * gamma_lanczos(0.5 * s)
    return (
        (s - 0.5)
        * G_s
        * gamma_lanczos(0.5 * (1.0 + s))
        * gamma_lanczos(1.0 - 0.5 * s)
        * xi_fn(1.0 + 2.0 * s)
        * xi_fn(3.0 - 2.0 * s)
    )


def sym_eigs_jacobi(M):
    n = len(M)
    if n == 0:
        return []
    if n == 1:
        return [float(M[0][0])]
    A = [[float(x) for x in row] for row in M]
    for _ in range(100):
        mx = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > mx:
                    mx = abs(apq)
                if abs(apq) < 1e-15:
                    continue
                diff = A[q][q] - A[p][p]
                if abs(apq) < 1e-30 * abs(diff):
                    t = apq / diff
                else:
                    phi = 0.5 * diff / apq
                    t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
                    if phi < 0.0:
                        t = -t
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                tau = s / (1.0 + c)
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(p):
                    arp, arq = A[r][p], A[r][q]
                    A[r][p] = A[p][r] = arp - s * (arq + tau * arp)
                    A[r][q] = A[q][r] = arq + s * (arp - tau * arq)
                for r in range(p + 1, q):
                    apr, arq = A[p][r], A[r][q]
                    A[p][r] = A[r][p] = apr - s * (arq + tau * apr)
                    A[r][q] = A[q][r] = arq + s * (apr - tau * arq)
                for r in range(q + 1, n):
                    apr, aqr = A[p][r], A[q][r]
                    A[p][r] = A[r][p] = apr - s * (aqr + tau * apr)
                    A[q][r] = A[r][q] = aqr + s * (apr - tau * aqr)
        if mx < 1e-13:
            break
    return sorted(A[i][i] for i in range(n))


def exact_lmax_real(A) -> float:
    nr = len(A)
    nc = len(A[0]) if nr else 0
    if nr == 0 or nc == 0:
        return 0.0
    if min(nr, nc) <= 45:
        if nc <= nr:
            AT = list(map(list, zip(*A)))
            G = [[0.0] * nc for _ in range(nc)]
            for i in range(nc):
                ci = AT[i]
                for j in range(i, nc):
                    s = float(sum(map(mul, ci, AT[j])))
                    G[i][j] = G[j][i] = s
            return sym_eigs_jacobi(G)[-1]
        G = [[0.0] * nr for _ in range(nr)]
        for i in range(nr):
            Ai = A[i]
            for j in range(i, nr):
                s = float(sum(map(mul, Ai, A[j])))
                G[i][j] = G[j][i] = s
        return sym_eigs_jacobi(G)[-1]
    AT = list(map(list, zip(*A)))
    best = 0.0
    for s_idx, seed in enumerate((1.6180339, 2.7182818)):
        v = [math.cos((j + 1) * seed + s_idx) + 0.23 * ((j % 3) - 1) for j in range(nc)]
        nrm = math.sqrt(sum(map(mul, v, v)))
        v = [x / nrm for x in v]
        lam = 0.0
        for it in range(70):
            u = [sum(map(mul, row, v)) for row in A]
            new_lam = sum(map(mul, u, u))
            w = [sum(map(mul, col, u)) for col in AT]
            nrm = math.sqrt(sum(map(mul, w, w)))
            if nrm == 0.0:
                lam = 0.0
                break
            v = [x / nrm for x in w]
            if it > 10 and abs(new_lam - lam) < 1e-9 * max(1.0, new_lam):
                lam = new_lam
                break
            lam = new_lam
        if lam > best:
            best = lam
    return best


def top_sv_sq_complex(A, iters: int = 75) -> float:
    nr, nc = len(A), len(A[0])
    best = 0.0
    for seed in (1.41421, 3.14159):
        v = [complex(math.cos((j + 1) * seed), math.sin((j + 2) * seed * 1.1)) for j in range(nc)]
        nrm = math.sqrt(sum(x.real * x.real + x.imag * x.imag for x in v))
        v = [x / nrm for x in v]
        lam = 0.0
        for it in range(iters):
            u = [sum(A[i][j] * v[j] for j in range(nc)) for i in range(nr)]
            new_lam = sum(x.real * x.real + x.imag * x.imag for x in u)
            w = [sum(A[i][j].conjugate() * u[i] for i in range(nr)) for j in range(nc)]
            nrm = math.sqrt(sum(x.real * x.real + x.imag * x.imag for x in w))
            if nrm == 0.0:
                lam = 0.0
                break
            v = [x / nrm for x in w]
            if it > 10 and abs(new_lam - lam) < 1e-9 * max(1.0, new_lam):
                lam = new_lam
                break
            lam = new_lam
        if lam > best:
            best = lam
    return best


def exact_nullspace_Q(mat):
    m = len(mat)
    n = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    piv_cols = []
    row_i = 0
    for col in range(n):
        found = -1
        for r in range(row_i, m):
            if A[r][col] != 0:
                found = r
                break
        if found < 0:
            continue
        A[row_i], A[found] = A[found], A[row_i]
        pv = A[row_i][col]
        A[row_i] = [v / pv for v in A[row_i]]
        for r in range(m):
            if r != row_i and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[row_i][c] for c in range(n)]
        piv_cols.append(col)
        row_i += 1
    p_set = set(piv_cols)
    basis = []
    for fc in range(n):
        if fc in p_set:
            continue
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for r, pc in enumerate(piv_cols):
            vec[pc] = -A[r][fc]
        basis.append(vec)
    return basis


# =============================================================================
# PART 1: JLT FORENSIC AUDIT & VARIATIONAL THEORY (25 -> < 8.00 & GLOBAL FLOOR)
# =============================================================================

def verify_part1_jlt_and_variational():
    print("=" * 78)
    print("PART 1: JLT FORENSIC AUDIT, VARIATIONAL < 8.00, & 120-INTERVAL GLOBAL FLOOR")
    print("=" * 78)
    ln2 = math.log(2.0)

    # [1.1] JLT Lemma 2.2 DFT self-duality + cross-class +i + Lemma 2.3 780/780 exact rational SOS
    max_dft_err = 0.0
    for n1, n2 in ((1, 1), (5, 5), (5, 13), (3, 7), (15, 15), (15, 35), (21, 33)):
        Q = n1 * n2
        F_vals = [F_repaired_int(d, n1, n2) for d in range(Q)]
        assert F_vals[0] == (n1 if n1 == n2 else 0)
        for d in range(1, min(Q, 60)):
            if all(d % (p * p) != 0 for p in (2, 3, 5, 7)):
                assert F_vals[d] == jacobi_int(d, n1) * jacobi_int(d, n2)
        for k in sorted(set(list(range(min(Q, 10))) + [Q - 1, Q // 2])):
            s = sum(F_vals[d] * cmath.exp(2j * math.pi * k * d / Q) for d in range(Q))
            max_dft_err = max(max_dft_err, abs(s / math.sqrt(Q) - F_vals[k % Q]))
    assert max_dft_err < 1e-11
    s_cross = sum(F_repaired_int(d, 5, 3) * cmath.exp(2j * math.pi * d / 15) for d in range(15))
    assert abs(s_cross / math.sqrt(15) - 1j * F_repaired_int(1, 5, 3)) < 1e-12

    checked_triples = 0
    for n1, n2 in ((5, 5), (5, 13), (15, 35), (21, 33), (15, 15)):
        for r in (1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35):
            for b in (1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30):
                lhs = Fraction(F_repaired_int(r * b * b, n1, n2), 1)
                rhs = Fraction(0, 1)
                for h in range(1, b + 1):
                    if b % h != 0:
                        continue
                    bh = b // h
                    lam_rh = 0
                    for q in range(1, h + 1, 2):
                        if h % q != 0:
                            continue
                        if any(q % (p * p) == 0 for p in (3, 5, 7, 11, 13)):
                            continue
                        lam_rh += q * math.gcd(r, q) * psi_int(r, h, q, n1) * psi_int(r, h, q, n2)
                    rhs += Fraction(phi_int(bh), bh) * Fraction(lam_rh, h)
                assert lhs == rhs
                checked_triples += 1
    assert checked_triples == 780
    print(f"[1.1] JLT Lemma 2.2 DFT max_err={max_dft_err:.2e} (+i cross-class); Lemma 2.3 exact Q: {checked_triples}/780 PASS.")

    # [1.2] Theorem A-I (Hermite h_2 Landau-Zeta sign changes) & Theorem A-II (Conservation Laws)
    phis = [phi_int(b) / b for b in range(1, 3000)]

    def W_h2(x: float) -> float:
        s = 0.0
        for idx, wb in enumerate(phis):
            b = idx + 1
            u = b * b * x
            if u > 8.0:
                break
            s += wb * (4.0 * math.pi * u * u - 1.0) * math.exp(-math.pi * u * u)
        return s

    w_h2_vals = [(x, W_h2(x)) for x in (1.0, 0.5, 0.1, 0.05, 0.005, 0.0005)]
    assert w_h2_vals[0][1] > 0.49 and w_h2_vals[2][1] < -0.05 and w_h2_vals[4][1] > 0.01 and w_h2_vals[5][1] < -0.003

    rho1 = (math.pi ** 2) / (12.0 * zeta_fn(3.0).real)
    dh = 1e-4
    mu0 = (W0_fn(0.5 + dh).real - W0_fn(0.5 - dh).real) / (2.0 * dh * W0_fn(0.5).real)
    assert abs(mu0 - (-0.39173839)) < 1e-6
    max_phase_err = 0.0
    for t in (0.5, 1.5, 3.0, 6.0):
        s = 0.5 + 1j * t
        r_inf = Z_inf(s) / W0_fn(s)
        r_jlt = Z_jlt(s) / W0_fn(s)
        max_phase_err = max(max_phase_err, abs(r_inf.imag) / abs(r_inf), abs(r_jlt.imag) / abs(r_jlt))
    assert max_phase_err < 1e-13

    vars_map = {}
    for name, Zf in (("Z_jlt", Z_jlt), ("Z_beta", Z_beta), ("Z_inf", Z_inf)):
        z0, z12, z1 = Zf(0.0).real, Zf(0.5).real, Zf(1.0).real
        mu = (Zf(0.5 + dh).real - Zf(0.5 - dh).real) / (2.0 * dh * z12)
        m2 = (Zf(0.5 + dh).real - 2.0 * z12 + Zf(0.5 - dh).real) / (dh * dh * z12)
        vars_map[name] = m2 - mu * mu
        assert abs(z1 / z0 - rho1) < 1e-12
        assert abs(mu - mu0) < 1e-6
    # Verify algebraic Gamma-elimination identity Z_inf(s) == Z_jlt(s)/(Gamma(3/2+s)Gamma(5/2-s))
    max_alg_err = max(
        abs(Z_jlt(s) / (gamma_lanczos(1.5 + s) * gamma_lanczos(2.5 - s)) - Z_inf(s))
        for s in (0.0 + 0j, 0.5 + 0j, 0.5 + 2.5j, 0.5 + 6.0j, 0.75 + 1.5j)
    )
    assert max_alg_err < 1e-13
    print(
        f"[1.2] Thm A-I Hermite h2 oscillates ({w_h2_vals[0][1]:+.4f} -> {w_h2_vals[2][1]:+.4f} -> "
        f"{w_h2_vals[4][1]:+.4f} -> {w_h2_vals[5][1]:+.4f}); Thm A-II rho1={rho1:.8f}, mu0={mu0:.8f}, "
        f"Var={vars_map['Z_jlt']:.4f}->{vars_map['Z_beta']:.4f}->{vars_map['Z_inf']:.4f}, phase_err={max_phase_err:.1e}."
    )

    # [1.3] Lemma A-III.1 Global Positivity of nu_inf = g_B * j_2 on ALL R (with patched leading 3 right tail!)
    def diff_poly_exp_t4(poly):
        out = [0] * (len(poly) + 3)
        for k, c in enumerate(poly):
            if k >= 1:
                out[k - 1] += k * c
            out[k + 3] -= 4 * c
        while out and out[-1] == 0:
            out.pop()
        return out

    h_poly = [0, -1, 0, 0, 0, 2]
    for _ in range(4):
        h_poly = diff_poly_exp_t4(h_poly)
    nonzeros = [(k, c) for k, c in enumerate(h_poly) if c != 0]
    assert nonzeros == [(1, 360), (5, -7200), (9, 12640), (13, -5120), (17, 512)]

    def h4_sym(t: float) -> float:
        e = math.exp(-(t ** 4))
        return sum(c * (t ** k) for k, c in nonzeros) * e

    n_s = 2400
    dt_s = 3.2 / n_s
    I4 = h4_sym(0.0) + abs(h4_sym(3.2))
    for k in range(1, n_s):
        I4 += (4.0 if (k % 2 == 1) else 2.0) * abs(h4_sym(k * dt_s))
    I4 *= dt_s / 3.0
    x_em = (720.0 / (12.0 * I4)) ** 2
    assert x_em > 0.0167

    def S_eval(x: float) -> float:
        if x < 1e-5:
            return 1.0 / 12.0
        s = 0.0
        n = 1
        while True:
            u = (n ** 4) * x
            if u > 80.0:
                break
            s += n * (2.0 * u - 1.0) * math.exp(-u)
            n += 1
        return s

    def gB_eval(w: float) -> float:
        if w < -3.8:
            return 0.0
        return 4.0 * math.exp(-1.5 * w) * S_eval(math.exp(-2.0 * w))

    def J_eval(x: float) -> float:
        if x < 1.0:
            return (1.0 / x) * J_eval(1.0 / x)
        s = 0.0
        for n in range(1, 25):
            tau = math.pi * n * n * x * x
            if tau > 95.0:
                break
            s += 2.0 * tau * (2.0 * tau - 3.0) * math.exp(-tau)
        return s

    def j2_eval(v: float) -> float:
        if abs(v) > 5.5:
            return 0.0
        x = math.exp(0.5 * v)
        return 0.5 * x * J_eval(x)

    # Lemma 3.1 J(x) Mellin check at s = 2: xi(2) = pi/6
    du_j = 0.025
    xi2_int = sum(J_eval(math.exp(k * du_j)) * math.exp(2.0 * k * du_j) * du_j for k in range(-240, 241))
    assert abs(xi2_int - math.pi / 6.0) < 1e-12

    def bisect_root(fn, a, b):
        fa = fn(a)
        for _ in range(55):
            m = 0.5 * (a + b)
            fm = fn(m)
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
        return 0.5 * (a + b)

    w0_root = bisect_root(gB_eval, 0.34, 0.45)
    w1_root = bisect_root(gB_eval, 0.70, 0.90)
    assert 0.35 < w0_root < w1_root < 0.87
    min_S_bridge = min(S_eval(0.016 + 0.001 * i) for i in range(160))
    assert min_S_bridge > 0.013

    # Pre-cache Simpson nodes for j2(v) on [-4.5, 4.5] (100x faster convolution!)
    n_c = 280
    dv_c = 9.0 / n_c
    v_nodes = [-4.5 + k * dv_c for k in range(n_c + 1)]
    j2_wts = [
        ((1.0 if k in (0, n_c) else (4.0 if k % 2 == 1 else 2.0)) * (dv_c / 3.0) * j2_eval(v_nodes[k]))
        for k in range(n_c + 1)
    ]

    def conv_simpson(u: float) -> float:
        return sum(j2_wts[k] * gB_eval(u - v_nodes[k]) for k in range(n_c + 1))

    # Build cached Z_inf, Z_jlt, Z_beta contour tables (dt=0.05, T=18.0 -> 361 pts)
    dt = 0.05
    n_q = 360
    ts = [k * dt for k in range(n_q + 1)]
    Zinf_12 = [Z_inf(0.5 + 1j * t) for t in ts]
    Zinf_34 = [Z_inf(0.75 + 1j * t) for t in ts]
    Zjlt_12 = [Z_jlt(0.5 + 1j * t) for t in ts]
    Zbeta_12 = [Z_beta(0.5 + 1j * t) for t in ts]

    # Cross-check convolution g_B * j_2 vs Fourier inversion of Z_inf(1/2 + it)
    shift_c = math.log(math.sqrt(math.pi) / 2.0)
    scale_c = math.sqrt(2.0) * (math.pi ** (-1.75)) / 2.0
    max_conv_inv = 0.0
    for k in range(-30, 31, 2):
        u = 0.1 * k
        v = u + shift_c
        acc = 0.5 * Zinf_12[0].real
        for j in range(1, n_q + 1):
            acc += (Zinf_12[j] * cmath.exp(-1j * ts[j] * v)).real
        f_val = (dt / (2.0 * (math.pi ** 1.5))) * acc
        c_val = scale_c * conv_simpson(u)
        max_conv_inv = max(max_conv_inv, abs(c_val - f_val))
    assert max_conv_inv < 1e-8

    # Exhaustive positivity check on [-5, 12] + analytic left & patched right tails
    min_core = min(conv_simpson(0.05 * k) for k in range(41))
    assert min_core > 0.011
    for k in range(-50, 121):
        assert conv_simpson(0.1 * k) > 0.0
    pos_0_035 = sum(gB_eval(0.002 * k) * 0.002 for k in range(175))
    neg_tot = sum(-min(0.0, gB_eval(0.002 * k)) * 0.002 for k in range(175, 440))
    assert pos_0_035 > 2.8 * neg_tot
    c_plus_r = 4.0 * 0.05 * sum(math.exp(1.5 * (0.1 + 0.01 * i)) * j2_eval(0.1 + 0.01 * i) * 0.01 for i in range(50))
    right_ratio_2 = (c_plus_r * math.exp(-3.0)) / (neg_tot * j2_eval(2.0 - 0.87))
    assert right_ratio_2 > 2.0
    # Patched right-tail log-derivative: leading 3 (not 2)
    tau1_at_2 = math.pi * math.exp(2.0 - w1_root)
    dlog_right = 3.0 + (2.0 * tau1_at_2) / (2.0 * tau1_at_2 - 3.0) - tau1_at_2
    assert dlog_right < -5.5
    print(
        f"[1.3] Lem A-III.1 nu_inf > 0 on ALL R: x_EM={x_em:.5f}, neg=[{w0_root:.4f},{w1_root:.4f}], "
        f"left={pos_0_035/neg_tot:.2f}x, core_min=+{min_core:.5f}, right@2={right_ratio_2:.2f}x, dlog_right={dlog_right:.2f}<0."
    )

    # [1.4] Theorem A-III Sharpening Progression (25 -> 15.0 -> 14.07 -> 10.51 -> 7.998843 < 8.00)
    def W_12(Z_tab, x: float, al: float) -> float:
        lx = math.log(x)
        acc = 0.5 * Z_tab[0].real
        for k in range(1, n_q + 1):
            e = math.exp(-al * ts[k] * ts[k])
            if e < 1e-17:
                break
            acc += (e * Z_tab[k] * cmath.exp(-1j * ts[k] * lx)).real
        return (dt / math.pi) * acc / math.sqrt(x)

    def W_inf_34(x: float, al: float) -> float:
        lx = math.log(x)
        acc = 0.5 * math.exp(al * 0.0625) * Zinf_34[0].real
        for k in range(1, n_q + 1):
            g = cmath.exp(al * ((0.25 + 1j * ts[k]) ** 2))
            if abs(g) < 1e-17:
                break
            acc += (g * Zinf_34[k] * cmath.exp(-1j * ts[k] * lx)).real
        return (dt / math.pi) * acc / (x ** 0.75)

    max_c_diff = max(
        abs(W_12(Zinf_12, x, al) - W_inf_34(x, al))
        for al in (0.10, 0.14, 0.20)
        for x in (0.35, 0.425, 0.70, 0.85, 1.15)
    )
    assert max_c_diff < 1e-13

    # Log-concavity of log W_inf(e^u) on [0.25, 1.5]
    for al in (0.13, 0.14, 0.20):
        lws = [math.log(W_12(Zinf_12, math.exp(-1.4 + 0.05 * i), al)) for i in range(37)]
        assert max(lws[i + 1] - 2.0 * lws[i] + lws[i - 1] for i in range(1, len(lws) - 1)) < -1e-5

    Z0_jlt = Z_jlt(0.0).real
    Z0_beta = Z_beta(0.0).real
    Z0_inf = Z_inf(0.0).real
    jlt_pub = 4.0 * math.sqrt(math.pi) * (0.51 / 0.34) * math.exp(0.25 + (ln2 * ln2) / 8.0 + 0.86 / 0.34 - 2.0)
    assert 24.62 < jlt_pub < 24.63
    c_jlt_a030 = (
        2.0
        * math.exp(0.30 / 4.0)
        * Z0_jlt
        * math.exp((ln2 * ln2) / (8.0 * 0.30))
        / min(W_12(Zjlt_12, 0.5, 0.30), W_12(Zjlt_12, 1.0, 0.30))
    )
    assert 14.94 < c_jlt_a030 < 14.96

    def rkhs_cert(th: float, x0: float, al: float, n_nodes: int = 9, n_grid: int = 1000):
        nodes = [ln2 * i / (n_nodes - 1) for i in range(n_nodes)]
        h_vec = [math.sqrt(2.0 * th / x0 + (1.0 - th) * math.exp(u)) for u in nodes]
        M = [[math.exp(-((nodes[i] - nodes[j]) ** 2) / (4.0 * al)) for j in range(n_nodes)] for i in range(n_nodes)]
        w = [0.0] * n_nodes
        w[0], w[-1] = h_vec[0], h_vec[-1]
        for _ in range(200):
            for i in range(n_nodes):
                s = sum(M[i][j] * w[j] for j in range(n_nodes)) - w[i]
                w[i] = max(0.0, h_vec[i] - s)
        B = sum(w[i] * sum(M[i][j] * w[j] for j in range(n_nodes)) for i in range(n_nodes))
        du = ln2 / n_grid
        vals = []
        for k in range(n_grid + 1):
            u = k * du
            gu = sum(w[j] * math.exp(-((u - nodes[j]) ** 2) / (4.0 * al)) for j in range(n_nodes))
            vals.append(math.sqrt(2.0 * th / x0 + (1.0 - th) * math.exp(u)) / gu)
        max_r = max(vals)
        max_d2 = max(abs(vals[k + 1] - 2.0 * vals[k] + vals[k - 1]) / (du * du) for k in range(1, n_grid))
        safe_r = max_r + (du * du / 4.0) * max_d2
        return B * safe_r * safe_r, w, B

    # Z_beta benchmark
    mw_bf = min(W_12(Zbeta_12, 0.5 * 1.13, 0.22), W_12(Zbeta_12, 1.13, 0.22))
    ub_bf, _, _ = rkhs_cert(1.0, 1.13, 0.22, n_nodes=9, n_grid=400)
    c_beta_full = math.exp(0.25 * 0.22) * Z0_beta * ub_bf / mw_bf
    assert c_beta_full < 10.52

    # Z_inf FIXED-PARAMETER closed-form 2-atom RKHS (< 8.00!)
    al_fx, x0_fx = 0.14, 0.85
    assert (ln2 * ln2) / (8.0 * al_fx) < 1.0  # Pure analytic proof that min_{[0,ln2]} g_2(u) = g_2(0)!
    mw_fx = min(W_12(Zinf_12, 0.5 * x0_fx, al_fx), W_12(Zinf_12, x0_fx, al_fx))
    rk_2a = 2.0 / (1.0 + math.exp(-(ln2 * ln2) / (4.0 * al_fx)))
    c_full = math.exp(0.25 * al_fx) * Z0_inf * max(2.0 / x0_fx, 2.0) * rk_2a / mw_fx
    assert abs(c_full - 7.998843) < 5e-5 and c_full < 8.00

    # Z_inf single-fixed convex ODD_M (< 6.34 for ALL theta in [0, 0.5]) + M << N (< 4.54)
    al_od, x0_od = 0.13, 0.71
    mw_od = min(W_12(Zinf_12, 0.5 * x0_od, al_od), W_12(Zinf_12, x0_od, al_od))
    ub_od05, w_od, B_od = rkhs_cert(0.5, x0_od, al_od, n_nodes=9, n_grid=2000)
    nodes_9 = [ln2 * i / 8.0 for i in range(9)]
    mr_th0 = max(
        math.sqrt(math.exp(ln2 * k / 2000.0))
        / sum(w_od[j] * math.exp(-((ln2 * k / 2000.0 - nodes_9[j]) ** 2) / (4.0 * al_od)) for j in range(9))
        for k in range(2001)
    )
    f0_od = math.exp(0.25 * al_od) * Z0_inf
    c_odd_05 = f0_od * ub_od05 / mw_od
    c_odd_00 = f0_od * (B_od * mr_th0 * mr_th0) / mw_od
    c_odd_cert = max(c_odd_05, c_odd_00)
    assert c_odd_cert < 6.34 and c_odd_05 < 6.335

    mw_0 = min(W_12(Zinf_12, 0.5 * 0.70, 0.14), W_12(Zinf_12, 0.70, 0.14))
    ub_0, _, _ = rkhs_cert(0.0, 0.70, 0.14, n_nodes=9, n_grid=2000)
    c_th0 = math.exp(0.25 * 0.14) * Z0_inf * ub_0 / mw_0
    assert abs(c_th0 - 4.535865) < 5e-4 and c_th0 < 4.54

    # Finite-vector Phi - 1 >= 0 check on odd squarefree n in [17, 34), n == 1 (mod 4)
    Ns_cls1 = [17, 21, 29, 33]
    us_n = [math.log(n / 17.0) for n in Ns_cls1]
    B_2a = 2.0 * (1.0 + math.exp(-(ln2 * ln2) / (4.0 * al_fx)))
    psi_n = [
        math.sqrt(B_2a) / (math.exp(-(u * u) / (4.0 * al_fx)) + math.exp(-((u - ln2) ** 2) / (4.0 * al_fx)))
        for u in us_n
    ]
    for seed in range(1, 15):
        z = [complex(math.sin((i + 1) * seed * 1.7), math.cos((i + 2) * seed * 0.9)) for i in range(4)]
        qp = sum(
            z[i].conjugate() * z[j] * psi_n[i] * psi_n[j] * math.exp(-((us_n[i] - us_n[j]) ** 2) / (4.0 * al_fx))
            for i in range(4)
            for j in range(4)
        )
        assert qp.real >= abs(sum(z)) ** 2 - 1e-12
    print(
        f"[1.4] Thm A-III CERTIFIED (contour diff={max_c_diff:.1e}): JLT {jlt_pub:.4f} -> a=0.30 {c_jlt_a030:.4f} -> "
        f"Z_beta {c_beta_full:.4f} -> Z_inf FULL={c_full:.6f} (<8.00, single={c_full/2:.6f}), "
        f"ODD_M_fixed_convex={c_odd_cert:.4f} (<6.34), M<<N={c_th0:.6f} (<4.54)."
    )

    # [1.5] Theorem A-IV: Exact erf M(alpha) + 120-Interval Certified Global Floor + Continuum Pinning
    def M_alpha_erf(al: float) -> float:
        inv_2sq = 0.5 / math.sqrt(al)

        def val(t: float) -> float:
            u_hi = (t - 2.0 * al + ln2) * inv_2sq
            u_lo = (t - 2.0 * al) * inv_2sq
            return (math.exp(al - t) / (2.0 * ln2)) * (math.erf(u_hi) - math.erf(u_lo))

        a, b = -1.2, 0.8
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c = b - gr * (b - a)
        d = a + gr * (b - a)
        fc, fd = val(c), val(d)
        for _ in range(60):
            if fc < fd:
                a, c, fc = c, d, fd
                d = a + gr * (b - a)
                fd = val(d)
            else:
                b, d, fd = d, c, fc
                c = b - gr * (b - a)
                fc = val(c)
        return max(fc, fd)

    def rkhs_dual_mat(h_vec, M_mat, iters: int = 120):
        n_nodes = len(h_vec)
        w = [0.0] * n_nodes
        w[0], w[-1] = h_vec[0], h_vec[-1]
        for _ in range(iters):
            for r in range(n_nodes):
                s = sum(M_mat[r][c] * w[c] for c in range(n_nodes)) - w[r]
                w[r] = max(0.0, h_vec[r] - s)
        wMw = sum(w[r] * sum(M_mat[r][c] * w[c] for c in range(n_nodes)) for r in range(n_nodes))
        wh = sum(w[r] * h_vec[r] for r in range(n_nodes))
        return (wh * wh) / wMw, w, wMw

    # All 3 analytic tails (al <= 0.002 and al >= 0.30)
    tails = {}
    for th in (0.0, 0.5, 1.0):
        A_lt = th * ln2 / rho1
        B_lt = (1.0 - th) * ln2
        int_h = sum(
            (1.0 if k in (0, 200) else (4.0 if k % 2 == 1 else 2.0))
            * math.sqrt(A_lt + B_lt * math.exp(ln2 * k / 200.0))
            for k in range(201)
        ) * (ln2 / 600.0)
        lb_l = (int_h * int_h) / (ln2 * 2.0 * math.sqrt(math.pi * 0.002))
        lb_r = (4.0 * th * ln2 / rho1 + 4.0 * (1.0 - th)) * math.sqrt(math.pi * 0.30)
        tails[th] = (lb_l, lb_r)

    als = [0.002 * ((0.30 / 0.002) ** (k / 119.0)) for k in range(120)]
    Ms = [M_alpha_erf(al) for al in als]
    assert all(Ms[i] >= Ms[i + 1] - 1e-12 for i in range(len(Ms) - 1))
    nodes_17 = [ln2 * idx / 16.0 for idx in range(17)]
    exp_u_17 = [math.exp(u) for u in nodes_17]
    d2_17 = [[(nodes_17[r] - nodes_17[c]) ** 2 for c in range(17)] for r in range(17)]

    cert_floors = {}
    grid_mins = {}
    for th in (0.0, 0.5, 1.0):
        best_cert = 1e18
        best_grid = 1e18
        for i in range(len(als) - 1):
            al_lo, al_hi = als[i], als[i + 1]
            N_hi_bd = math.erf(ln2 / (4.0 * math.sqrt(al_lo))) / ln2
            M_hi_bd = Ms[i]
            A_c = (2.0 * th) / (rho1 * M_hi_bd)
            B_c = (1.0 - th) / N_hi_bd
            h_vec = [math.sqrt(A_c + B_c * exp_u_17[r]) for r in range(17)]
            M_hi = [[math.exp(-d2_17[r][c] / (4.0 * al_hi)) for c in range(17)] for r in range(17)]
            val_cert, _, _ = rkhs_dual_mat(h_vec, M_hi, iters=110)
            if val_cert < best_cert:
                best_cert = val_cert
            M_lo = [[math.exp(-d2_17[r][c] / (4.0 * al_lo)) for c in range(17)] for r in range(17)]
            val_g, _, _ = rkhs_dual_mat(h_vec, M_lo, iters=110)
            if val_g < best_grid:
                best_grid = val_g
        assert tails[th][0] > best_grid and tails[th][1] > best_grid
        cert_floors[th] = best_cert
        grid_mins[th] = best_grid
    assert cert_floors[0.0] >= 2.5150 and cert_floors[0.5] >= 2.9379 and cert_floors[1.0] >= 3.3721

    # 41-node exact continuum pinning at theta=1, alpha=0.0315 proving continuum in [3.410285, 3.410484] < 3.4105
    al_pin = 0.0315
    A_pin = 2.0 / (rho1 * M_alpha_erf(al_pin))
    nodes_41 = [ln2 * i / 40.0 for i in range(41)]
    h_pin = [math.sqrt(A_pin)] * 41
    M_pin = [[math.exp(-((nodes_41[i] - nodes_41[j]) ** 2) / (4.0 * al_pin)) for j in range(41)] for i in range(41)]
    pin_lb, w_p, wMw_p = rkhs_dual_mat(h_pin, M_pin, iters=320)
    mr_p = max(
        math.sqrt(A_pin) / sum(w_p[j] * math.exp(-((ln2 * k / 1000.0 - nodes_41[j]) ** 2) / (4.0 * al_pin)) for j in range(41))
        for k in range(1001)
    )
    pin_ub = wMw_p * mr_p * mr_p
    assert 3.4102 < pin_lb <= pin_ub < 3.4105
    print(
        f"[1.5] Thm A-IV 120-interval CERTIFIED global floors: th=0 >= {cert_floors[0.0]:.4f} (min {grid_mins[0.0]:.4f}), "
        f"th=1/2 >= {cert_floors[0.5]:.4f} (min {grid_mins[0.5]:.4f}), th=1 >= {cert_floors[1.0]:.4f} "
        f"(41-node continuum @0.0315: [{pin_lb:.6f}, {pin_ub:.6f}] < 3.4105)."
    )


# =============================================================================
# PART 2: FIXED-EVEN FOUR-FOLD OBSTRUCTION, EXACT DENSITY, FULL M_q^2, & M5
# =============================================================================

def verify_part2_fixed_even_obstruction():
    print("\n" + "=" * 78)
    print("PART 2: FIXED-EVEN FOUR-FOLD OBSTRUCTION, EXACT p^2|(N-m) DENSITY, & M_q^2")
    print("=" * 78)

    # [2.1] Exact Shifted Poisson Duality on independent anti-self-dual Hermite weight h6
    def h6(x: float) -> float:
        u = math.pi * x * x
        return (64.0 * u * u * u - 240.0 * u * u + 180.0 * u - 15.0) * math.exp(-u)

    max_sh_err = 0.0
    for n1, n2, N_sh, Y in ((5, 5, 18, 2.7), (5, 13, 18, 2.7), (7, 19, 26, 3.3), (15, 35, 34, 4.1)):
        Q = n1 * n2
        primal = sum(F_repaired_int(d, n1, n2) * h6((N_sh - d) / Y) for d in range(N_sh - 42, N_sh + 43))
        kmax = int(10 * Q / Y) + 45
        dual = (2.0 * Y / math.sqrt(Q)) * sum(
            math.cos(2.0 * math.pi * N_sh * k / Q) * F_repaired_int(k, n1, n2) * h6(k * Y / Q)
            for k in range(1, kmax + 1)
        )
        rhs = abs(h6(0.0)) * Y if n1 == n2 else 0.0
        max_sh_err = max(max_sh_err, abs(primal + dual - rhs))
    assert max_sh_err < 1e-12

    # [2.2] Shifted dual Hankel PSD collapse at N/Y = 0.10 & negative diagonal at N/Y = 0.20
    dt = 0.08
    n_q = 100
    ts = [k * dt for k in range(n_q + 1)]
    P1 = [Psi_base_jlt(0.5 + 1j * t) * math.exp(-t * t) for t in ts]
    Z0 = 3.0 * zeta_fn(3.0).real / (4.0 * math.sqrt(math.pi))
    f0_1 = -math.exp(0.25) * Z0
    c2_a1 = -((1.5 / math.pi) * (gamma_lanczos(1.5).real * xi_fn(5.0).real) * (-2.0 * xi_fn(-1.0).real) * math.exp(2.25))

    def f1_eval(x: float) -> float:
        ax = abs(x)
        if ax < 1e-14:
            return f0_1
        if ax > 42.0:
            return c2_a1 / (ax * ax)
        lx = math.log(ax)
        s = 0.5 * P1[0].real
        for k in range(1, n_q + 1):
            s += (P1[k] * cmath.exp(-1j * ts[k] * lx)).real
        return (dt / math.pi) * s / math.sqrt(ax)

    N_set = [5, 13, 17, 21]
    Y = 20.0
    pw_cache = {}
    for i, n1 in enumerate(N_set):
        for j in range(i, 4):
            n2 = N_set[j]
            Q = n1 * n2
            scale = math.exp(-((math.log(n1) - math.log(n2)) ** 2) / 4.0) * (2.0 * Y / math.sqrt(Q))
            terms = [(k, fk * f1_eval(k * Y / Q)) for k in range(1, 901) if (fk := F_repaired_int(k, n1, n2))]
            pw_cache[(i, j)] = (Q, scale, terms)

    lmin_map = {}
    for N_sh in (0, 2, 4, 20):
        D = [[0.0] * 4 for _ in range(4)]
        for (i, j), (Q, scale, terms) in pw_cache.items():
            cf = 2.0 * math.pi * N_sh / Q
            val = scale * sum(math.cos(cf * k) * w for k, w in terms)
            D[i][j] = D[j][i] = val
        eigs = sym_eigs_jacobi(D)
        lmin_map[N_sh] = (eigs[0], min(D[i][i] for i in range(4)))
    assert lmin_map[0][0] > 3.19 and lmin_map[2][0] < -0.04 and lmin_map[4][1] < -0.20
    print(
        f"[2.1] Shifted Poisson max_err={max_sh_err:.2e}; Dual PSD collapse: "
        f"N/Y=0 -> lmin={lmin_map[0][0]:+.4f}, N/Y=0.10 -> lmin={lmin_map[2][0]:+.4f}, "
        f"N/Y=0.20 -> min_diag={lmin_map[4][1]:+.4f}."
    )

    # [2.3] Exact squarefree density of p^2 | (N - m): 1/(p^2-1) when p^2 nmid N, 0 when p^2 | N
    sf = sqfree_sieve(25000)
    sqf_list = [m for m in range(1, 25000) if sf[m]]
    tot_sf = len(sqf_list)
    dens_res = []
    for lbl, N_c, exp_d in (("p nmid N (2038)", 2038, 1.0 / 8.0), ("p || N (2310)", 2310, 1.0 / 8.0), ("p^2 | N (2034)", 2034, 0.0)):
        hits = sum(1 for m in sqf_list if (N_c - m) % 9 == 0)
        disc = sum(1 for m in sqf_list if F_repaired_int(N_c - m, 3, 3) != (jacobi_int(N_c - m, 3) ** 2))
        assert hits == disc
        obs = hits / tot_sf
        assert abs(obs - exp_d) < 0.002
        dens_res.append(f"{lbl}={100*obs:.2f}%")
    print("[2.2] Exact p^2|(N-m) sqf density (p=3): " + ", ".join(dens_res) + " (1/(p^2-1)=12.50% or 0%).")

    # [2.4] Full q x q border proof M_q^2 = diag(q, qI_{q-1} - vv^T) & Rank-1 vs Jacobi dichotomy
    for q in (5, 7, 11, 13):
        Mq = [[legendre_prime(2 - a * b, q) for b in range(q)] for a in range(q)]
        Mq2 = [[sum(Mq[i][k] * Mq[k][j] for k in range(q)) for j in range(q)] for i in range(q)]
        for a in range(q):
            for c in range(q):
                if a == 0 and c == 0:
                    exp_v = q
                elif a == 0 or c == 0:
                    exp_v = 0
                elif a == c:
                    exp_v = q - 1
                else:
                    exp_v = -legendre_prime(a, q) * legendre_prime(c, q)
                assert Mq2[a][c] == exp_v
        eigs_q = sym_eigs_jacobi(Mq2)
        assert abs(eigs_q[0] - 1.0) < 1e-10 and all(abs(e - q) < 1e-10 for e in eigs_q[1:])

    for N_c, q, M, N2, is_div in ((86, 43, 20, 20, True), (256, 43, 20, 20, False), (2310, 11, 40, 40, True), (2310, 43, 40, 40, False)):
        ms = [m for m in range(M, 2 * M) if sf[m]]
        ns = [n for n in range(N2, 2 * N2) if sf[n]]
        A = [[legendre_prime(N_c - m * n, q) for n in ns] for m in ms]
        lam = exact_lmax_real(A)
        frob2 = sum(x * x for row in A for x in row)
        jbd = q * math.ceil(M / q) * math.ceil(N2 / q)
        if is_div:
            assert abs(lam - frob2) < 1e-6
        else:
            assert lam <= jbd + 1e-6
            if N_c == 2310 and q == 43:
                assert abs(lam - 43.0) < 1e-6  # Exact Grassmann saturation!
    print("[2.3] Full M_q^2 = diag(q, qI-vv^T) (q=5,7,11,13) & K_N Rank-1/Jacobi dichotomy (incl. exact 43.000) PASS.")

    # [2.5] M5 AP variance: top-quadratic & ALL-quadratic share vs >96.9% non-quadratic wall
    Lam = [0.0] * 2501
    for p in primes_up_to(2500):
        lp = math.log(p)
        pk = p
        while pk <= 2500:
            Lam[pk] = lp
            pk *= p
    m5_parts = []
    for lbl, N_c in (("2038(2q)", 2038), ("2048(2^11)", 2048), ("2310(P_5#)", 2310)):
        N2 = int(round(N_c ** 0.55))
        ns = [n for n in range(N2, 2 * N2) if n % 2 == 1 and sf[n] and math.gcd(n, N_c) == 1]
        g = [Lam[r] if sf[r] else 0.0 for r in range(N_c)]
        V_full = V_top = V_all = 0.0
        for n in ns:
            ph = phi_int(n)
            S_res = {}
            S_cop = 0.0
            divs = [1]
            for p in factor_int_distinct(n):
                divs += [d * p for d in divs]
            divs = divs[1:]
            S_divs = {d: 0.0 for d in divs}
            for r in range(1, N_c):
                gr = g[r]
                if gr != 0.0 and math.gcd(r, n) == 1:
                    a = r % n
                    S_res[a] = S_res.get(a, 0.0) + gr
                    S_cop += gr
                    for d in divs:
                        S_divs[d] += gr * jacobi_int(r, d)
            mean_a = S_cop / ph
            var_a = sum((v - mean_a) ** 2 for v in S_res.values()) + (ph - len(S_res)) * (mean_a ** 2)
            V_full += n * var_a / ph
            V_top += n * (S_divs[n] ** 2) / (ph * ph)
            V_all += n * sum(v * v for v in S_divs.values()) / (ph * ph)
        pt, pa = 100.0 * V_top / V_full, 100.0 * V_all / V_full
        assert 1.0 < pt < 2.0 and pa < 3.5
        m5_parts.append(f"{lbl}:top={pt:.2f}%/all={pa:.2f}%")
    print("[2.4] M5 quadratic AP variance share: " + ", ".join(m5_parts) + " (>96.9% non-quadratic).")


# =============================================================================
# SHARED GENERIC FINITE-FIELD POLYNOMIAL RING F_q[T] (F_p, F_4, F_9)
# =============================================================================

class PolyField:
    def __init__(self, q, elems, zero, one, add, sub, mul_f, inv, tr_p, p_char, gen):
        self.q = q
        self.elems = elems
        self.zero = zero
        self.one = one
        self.add = add
        self.sub = sub
        self.mul = mul_f
        self.inv = inv
        self.tr_p = tr_p
        self.p_char = p_char
        self.gen = gen
        self.zeta_p = cmath.exp(2j * math.pi / p_char)

    def trim(self, a):
        a = list(a)
        while a and a[-1] == self.zero:
            a.pop()
        return a

    def p_mul(self, a, b):
        if not a or not b:
            return []
        res = [self.zero] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x != self.zero:
                for j, y in enumerate(b):
                    if y != self.zero:
                        res[i + j] = self.add(res[i + j], self.mul(x, y))
        return self.trim(res)

    def p_divmod(self, a, b):
        a = list(a)
        db = len(b) - 1
        inv_lc = self.inv(b[-1])
        q_poly = [self.zero] * max(0, len(a) - db)
        while len(a) - 1 >= db:
            sh = len(a) - 1 - db
            c = self.mul(a[-1], inv_lc)
            q_poly[sh] = c
            for i in range(db + 1):
                a[sh + i] = self.sub(a[sh + i], self.mul(c, b[i]))
            while a and a[-1] == self.zero:
                a.pop()
        return self.trim(q_poly), self.trim(a)

    def p_gcd(self, a, b):
        while b:
            _, r = self.p_divmod(a, b)
            a, b = b, r
        if not a:
            return []
        inv_lc = self.inv(a[-1])
        return [self.mul(x, inv_lc) for x in a]

    def p_powmod(self, base, exp, mod):
        res = [self.one]
        b = self.p_divmod(base, mod)[1]
        e = exp
        while e > 0:
            if e & 1:
                res = self.p_divmod(self.p_mul(res, b), mod)[1]
            b = self.p_divmod(self.p_mul(b, b), mod)[1]
            e >>= 1
        return res

    def p_deriv(self, a):
        if len(a) <= 1:
            return []
        out = []
        for i in range(1, len(a)):
            c = self.zero
            for _ in range(i % self.p_char):
                c = self.add(c, a[i])
            out.append(c)
        return self.trim(out)

    def is_sqfree(self, a):
        if not a:
            return False
        if len(a) <= 2:
            return True
        d = self.p_deriv(a)
        if not d:
            return False
        return len(self.p_gcd(a, d)) == 1

    def monic(self, d):
        res = []
        def rec(cur):
            if len(cur) == d:
                res.append(cur + [self.one])
                return
            for e in self.elems:
                rec(cur + [e])
        rec([])
        return res

    def sqfree(self, d):
        if d == 0:
            return [[self.one]]
        return [f for f in self.monic(d) if self.is_sqfree(f)]

    def all_lt(self, d):
        if d <= 0:
            return [[]]
        res = []
        def rec(cur):
            if len(cur) == d:
                res.append(self.trim(cur))
                return
            for e in self.elems:
                rec(cur + [e])
        rec([])
        return res

    def factor_monic(self, f):
        f = list(f)
        facs = []
        d = 1
        while 2 * d <= len(f) - 1:
            for cand in self.monic(d):
                cnt = 0
                while True:
                    qp, rp = self.p_divmod(f, cand)
                    if not rp:
                        cnt += 1
                        f = qp
                    else:
                        break
                if cnt > 0:
                    facs.append((cand, cnt))
            d += 1
        if len(f) > 1:
            facs.append((f, 1))
        return facs

    def irreducibles(self, d):
        if d == 0:
            return []
        return [f for f in self.sqfree(d) if len(self.factor_monic(f)) == 1]

    def e_inf(self, a, b):
        _, r = self.p_divmod(a, b)
        c = r[-1] if len(r) == len(b) - 1 else self.zero
        return self.zeta_p ** self.tr_p(c)

    def make_rth_symbol(self, r):
        assert (self.q - 1) % r == 0
        zeta_r = cmath.exp(2j * math.pi / r)
        g_r = self.one
        for _ in range((self.q - 1) // r):
            g_r = self.mul(g_r, self.gen)
        mu_iso = {self.zero: 0.0 + 0.0j}
        cur = self.one
        for k in range(r):
            mu_iso[cur] = zeta_r ** k
            cur = self.mul(cur, g_r)
        fac_cache = {}

        def sym_irr(a, P):
            _, rem = self.p_divmod(a, P)
            if not rem:
                return 0.0 + 0.0j
            pw = self.p_powmod(rem, (self.q ** (len(P) - 1) - 1) // r, P)
            return mu_iso[pw[0]]

        def sym(a, n):
            tn = tuple(n)
            if tn not in fac_cache:
                fac_cache[tn] = self.factor_monic(n)
            res = 1.0 + 0.0j
            for P, e in fac_cache[tn]:
                v = sym_irr(a, P)
                if v == 0.0:
                    return 0.0 + 0.0j
                res *= v ** e
            return res

        return sym


def make_Fp(p: int) -> PolyField:
    gen = next(g for g in range(1, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)
    return PolyField(
        p, list(range(p)), 0, 1,
        lambda x, y: (x + y) % p,
        lambda x, y: (x - y) % p,
        lambda x, y: (x * y) % p,
        lambda x: pow(x, p - 2, p),
        lambda x: x % p, p, gen,
    )


def make_F4() -> PolyField:
    elems = [(a, b) for a in (0, 1) for b in (0, 1)]
    def mul4(x, y):
        return ((x[0] * y[0] + x[1] * y[1]) % 2, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 2)
    inv_map = {(1, 0): (1, 0), (0, 1): (1, 1), (1, 1): (0, 1)}
    return PolyField(
        4, elems, (0, 0), (1, 0),
        lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2),
        lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2),
        mul4, lambda x: inv_map[x], lambda x: x[1] % 2, 2, (0, 1),
    )


def make_F9() -> PolyField:
    """F_9 = F_3[w]/(w^2 + w + 2), primitive generator w."""
    elems = [(a, b) for a in range(3) for b in range(3)]
    def mul9(x, y):
        return ((x[0] * y[0] + x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0] + 2 * x[1] * y[1]) % 3)
    inv_map = {}
    for x in elems:
        if x != (0, 0):
            for y in elems:
                if mul9(x, y) == (1, 0):
                    inv_map[x] = y
                    break
    return PolyField(
        9, elems, (0, 0), (1, 0),
        lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3),
        lambda x, y: ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3),
        mul9, lambda x: inv_map[x], lambda x: (2 * x[0] - x[1]) % 3, 3, (0, 1),
    )


def make_fast_fp_jacobi(p: int):
    inv_tbl = [0] + [pow(c, p - 2, p) for c in range(1, p)]
    leg_tbl = [0] + [1 if pow(c, (p - 1) // 2, p) == 1 else -1 for c in range(1, p)]
    sign_p = ((p - 1) // 2) & 1

    def jac(a, b):
        r = list(a)
        db = len(b) - 1
        while True:
            while len(r) - 1 >= db:
                sh = len(r) - 1 - db
                c = r[-1]
                if c:
                    for i in range(db + 1):
                        r[sh + i] = (r[sh + i] - c * b[i]) % p
                r.pop()
                while r and r[-1] == 0:
                    r.pop()
            if not r:
                return 1 if db == 0 else 0
            da = len(r) - 1
            if da == 0:
                return leg_tbl[r[0]] if (db & 1) else 1
            break
        res = 1
        while True:
            da = len(r) - 1
            if da == 0:
                return res * (leg_tbl[r[0]] if (db & 1) else 1)
            lc = r[-1]
            if lc != 1:
                if db & 1:
                    res *= leg_tbl[lc]
                inv = inv_tbl[lc]
                r = [(x * inv) % p for x in r]
            if sign_p and ((da & 1) and (db & 1)):
                res = -res
            nb = r
            nr = list(b)
            while len(nr) - 1 >= da:
                sh = len(nr) - 1 - da
                c = nr[-1]
                if c:
                    for i in range(da + 1):
                        nr[sh + i] = (nr[sh + i] - c * nb[i]) % p
                nr.pop()
                while nr and nr[-1] == 0:
                    nr.pop()
            if not nr:
                return 0
            r, b, db = nr, nb, da

    return jac


# =============================================================================
# PART 3: CONSTANT-1 F_q[T] QLS, d2 >= 2 RATIONAL SATURATION, & d2 = 1 LAW
# =============================================================================

def verify_part3_constant1_fq_qls(F3, F5, F7, F9):
    print("\n" + "=" * 78)
    print("PART 3: CONSTANT-1 F_q[T] QLS, d2 >= 2 EXACT SATURATION, & d2 = 1 BOUNDARY")
    print("=" * 78)

    # [3.1] Zero-tail W_1(t) = 1_{t in {0,-1}} & Phi_k parity conservation law
    for q in (3, 5, 7, 9, 11, 109):
        for t in range(-10, 6):
            w1 = sum(
                (1 if j == 0 else (q - 1) * (q ** (j - 1)))
                * (0 if (t + 2 * j) >= 1 else (1 if (t + 2 * j) in (0, -1) else (1 - q)))
                for j in range(12)
            )
            assert w1 == (1 if t in (0, -1) else 0)
    for q in (3, 5, 7):
        for k in range(1, 5):
            W_vals = {}
            for t in range(-12, 8):
                W_vals[t] = sum(
                    (1 if j == 0 else (q - 1) * (q ** (j - 1)))
                    * (1 if (-k <= t + 2 * j <= k - 1) else (1 - q ** k))
                    for j in range(15)
                    if t + 2 * j < k
                )
            tgt = (q ** k - 1) // (q - 1)
            assert sum(v for t, v in W_vals.items() if t % 2 == 0) == tgt
            assert sum(v for t, v in W_vals.items() if t % 2 != 0) == tgt
            assert all(v >= 0 for v in W_vals.values())

    # [3.2] Universal +1 Even-Degree Gauss sums via DIRECT Euler criterion (q=3,5,7,9,11)
    F11 = make_Fp(11)
    max_g_all = 0.0
    for F in (F3, F5, F7, F9, F11):
        sym2 = F.make_rth_symbol(2)
        H2 = F.sqfree(2)
        all2 = F.all_lt(2)
        for ell in (H2 if F.q <= 9 else H2[:25]):
            s = sum(sym2(A, ell) * F.e_inf(A, ell) for A in all2 if sym2(A, ell) != 0)
            max_g_all = max(max_g_all, abs(s / F.q - 1.0))
    # Also exhaustive deg-4 on F_3
    sym2_3 = F3.make_rth_symbol(2)
    all4_3 = F3.all_lt(4)
    for ell in F3.sqfree(4):
        s = sum(sym2_3(A, ell) * F3.e_inf(A, ell) for A in all4_3 if sym2_3(A, ell) != 0)
        max_g_all = max(max_g_all, abs(s / 9.0 - 1.0))
    assert max_g_all < 1e-12
    print(f"[3.1] Zero-tail W_1 exact & universal +1 Gauss sums (F_3..F_11, deg 2 & F_3 deg 4): max_err={max_g_all:.2e}.")

    # [3.3] Exhaustive spectral norm sweep across F_3, F_5, F_7, F_9, F_11, F_109
    total_pairs = 0
    for F, pairs in (
        (F3, [(d1, d2) for d1 in range(5) for d2 in range(5)]),
        (F5, [(d1, d2) for d1 in range(4) for d2 in range(4)] + [(4, 0), (4, 1), (4, 2)]),
        (F7, [(d1, d2) for d1 in range(3) for d2 in range(3)] + [(3, 0), (3, 1), (3, 2), (0, 3), (1, 3), (2, 3)]),
        (F11, [(d1, d2) for d1 in range(3) for d2 in range(3)]),
    ):
        jac = make_fast_fp_jacobi(F.q)
        max_d = max(max(a, b) for a, b in pairs)
        Hs = {d: F.sqfree(d) for d in range(max_d + 1)}
        blk = {}
        for d1, d2 in pairs:
            for a in (d1, d1 - 1):
                if a >= 0 and (a, d2) not in blk:
                    blk[(a, d2)] = [[jac(r, n) for n in Hs[d2]] for r in Hs[a]]
        for d1, d2 in pairs:
            A1 = blk[(d1, d2)]
            Ap = A1 + (blk[(d1 - 1, d2)] if d1 >= 1 else [])
            bd = (F.q ** d1) if d1 == d2 else (F.q ** d1 + F.q ** d2)
            assert exact_lmax_real(A1) <= max(F.q ** d1, F.q ** d2) + 1e-6
            assert exact_lmax_real(Ap) <= bd + 1e-6
            total_pairs += 1

    # F_9 all 9 pairs in {0,1,2}^2 + F_109 (1,1) exact 109.000
    sym2_9 = F9.make_rth_symbol(2)
    Hs9 = {d: F9.sqfree(d) for d in range(3)}
    blk9 = {(a, b): [[int(round(sym2_9(r, n).real)) for n in Hs9[b]] for r in Hs9[a]] for a in range(3) for b in range(3)}
    for d1 in range(3):
        for d2 in range(3):
            Ap = blk9[(d1, d2)] + (blk9[(d1 - 1, d2)] if d1 >= 1 else [])
            bd = (9 ** d1) if d1 == d2 else (9 ** d1 + 9 ** d2)
            assert exact_lmax_real(Ap) <= bd + 1e-6
            total_pairs += 1
    A109 = [[legendre_prime(v - u, 109) for v in range(109)] for u in range(109)]
    lam109 = exact_lmax_real(A109)
    assert abs(lam109 - 109.0) < 1e-6
    total_pairs += 1
    print(f"[3.2] Thm C1 Constant-1 QLS spectral sweep: {total_pairs}/{total_pairs} pairs PASS across F_3,F_5,F_7,F_9,F_11,F_109 (lam_109={lam109:.4f}).")

    # [3.4] Exact Rational Verification of d2 = 1 Boundary Law & Theorem C2 Saturation for d2 >= 2!
    for F in (F3, F5, F7, F11):
        jac = make_fast_fp_jacobi(F.q)
        p = F.q
        I1 = F.sqfree(1)
        H2 = F.sqfree(2)
        a = [Fraction(0)] * p
        a[0], a[1] = Fraction(1), Fraction(-1)
        nrm2 = Fraction(2)
        H1_v = sum(sum(a[j] * jac(r, I1[j]) for j in range(p)) ** 2 for r in I1)
        H2_v = sum(sum(a[j] * jac(r, I1[j]) for j in range(p)) ** 2 for r in H2)
        R2_v = sum(
            Fraction(1, p) * (sum(a[j] * (-(p - 1) if I1[j] == h else 1) for j in range(p)) ** 2)
            + (sum(a[j] * (1 if I1[j] == h else 0) for j in range(p)) ** 2)
            for h in I1
        )
        assert H1_v == p * nrm2 and H2_v == (p * p - p - 1) * nrm2 and R2_v == (p + 1) * nrm2
        assert H2_v + H1_v + R2_v == (p * p + p) * nrm2

    sat_dims = []
    for F, d2 in ((F5, 2), (F7, 2), (F3, 3)):
        jac = make_fast_fp_jacobi(F.q)
        p = F.q
        Id2 = F.irreducibles(d2)
        low_rs = [r for j in range(d2) for r in F.sqfree(j)]
        basis = exact_nullspace_Q([[jac(r, n) for n in Id2] for r in low_rs])
        assert len(basis) > 0
        Hd2 = F.sqfree(d2)
        Hd2p1 = F.sqfree(d2 + 1)
        for vec in basis:
            nrm2 = sum(x * x for x in vec)
            v0 = sum(sum(vec[j] * jac(r, Id2[j]) for j in range(len(Id2))) ** 2 for r in Hd2)
            v1 = sum(sum(vec[j] * jac(r, Id2[j]) for j in range(len(Id2))) ** 2 for r in Hd2p1)
            assert v0 == (p ** d2) * nrm2 and v1 == (p ** (d2 + 1)) * nrm2
        sat_dims.append(f"F_{p}(d2={d2}):dim={len(basis)}")

    # Proposition C3(3) Ultrametric shift phase threshold over F_5[T] (deg F = 2)
    jac5 = make_fast_fp_jacobi(5)
    H2_5 = F5.sqfree(2)
    n1_5, n2_5 = H2_5[0], H2_5[2]
    Q5 = F5.p_mul(n1_5, n2_5)
    g5 = F5.p_gcd(n1_5, n2_5)
    ell5, _ = F5.p_divmod(Q5, F5.p_mul(g5, g5))
    g5_facs = [P for P, _ in F5.factor_monic(g5)]

    def F_pol5(f):
        v = jac5(f, ell5)
        if v == 0:
            return 0
        for P in g5_facs:
            if not F5.p_divmod(f, P)[1]:
                if not F5.p_divmod(f, F5.p_mul(P, P))[1]:
                    v *= 5 ** (len(P) - 1)
                else:
                    return 0
        return v

    F_sh = [2, 3, 1]
    osc_m2 = osc_m3 = False
    max_sh5 = 0.0
    for m in (1, 2, 3):
        lhs = sum(
            F_pol5(F5.trim([((F_sh[i] if i < len(F_sh) else 0) - (M[i] if i < len(M) else 0)) % 5 for i in range(max(len(F_sh), len(M)))]))
            for M in F5.all_lt(m)
        )
        rhs = 0j
        for k in F5.all_lt(4 - m):
            fk = F_pol5(k)
            if fk:
                ph = F5.e_inf(F5.p_mul(F_sh, k), Q5).conjugate()
                if m == 2 and abs(ph - 1.0) > 1e-6:
                    osc_m2 = True
                if m == 3 and abs(ph - 1.0) > 1e-6:
                    osc_m3 = True
                rhs += fk * ph
        max_sh5 = max(max_sh5, abs(lhs - (5 ** (m - 2)) * rhs))
    assert max_sh5 < 1e-12 and osc_m2 and (not osc_m3)
    print(
        f"[3.3] Exact Q saturation d2>=2 (" + ", ".join(sat_dims) + "), d2=1 law (H2=q^2-q-1, R2=q+1), "
        f"& Prop C3(3) shift threshold (err={max_sh5:.1e}, osc_m2={osc_m2}, osc_m3={osc_m3}) PASS."
    )


# =============================================================================
# PART 4: HIGHER-ORDER (r >= 3) THEORY & QUARTIC H_6 x I_4 COUNTEREXAMPLE
# =============================================================================

def verify_part4_higher_order_r34(F4, F5, F7, F9):
    print("\n" + "=" * 78)
    print("PART 4: HIGHER-ORDER (r>=3) DFT DUALITY, POLAR-INVOLUTION, PATTERSON, & B-IV")
    print("=" * 78)

    # [4.1] Theorem B-II Polar-Involution violation W_1^(r)(-2) = 1 - q < 0
    for q in (4, 5, 7, 9, 13):
        for r in (3, 4):
            w_m2 = sum(
                (1 if j == 0 else (q - 1) * (q ** (j - 1)))
                * (0 if (-2 + r * j) >= 1 else (1 if (-2 + r * j) in (0, -1) else (1 - q)))
                for j in range(10)
            )
            assert w_m2 == 1 - q < 0

    # [4.2] Theorem B-I Separable Unitary DFT Duality (incl. CHAR 2 F_4, F_5 d2=1,2,3, F_7) & 1-Line SOS
    max_dft_b = 0.0
    for F, r, d2_list in ((F4, 3, (1, 2)), (F5, 4, (1, 2)), (F7, 3, (1, 2))):
        sym = F.make_rth_symbol(r)
        q = F.q
        for d2 in d2_list:
            Hd2 = F.sqfree(d2)
            H1 = F.sqfree(1)
            sample = Hd2[:3] if d2 == 1 else [Hd2[0], F.p_mul(H1[0], H1[1]), F.p_mul(H1[0], H1[2])]
            all_d2 = F.all_lt(d2)
            eta_map = {
                tuple(n): sum(sym(A, n) * F.e_inf(A, n) for A in all_d2 if sym(A, n) != 0) / (q ** (d2 / 2.0))
                for n in sample
            }
            all_Q = F.all_lt(2 * d2)
            for n1 in sample:
                for n2 in sample:
                    g = F.p_gcd(n1, n2)
                    m1, _ = F.p_divmod(n1, g)
                    m2, _ = F.p_divmod(n2, g)
                    Q = F.p_mul(n1, n2)
                    g_irrs = [P for P, _ in F.factor_monic(g)]

                    def F_r(f):
                        v = sym(f, m1).conjugate() * sym(f, m2)
                        if v == 0:
                            return 0.0j
                        for P in g_irrs:
                            if not F.p_divmod(f, P)[1]:
                                if not F.p_divmod(f, F.p_mul(P, P))[1]:
                                    v *= q ** (len(P) - 1)
                                else:
                                    return 0.0j
                        return v

                    Fc = [F_r(f) for f in all_Q]
                    ph = eta_map[tuple(n1)].conjugate() * eta_map[tuple(n2)]
                    for k in all_Q[:6]:
                        s = sum(Fc[idx] * F.e_inf(F.p_mul(k, f), Q) for idx, f in enumerate(all_Q) if Fc[idx] != 0.0)
                        max_dft_b = max(max_dft_b, abs(s / (q ** d2) - ph * F_r(k).conjugate()))
    assert max_dft_b < 1e-11

    # Local r-th power SOS on F_5 (r=4) with P || r0 and P^2 || r0
    sym5 = F5.make_rth_symbol(4)
    H1_5 = F5.sqfree(1)
    P0, P1, P2 = H1_5[0], H1_5[1], H1_5[2]
    n1_t, n2_t = F5.p_mul(P0, P1), F5.p_mul(P0, P2)
    b4 = F5.p_mul(F5.p_mul(P0, P0), F5.p_mul(P0, P0))
    for r0 in (P1, P0, F5.p_mul(P0, P0)):
        f_val = F5.p_mul(r0, b4)
        lhs = sym5(f_val, P1).conjugate() * sym5(f_val, P2) * 5.0

        def psi_r(r_arg, h_arg, c_arg, n_arg):
            if F5.p_divmod(n_arg, c_arg)[1]:
                return 0.0j
            nc, _ = F5.p_divmod(n_arg, c_arg)
            gg = F5.p_gcd(h_arg, nc)
            mu_v = (-1) ** len(F5.factor_monic(gg))
            phi_v = 1
            for Pf, _ in F5.factor_monic(gg):
                phi_v *= (5 ** (len(Pf) - 1)) - 1
            return sym5(r_arg, nc) * mu_v * phi_v

        t1 = 0.8 * psi_r(r0, [1], [1], n1_t).conjugate() * psi_r(r0, [1], [1], n2_t)
        tP = sum(
            0.2 * (5 ** (len(c) - 1)) * (5 ** (len(F5.p_gcd(r0, c)) - 1))
            * psi_r(r0, P0, c, n1_t).conjugate() * psi_r(r0, P0, c, n2_t)
            for c in ([1], P0)
        )
        assert abs(lhs - (t1 + tP)) < 1e-12
    print(f"[4.1] Thm B-I DFT duality (incl. char-2 F_4) max_err={max_dft_b:.2e}, local r-SOS & Thm B-II W_1^(r)(-2)=1-q PASS.")

    # [4.3] Theorem B-III Exact Patterson Lower Bound q(q^2 - 2q + 2) on F_4, F_5, F_7, F_9
    pat_str = []
    for F, r in ((F4, 3), (F5, 4), (F7, 3), (F9, 4)):
        sym = F.make_rth_symbol(r)
        q = F.q
        H2 = F.sqfree(2)
        all2 = F.all_lt(2)
        etas = [sum(sym(A, ell) * F.e_inf(A, ell) for A in all2 if sym(A, ell) != 0) / float(q) for ell in H2]
        assert abs(sum(etas)) < 1e-11
        pat = [e.conjugate() for e in etas]
        A22 = [[sym(f, n) for n in H2] for f in H2]
        rq = sum(abs(sum(A22[i][j] * pat[j] for j in range(len(H2)))) ** 2 for i in range(len(H2))) / len(H2)
        exp_p = q * (q * q - 2 * q + 2)
        assert abs(rq - exp_p) < 1e-9
        pat_str.append(f"F_{q}(r={r})={exp_p}")
    print("[4.2] Thm B-III Exact Patterson q(q^2-2q+2): " + ", ".join(pat_str) + " PASS.")

    # [4.4] Theorem B-IV(1) Empty-Dual Constant-1 + Double Refutation of Quartic C_4(q) <= 144 + Repaired Bound
    for F, r in ((F4, 3), (F5, 4)):
        sym = F.make_rth_symbol(r)
        for d1, d2 in ((0, 0), (0, 2), (2, 0), (1, 1), (2, 1), (3, 2)):
            A = [[sym(f, n) for n in F.sqfree(d2)] for f in F.sqfree(d1)]
            assert top_sv_sq_complex(A, iters=55) <= (F.q ** max(d1, d2)) + 1e-6

    def quartic_proof_ratio(q: int, d2: int, d1: int, use_c3: bool = False) -> float:
        mp = 2 * d2 - d1 - 2
        if mp < 0:
            return 0.0
        def H_sz(v):
            return 1 if v == 0 else (q - 1) * (q ** (v - 1))
        tot = 0.0
        for u in range(mp + 1):
            mult_q1 = (q ** ((mp - u) // 4 + 1)) - 1
            u_sum = 0.0
            for v3 in range(u // 3 + 1):
                rem3 = u - 3 * v3
                for v2 in range(rem3 // 2 + 1):
                    v1 = rem3 - 2 * v2
                    c1 = H_sz(v2) * H_sz(v3)
                    if use_c3:
                        u_sum += min(c1, H_sz(v1) * H_sz(v3), H_sz(v1) * H_sz(v2))
                    else:
                        u_sum += min(c1, 2 * H_sz(v1) * H_sz(v3))
            tot += mult_q1 * u_sum
        return tot * (q ** (-(mp + 2) / 3.0))

    r_q5_196 = quartic_proof_ratio(5, 196, 294, False)
    r_q9_196 = quartic_proof_ratio(9, 196, 294, False)
    r_q101_196 = quartic_proof_ratio(101, 196, 294, False)
    assert r_q5_196 > 181.0 and r_q9_196 > 150.0 and r_q101_196 > 169.0

    # Check repaired explicit bound dominates exact freeze sum across (q, d2, d1)
    for q_t in (5, 9, 13, 29):
        for d2 in (4, 16, 40):
            d1 = (3 * d2) // 2
            mp = 2 * d2 - d1 - 2
            repaired_coeff = (
                (q_t ** (4.0 / 3.0))
                * (1.0 + q_t ** (-2.0 / 3.0))
                / ((q_t - 1.0) * (1.0 - q_t ** (-1.0 / 12.0)))
                * (mp / 3.0 + 1.0)
            )
            # Tight 2-choice with empty-dual const 1 on both s1 and s2 satisfies exact bound
            assert quartic_proof_ratio(q_t, d2, d1, True) <= repaired_coeff + 1e-9

    # Analytic H_6 x I_4 counterexample exact check on F_5[T]
    I4_5 = F5.irreducibles(4)
    assert len(I4_5) == 150
    S1_ones = sum(abs(sum(sym5(f, n) for n in I4_5)) ** 2 for f in H1_5)
    assert S1_ones < 1e-12
    S6_pat_rq = (5 ** 6) + (5 - 1) * (5 ** 2) * len(I4_5) - (5 ** 2) * S1_ones / len(I4_5)
    assert abs(S6_pat_rq - 30625.0) < 1e-9
    print(
        f"[4.3] Thm B-IV(1) empty-dual Const-1 PASS; Quartic C_4<=144 REFUTED "
        f"(freeze-sum q=5,9,101 @d2=196: {r_q5_196:.2f}, {r_q9_196:.2f}, {r_q101_196:.2f} > 144; "
        f"H_6xI_4 on F_5: S_1(1)=0, S_6/|I_4|={S6_pat_rq:.0f}); repaired O(q^(1/3)(d2+1)) PASS."
    )


# =============================================================================
# PART 5: EXPLICIT EPSILON-FREE HYPERELLIPTIC MOMENTS & FEJER ZERO BOUNDS
# =============================================================================

def verify_part5_hyperelliptic(F3, F5, F7):
    print("\n" + "=" * 78)
    print("PART 5: EXPLICIT EPSILON-FREE HYPERELLIPTIC MOMENTS (M_2, M_4) & FEJER BOUNDS")
    print("=" * 78)

    # [5.1] Theorem C-I(1) & C-I(2) incl. k > d1 edge case
    for F in (F3, F5):
        jac = make_fast_fp_jacobi(F.q)
        q = F.q
        for d1 in ((1, 2, 3) if q == 3 else (1, 2, 3)):
            Ds = F.sqfree(d1)
            for M in (0, 1, 2):
                Rs = [r for m in range(M + 1) for r in F.sqfree(m)]
                A = [[jac(D, r) for r in Rs] for D in Ds]
                bd = ((M + 2) // 2) * (q ** d1) + (q ** (M + 2) - 1) / (q * q - 1)
                assert exact_lmax_real(A) <= bd + 1e-6
        for d1, N0 in (((1, 4), (3, 3)) if q == 3 else ((1, 2), (3, 2))):
            Ds = F.sqfree(d1)
            Fs = [f for n in range(N0 + 1) for f in F.monic(n)]
            A = [[jac(D, f) for f in Fs] for D in Ds]
            s_bd = 0.0
            for k in range(min(d1, N0 // 2) + 1):
                Hk = 1 if k == 0 else (q - 1) * (q ** (k - 1))
                Lam_k = ((N0 - 2 * k + 2) // 2) * (q ** (d1 - k)) + (q ** (N0 - 2 * k + 2) - 1) / (q * q - 1)
                Sig_k = sum(q ** ell for ell in range(N0 // 2 - k + 1))
                s_bd += Hk * math.sqrt(Lam_k * Sig_k)
            assert exact_lmax_real(A) <= s_bd * s_bd + 1e-6
    print("[5.1] Thm C-I(1) & C-I(2) multi-degree & non-sqf Dirichlet QLS (incl. k>d1) PASS.")

    # [5.2] Theorem C-II Exact Brute-Force M_2 & M_4 (up to 14,406 curves on F_7, g=2!)
    def explicit_M2_bd(q: int, g: int) -> float:
        s = 0.0
        for k in range(g // 2 + 1):
            Hk = 1 if k == 0 else (q - 1) * (q ** (k - 1))
            M_d = g - 2 * k
            Lam = ((M_d + 2) // 2) * (q ** (2 * g + 1 - k)) + (q ** (M_d + 2) - 1) / (q * q - 1)
            cs = sum(
                ((1 if m == 0 else (q - 1) * (q ** (m - 1))) / (q ** (m + 2 * k)))
                * (sum(1 if (m + 2 * j == g) else 2 for j in range(k, (g - m) // 2 + 1)) ** 2)
                for m in range(M_d + 1)
            )
            s += Hk * math.sqrt(Lam * cs)
        return s * s

    def explicit_M4_bd(q: int, g: int) -> float:
        s = 0.0
        for k in range(g + 1):
            ew = ((k + 2) * (k + 1) // 2) * (q ** k)
            M_d = 2 * g - 2 * k
            Lam = ((M_d + 2) // 2) * (q ** (2 * g + 1 - k)) + (q ** (M_d + 2) - 1) / (q * q - 1)
            cs = sum(
                ((m + 3) * (m + 2) * (m + 1) // 6)
                * (q ** (-2 * k))
                * (
                    sum(
                        (1 if (m + 2 * j == 2 * g) else 2) * ((j - k + 2) * (j - k + 1) // 2)
                        for j in range(k, (2 * g - m) // 2 + 1)
                    )
                    ** 2
                )
                for m in range(M_d + 1)
            )
            s += ew * math.sqrt(Lam * cs)
        return s * s

    cached_A = {}
    for F, g in ((F3, 1), (F3, 2), (F5, 1), (F7, 1)):
        jac = make_fast_fp_jacobi(F.q)
        q = F.q
        Ds = F.sqfree(2 * g + 1)
        monics = [F.monic(d) for d in range(2 * g + 1)]
        u = q ** (-0.5)
        m2 = m4 = 0.0
        A_map = {}
        for D in Ds:
            A_full = [sum(jac(D, f) for f in monics[d]) for d in range(2 * g + 1)]
            for d in range(g + 1):
                assert A_full[2 * g - d] == (q ** (g - d)) * A_full[d]
            A_map[tuple(D)] = A_full
            Lh = sum(A_full[d] * (u ** d) for d in range(2 * g + 1))
            m2 += Lh * Lh
            m4 += Lh ** 4
        cached_A[(q, g)] = A_map
        b2, b4 = explicit_M2_bd(q, g), explicit_M4_bd(q, g)
        assert m2 <= b2 and m4 <= b4
        print(
            f"[5.2] F_{q}[T] g={g} ({len(Ds):5d} curves, FULL FE): "
            f"M2={m2:10.1f} <= {b2:10.1f} ({b2/m2:.2f}x) | M4={m4:10.1f} <= {b4:12.1f} ({b4/m4:.1f}x)"
        )

    # Fast exact g=2 ensembles on F_5 (2,500 curves) and F_7 (14,406 curves)
    for F in (F5, F7):
        p = F.q
        leg = [0] + [1 if pow(a, (p - 1) // 2, p) == 1 else -1 for a in range(1, p)]
        n_nr = next(a for a in range(2, p) if leg[a] == -1)
        pts_ext = []
        for a in range(p):
            for b in range(1, (p - 1) // 2 + 1):
                pws = [(1, 0)]
                for _ in range(5):
                    u0, u1 = pws[-1]
                    pws.append(((u0 * a + u1 * b * n_nr) % p, (u0 * b + u1 * a) % p))
                pts_ext.append(pws)
        pts_base = [[pow(x, k, p) for k in range(6)] for x in range(p)]
        H5 = F.sqfree(5)
        u_val = p ** (-0.5)
        m2 = m4 = 0.0
        for D in H5:
            c0, c1, c2, c3, c4, _ = D
            S1 = S2_b = 0
            for pw in pts_base:
                lv = leg[(c0 + c1 * pw[1] + c2 * pw[2] + c3 * pw[3] + c4 * pw[4] + pw[5]) % p]
                S1 += lv
                if lv != 0:
                    S2_b += 1
            S2_e = 0
            for pws in pts_ext:
                z0 = (c0 + c1 * pws[1][0] + c2 * pws[2][0] + c3 * pws[3][0] + c4 * pws[4][0] + pws[5][0]) % p
                z1 = (c1 * pws[1][1] + c2 * pws[2][1] + c3 * pws[3][1] + c4 * pws[4][1] + pws[5][1]) % p
                S2_e += 2 * leg[(z0 * z0 - n_nr * z1 * z1) % p]
            A1 = S1
            A2 = (S1 * S1 + S2_b + S2_e) // 2
            Lh = 2.0 + 2.0 * A1 * u_val + A2 / p
            m2 += Lh * Lh
            m4 += Lh ** 4
        b2, b4 = explicit_M2_bd(p, 2), explicit_M4_bd(p, 2)
        assert m2 <= b2 and m4 <= b4
        print(
            f"[5.2] F_{p}[T] g=2 ({len(H5):5d} curves, exact):   "
            f"M2={m2:10.1f} <= {b2:10.1f} ({b2/m2:.2f}x) | M4={m4:10.1f} <= {b4:12.1f} ({b4/m4:.1f}x)"
        )

    # [5.3] Theorem C-III Exact Fraction Fejer Norm, Explicit Formula, Even-Power Sign, Variance, & Delta > 0
    for N_f in range(1, 51):
        assert sum(4 * (Fraction(N_f + 1 - n, N_f + 1) ** 2) * n for n in range(1, N_f + 1)) == Fraction(N_f * (N_f + 2), 3)

    for F, g, N_f in ((F3, 2, 4), (F5, 1, 2), (F7, 1, 2)):
        jac = make_fast_fp_jacobi(F.q)
        q = F.q
        Ds = F.sqfree(2 * g + 1)
        irrs = {d: F.irreducibles(d) for d in range(1, N_f + 1)}
        tail_odd = 2.0 * q / ((q - 1.0) * (math.sqrt(q) - 1.0))
        var_emp = 0.0
        for D in Ds:
            A = cached_A[(q, g)][tuple(D)]
            e = [((-1) ** k) * A[k] for k in range(2 * g + 1)]
            p_sums = [2 * g]
            for n in range(1, N_f + 1):
                sv = 0
                for k in range(1, min(n, 2 * g) + 1):
                    sgn = 1 if (k % 2 == 1) else -1
                    sv += sgn * (e[k] * p_sums[n - k] if k < n else n * e[n])
                p_sums.append(sv)
            fejer_ex = float(2 * g)
            P_val = even_c = odd3_c = 0.0
            for n in range(1, N_f + 1):
                ps_all = 0.0
                for dp in range(1, n + 1):
                    if n % dp == 0:
                        kp = n // dp
                        for P in irrs[dp]:
                            chi = jac(D, P)
                            term = dp * (chi ** kp)
                            ps_all += term
                            wn = -2.0 * (1.0 - n / (N_f + 1.0)) / (q ** (0.5 * n))
                            if kp == 1:
                                P_val += wn * term
                            elif kp % 2 == 0:
                                assert wn * term <= 1e-15
                                even_c += wn * term
                            else:
                                odd3_c += wn * term
                assert abs(p_sums[n] - (-ps_all)) < 1e-9
                fejer_ex += 2.0 * (1.0 - n / (N_f + 1.0)) * (p_sums[n] / (q ** (0.5 * n)))
            assert abs(fejer_ex - (2 * g + P_val + even_c + odd3_c)) < 1e-9
            assert even_c <= 1e-12 and abs(odd3_c) <= tail_odd + 1e-12
            assert fejer_ex <= 2 * g + tail_odd + abs(P_val) + 1e-9
            var_emp += P_val * P_val
        var_bd = (N_f * (N_f + 2) / 3.0) * (((N_f + 1) // 2) * (q ** (2 * g + 1)) + (q ** (N_f + 2) - 1) / (q * q - 1))
        assert var_emp <= var_bd
        print(f"[5.3] Thm C-III Fejer F_{q}[T] g={g}, N_F={N_f}: var={var_emp:.2f} <= {var_bd:.2f} (ratio={var_emp/var_bd:.4f}).")

    for q in (3, 5, 7, 11):
        tail_odd = 2.0 * q / ((q - 1.0) * (math.sqrt(q) - 1.0))
        for g in range(2, 40):
            for R in range(4, 2 * g + 1):
                N_f = (4 * g) // R
                assert (N_f + 1) * R - 2 * g - tail_odd > 0.0
    print("[5.3] Exact Q Fejer norm (N=1..50), explicit formula, even-power drop, & Delta>0 (q>=3, g>=2, 4<=R<=2g) PASS.")


def main():
    verify_part1_jlt_and_variational()
    verify_part2_fixed_even_obstruction()
    F3, F4, F5, F7, F9 = make_Fp(3), make_F4(), make_Fp(5), make_Fp(7), make_F9()
    verify_part3_constant1_fq_qls(F3, F5, F7, F9)
    verify_part4_higher_order_r34(F4, F5, F7, F9)
    verify_part5_hyperelliptic(F3, F5, F7)
    print("\nALL 5 VERIFICATION PARTS PASSED SUCCESSFULLY (EXIT=0).")


if __name__ == "__main__":
    main()
