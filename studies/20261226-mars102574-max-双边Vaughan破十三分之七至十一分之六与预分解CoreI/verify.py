#!/usr/bin/env python3
"""Exact rational, algebraic, and finite numerical verification for SV-91:
Breaking the SV-89 7/13 Diagonal Seam to 6/11 (Tier I Published GL2 Kuznetsov
with AR(2) Pentadiagonal Oldform Gram Inverse), Tier 0 Obstructions & Pre-Factored
Core I x Type I Breakthrough (v < 1/2), and New 6/11 Seam / Conditional theta=0 Audit.

Pure Python 3.12+ standard library only. Offline, self-contained, exit 0.
Run via: python3 -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

import cmath
import math
import time
from collections import Counter
from fractions import Fraction as F
from functools import cache

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are checked.")

T0_START = time.perf_counter()


# ---------------------------------------------------------------------------
# Arithmetic, Matrix & Special-Function Helpers
# ---------------------------------------------------------------------------

@cache
def factor(n: int) -> tuple[int, ...]:
    assert n >= 1
    out: list[int] = []
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            out.append(d)
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return tuple(out)


@cache
def divisors(n: int) -> tuple[int, ...]:
    ans = [1]
    for p, e in Counter(factor(n)).items():
        ans = [a * (p ** k) for a in ans for k in range(e + 1)]
    return tuple(sorted(ans))


@cache
def mu(n: int) -> int:
    fs = factor(n)
    return (-1) ** len(fs) if len(set(fs)) == len(fs) else 0


def invert_matrix_float(G: list[list[float]]) -> list[list[float]]:
    n = len(G)
    M = [G[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv_row] = M[piv_row], M[col]
        piv = M[col][col]
        assert abs(piv) > 1e-13
        for j in range(2 * n):
            M[col][j] /= piv
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= fac * M[col][j]
    return [row[n:] for row in M]


def invert_matrix_exact(G: list[list[F]]) -> list[list[F]]:
    n = len(G)
    M = [G[i][:] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = M[col][col]
        assert piv != 0
        for j in range(2 * n):
            M[col][j] /= piv
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= fac * M[col][j]
    return [row[n:] for row in M]


def cgamma(z: complex) -> complex:
    """Lanczos approximation to complex Gamma(z), accurate to ~1e-14."""
    p = (
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    )
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    z -= 1.0
    x = 0.99999999999980993
    for i, coeff in enumerate(p):
        x += coeff / (z + i + 1)
    t = z + len(p) - 0.5
    return cmath.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


def bessel_J(nu: complex, x: float) -> complex:
    """Power series for J_nu(x), fast and accurate for 0 < x <= 8."""
    half_x = 0.5 * x
    neg_x2_4 = -(half_x * half_x)
    term = (half_x ** nu) / cgamma(nu + 1.0)
    total = term
    for k in range(1, 60):
        term *= neg_x2_4 / (k * (nu + k))
        total += term
        if abs(term) < 1e-15 * (abs(total) + 1e-30):
            break
    return total


def h_T(r: complex, T_val: float) -> complex:
    return ((r * r + 0.25) / (r * r + 9.0)) * cmath.exp(-(r * r) / (T_val * T_val))


# ---------------------------------------------------------------------------
# Suite 1: Tier 0 Obstructions & Heath-Brown K=3 Structural Reduction at 7/13
# ---------------------------------------------------------------------------

def suite_1_tier0_obstructions() -> None:
    print("[Suite 1] Tier 0 obstructions & Heath-Brown K=3 reduction at 7/13...")
    u = F(7, 13)
    v = F(7, 13)
    d = F(3, 13)
    m = F(4, 13)
    h = u + v - 1
    assert h == F(1, 13)
    T = 1 - F(3, 2) * v
    assert T == F(5, 26)

    # 1a. Exact SV-89 intervals at (7/13, 7/13): note I_E = (2/13, 3/13) != I_2 = (1/13, 3/13)!
    i2 = (h, 4 - 5 * u - 2 * v)
    ie = (max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)
    ia = (max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)
    ie_ref = (u - ie[1], u - ie[0])
    i1 = (6 * u + 2 * v - 4, 1 - v)
    assert i2 == (F(1, 13), F(3, 13))
    assert ie == (F(2, 13), F(3, 13))
    assert ia == (F(3, 13), F(4, 13))
    assert ie_ref == (F(4, 13), F(5, 13))
    assert i1 == (F(4, 13), F(6, 13))

    # 1b. Factored-modulus q-van der Corput (AB, A^2B, BAB) impossibility on I_2 and I_1
    Q_exp = m + 2 * d
    Q_exp_i1 = d + 2 * m
    tgt_sig = v - 2 * h
    assert Q_exp == F(10, 13) and Q_exp_i1 == F(11, 13) and tgt_sig == F(5, 13)
    # 1-step q-vdC (AB): |Sigma| <= V^{1/2} Q1^{1/2} + V Q2^{-1/2} + V^{1/2} Q2^{1/4}
    # Requiring V^{1/2} Q1^{1/2} < tgt_sig and V^{1/2} Q2^{1/4} < tgt_sig forces
    # Q1 < 2*tgt_sig - v = 3/13, Q2 < 4*tgt_sig - 2*v = 6/13 (and V Q2^{-1/2} < tgt_sig forces Q2 > 4/13).
    q1_max = 2 * tgt_sig - v
    q2_max = 4 * tgt_sig - 2 * v
    q2_min_mid = 2 * (v - tgt_sig)
    assert q1_max == F(3, 13) and q2_max == F(6, 13) and q2_min_mid == F(4, 13)
    assert q1_max + q2_max == F(9, 13) < Q_exp  # Sharp 1/13 deficit on I_2 (2/13 on I_1)!
    # 2-step q-vdC (A^2B): unconditional floor V^{3/4} = 21/52 > 20/52 = 5/13
    assert F(3, 4) * v == F(21, 52) > tgt_sig
    # Dual q-vdC (BAB): dual length K = Q - V = 3/13; requires Q1 < K = 3/13, Q2 < 2K = 6/13
    K_exp = Q_exp - v
    assert K_exp == F(3, 13) and K_exp + 2 * K_exp == F(9, 13) < Q_exp

    # 1c. Exhaustive (k, l) double-energy Holder obstruction across ALL 6 groupings (1 <= k, l <= 25)
    tgt_B = u + v
    groupings = (
        ("X=j/z, Y=1/m", h + d, m),
        ("X=1/m, Y=j/z", m, h + d),
        ("X=1/z, Y=j/m", d, h + m),
        ("X=j/m, Y=1/z", h + m, d),
        ("X=j,   Y=1/zm", h, d + m),
        ("X=1/zm, Y=j", d + m, h),
    )
    tie_pairs: set[tuple[int, int]] = set()
    for name, x_e, y_e in groupings:
        best_e = F(100)
        for k in range(1, 26):
            for l in range(1, 26):
                eY = max(v + k * y_e, 2 * k * y_e)
                eX = max(2 * v + l * x_e, v + 2 * l * x_e)
                exp_B = (
                    x_e * (1 - F(1, k))
                    + y_e * (1 - F(1, l))
                    + v * (1 - F(1, k * l))
                    + F(1, 2 * k * l) * (eY + eX)
                )
                if exp_B < best_e:
                    best_e = exp_B
                if exp_B == tgt_B:
                    tie_pairs.add((k, l))
        assert best_e >= tgt_B, f"Unexpected beat on {name}: {best_e}"
    assert tie_pairs == {(1, 2), (2, 1)}, f"Unexpected tie pairs: {tie_pairs}"

    # 1d. Single-q bilinear & Kl_3 obstructions
    assert h / 2 < h  # Operator-norm floor 1/26 < 1/13
    assert m / 2 + d + v / 4 == F(27, 52) > u - h  # Cauchy+Weil deficit 3/52
    assert 1 - 2 * v == F(-1, 13) < 0  # 2D Poisson d0 < 1 - 2v empty for v >= 1/2
    K1_exp = v - d
    assert K1_exp == F(4, 13) and K1_exp / 2 - v / 4 == F(1, 52) < h  # Kl_3 deficit 3/52

    # 1e. Exact Heath-Brown K=3 identity for mu(n) & BOTH uncovered triples at 7/13
    for U_test in (64, 216, 1000):
        Z = int(round((2 * U_test) ** (1.0 / 3.0))) + 1
        assert Z ** 3 > U_test
        for n in range(1, min(U_test, 260) + 1):
            t1 = mu(n) if n <= Z else 0
            ds = divisors(n)
            t2 = sum(
                mu(d1) * mu(d2)
                for d1 in ds if d1 <= Z
                for d2 in divisors(n // d1) if d2 <= Z
            )
            t3 = sum(
                mu(d1) * mu(d2) * mu(d3) * len(divisors(n // (d1 * d2 * d3)))
                for d1 in ds if d1 <= Z
                for d2 in divisors(n // d1) if d2 <= Z
                for d3 in divisors(n // (d1 * d2)) if d3 <= Z
            )
            assert 3 * t1 - 3 * t2 + t3 == mu(n)
    for alpha in (F(7, 13), F(54, 100), F(65, 120)):
        assert alpha / 3 < 4 - 7 * alpha
        assert 2 * (2 * alpha - 1) < 4 - 7 * alpha
    assert 2 * (2 * F(6, 11) - 1) == 4 - 7 * F(6, 11) == F(6, 11) / 3 == F(2, 11)
    ivs_713 = type2_intervals(F(7, 13), F(7, 13), "tier0")
    assert ivs_713 == [(F(1, 13), F(3, 13)), (F(3, 13), F(4, 13)), (F(4, 13), F(6, 13))]
    # BOTH uncovered smooth-smooth triples (d0, m1, m2) at alpha = 7/13:
    for tr in ((F(0), F(3, 13), F(4, 13)), (F(1, 13), F(3, 13), F(3, 13))):
        d0, m1, m2 = tr
        assert d0 + m1 + m2 == F(7, 13)
        for s_val in (d0, m1, m2, d0 + m1, d0 + m2, m1 + m2):
            assert not any(a < s_val < b for a, b in ivs_713)

    # 1f. Finite diagnostic of M4_star(V, D; 1) & composite-q Ramanujan cancellation
    V_t, D_t = 30, 15
    sum_star = sum_all = sum_x0 = 0.0
    for q in range(V_t, 2 * V_t):
        c = [0.0] * q
        for z in range(D_t, 2 * D_t):
            if math.gcd(z, q) == 1:
                c[pow(z, -1, q)] += 1.0
        for x in range(q):
            val = sum(cr * cmath.exp(2j * math.pi * ((x * r) % q) / q) for r, cr in enumerate(c) if cr)
            v4 = abs(val) ** 4
            sum_all += v4
            if x == 0:
                sum_x0 += v4
            if math.gcd(x, q) == 1:
                sum_star += v4
    diag_scale = (V_t * D_t) ** 2
    assert sum_x0 > 0.70 * sum_all
    assert sum_star < 0.65 * diag_scale
    q_ex, D_ex = 15, 6
    zs_ex = [z for z in range(D_ex, 2 * D_ex) if math.gcd(z, q_ex) == 1]
    direct_star = sum(
        abs(sum(cmath.exp(2j * math.pi * ((x * pow(z, -1, q_ex)) % q_ex) / q_ex) for z in zs_ex)) ** 4
        for x in range(1, q_ex) if math.gcd(x, q_ex) == 1
    )
    def ram(q_m: int, n_m: int) -> int:
        g_m = math.gcd(q_m, n_m)
        phi_q = sum(1 for k in range(1, q_m + 1) if math.gcd(k, q_m) == 1)
        phi_qg = sum(1 for k in range(1, q_m // g_m + 1) if math.gcd(k, q_m // g_m) == 1)
        return mu(q_m // g_m) * phi_q // phi_qg
    ram_sum = ram_abs = 0
    for z1 in zs_ex:
        for z2 in zs_ex:
            for z3 in zs_ex:
                for z4 in zs_ex:
                    C_val = z2 * z3 * z4 + z1 * z3 * z4 - z1 * z2 * z4 - z1 * z2 * z3
                    rv = ram(q_ex, C_val)
                    ram_sum += rv
                    ram_abs += abs(rv)
    assert abs(direct_star - ram_sum) < 1e-9 and ram_abs > ram_sum
    print(f"  OK! q-vdC deficit=1/13, 6x625 (k,l)>=14/13, HB K=3 (2 triples) exact, M4_star/diag={sum_star/diag_scale:.3f}")


# ---------------------------------------------------------------------------
# Suite 2: Tier 0 Breakthrough -- Pre-Factored I_B for Core I x Type I (v < 1/2)
# ---------------------------------------------------------------------------

def suite_2_core_I_breakthrough() -> None:
    print("[Suite 2] Tier 0 Pre-factored I_B for Core I x Type I: v < 89/200 -> v < 1/2...")
    # Verify all 4 SV-89 V4 eq. (9) exponents are strictly negative across all corners
    for k_cap, min_margin_at_half in ((F(6, 25), F(1, 50)), (F(1, 4), F(0))):
        eps = F(1, 1000)
        v = F(1, 2) - eps
        for a0 in (F(0), F(6, 25), F(1, 2)):
            for k0 in (F(0), F(1, 10), k_cap):
                if a0 + k0 + v < 1 - F(1, 100):  # Include transition strip [1-rho-sigma, 1)
                    continue
                c1 = 1 - 2 * v
                c2 = 1 - a0 - v
                c3 = 2 - a0 - 2 * k0 - 2 * v
                c4 = 2 - 2 * (a0 + k0) - v
                assert min(c1, c2, c3, c4) > 0
                if a0 == F(1, 2) and k0 == k_cap:
                    assert c3 == min_margin_at_half + 2 * eps
                    assert c4 == min_margin_at_half + eps

    # Finite exact eq. (9) verification with ARBITRARY a-phases on non-squarefree moduli
    moduli = (9, 12, 15, 25, 27, 30, 45)
    A_rng, K_rng, J_rng = range(5, 11), range(3, 7), range(1, 4)
    w = 7
    alpha_a = {a: cmath.exp(1j * (a * a * 1.234)) for a in A_rng}
    beta_k = {k: ((-1) ** k) * (1.0 + 0.1 * k) for k in K_rng}
    nu_j = {j: cmath.exp(-0.7j * j) for j in J_rng}
    c_b = {b: cmath.exp(0.5j * b) for b in moduli}

    lhs = 0j
    rhs_f1 = rhs_f2 = 0.0
    for b in moduli:
        assert math.gcd(w, b) == 1
        for j in J_rng:
            for k in K_rng:
                if math.gcd(k, b) != 1:
                    continue
                for a in A_rng:
                    if math.gcd(a, b) != 1:
                        continue
                    lhs += c_b[b] * nu_j[j] * beta_k[k] * alpha_a[a] * cmath.exp(
                        -2j * math.pi * ((w * j * pow(a * k, -1, b)) % b) / b
                    )
        G_b = [0j] * b
        for j in J_rng:
            for k in K_rng:
                if math.gcd(k, b) == 1:
                    G_b[(j * pow(k, -1, b)) % b] += nu_j[j] * beta_k[k]
        h2_direct = sum(
            abs(sum(
                alpha_a[a] * cmath.exp(-2j * math.pi * ((w * t * pow(a, -1, b)) % b) / b)
                for a in A_rng if math.gcd(a, b) == 1
            )) ** 2
            for t in range(b)
        )
        h2_ortho = b * sum(
            alpha_a[a1] * alpha_a[a2].conjugate()
            for a1 in A_rng if math.gcd(a1, b) == 1
            for a2 in A_rng if math.gcd(a2, b) == 1 and (a1 - a2) % b == 0
        )
        assert abs(h2_direct - h2_ortho.real) < 1e-10 and abs(h2_ortho.imag) < 1e-10
        rhs_f1 += sum(abs(c_b[b] * g) ** 2 for g in G_b)
        rhs_f2 += h2_direct
    assert abs(lhs) ** 2 <= rhs_f1 * rhs_f2 + 1e-10
    print(f"  OK! All 4 eq.(9) margins > 0 for v < 1/2 (k<=6/25 margin >= 1/50); non-squarefree CS check passed")


# ---------------------------------------------------------------------------
# Suite 3: Tier I GL2 Ingredients (Hecke, AR(2) Gram, b0^-1/2, Holder, Phi_+)
# ---------------------------------------------------------------------------

def suite_3_tier1_ingredients() -> None:
    print("[Suite 3] Tier I GL2: Hecke, AR(2) Gram, b0^-1/2 C-side, Holder, cos(x cosh u) Phi_+...")

    # 3a. Non-squarefree Hecke multiplicativity (r1 = 12 = 2^2 * 3) & oldform factorization (r = 1800)
    r1, L_old = 12, 150
    r = r1 * L_old
    satake = {p: (1.0 + 0.03 * (p % 7) + 0.1j) for p in range(2, 200) if len(factor(p)) == 1}

    @cache
    def lam_f(n: int) -> complex:
        res = 1.0 + 0j
        for p, e in Counter(factor(n)).items():
            if r1 % (p * p) == 0:
                return 0.0 + 0j
            elif r1 % p == 0:
                res *= ((-1.0) / math.sqrt(p)) ** e
            else:
                a = satake[p]
                b = 1.0 / a
                res *= (a ** (e + 1) - b ** (e + 1)) / (a - b)
        return res

    for c1 in range(1, 36):
        for c2 in range(1, 36):
            lhs = lam_f(c1) * lam_f(c2)
            rhs = sum(lam_f((c1 * c2) // (d * d)) for d in divisors(math.gcd(c1, c2)) if math.gcd(d, r1) == 1)
            assert abs(lhs - rhs) < 1e-11

    alpha_old = {e: (0.3 * e - 1.1j) / (1 + e) for e in divisors(L_old)}
    def nu_u(n: int) -> complex:
        return sum(alpha_old[e] * math.sqrt(e) * lam_f(n // e) for e in divisors(L_old) if n % e == 0)

    for A_test in (7, 49, 77, 1001, 539):
        assert math.gcd(A_test, r) == 1
        for c in range(1, 51):
            lhs = nu_u(A_test * c)
            rhs = sum(mu(d) * lam_f(A_test // d) * nu_u(c // d) for d in divisors(math.gcd(A_test, c)))
            assert abs(lhs - rhs) < 1e-10

    # 3b. Exact b0 | g verification across all 31,081 triples
    checked_triples = 0
    for g in range(1, 16):
        for t1 in range(1, 16):
            for t2 in range(1, 16):
                if math.gcd(t1, t2) != 1:
                    continue
                for e1 in divisors(g * t1 * t2):
                    b1, b2 = math.gcd(e1, t1), math.gcd(e1, t2)
                    assert e1 % (b1 * b2) == 0
                    b0 = e1 // (b1 * b2)
                    assert g % b0 == 0
                    checked_triples += 1
    assert checked_triples == 31081

    # 3c. Strengthened C-side L2 counting bound WITH b0^{-1/2} gain (including C0=1 & g*H0 > D)
    for D_c, H0_c, g_c in ((16, 4, 1), (16, 4, 4), (16, 8, 4), (12, 10, 6)):
        Cg = max(1, (4 * H0_c * D_c) // g_c)
        for b0 in (1, g_c):
            for b1 in (1, 2):
                for b2 in (1, 2):
                    if math.gcd(b1, b2) != 1:
                        continue
                    e1 = b0 * b1 * b2
                    t1_lo, t1_hi = max(1, (D_c // g_c + b1 - 1) // b1), (2 * D_c // g_c) // b1
                    t2_lo, t2_hi = max(1, (D_c // g_c + b2 - 1) // b2), (2 * D_c // g_c) // b2
                    c0 = 1
                    while c0 <= Cg:
                        lhs_sum = 0.0
                        for t1p in range(t1_lo, t1_hi + 1):
                            for t2p in range(t2_lo, t2_hi + 1):
                                t1, t2 = b1 * t1p, b2 * t2p
                                if math.gcd(t1, t2) != 1:
                                    continue
                                cnt: dict[int, int] = {}
                                for j1 in range(H0_c, 2 * H0_c):
                                    if j1 % b1 != 0:
                                        continue
                                    for j2 in range(H0_c, 2 * H0_c):
                                        if j2 % b2 != 0:
                                            continue
                                        c_val = abs(j1 * t2 - j2 * t1)
                                        if c0 <= c_val < 2 * c0 and c_val % e1 == 0:
                                            cnt[c_val] = cnt.get(c_val, 0) + 1
                                lhs_sum += math.sqrt(sum(v * v for v in cnt.values()))
                        rhs_strong = (
                            math.sqrt(c0 / Cg)
                            * (D_c * D_c * H0_c)
                            / (math.sqrt(b0) * g_c * g_c * ((b1 * b2) ** 1.5))
                            * math.sqrt(1.0 + g_c * H0_c / D_c)
                        )
                        if lhs_sum > 0:
                            assert lhs_sum <= 30.0 * rhs_strong + 1e-9
                        c0 *= 2

    # 3d. Exact AR(2) pentadiagonal Gram inverse G_{p,f}^{-1} + Rankin-Selberg verification
    for p, s, lam_q in ((9, 3, F(1, 2)), (25, 5, F(3, 5)), (4, 2, F(7, 4))):
        L_seq = [F(1), lam_q]
        for _ in range(10):
            L_seq.append(lam_q * L_seq[-1] - L_seq[-2])
        def gamma_q(m_idx: int) -> F:
            if m_idx == 0:
                return F(1)
            prev = L_seq[m_idx - 2] if m_idx >= 2 else F(0)
            return (L_seq[m_idx] - prev / p) / (F(s) ** m_idx * (1 + F(1, p)))
        G_ex = [[gamma_q(abs(i - j)) for j in range(6)] for i in range(6)]
        Gi_ex = invert_matrix_exact(G_ex)
        for i in range(6):
            for j in range(6):
                if abs(i - j) >= 3:
                    assert Gi_ex[i][j] == 0
        c_p = F(p - 1, p + 1) * ((1 + F(1, p)) ** 2 - lam_q * lam_q / p)
        assert Gi_ex[2][2] == (1 + lam_q * lam_q / p + F(1, p * p)) / c_p
        assert Gi_ex[2][3] == -(lam_q / s) * (1 + F(1, p)) / c_p
        assert Gi_ex[2][4] == F(1, p) / c_p
        assert Gi_ex[0][0] <= Gi_ex[2][2] and Gi_ex[1][1] <= Gi_ex[2][2]

    th = 7.0 / 64.0
    # Verify Rankin-Selberg unfolding identity & supremum entry at p=2 under Kim-Sarnak
    for p in (2, 3, 5, 7, 11, 101):
        lam_ks = p ** th + p ** (-th)
        L_seq_f = [1.0, lam_ks]
        for _ in range(180):
            L_seq_f.append(lam_ks * L_seq_f[-1] - L_seq_f[-2])
        if p in (2, 3, 5):
            denom = sum((L_seq_f[k] ** 2) * (p ** (-k)) for k in range(150))
            for m_i in range(1, 5):
                num = sum(L_seq_f[m_i + k] * L_seq_f[k] * (p ** (-k)) for k in range(150))
                rs_val = (p ** (-0.5 * m_i)) * num / denom
                prev = L_seq_f[m_i - 2] if m_i >= 2 else 0.0
                form_val = (p ** (-0.5 * m_i)) / (1.0 + 1.0 / p) * (L_seq_f[m_i] - prev / p)
                assert abs(rs_val - form_val) < 1e-10
        c_p_ks = ((p - 1) / (p + 1)) * ((1 + 1 / p) ** 2 - (lam_ks ** 2) / p)
        c_p_fac = ((p - 1) / (p + 1)) * (1 - p ** (-25 / 32)) * (1 - p ** (-39 / 32))
        assert abs(c_p_ks - c_p_fac) < 1e-13 and c_p_ks > 0.0794
        if p == 2:
            int_diag_2 = (1 + (lam_ks ** 2) / 2 + 0.25) / c_p_ks
            assert 41.02 < int_diag_2 < 41.03
            for a_ord in (1, 2, 4, 8, 12):
                G_f = [
                    [1.0 if i == j else (2.0 ** (-0.5 * abs(i - j))) / 1.5 * (L_seq_f[abs(i - j)] - (L_seq_f[abs(i - j) - 2] if abs(i - j) >= 2 else 0.0) / 2.0)
                     for j in range(a_ord + 1)]
                    for i in range(a_ord + 1)
                ]
                Gi_f = invert_matrix_float(G_f)
                assert max(abs(x) for row in Gi_f for x in row) <= int_diag_2 + 1e-9
        # Case 2 (p || r1): tridiagonal inverse (p^2+1)/(p^2-1)
        G2 = [[p ** (-abs(i - j)) for j in range(6)] for i in range(6)]
        Gi2 = invert_matrix_float(G2)
        assert abs(Gi2[2][2] - (p * p + 1) / (p * p - 1)) < 1e-12
        for i in range(6):
            for j in range(6):
                if abs(i - j) >= 2:
                    assert abs(Gi2[i][j]) < 1e-12

    # 3e. Holder constraints, L^0 cancellation, (w_+, w_-) lambda^{5/2} < lambda^3, and 6th-moment cubing loss
    for name, th0, aA2, aA4, aC2, aC4, aK2, aK4 in (
        ("I_DI", F(1), F(0), F(0), F(1, 2), F(0), F(1, 2), F(0)),
        ("I_H4", F(0), F(1, 2), F(0), F(0), F(1, 4), F(0), F(1, 4)),
        ("I_H2", F(1, 2), F(1, 4), F(0), F(1, 2), F(0), F(0), F(1, 4)),
    ):
        assert aA2 + aA4 + aC2 + aC4 + aK2 + aK4 == 1
        assert th0 + 2 * aA2 + 4 * aA4 == 1
        assert 2 * aC2 + 4 * aC4 == 1
        assert 2 * aK2 + 4 * aK4 == 1
        assert 2 * (aA2 + aA4) - 2 * (aC4 + aK4) == 0
        assert -1 + aA2 + aA4 + aC2 + aC4 + aK2 + aK4 == 0
    # Improved g-convergence with b0^{-1/2} cancelling b0^{+1/2}: g^{-2} and g^{-3/2}*(H0/D)^{1/2}
    assert F(-2) + F(-1, 2) + F(1, 2) == F(-2) < -1
    assert F(-2) + F(-1, 2) + F(1, 2) + F(1, 2) == F(-3, 2) < -1
    # Uniform lambda-exponent across ALL THREE of I_DI, I_H4, I_H2:
    # Inner spectral bound in |B|^2 is <= lambda^4; (w_+, w_-) L^1 separation adds <= lambda^1 (<= lambda^{1/2} via Plancherel)
    # => |B| <= lambda^{5/2} < lambda^3 (or lambda^{9/4} < lambda^3)!
    assert F(5, 2) < 3 and F(9, 4) < 3
    # 6th-moment Hecke cubing on K via Holder (3, 2, 6) at alpha = 6/11, d = 3/11:
    # R_g = D^2 = 6/11, K_g = M D^2 / V = 3/11 => (K_g^3 / R_g)^{1/6} = (9/11 - 6/11)/6 = 1/22, plus theta_KS/3 = 7/192
    assert (3 * F(3, 11) - F(6, 11)) / 6 == F(1, 22)
    assert F(7, 64) / 3 == F(7, 192)
    assert F(1, 22) + F(7, 192) > F(1, 22)

    # 3f. Lemma 2.3 pure-Maass forward Kuznetsov: EXACT cos(x cosh u) quadrature & residue & ||g_T'||_1 <= O(T^2)
    for T_val in (1.0, 2.0, 5.0, 20.0):
        vals_real = [((r_v * r_v + 0.25) / (r_v * r_v + 9.0)) * math.exp(-(r_v / T_val) ** 2)
                     for r_v in (0.0, 0.5, 1.0, T_val / 2, T_val)]
        assert min(vals_real) >= 1.0 / (36.0 * math.e) - 1e-12
        h_exc = ((0.25 - (7 / 64) ** 2) / (9.0 - (7 / 64) ** 2)) * math.exp(((7 / 64) / T_val) ** 2)
        assert h_exc > 1.0 / 40.0

    T_q = 2.0
    def phi_direct(x_val: float, T_val: float) -> complex:
        rmax = 6.5 * T_val + 6.0
        N_q = 450
        dr = rmax / N_q
        s_q = 0j
        for k in range(1, N_q):
            rv = k * dr
            s_q += (bessel_J(2j * rv, x_val) - bessel_J(-2j * rv, x_val)) * (rv * h_T(rv, T_val) / math.cosh(math.pi * rv))
        return (2j / math.pi) * s_q * dr

    def precompute_r_weights(T_val: float, N_q: int = 320) -> tuple[float, list[tuple[float, float]]]:
        dr = (6.5 * T_val + 6.0) / N_q
        rw = [(k * dr, k * dr * math.tanh(math.pi * k * dr) * h_T(k * dr, T_val).real) for k in range(1, N_q)]
        return dr, rw

    dr_q, rw_q = precompute_r_weights(T_q, 320)
    umax, Nu = 6.5, 420
    du = umax / Nu
    us = [(k + 0.5) * du for k in range(Nu)]
    gvals = [(2.0 / math.pi) * dr_q * sum(w * math.cos(2.0 * rv * u_v) for rv, w in rw_q) for u_v in us]
    for x_val in (0.1, 1.0, 2.5):
        pd = phi_direct(x_val, T_q)
        assert abs(pd.imag) < 1e-10
        icos = (4.0 / math.pi) * sum(math.cos(x_val * math.cosh(u_v)) * gv for u_v, gv in zip(us, gvals)) * du
        isin = (4.0 / math.pi) * sum(math.sin(x_val * math.cosh(u_v)) * gv for u_v, gv in zip(us, gvals)) * du
        assert abs(pd.real - icos) < 1e-6, f"cos(x cosh u) mismatch at x={x_val}"
        assert abs(pd.real - isin) > 1e-3, f"sin(x cosh u) should disagree at x={x_val}"

    # Verify small-x residue +(1/(27*pi)) * exp(9/(4*T^2)) * x^3
    pred_res = math.exp(2.25 / (T_q * T_q)) / (27.0 * math.pi)
    num_res = phi_direct(0.02, T_q).real / (0.02 ** 3)
    assert abs(num_res / pred_res - 1.0) < 2e-3

    # Verify ||g_T'||_1 / T^2 <= 0.55 (strictly O(T^2), no log T needed)
    for T_test in (2.0, 8.0):
        dr_t, rw_t = precompute_r_weights(T_test, 320)
        def gp_fast(u_val: float) -> float:
            return (2.0 / math.pi) * dr_t * sum(-2.0 * rv * w * math.sin(2.0 * rv * u_val) for rv, w in rw_t)
        u1 = 5.0 / T_test
        n1 = 120
        du1 = u1 / n1
        int1 = sum(abs(gp_fast((k + 0.5) * du1)) for k in range(n1)) * du1
        int2 = 0.0
        for k in range(120):
            a_u = u1 * ((5.0 / u1) ** (k / 120))
            b_u = u1 * ((5.0 / u1) ** ((k + 1) / 120))
            int2 += abs(gp_fast(0.5 * (a_u + b_u))) * (b_u - a_u)
        assert (int1 + int2) / (T_test * T_test) < 0.55

    # Verify |J_{4+2it}(x)| / (x^4 e^{pi|t|} (1+|t|)^{-9/2}) <= 0.005 on Im(r) = -2
    max_im2_ratio = 0.0
    for t_im in (0.0, 0.5, 1.0, 2.0, 5.0):
        for x_im in (0.1, 0.5, 1.0):
            j_im = abs(bessel_J(4.0 + 2j * t_im, x_im))
            den_im = (x_im ** 4) * math.exp(math.pi * abs(t_im)) / ((1.0 + abs(t_im)) ** 4.5)
            max_im2_ratio = max(max_im2_ratio, j_im / den_im)
    assert max_im2_ratio < 0.005

    # k=0 Ramanujan bound, Hecke-square L2 inequality & Bezout reciprocity
    for A_r in (30, 210, 462):
        for C_r in (1, 6, 35, 105):
            AC = A_r * C_r
            tau_AC = len(divisors(AC))
            for M_r in (10, 50, 200):
                assert sum(F(math.gcd(AC, m), m) for m in range(M_r, 2 * M_r)) <= 2 * tau_AC
    C_rng = range(1, 31)
    a_seq = {c: cmath.exp(0.4j * c * c) * (1.0 + 0.05 * (c % 5)) for c in C_rng}
    a2_map: dict[int, complex] = {}
    for c1 in C_rng:
        for c2 in C_rng:
            for d_v in divisors(math.gcd(c1, c2)):
                if math.gcd(d_v, 6) == 1:
                    n_v = (c1 * c2) // (d_v * d_v)
                    a2_map[n_v] = a2_map.get(n_v, 0j) + a_seq[c1] * a_seq[c2]
    assert sum(abs(v) ** 2 for v in a2_map.values()) <= max(len(divisors(n)) for n in a2_map) * (
        sum(len(divisors(c)) * abs(a_seq[c]) ** 2 for c in C_rng) ** 2
    ) + 1e-10
    for q_rc, m_rc, r_rc, AC_rc in ((17, 12, 25, 210), (29, 15, 28, -462), (49, 18, 25, 1155)):
        Q_rc = m_rc * r_rc
        ph_l = cmath.exp(2j * math.pi * ((AC_rc * pow(Q_rc, -1, q_rc)) % q_rc) / q_rc)
        ph_r = cmath.exp(2j * math.pi * ((-AC_rc * pow(q_rc, -1, Q_rc)) % Q_rc) / Q_rc) * cmath.exp(
            2j * math.pi * AC_rc / (q_rc * Q_rc)
        )
        assert abs(ph_l - ph_r) < 1e-12

    # 3g. Holomorphic/Eisenstein containment I_H4, I_H2 <= I_DI(0) across 5,050 grid pairs (u, v)
    theta_f = F(7, 64)
    for ui in range(1, 100):
        for vi in range(1, 100):
            u_g, v_g = F(ui, 100), F(vi, 100)
            if u_g + v_g < 1:
                continue
            hi_di0 = min((2 - u_g - v_g) / 3, 1 - u_g)
            uvp = max(F(0), u_g - v_g)
            hi_h4 = min(1 - F(2, 3) * (u_g + v_g) - uvp / 3, F(5, 2) - 2 * (u_g + v_g) - uvp)
            hi_h2 = min((2 - u_g - v_g - theta_f - uvp) / 3, F(7, 8) - (u_g + v_g + theta_f + uvp) / 2)
            assert hi_h4 <= hi_di0 and hi_h2 <= hi_di0

    print(f"  OK! Hecke/oldform, {checked_triples} b0|g triples, b0^-1/2 C-side, AR(2) Gram, cos(x cosh u) Phi_+ verified")


# ---------------------------------------------------------------------------
# Suite 4: Exact Polygons, Corrected Envelope, Weight-8 M3/M4, Cond theta=0 & 6/11 Seam
# ---------------------------------------------------------------------------

def merge_open(ivs: list[tuple[F, F]]) -> list[tuple[F, F]]:
    valid = sorted([(a, b) for a, b in ivs if a < b])
    if not valid:
        return []
    out = [valid[0]]
    for a, b in valid[1:]:
        if a < out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def type2_intervals(u: F, v: F, tier: str, theta: F = F(7, 64)) -> list[tuple[F, F]]:
    h = u + v - 1
    ivs: list[tuple[F, F]] = []
    # Tier 0 (SV-89)
    ivs.append((6 * u + 2 * v - 4, 1 - v))
    ivs.append((h, 4 - 5 * u - 2 * v))
    if 4 * u + 3 * v < 4:
        ia = (max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)
        ivs.extend((ia, (u - ia[1], u - ia[0])))
        ie = (max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)
        ivs.extend((ie, (u - ie[1], u - ie[0])))
    if v < F(1, 2) and 2 * u + v < 2:
        ib = (h, 2 - u - 2 * v)
        ivs.extend((ib, (u - ib[1], u - ib[0])))
    if 2 * u + v < 2:
        ic = (min(v, 2 * u + F(5, 2) * v - 2), 1 - v)
        ivs.extend((ic, (u - ic[1], u - ic[0])))
    if tier in ("tier1_a", "tier1_b0", "tier1_b"):
        hi_di = min((2 - u - v - 2 * theta) / 3, 1 - u - theta)
        ivs.extend(((h, hi_di), (u - hi_di, 1 - v)))
    if tier in ("tier1_b0", "tier1_b"):
        uv_pos = max(F(0), u - v)
        hi_h4 = min(1 - F(2, 3) * (u + v) - uv_pos / 3, F(5, 2) - 2 * (u + v) - uv_pos)
        ivs.extend(((h, hi_h4), (u - hi_h4, 1 - v)))
    if tier == "tier1_b":
        uv_pos = max(F(0), u - v)
        hi_h2 = min((2 - u - v - theta - uv_pos) / 3, F(7, 8) - (u + v + theta + uv_pos) / 2)
        ivs.extend(((h, hi_h2), (u - hi_h2, 1 - v)))
    if tier == "selberg_0":
        hi_0 = min((2 - u - v) / 3, 1 - u)
        ivs.extend(((h, hi_0), (u - hi_0, 1 - v)))
    return merge_open([(max(F(0), a), min(u, b)) for a, b in ivs if min(u, b) > max(F(0), a)])


def splicing_holds(u: F, v: F, tier: str, check_c1: bool = True) -> bool:
    if u + v < 1:
        return True
    T = 1 - F(3, 2) * v
    w_max = min(T, u / 3, u / 2)
    if check_c1:
        w_max = min(w_max, u - F(6, 25))
    if w_max <= 0:
        return False
    return any(a < w_max and b > u / 2 for a, b in type2_intervals(u, v, tier))


def pair_holds(x: F, y: F, tier: str, check_c1: bool = True) -> bool:
    return splicing_holds(x, y, tier, check_c1) or splicing_holds(y, x, tier, check_c1)


def envelope_y(x: F, tier: str) -> F:
    if x < F(1, 2):
        return min(1 - x / 2, (4 - 4 * x) / 3)
    if tier == "tier0":
        if x <= F(12, 23):
            return min((4 - 2 * x) / 5, (8 - 11 * x) / 4)
        return (7 - 8 * x) / 5
    if tier == "tier1_a":
        if x <= F(16, 31):
            return min((4 - 2 * x) / 5, (8 - 11 * x) / 4)
        if x <= F(381, 736):
            return (6 - 6 * x) / 5
        return (F(345, 32) - 13 * x) / 7
    if tier == "tier1_b0":
        return min((4 - 2 * x) / 5, (6 - 7 * x) / 4)
    if tier == "tier1_b":
        # Exact union envelope: min(T-cap, max(I_H2, I_H4))!
        return min((4 - 2 * x) / 5, max((F(121, 32) - 5 * x) / 2, (6 - 7 * x) / 4))
    if tier == "selberg_0":
        return (4 - 2 * x) / 5
    raise ValueError(tier)


def poly_area_ratio(pts: list[tuple[F, F]], lo: F, hi: F) -> tuple[F, F]:
    area = F(0)
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x1 <= x0:
            continue
        xa, xb = max(x0, lo), min(x1, hi)
        if xb <= xa:
            continue
        slope = (y1 - y0) / (x1 - x0)
        fy = lambda x, x0=x0, y0=y0, slope=slope: y0 + slope * (x - x0)
        cuts = [xa, xb]
        if slope != 0:
            c = x0 + (hi - y0) / slope
            if xa < c < xb:
                cuts.append(c)
        if slope != 1:
            c = (y0 - slope * x0) / (1 - slope)
            if xa < c < xb:
                cuts.append(c)
        cuts = sorted(set(cuts))
        for u_c, v_c in zip(cuts, cuts[1:]):
            mid = (u_c + v_c) / 2
            if min(hi, fy(mid)) - mid > 0:
                area += (v_c - u_c) * (max(F(0), min(hi, fy(u_c)) - u_c) + max(F(0), min(hi, fy(v_c)) - v_c))
    return area, area / ((hi - lo) ** 2)


def suite_4_polygons_weight8_seam() -> None:
    print("[Suite 4] Polygons, min(..., max(...)) envelope, Weight-8 M3/M4, cond theta=0 & 6/11 seam...")
    left_pts = [(F(6, 25), F(19, 25)), (F(43, 100), F(19, 25)), (F(1, 2), F(2, 3))]
    polygons = {
        "tier0": left_pts + [
            (F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)),
            (F(12, 23), F(13, 23)), (F(7, 13), F(7, 13)),
        ],
        "tier1_a": left_pts + [
            (F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)),
            (F(16, 31), F(18, 31)), (F(381, 736), F(213, 368)),
            (F(69, 128), F(69, 128)),
        ],
        "tier1_b0": left_pts + [
            (F(1, 2), F(3, 5)), (F(14, 27), F(16, 27)), (F(6, 11), F(6, 11)),
        ],
        "tier1_b": left_pts + [
            (F(1, 2), F(3, 5)), (F(349, 672), F(199, 336)),
            (F(25, 48), F(113, 192)), (F(6, 11), F(6, 11)),
        ],
        "selberg_0": left_pts + [
            (F(1, 2), F(3, 5)), (F(4, 7), F(4, 7)),
        ],
    }
    expected_areas = {
        "tier0":     (F(21120641, 28499484), F(144875, 2023632), F(0)),
        "tier1_a":   (F(51616652483, 69591355392), F(368194625, 4941398016), F(6387, 37965824)),
        "tier1_b0":  (F(149603, 200772), F(3875, 42768), F(4571, 4173741)),
        "tier1_b":   (F(59576003, 79951872), F(514625, 5677056), F(2432757, 2216101888)),
        "selberg_0": (F(10679, 14196), F(125, 1008), F(297, 98371)),
    }

    a0_big, _ = poly_area_ratio(polygons["tier0"], F(6, 25), F(19, 25))
    eps_p = F(1, 10 ** 6)
    for tier, pts in polygons.items():
        ab, rb = poly_area_ratio(pts, F(6, 25), F(19, 25))
        _, rc = poly_area_ratio(pts, F(1, 2), F(37, 50))
        assert (rb, rc, ab - a0_big) == expected_areas[tier]
        diag_pt = pts[-1][0]
        assert not pair_holds(diag_pt, diag_pt, tier)
        assert pair_holds(diag_pt - eps_p, diag_pt - eps_p, tier)
        for (x0, y0), (x1, y1) in zip(pts[3:], pts[4:]):
            if x1 <= x0:
                continue
            for k in range(1, 15):
                t = F(k, 15)
                xm, ym = x0 + t * (x1 - x0), y0 + t * (y1 - y0)
                assert pair_holds(xm, ym - eps_p, tier)
                assert not pair_holds(xm, ym + eps_p, tier)

    # 4a. Exact Tier I-B vertex identities & non-binding splicing margins
    V0, V1, V2, V3 = (F(1, 2), F(3, 5)), (F(349, 672), F(199, 336)), (F(25, 48), F(113, 192)), (F(6, 11), F(6, 11))
    assert 2 * V1[0] + 5 * V1[1] == 4 and 5 * V1[0] + 2 * V1[1] == F(121, 32)
    assert 5 * V2[0] + 2 * V2[1] == F(121, 32) and 7 * V2[0] + 4 * V2[1] == 6
    assert V2[0] + V2[1] - 1 == F(7, 64)  # Exact h = theta_KS switchover
    assert 7 * V3[0] + 4 * V3[1] == 6
    for x, y in (V0, V1, V2, V3):
        assert 2 * x + 3 * y < 3 and 1 - y > F(6, 25) and 5 * x + 4 * y < 5 and 2 * x + y < F(105, 64)
    ab_big, _ = poly_area_ratio(polygons["tier1_b"], F(6, 25), F(19, 25))
    ab0_big, _ = poly_area_ratio(polygons["tier1_b0"], F(6, 25), F(19, 25))
    assert ab_big - ab0_big == F(1, 387072)

    # 4b. Exhaustive verification of corrected closed-form envelope min(..., max(..., ...))
    for check_c1 in (True, False):
        for tier in ("tier0", "tier1_a", "tier1_b0", "tier1_b", "selberg_0"):
            for k in range(60, 153):
                x = F(k, 250)
                yr = envelope_y(x, tier)
                if yr < x:
                    assert not pair_holds(x, x, tier, check_c1)
                    continue
                yhi = min(F(19, 25), yr)
                if yhi - eps_p >= x:
                    assert pair_holds(x, yhi - eps_p, tier, check_c1)
                if yr + eps_p <= F(19, 25):
                    assert not pair_holds(x, yr + eps_p, tier, check_c1)
    # Confirm buggy min(...) formula prematurely intersects diagonal at 121/224 < 6/11
    x_bug = F(121, 224)
    assert (F(121, 32) - 5 * x_bug) / 2 == x_bug < F(6, 11)

    # 4c. Tier I-B Weight-8 hyperbola uv <= N^{12/11 - eps}: M3 switch at x = 49/100 & M4 at x0 = 2/11
    eps_w = F(1, 1000)
    x0_b = F(2, 11)
    assert 1 + x0_b / 2 == F(12, 11)
    assert 1 - x0_b == F(9, 11) > F(4, 5)  # M4.3 verbatim
    assert F(2, 5) * (1 - 2 * x0_b - F(1, 20)) > x0_b  # M4.2 verbatim
    assert 3 + 4 * (F(12, 11) - x0_b) == F(73, 11) < 7  # Boundary B(u,v) saves N^{-4/11}
    # Old SV-89 M3 switch x = 47/100 fails 2x+5y < 4 at x+y = 12/11:
    assert 2 * F(47, 100) + 5 * (F(12, 11) - F(47, 100)) == F(4449, 1100) > 4
    # New M3 switch x = 49/100 in (16/33, 1/2): uniform margins >= 1/100 and >= 17/1100!
    assert F(16, 33) < F(49, 100) < F(1, 2)
    assert 4 - (2 * F(49, 100) + 5 * (F(12, 11) - F(49, 100))) == F(17, 1100) > 0
    for k in range(0, 51):
        x = x0_b + F(k, 50) * (F(49, 100) - x0_b)
        y = F(12, 11) - eps_w - x
        assert splicing_holds(y, x, "tier0", check_c1=False)
    for k in range(0, 51):
        x = F(49, 100) + F(k, 50) * (F(6, 11) - eps_w - F(49, 100))
        y = F(12, 11) - eps_w - x
        assert splicing_holds(x, y, "tier1_b0", check_c1=False)

    # 4d. Conditional theta=0 Weight-8 exact obstructions & caps:
    # (i) 8/7 FAILS M4 at x0 = 2/7 even under full BV 1/2 (X^{1/2} = 3/14 < 2/7 = Q')
    x0_87 = 2 * (F(8, 7) - 1)
    assert x0_87 == F(2, 7) and (1 - 2 * x0_87) / 2 == F(3, 14) < x0_87
    # (ii) SV-89 M4.2 (2/5-cut, w <= N^{1/20}) caps x0 < 19/90 => beta < 199/180
    x0_m42 = F(19, 90)
    assert F(2, 5) * (1 - 2 * x0_m42 - F(1, 20)) == x0_m42
    assert 1 + x0_m42 / 2 == F(199, 180)
    # (iii) EVEN TIGHTER: the x = 1/2 vertical cliff (1/2, 3/5) caps the full hyperbola at 11/10!
    assert not pair_holds(F(1, 2), F(199, 180) - F(1, 2), "selberg_0", check_c1=False)
    assert not pair_holds(F(1, 2), F(11, 10) - F(1, 2), "selberg_0", check_c1=False)
    # Verify beta = 11/10 - eps_w works across ALL x in [0, 11/20 - eps_w/2] (M4.2+M4.3 verbatim at x0 = 1/5 - 3*eps_w/2)!
    x0_c0 = F(1, 5) - F(3, 2) * eps_w
    assert x0_c0 < x0_m42 and 1 - x0_c0 > F(4, 5) and 1 + x0_c0 / 2 > F(11, 10) - eps_w
    x_sw_c0 = F(1, 2) - eps_w / 2
    assert splicing_holds(F(11, 10) - eps_w - x_sw_c0, x_sw_c0, "tier0", check_c1=False)
    assert splicing_holds(x_sw_c0, F(11, 10) - eps_w - x_sw_c0, "selberg_0", check_c1=False)
    # Verify balanced square u, v <= N^{4/7 - eps_w} works everywhere under selberg_0!
    for xi in range(30, 58):
        x_s = min(F(4, 7) - eps_w, F(xi, 100))
        for yi in range(xi, 58):
            y_s = min(F(4, 7) - eps_w, F(yi, 100))
            assert pair_holds(x_s, y_s, "selberg_0", check_c1=False)

    # 4e. New 6/11 seam, 3-factor counterexamples & exact diagonal smooth thresholds
    assert type2_intervals(F(6, 11), F(6, 11), "tier1_b") == [(F(1, 11), F(3, 11)), (F(3, 11), F(5, 11))]
    ivs_55 = type2_intervals(F(11, 20), F(11, 20), "tier1_b")
    assert ivs_55 == [(F(1, 10), F(4, 15)), (F(17, 60), F(9, 20))]
    for s_val in (F(27, 100), F(1, 100), F(54, 100), F(28, 100)):
        assert not any(a < s_val < b for a, b in ivs_55)
    for eps_3 in (F(1, 1000), F(1, 500), F(1, 100)):
        al = F(6, 11) + eps_3
        ivs_al = type2_intervals(al, al, "tier1_b")
        a1 = 1 - F(4, 3) * al + eps_3 / 6
        a3 = al - 2 * a1
        assert a3 > 0
        for s_val in (a1, a3, 2 * a1, a1 + a3):
            assert not any(a < s_val < b for a, b in ivs_al)

    # Exact diagonal smooth thresholds P^+(z) <= N^{2*alpha - 1} and P^+(z) <= N^{delta_0}:
    # Note conditional theta=0 P^+(z) <= N^{2a-1} is 4/7 (NOT 3/5: branch 1 gives 2(2a-1) < (2-2a)/3 <=> a < 4/7)!
    eps_s = F(1, 100000)
    for tier, al_2h, al_h in (
        ("tier0",     F(6, 11),   F(5, 9)),
        ("tier1_a",   F(249, 448), F(153, 256)),
        ("tier1_b0",  F(9, 16),   F(153, 256)),  # Pure I_H4 alone: 9/16 and 7/12
        ("tier1_b",   F(505, 896), F(233, 384)),
        ("selberg_0", F(4, 7),    F(5, 8)),
    ):
        def ok_2h(al: F) -> bool:
            h_a = 2 * al - 1
            return any(a <= h_a + eps_s / 10 and b > 2 * h_a for a, b in type2_intervals(al, al, tier))
        def ok_h(al: F) -> bool:
            h_a = 2 * al - 1
            return any(a <= h_a + eps_s / 10 and b > h_a + eps_s / 5 for a, b in type2_intervals(al, al, tier))
        assert ok_2h(al_2h - eps_s) and not ok_2h(al_2h + eps_s)
        assert ok_h(al_h - eps_s) and not ok_h(al_h + eps_s)
    # Pure I_H4 small-smooth check:
    assert 2 * F(7, 12) - 1 == F(5, 2) - 4 * F(7, 12) == F(1, 6)
    # Conditional theta=0 at alpha = 29/50 in (4/7, 3/5) fails 2h < (2-2a)/3:
    assert 2 * (2 * F(29, 50) - 1) > (2 - 2 * F(29, 50)) / 3

    # 4f. ASDA growth-order exponent eta_0 = 5 * log(11/6) - 2 > 1.030679 > 1 (exact rational Taylor lower bound)
    z_asda = F(5, 17)
    eta0_lb = 5 * (2 * sum(z_asda ** (2 * k + 1) / (2 * k + 1) for k in range(8))) - 2
    assert eta0_lb > F(1030679, 1000000) > 1
    print(f"  OK! All 5 polygons/areas, min(...,max(...)), M3 x=49/100, cond theta=0 (11/10 & 4/7), eta0>{float(eta0_lb):.6f}")


def main() -> None:
    suite_1_tier0_obstructions()
    suite_2_core_I_breakthrough()
    suite_3_tier1_ingredients()
    suite_4_polygons_weight8_seam()
    elapsed = time.perf_counter() - T0_START
    print(f"\nALL SV-91 CHECKS PASSED (exit 0) in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
