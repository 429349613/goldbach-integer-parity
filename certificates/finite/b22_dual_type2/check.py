"""Independent cross-platform offline certificate for Dual Type II same-support
normalization, spectral bridge interface repairs, oldform Gram inversion,
finite-center parity blindness, and B22Separated sawtooth non-emptiness.

Pure Python 3 standard library only (Ubuntu + Windows compatible; no POSIX-only
modules, no external packages). Execute with:
    python3 -E -S -B -X utf8 <path/to/this_script.py>

Scope notice: These finite rational, algebraic, and integer checks verify exact
identities, exponent bounds, spectral interface corners, and adversary models.
They do not prove Binary Goldbach or break the parity barrier.
"""
from __future__ import annotations

import math
import sys
import time
import tracemalloc
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not pass -O).")


# =============================================================================
# Core Pure-Stdlib Utilities (Exact Arithmetic, Sieves, Jacobi Eigenvalues)
# =============================================================================

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factorize_int(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def radical(n: int) -> int:
    r = 1
    for p in factorize_int(n):
        r *= p
    return r


def shoelace_area(pts: list[tuple[F, F]]) -> F:
    total = F(0)
    m = len(pts)
    for i in range(m):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % m]
        total += x1 * y2 - x2 * y1
    return abs(total) / 2


def strip_sym_area(x: F, y: F, xp: F, yp: F) -> F:
    """Symmetrized area in [0, 1]^2 under segment (x, y)-(xp, yp) above y = x."""
    return (xp - x) * (y + yp - x - xp)


def mat_mul_exact(A: list[list[F]], B: list[list[F]]) -> list[list[F]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[F(0)] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for r in range(k):
            air = Ai[r]
            if air:
                Br = B[r]
                for j in range(m):
                    if Br[j]:
                        oi[j] += air * Br[j]
    return out


def mat_det_exact(A: list[list[F]]) -> F:
    n = len(A)
    M = [row[:] for row in A]
    det = F(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            return F(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for row in range(col + 1, n):
            fac = M[row][col] / pv
            if fac:
                for j in range(col, n):
                    M[row][j] -= fac * M[col][j]
    return det


def sym_eigvals_jacobi(A: list[list[float]], max_sweeps: int = 100) -> list[float]:
    """Cyclic Jacobi eigenvalue solver for small real symmetric matrices."""
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            Mp = M[p]
            for q in range(p + 1, n):
                v = abs(Mp[q])
                if v > max_off:
                    max_off = v
        if max_off < 1e-15:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) < 1e-16:
                    continue
                app = M[p][p]
                aqq = M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = M[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = M[r][p]
                        arq = M[r][q]
                        M[r][p] = M[p][r] = c * arp - s * arq
                        M[r][q] = M[q][r] = s * arp + c * arq
    return sorted(M[i][i] for i in range(n))


def build_arith_tables(max_n: int):
    spf = list(range(max_n + 1))
    lim = math.isqrt(max_n)
    for i in range(2, lim + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (max_n + 1)
    lam = [0] * (max_n + 1)
    is_p = [False] * (max_n + 1)
    mu[1] = 1
    lam[1] = 1
    for i in range(2, max_n + 1):
        p = spf[i]
        q = i // p
        lam[i] = -lam[q]
        mu[i] = 0 if q % p == 0 else -mu[q]
        if p == i:
            is_p[i] = True
    vm = [0.0] * (max_n + 1)
    pp_list: list[tuple[int, float]] = []
    for p in range(2, max_n + 1):
        if is_p[p]:
            lp = math.log(p)
            pk = p
            while pk <= max_n:
                vm[pk] = lp
                pk *= p
    for k in range(2, max_n + 1):
        if vm[k] > 0.0:
            pp_list.append((k, vm[k]))
    logs = [0.0] + [math.log(k) for k in range(1, max_n + 1)]
    return mu, lam, is_p, vm, pp_list, logs


def W_bump(u: float) -> float:
    if u <= 0.0 or u >= 1.0:
        return 0.0
    v = u * (1.0 - u)
    if v < 1e-6:
        return 0.0
    return math.exp(4.0 - 1.0 / v)


def W_poly(u: float) -> float:
    if u <= 0.0 or u >= 1.0:
        return 0.0
    return 30.0 * (u * u) * ((1.0 - u) ** 2)


def W_cc_05(u: float) -> float:
    """Compactly supported C_c^infty((0.05, 0.95)) bump window."""
    if u <= 0.05 or u >= 0.95:
        return 0.0
    v = (u - 0.05) * (0.95 - u)
    if v < 1e-7:
        return 0.0
    return math.exp(1.0 - 0.2025 / v)


W0_BUMP = sum(W_bump((i + 0.5) / 2000.0) for i in range(2000)) / 2000.0
W0_CC05 = sum(W_cc_05((i + 0.5) / 2000.0) for i in range(2000)) / 2000.0


def _sumprod(a, b) -> float:
    if hasattr(math, "sumprod"):
        return math.sumprod(a, b)
    return sum(x * y for x, y in zip(a, b))


# =============================================================================
# CERT 1: SV-76 BUG-31, Balanced Collapse, SV-77 D1/SR-2, SV-78 BUG-60
# =============================================================================

def verify_cert1_errata() -> None:
    print("[CERT 1] SV-76 BUG-31, Balanced Collapse, SV-77 D1/SR-2, SV-78 BUG-60")
    theta = F(7, 64)

    def s2_eval(m1: F, m2: F, u1: F, r: int = 2):
        v1 = m1 - u1
        h = m1 + m2 - 1
        q = 2 * u1
        k = m2 - v1
        Pr = (
            F(r - 1, 2 * r) * max(F(0), F(1, 2) - q)
            + F(1, 2 * r) * max(F(0), r * k - q)
            + max(F(0), h - u1)
            + theta / r
        )
        s_true = (h + (m2 + v1) / 2 - u1 - Pr) / 2
        half_inf = max(F(0), h - u1) / 4
        full_inf = u1 + half_inf
        return h, s_true, s_true - h, half_inf, full_inf, s_true + full_inf - h

    expected_corners = [
        ("TR asym",  F(2, 3),   F(2, 3),   F(1, 4),   F(187, 768), F(-23, 256),  F(1, 48),  F(13, 48), F(139, 768)),
        ("TR sym",   F(2, 3),   F(2, 3),   F(1, 3),   F(57, 256),  F(-85, 768),  F(0),      F(1, 3),   F(57, 256)),
        ("TL swap",  F(2, 3),   F(3, 4),   F(1, 3),   F(57, 256),  F(-149, 768), F(1, 48),  F(17, 48), F(41, 256)),
        ("TL asym",  F(3, 4),   F(2, 3),   F(1, 3),   F(187, 768), F(-133, 768), F(1, 48),  F(17, 48), F(139, 768)),
        ("TL sym",   F(3, 4),   F(2, 3),   F(3, 8),   F(179, 768), F(-47, 256),  F(1, 96),  F(37, 96), F(155, 768)),
        ("BL sym",   F(3, 4),   F(3, 4),   F(3, 8),   F(65, 256),  F(-63, 256),  F(1, 32),  F(13, 32), F(41, 256)),
        ("BL 13/16", F(13, 16), F(13, 16), F(13, 32), F(71, 256),  F(-89, 256),  F(7, 128), F(59, 128), F(29, 256)),
    ]
    for name, m1, m2, u1, exp_s, exp_m, exp_hi, exp_fi, exp_fm in expected_corners:
        h, st, marg, hi, fi, fm = s2_eval(m1, m2, u1, r=2)
        assert st == exp_s and marg == exp_m, (name, st, marg)
        assert hi == exp_hi and fi == exp_fi and fm == exp_fm, (name, hi, fi, fm)
        assert marg < 0 and fm > 0, (name, marg, fm)

    # Balanced 2-factor in SV-76 S2: x < 2*(r - theta)/(4*r - 1)
    for r, exp_x in [(2, F(121, 224)), (3, F(185, 352))]:
        x_lim = 2 * (r - theta) / (4 * r - 1)
        assert x_lim == exp_x
        # Exact zero margin at x_lim
        _, _, m_zero, _, _, _ = s2_eval(x_lim, x_lim, x_lim / 2, r=r)
        assert m_zero == 0
        _, _, m_below, _, _, _ = s2_eval(x_lim - F(1, 10000), x_lim - F(1, 10000), (x_lim - F(1, 10000)) / 2, r=r)
        assert m_below > 0
    assert F(6, 11) - F(121, 224) == F(13, 2464) and F(121, 224) < F(6, 11)

    # SV-77 D1: balanced 2-factor Maass-1 = +x/4 > 0; balanced 3-factor x < 3/5
    for num in range(1, 20):
        x = F(num, 24)
        h = 2 * x - 1
        u2 = x / 2
        maass1_bal2 = (5 * u2 - h - 1) / 2
        assert maass1_bal2 == x / 4 and maass1_bal2 > 0
        u3_hi = 2 * x / 3
        assert (5 * u3_hi - h - 1) / 2 == 2 * x / 3 > 0
    x3 = F(3, 5)
    assert (2 * x3 - 1) - x3 / 3 == 0  # diag h - u = 0 at x = 3/5
    assert 2 * x3 == F(6, 5) < F(5, 4) and F(5, 4) - F(6, 5) == F(1, 20)

    # SV-77 SR-2 BUG-37 rescaling + prime a = 1009
    alpha, beta, rho_b = F(524, 1000), F(555, 1000), F(15, 1000)
    assert 11 * alpha + 4 * beta == F(998, 125) < 8
    alpha_s = alpha / (1 - rho_b)
    beta_s = (beta - rho_b) / (1 - rho_b)
    assert 11 * alpha_s + 4 * beta_s == F(7924, 985) > 8
    assert is_prime_int(1009)
    # Only ordered 3-factorization of 1009 is (1, 1, 1009)
    facs_1009 = [
        (a1, a2, 1009 // (a1 * a2))
        for a1 in range(1, 1010)
        if 1009 % a1 == 0
        for a2 in range(a1, 1010)
        if (1009 // a1) % a2 == 0 and a2 <= 1009 // (a1 * a2)
    ]
    assert facs_1009 == [(1, 1, 1009)]

    # SV-78 BUG-60 witness & diagonal open gap
    m1_w, m2_w, v1_w = F(51, 64), F(51, 64), F(1, 3)
    delta_w = 1 - m2_w - v1_w
    assert m1_w + m2_w == F(51, 32) < F(13, 8)
    assert m1_w + m2_w > F(25, 16)
    assert delta_w == F(-25, 192) < 0
    assert F(6, 7) - F(13, 16) == F(5, 112)
    print("  PASS: All 7 B22 corners, balanced 121/224 & 185/352, D1 +x/4 & 3/5, SR-2 7924/985, BUG-60 -25/192 & gap 5/112.")


# =============================================================================
# CERT 2: Class 1 Prop 5.2 LP & Class 2 / Class 2+ / I_HDI4' Polygons
# =============================================================================

def verify_cert2_polygons() -> None:
    print("[CERT 2] Class 1 Prop 5.2 LP, Class 2 / Class 2+ / I_HDI4' Polygons & Kloosterman Lemmas")
    theta1 = F(7, 32)

    def prop52_feasible(u: F, A: F, B: F, C: F) -> bool:
        if u <= 0 or A < 0 or B < 0 or C < 0:
            return False
        i1 = A <= u
        i2 = 2 * u + B + 2 * C <= 1
        i3 = theta1 + u + A + 5 * B + 2 * C <= 2
        i4 = 2 * theta1 * (u + C - B) + u + A + 5 * B + 2 * C <= 2
        return i1 and i2 and i3 and i4

    # Dual combination: (7/8)*I1 + (3/8)*I2 + (1/8)*I3 gives A+B+C <= 153/256
    assert F(7, 8) * 1 + F(3, 8) * 0 + F(1, 8) * 1 == 1  # coeff of A
    assert F(7, 8) * 0 + F(3, 8) * 1 + F(1, 8) * 5 == 1  # coeff of B
    assert F(7, 8) * 0 + F(3, 8) * 2 + F(1, 8) * 2 == 1  # coeff of C
    assert F(7, 8) * (-1) + F(3, 8) * 2 + F(1, 8) * 1 == 0  # coeff of u
    assert F(7, 8) * 0 + F(3, 8) * 1 + F(1, 8) * (2 - theta1) == F(153, 256)

    # Unfactored max <= 1/2 across all 3 slots; doubly WF unique peak (103/256, 153/256);
    # triply WF exact min(153/256, 1 - u), collapsing to 1/2 at u = 1/2
    for num in range(1, 129):
        u = F(num, 256)
        # Unfactored slots
        sA = u
        sB = min(1 - 2 * u, (2 - theta1 - u) / 5)
        sC = (1 - 2 * u) / 2
        assert max(sA, sB, sC) <= F(1, 2)
        # Triply WF primal attainment
        if u <= F(103, 256):
            A, B, C = u, F(25, 128), F(103, 256) - u
            assert prop52_feasible(u, A, B, C) and A + B + C == F(153, 256)
        else:
            A, B, C = u, 1 - 2 * u, F(0)
            assert prop52_feasible(u, A, B, C) and A + B + C == 1 - u
        # Doubly WF (one of A, B, C is 0) strictly below 153/256 except at u = 103/256
        dbl_c0 = u + min(1 - 2 * u, (2 - theta1 - 2 * u) / 5)
        dbl_a0 = min(F(153, 256) - F(7, 8) * u, 1 - 2 * u)
        dbl_b0 = u + (1 - 2 * u) / 2
        dbl_max = max(dbl_c0, dbl_a0, dbl_b0)
        if u == F(103, 256):
            assert dbl_max == F(153, 256) and prop52_feasible(u, F(103, 256), F(25, 128), F(0))
        else:
            assert dbl_max < F(153, 256)
    assert prop52_feasible(F(1, 2), F(1, 2), F(0), F(0))
    assert not prop52_feasible(F(1, 2), F(1, 2), F(1, 1000), F(0))
    assert not prop52_feasible(F(1, 2), F(1, 2), F(0), F(1, 1000))

    # Published Class 2 4-vertex polygon
    c2_pub_T = [(F(0), F(0)), (F(17, 33), F(17, 33)), (F(21, 43), F(23, 43)), (F(2, 5), F(4, 5)), (F(0), F(1))]
    assert 2 * shoelace_area(c2_pub_T) == F(4262, 7095)
    assert F(17, 33) + F(17, 33) == F(34, 33)
    assert F(17, 33) < F(2, 3)  # 0% overlap with [2/3, 13/16]^2
    assert F(4, 3) - F(34, 33) == F(10, 33)
    assert F(17, 33) - F(1, 2) == F(1, 66)
    # BC18 error exponent at eta+nu = 1/100 (x = y = 51/100)
    x51 = F(51, 100)
    bc_e1 = F(3, 20) + F(7, 10) * (x51 + x51) + F(1, 4) * x51
    assert bc_e1 == F(1983, 2000)

    # Notch-filled Class 2 pentagon in T
    c2_notch_T = [(F(0), F(0)), (F(17, 33), F(17, 33)), (F(1, 2), F(10, 19)), (F(1, 2), F(1)), (F(0), F(1))]
    assert shoelace_area(c2_notch_T) == F(941, 2508)
    assert 2 * shoelace_area(c2_notch_T) == F(941, 1254)

    # Direct check of twisted Kloosterman multiplicativity on small coprime moduli
    def kloosterman(a: int, b: int, q: int) -> complex:
        s = 0j
        two_pi_q = 2.0 * math.pi / q
        for x in range(1, q):
            if math.gcd(x, q) == 1:
                xinv = pow(x, -1, q)
                ang = two_pi_q * ((a * x + b * xinv) % q)
                s += complex(math.cos(ang), math.sin(ang))
        return s

    max_kloo_err = 0.0
    for m1, m1p in [(5, 7), (6, 11), (8, 9), (7, 12)]:
        inv_m1 = pow(m1, -1, m1p)
        inv_m1p = pow(m1p, -1, m1)
        for N_test, k, h, hp in [(2038, 3, 2, 5), (2310, 7, 1, 4), (4096, 5, 3, 2)]:
            lhs = kloosterman(k, N_test * (hp * m1 - h * m1p), m1 * m1p)
            rhs = kloosterman(k * inv_m1p, -N_test * h, m1) * kloosterman(k * inv_m1, N_test * hp, m1p)
            err = abs(lhs - rhs)
            if err > max_kloo_err:
                max_kloo_err = err
    assert max_kloo_err < 1e-11, max_kloo_err

    # Direct exhaustive check of multiplicity bound R_{m1}(a) <= 4*K
    max_ratio = 0.0
    for M1, K in [(10, 6), (18, 9), (25, 12)]:
        for m1 in range(M1, 2 * M1):
            counts = [0] * m1
            coprimes = [m1p for m1p in range(M1, 2 * M1) if math.gcd(m1p, m1) == 1]
            invs = [pow(m1p, -1, m1) for m1p in coprimes]
            for k in range(-K, K + 1):
                if k == 0:
                    continue
                for inv in invs:
                    counts[(k * inv) % m1] += 1
            mx = max(counts)
            assert mx <= 4 * K, (M1, K, m1, mx)
            if mx / K > max_ratio:
                max_ratio = mx / K
    assert max_ratio <= 4.0

    # Factored Class 2+ areas in T
    c2p_bal_ks_T = [
        (F(0), F(0)), (F(17, 33), F(17, 33)),
        (F(539, 1072), F(281, 536)), (F(1, 2), F(17, 32)), (F(1, 2), F(1)), (F(0), F(1))
    ]
    assert shoelace_area(c2p_bal_ks_T) == F(849491, 2264064)
    assert F(57, 112) < F(17, 33)  # balanced KS diagonal 5x+2y=57/16 -> x=57/112 < 17/33
    c2p_bal_sel_T = [(F(0), F(0)), (F(4, 7), F(4, 7)), (F(1, 2), F(3, 4)), (F(1, 2), F(1)), (F(0), F(1))]
    assert shoelace_area(c2p_bal_sel_T) == F(43, 112)
    c2p_wf_ks_T = [(F(0), F(0)), (F(153, 256), F(153, 256)), (F(1, 2), F(89, 128)), (F(1, 2), F(1)), (F(0), F(1))]
    assert shoelace_area(c2p_wf_ks_T) == F(25201, 65536)
    c2p_wf_sel_T = [(F(0), F(0)), (F(5, 8), F(5, 8)), (F(1, 2), F(3, 4)), (F(1, 2), F(1)), (F(0), F(1))]
    assert shoelace_area(c2p_wf_sel_T) == F(25, 64)

    # I_HDI4' vs SV-89 exact polygons
    left_full = strip_sym_area(F(0), F(1), F(2, 5), F(4, 5)) + strip_sym_area(F(2, 5), F(4, 5), F(1, 2), F(2, 3))
    left_box = strip_sym_area(F(6, 25), F(19, 25), F(43, 100), F(19, 25)) + strip_sym_area(F(43, 100), F(19, 25), F(1, 2), F(2, 3))
    right_hdi4 = strip_sym_area(F(1, 2), F(3, 5), F(14, 27), F(16, 27)) + strip_sym_area(F(14, 27), F(16, 27), F(6, 11), F(6, 11))
    right_sv89 = (
        strip_sym_area(F(1, 2), F(3, 5), F(24, 47), F(28, 47))
        + strip_sym_area(F(24, 47), F(28, 47), F(12, 23), F(13, 23))
        + strip_sym_area(F(12, 23), F(13, 23), F(7, 13), F(7, 13))
    )
    assert left_full + right_hdi4 == F(1847, 2970)
    assert left_full + right_sv89 == F(261719, 421590)
    assert (left_full + right_hdi4) - (left_full + right_sv89) == F(4571, 4173741)
    assert (left_box + right_hdi4) / (F(13, 25) ** 2) == F(149603, 200772)
    assert (left_box + right_sv89) / (F(13, 25) ** 2) == F(21120641, 28499484)
    core_hdi4 = right_hdi4 / (F(6, 25) ** 2)
    core_sv89 = right_sv89 / (F(6, 25) ** 2)
    assert core_hdi4 == F(3875, 42768)
    assert core_sv89 == F(144875, 2023632)
    assert (core_hdi4 - core_sv89) / core_sv89 == F(91420, 344223)
    assert F(4, 3) - F(12, 11) == F(8, 33)
    assert F(13, 8) - F(12, 11) == F(47, 88)
    print(f"  PASS: Prop 5.2 LP, Class 2 4262/7095 & notch 941/2508 (kloo_err={max_kloo_err:.1e}, max R/K={max_ratio:.2f}), Class 2+ & I_HDI4' 1847/2970.")


# =============================================================================
# CERT 3: Spectral Interface Surgical Repairs 1 & 2 (ALL 40 Corners)
# =============================================================================

def eval_maass_corner(eta_b: int, b1: int, b2: int, b3: int, cancel_d2: bool = True, small_mode: str = "none"):
    e = {k: F(0) for k in ("Gp", "LG", "L1", "L2", "d1", "d2G", "d21", "d22", "h1")}
    # Summed count #(G', t1, t2) ~ M^2 / (G' * LG^2 * L1 * L2)
    e["Gp"] -= 1; e["LG"] -= 2; e["L1"] -= 1; e["L2"] -= 1
    # Spectral prefactor sqrt(d1 d2) / L_old
    e["LG"] -= 1; e["L1"] -= 1; e["L2"] -= 1
    e["d1"] += F(1, 2); e["d2G"] += F(1, 2); e["d21"] += F(1, 2); e["d22"] += F(1, 2)
    # Factor 2 base (K')^{1/2}
    e["Gp"] -= F(1, 2); e["LG"] -= F(1, 2); e["d1"] -= F(1, 2)
    # Factor 3 base ||eta||_2 (Bound A)
    if cancel_d2:
        e["d21"] -= F(1, 2); e["d22"] -= F(1, 2)
    if eta_b:
        e["Gp"] += F(1, 2); e["LG"] += F(1, 2)
    # b1: ((w')^{1/2} / R1)^{1/2}
    if b1:
        e["h1"] -= F(1, 4); e["Gp"] += F(1, 2); e["LG"] += 1; e["L1"] += F(1, 2); e["L2"] += F(1, 2)
    # b2: ((K')^2 / R1)^{1/4}
    if b2:
        e["Gp"] -= F(1, 4); e["L1"] += F(1, 4); e["L2"] += F(1, 4); e["d1"] -= F(1, 2)
    # b3: ((N0'')^2 / R1)^{1/4}
    if b3:
        e["Gp"] -= F(1, 4); e["L1"] += F(1, 4); e["L2"] += F(1, 4)
        e["d2G"] -= F(1, 2); e["d21"] -= F(1, 2); e["d22"] -= F(1, 2); e["h1"] -= F(1, 2)
    if small_mode == "B_alone":
        e["Gp"] += F(1, 2); e["LG"] += F(1, 2); e["L1"] += F(1, 2); e["L2"] += F(1, 2)
        e["d21"] -= F(1, 2); e["d22"] -= F(1, 2)
    elif small_mode == "repair2" and b3 == 0:
        e["Gp"] += F(1, 4); e["LG"] += F(1, 4); e["L1"] += F(1, 4); e["L2"] += F(1, 4)
        e["d21"] -= F(1, 4); e["d22"] -= F(1, 4)
    eff_LG = e["LG"] + max(F(0), e["d2G"])
    eff_L1 = e["L1"] + max(F(0), e["d21"])
    eff_L2 = e["L2"] + max(F(0), e["d22"])
    ok = (
        e["Gp"] <= 0
        and eff_LG <= -1
        and eff_L1 <= -1
        and eff_L2 <= -1
        and e["d1"] <= 0
        and e["h1"] <= 0
    )
    return ok, (e["Gp"], eff_LG, eff_L1, eff_L2, e["d1"], e["h1"])


def eval_eis_corner(eta_b: int, e1: int, e2: int):
    e = {k: F(0) for k in ("Gp", "LG", "L1", "L2", "d1", "d2G", "d21", "d22", "h1")}
    e["Gp"] -= 1; e["LG"] -= 2; e["L1"] -= 1; e["L2"] -= 1
    e["LG"] -= 1; e["L1"] -= 1; e["L2"] -= 1
    e["d1"] += F(1, 2); e["d2G"] += F(1, 2); e["d21"] += F(1, 2); e["d22"] += F(1, 2)
    e["Gp"] -= F(1, 2); e["LG"] -= F(1, 2); e["d1"] -= F(1, 2)
    e["d21"] -= F(1, 2); e["d22"] -= F(1, 2)
    if eta_b:
        e["Gp"] += F(1, 2); e["LG"] += F(1, 2)
    if e1:
        e["LG"] += F(1, 2); e["L1"] += F(1, 2); e["L2"] += F(1, 2); e["d1"] -= F(1, 2)
    if e2:
        e["LG"] += F(1, 2); e["L1"] += F(1, 2); e["L2"] += F(1, 2)
        e["d2G"] -= F(1, 2); e["d21"] -= F(1, 2); e["d22"] -= F(1, 2); e["h1"] -= F(1, 2)
    eff_LG = e["LG"] + max(F(0), e["d2G"])
    eff_L1 = e["L1"] + max(F(0), e["d21"])
    eff_L2 = e["L2"] + max(F(0), e["d22"])
    ok = (
        e["Gp"] <= 0
        and eff_LG <= -1
        and eff_L1 <= -1
        and eff_L2 <= -1
        and e["d1"] <= 0
        and e["h1"] <= 0
    )
    return ok, (e["Gp"], eff_LG, eff_L1, eff_L2, e["d1"], e["h1"])


def verify_cert3_repairs() -> None:
    print("[CERT 3] Spectral Bridge Surgical Repairs 1 & 2 (All 40 Corners)")
    # 16 Maass/holomorphic corners (Repair 1)
    for eb in (0, 1):
        for b1 in (0, 1):
            for b2 in (0, 1):
                for b3 in (0, 1):
                    ok, _ = eval_maass_corner(eb, b1, b2, b3, cancel_d2=True, small_mode="none")
                    assert ok, ("Repair 1 Maass failed", eb, b1, b2, b3)
    _, rep_110 = eval_maass_corner(1, 1, 1, 0, cancel_d2=True, small_mode="none")
    assert rep_110[:4] == (F(-3, 4), F(-3, 2), F(-5, 4), F(-5, 4))
    ok_unrep, unrep_110 = eval_maass_corner(1, 1, 1, 0, cancel_d2=False, small_mode="none")
    assert (not ok_unrep) and unrep_110[2] == F(-3, 4) and unrep_110[3] == F(-3, 4)
    _, rep_111 = eval_maass_corner(1, 1, 1, 1, cancel_d2=True, small_mode="none")
    assert rep_111[:4] == (F(-1), F(-2), F(-1), F(-1))

    # 8 Eisenstein Method A corners
    for eb in (0, 1):
        for e1 in (0, 1):
            for e2 in (0, 1):
                ok, _ = eval_eis_corner(eb, e1, e2)
                assert ok, ("Repair 1 Eisenstein failed", eb, e1, e2)
    _, eis_11 = eval_eis_corner(1, 1, 1)
    assert eis_11[:4] == (F(-1), F(-2), F(-1), F(-1))

    # 16 small-X0 corners (Repair 2 vs Bound B alone)
    b_alone_fails = 0
    for eb in (0, 1):
        for b1 in (0, 1):
            for b2 in (0, 1):
                for b3 in (0, 1):
                    ok2, _ = eval_maass_corner(eb, b1, b2, b3, cancel_d2=True, small_mode="repair2")
                    assert ok2, ("Repair 2 failed", eb, b1, b2, b3)
                    okB, _ = eval_maass_corner(eb, b1, b2, b3, cancel_d2=True, small_mode="B_alone")
                    if not okB:
                        b_alone_fails += 1
    assert b_alone_fails == 6
    _, tight_r2 = eval_maass_corner(1, 1, 1, 0, cancel_d2=True, small_mode="repair2")
    assert tight_r2[:4] == (F(-1, 2), F(-5, 4), F(-1), F(-1))
    _, worst_B = eval_maass_corner(1, 1, 1, 1, cancel_d2=True, small_mode="B_alone")
    assert worst_B[2] == F(-1, 2) and worst_B[3] == F(-1, 2)
    print("  PASS: 16/16 Maass/hol + 8/8 Eisenstein + 16/16 Small-X0 corners closed; failure modes exact.")


# =============================================================================
# CERT 4 (P1): Exact Fraction Oldform Gram Matrix Pentadiagonal Inverse & Plateau
# =============================================================================

def build_gram_b0_exact(p: F, t: F, a: int) -> list[list[F]]:
    """Build G_{p^a}(lam) using exact parameter t = sqrt(p) * lam."""
    c = [F(0)] * (a + 1)
    c[0] = F(1)
    if a >= 1:
        c[1] = t / (p + 1)
    for m in range(2, a + 1):
        c[m] = (t / p) * c[m - 1] - c[m - 2] / p
    return [[c[abs(i - j)] for j in range(a + 1)] for i in range(a + 1)]


def build_gram_b0_inv_exact(p: F, t: F, a: int) -> list[list[F]]:
    """Exact closed-form pentadiagonal inverse of G_{p^a}(lam), t = sqrt(p) * lam."""
    delta = (p + 1) ** 2 - t * t
    if a == 1:
        fac = (p + 1) / delta
        return [[fac * (p + 1), -fac * t], [-fac * t, fac * (p + 1)]]
    K = (p - 1) * delta
    M = [[F(0)] * (a + 1) for _ in range(a + 1)]
    M[0][0] = M[a][a] = p * p * (p + 1)
    M[0][1] = M[1][0] = -p * (p + 1) * t
    M[a - 1][a] = M[a][a - 1] = -p * (p + 1) * t
    for j in range(a - 1):
        M[j][j + 2] = M[j + 2][j] = p * (p + 1)
    if a == 2:
        M[1][1] = (p + 1) * (p * p - 1 + t * t)
    else:
        M[1][1] = M[a - 1][a - 1] = (p + 1) * (p * p + t * t)
        for j in range(1, a - 1):
            M[j][j + 1] = M[j + 1][j] = -((p + 1) ** 2) * t
        for j in range(2, a - 1):
            M[j][j] = (p + 1) * (p * p + t * t + 1)
    return [[val / K for val in row] for row in M]


def gram_b0_opnorm_float(p: int, a: int, lam: float) -> float:
    c = [0.0] * (a + 1)
    c[0] = 1.0
    sp = math.sqrt(p)
    if a >= 1:
        c[1] = sp * lam / (p + 1.0)
    for m in range(2, a + 1):
        c[m] = (lam / sp) * c[m - 1] - c[m - 2] / p
    G = [[c[abs(i - j)] for j in range(a + 1)] for i in range(a + 1)]
    eigs = sym_eigvals_jacobi(G)
    return 1.0 / eigs[0]


def verify_cert4_gram_p1() -> None:
    print("[CERT 4 / P1] Exact Oldform Gram Pentadiagonal Inverse, Cholesky, Det & Staircase Plateau")
    primes = [2, 3, 5, 7, 11, 13]
    # 1. Exact Fraction verification on actual primes p with rational t = sqrt(p)*lam
    #    AND rational (sqrt(p), lam) pairs
    test_cases: list[tuple[F, F]] = []
    for p in primes:
        for t in (F(0), F(1, 2), F(-3, 4), F(p, 2)):
            if abs(t) < p + 1:
                test_cases.append((F(p), t))
    for sp, lam in [(F(2), F(3, 2)), (F(3), F(-5, 3)), (F(5, 2), F(7, 4))]:
        test_cases.append((sp * sp, sp * lam))

    for p, t in test_cases:
        delta = (p + 1) ** 2 - t * t
        for a in range(1, 6):
            G = build_gram_b0_exact(p, t, a)
            Ginv = build_gram_b0_inv_exact(p, t, a)
            # Check strict pentadiagonality
            for i in range(a + 1):
                for j in range(a + 1):
                    if abs(i - j) >= 3:
                        assert Ginv[i][j] == 0
            # Check G * Ginv == I identically
            prod_mat = mat_mul_exact(G, Ginv)
            for i in range(a + 1):
                for j in range(a + 1):
                    assert prod_mat[i][j] == (F(1) if i == j else F(0))
            # Check 3-term Cholesky L * G * L^T == D
            L = [[F(1) if i == j else F(0) for j in range(a + 1)] for i in range(a + 1)]
            L[1][0] = -t / (p + 1)
            for j in range(2, a + 1):
                L[j][j - 1] = -t / p
                L[j][j - 2] = F(1) / p
            LT = [[L[j][i] for j in range(a + 1)] for i in range(a + 1)]
            D = mat_mul_exact(mat_mul_exact(L, G), LT)
            for i in range(a + 1):
                for j in range(a + 1):
                    if i != j:
                        assert D[i][j] == 0
            assert D[0][0] == F(1)
            assert D[1][1] == delta / ((p + 1) ** 2)
            for j in range(2, a + 1):
                assert D[j][j] == (p - 1) * delta / (p * p * (p + 1))
            # Check exact closed-form determinant
            det_formula = ((p - 1) ** (a - 1)) * (delta ** a) / ((p ** (2 * a - 2)) * ((p + 1) ** (a + 1)))
            assert mat_det_exact(G) == det_formula

    # 2. b = 1 Steinberg tridiagonal inverse & det = (1 - p^{-2})^{a-1}; b >= 2 identity
    for p_int in primes:
        p = F(p_int)
        for eps in (F(1), F(-1)):
            for a in range(2, 6):
                n = a  # indices 0..a-1
                r = eps / p
                G1 = [[r ** abs(i - j) for j in range(n)] for i in range(n)]
                fac = p * p / (p * p - 1)
                G1inv = [[F(0)] * n for _ in range(n)]
                for i in range(n):
                    G1inv[i][i] = fac * (F(1) if i in (0, n - 1) else F(1) + F(1) / (p * p))
                    if i + 1 < n:
                        G1inv[i][i + 1] = G1inv[i + 1][i] = -fac * r
                prod1 = mat_mul_exact(G1, G1inv)
                for i in range(n):
                    for j in range(n):
                        assert prod1[i][j] == (F(1) if i == j else F(0))
                        if abs(i - j) >= 2:
                            assert G1inv[i][j] == 0
                assert mat_det_exact(G1) == (F(1) - F(1) / (p * p)) ** (a - 1)
        # b = 2 trivial nebentypus: U_p f = 0 => Gram matrix = I_{a-b+1}
        for a in range(2, 6):
            dim = a - 2 + 1
            G2 = [[F(1) if i == j else F(0) for j in range(dim)] for i in range(dim)]
            assert mat_det_exact(G2) == F(1)

    # 3. lambda = 0 staircase plateau across p in {2,3,5,7,11,13}, a in {1..5}
    for p in primes:
        n1 = gram_b0_opnorm_float(p, 1, 0.0)
        n2 = gram_b0_opnorm_float(p, 2, 0.0)
        n3 = gram_b0_opnorm_float(p, 3, 0.0)
        n4 = gram_b0_opnorm_float(p, 4, 0.0)
        n5 = gram_b0_opnorm_float(p, 5, 0.0)
        exp4 = (2.0 * p * p) / (2.0 * p * p + 1.0 - math.sqrt(8.0 * p * p + 1.0))
        assert abs(n1 - 1.0) < 1e-13
        assert abs(n2 - p / (p - 1.0)) < 1e-13
        assert abs(n3 - n2) < 1e-13
        assert abs(n4 - exp4) < 1e-13
        assert abs(n5 - n4) < 1e-13
    print("  PASS [P1]: Exact Fraction Cholesky/det/pentadiagonal inverse (b=0,1,2) & lam=0 staircase plateau.")


# =============================================================================
# Vaughan Decomposition, P3 Fast L2-Envelope, and Relaxed B22 Prime Counter
# =============================================================================

def vaughan_decomp(N: int, U: int, V: int, mu: list[int], vm: list[float], pp_list: list[tuple[int, float]], logs: list[float]):
    L0 = [vm[n] if n <= V else 0.0 for n in range(N + 1)]
    aU = [0] * (N + 1)
    for d in range(1, U + 1):
        md = mu[d]
        if md:
            for m in range(d, N + 1, d):
                aU[m] += md
    # Exact identity: (mu_{<=U} * log)(n) = aU(n)*log(n) - sum_{a<=U, a|n} mu(a)*log(a)
    L1 = [aU[n] * logs[n] if aU[n] else 0.0 for n in range(N + 1)]
    for a in range(2, U + 1):
        ma = mu[a]
        if ma:
            mla = ma * logs[a]
            for n in range(a, N + 1, a):
                L1[n] -= mla
    # Exact identity: ((mu_{<=U} * Lambda_{<=V}) * 1)(n) = sum_{b<=V, b|n} Lambda(b) * aU(n/b)
    nz_aU_all = [(m, aU[m]) for m in range(1, N + 1) if aU[m] != 0]
    for b, vb in pp_list:
        if b > V:
            break
        lim = N // b
        for m, am in nz_aU_all:
            if m > lim:
                break
            if am == 1:
                L1[m * b] -= vb
            elif am == -1:
                L1[m * b] += vb
            else:
                L1[m * b] -= am * vb
    L2 = [0.0] * (N + 1)
    nz_aU_hi = [(m, am) for (m, am) in nz_aU_all if m > U]
    for k, vk in pp_list:
        if k <= V:
            continue
        lim = N // k
        if lim <= U:
            break
        for m, am in nz_aU_hi:
            if m > lim:
                break
            if am == 1:
                L2[m * k] -= vk
            elif am == -1:
                L2[m * k] += vk
            else:
                L2[m * k] -= am * vk
    max_err = max(abs((L0[n] + L1[n] + L2[n]) - vm[n]) for n in range(1, N + 1))
    return L0, L1, L2, aU, max_err


def eval_vaughan_on_windows(
    N: int,
    U: int,
    windows: list[tuple[str, list[float], float]],
    mu,
    lam,
    is_p,
    vm,
    pp_list,
    logs,
):
    L0, L1, L2, aU, max_err = vaughan_decomp(N, U, U, mu, vm, pp_list, logs)
    assert max_err < 1e-11, (N, U, max_err)
    LI = [L0[n] + L1[n] for n in range(N + 1)]
    norm_aU = sum(aU[m] * aU[m] for m in range(1, N + 1))
    norm_aU_lam = sum((aU[m] * lam[m]) ** 2 for m in range(1, N + 1))
    assert norm_aU == norm_aU_lam

    # Pre-collect half-range indices (exploiting symmetry x <-> N - x of W)
    half = N // 2
    pp_pairs = [x for x in range(1, half + 1) if vm[x] > 0.0 and vm[N - x] > 0.0]
    prime_touch = [x for x in range(1, half + 1) if is_p[x] or is_p[N - x]]
    L2_rev = L2[N - 1 : 0 : -1]
    L2L_rev = [0.0 if not L2[N - x] else (L2[N - x] if lam[N - x] == 1 else -L2[N - x]) for x in range(1, N)]

    results = {}
    for wname, W_arr, W0_val in windows:
        norm = N * W0_val
        G_tr = G_wm = G_ev = E_pp = 0.0
        r_pw = r_pw_wm = r_pw_ev = 0.0
        for x in pp_pairs:
            w = W_arr[x]
            if w == 0.0:
                continue
            y = N - x
            mult = 1.0 if x == y else 2.0
            px = is_p[x]
            py = is_p[y]
            lx = lam[x]
            ly = lam[y]
            wm = 1.0 - lx * ly
            wev = (1.0 + (ly if px else 0.0)) * (1.0 + (lx if py else 0.0))
            term = vm[x] * vm[y] * w * mult
            G_tr += term
            G_wm += term * wm
            G_ev += term * wev
            if px and py:
                wm_mult = w * mult
                r_pw += wm_mult
                r_pw_wm += wm_mult * wm
                r_pw_ev += wm_mult * wev
            else:
                E_pp += term

        # C-level dot products for G22_tr and G22_lam
        L2W = [L2[x] * W_arr[x] if L2[x] else 0.0 for x in range(1, N)]
        G22_tr = _sumprod(L2W, L2_rev)
        L2WL = [0.0 if not L2W[i] else (L2W[i] if lam[i + 1] == 1 else -L2W[i]) for i in range(N - 1)]
        G22_lam = _sumprod(L2WL, L2L_rev)

        # Since w_evil(x, y) == 1 identically on composite x composite, diffs vanish outside prime_touch
        d22 = d12 = d11 = 0.0
        for x in prime_touch:
            w = W_arr[x]
            if w == 0.0:
                continue
            y = N - x
            px = is_p[x]
            py = is_p[y]
            wev_m1 = (1.0 + (lam[y] if px else 0.0)) * (1.0 + (lam[x] if py else 0.0)) - 1.0
            if wev_m1 == 0.0:
                continue
            fac = wev_m1 * w * (1.0 if x == y else 2.0)
            l2x, l2y = L2[x], L2[y]
            if l2x and l2y:
                d22 += l2x * l2y * fac
            l1x, l1y = LI[x], LI[y]
            d12 += (l1x * l2y + l2x * l1y) * fac
            d11 += l1x * l1y * fac

        results[wname] = {
            "U": U,
            "max_err": max_err,
            "G_tr": G_tr / norm,
            "G_wm": G_wm / norm,
            "G_ev": G_ev / norm,
            "G_minus_Epp": G_tr - E_pp,
            "d22": d22 / norm,
            "d12": d12 / norm,
            "d11": d11 / norm,
            "G22_tr": G22_tr / norm,
            "G22_lam": G22_lam / norm,
            "r_pw": r_pw,
            "r_pw_wm": r_pw_wm,
            "r_pw_ev": r_pw_ev,
        }
    return results


def eval_p3_regime(N: int, x: float, y: float, mu, lam, W_arr: list[float], use_round: bool = True):
    M1 = round(N ** x) if use_round else int(N ** x)
    M2 = round(N ** y) if use_round else int(N ** y)
    M1_hi, M2_hi = 2 * M1, 2 * M2
    F_arr = [0] * (N + 1)
    for m1 in range(M1, M1_hi):
        a = mu[m1]
        if a:
            for t in range(m1, N, m1):
                F_arr[t] += a
    FW = [
        0.0 if not F_arr[t] else (W_arr[t] if F_arr[t] == 1 else (-W_arr[t] if F_arr[t] == -1 else F_arr[t] * W_arr[t]))
        for t in range(N + 1)
    ]
    FWL = [0.0 if not FW[t] else (FW[t] if lam[t] == 1 else -FW[t]) for t in range(N + 1)]
    fN = [0] * M1_hi
    for e in range(1, M1_hi):
        if N % e == 0:
            for k in range(1, (M1_hi - 1) // e + 1):
                fN[e * k] += e * mu[k]
    Ainv = [0.0] * M1_hi
    for d in range(1, M1_hi):
        if fN[d]:
            s = 0.0
            start = ((M1 + d - 1) // d) * d
            for m1 in range(start, M1_hi, d):
                if mu[m1]:
                    s += mu[m1] / m1
            Ainv[d] = fN[d] * s
    MT_acc = [0.0] * (M2_hi - M2)
    for d in range(1, M1_hi):
        c = Ainv[d]
        if c != 0.0:
            start = ((M2 + d - 1) // d) * d
            for m2 in range(start, M2_hi, d):
                MT_acc[m2 - M2] += c
    s_l2 = 0.0
    s_l2_lam = 0.0
    E_tot = 0.0
    norm_g2 = 0
    NW0 = N * W0_BUMP
    Nm1 = N - 1
    for m2 in range(M2, M2_hi):
        g = mu[m2]
        if g:
            norm_g2 += 1
        raw = sum(FW[N - m2 : 0 : -m2])
        cnt = Nm1 // m2
        raw_lam = lam[m2] * _sumprod(lam[1 : cnt + 1], FWL[N - m2 : 0 : -m2])
        mt = (NW0 / m2) * MT_acc[m2 - M2]
        delta = raw - mt
        s_l2 += delta * delta
        s_l2_lam += raw_lam * raw_lam
        if g:
            E_tot += g * delta
    e_l2 = math.sqrt(norm_g2 * s_l2)
    e_l2_lam = math.sqrt(norm_g2 * s_l2_lam)
    return {
        "M1": M1,
        "M2": M2,
        "el2_n": e_l2 / NW0,
        "el2_lam_n": e_l2_lam / NW0,
        "cliff": e_l2_lam / e_l2,
        "E_n": abs(E_tot) / NW0,
        "rcs": abs(E_tot) / e_l2,
        "rcs_sqrtM2": (abs(E_tot) / e_l2) * math.sqrt(M2),
        "scaled": (e_l2 / NW0) / (N ** (-(1.0 - y) / 2.0)),
    }


def count_b22_relaxed_and_official(N: int, is_p: list[bool]):
    """Fast Diophantine solver for ap + bq = N with N^{1/4} <= a < b <= N^{1/3}, p, q > sqrt(N)."""
    a_lo = int(N ** 0.25)
    while a_lo ** 4 < N:
        a_lo += 1
    while (a_lo - 1) ** 4 >= N and a_lo > 1:
        a_lo -= 1
    b_hi = int(round(N ** (1.0 / 3.0)))
    while (b_hi + 1) ** 3 <= N:
        b_hi += 1
    while b_hi ** 3 > N:
        b_hi -= 1
    R = math.exp(math.log(N) ** (3.0 / 50.0))
    sq = math.isqrt(N)
    off_pairs = 0
    rel_prime_pairs = 0
    for a in range(a_lo, b_hi):
        for b in range(a + 1, b_hi + 1):
            if b > a * R:
                off_pairs += 1
            g = math.gcd(a, b)
            if N % g != 0:
                continue
            ap, bp, Np = a // g, b // g, N // g
            p0 = (Np * pow(ap, -1, bp)) % bp
            p_min = sq + 1
            rem = (p0 - p_min) % bp
            p = p_min + rem
            p_max = (N - b * (sq + 1)) // a
            while p <= p_max:
                if is_p[p]:
                    q = (N - a * p) // b
                    if is_p[q]:
                        rel_prime_pairs += 1
                p += bp
    return a_lo, b_hi, off_pairs, rel_prime_pairs


# =============================================================================
# SECTION 5: Standard 5 Even Centers + 5 Odd Controls
# =============================================================================

def verify_standard_and_odd(mu, lam, is_p, vm, pp_list, logs) -> dict[int, dict]:
    print("[SECTION 5] Standard 5 Even Centers & 5 Odd Controls")
    std_even = [128, 2038, 2310, 4096, 16384]
    odd_ctrls = [95, 105, 121, 1001, 1019]
    cached_even: dict[int, dict] = {}

    for N in std_even:
        inv_N = 1.0 / N
        W_arr = [W_bump(t * inv_N) for t in range(N + 1)]
        res = eval_vaughan_on_windows(N, int(N ** (1.0 / 3.0)), [("bump", W_arr, W0_BUMP)], mu, lam, is_p, vm, pp_list, logs)
        st = res["bump"]
        assert st["d22"] == 0.0
        assert st["r_pw"] > 0.0 and st["r_pw_wm"] == 0.0 and st["r_pw_ev"] == 0.0
        cached_even[N] = st

    # Odd controls: zero false positives under compact C_c^infty((0.05, 0.95)) window
    for N in odd_ctrls:
        inv_N = 1.0 / N
        W_arr = [W_cc_05(t * inv_N) for t in range(N + 1)]
        res = eval_vaughan_on_windows(N, int(N ** (1.0 / 3.0)), [("cc05", W_arr, W0_CC05)], mu, lam, is_p, vm, pp_list, logs)
        st = res["cc05"]
        assert abs(st["G_minus_Epp"]) < 1e-12, (N, st["G_minus_Epp"])
        assert st["r_pw"] == 0.0 and st["d22"] == 0.0

    # 2310 exact 0 relaxed B22 prime pairs via 7 singleton radical classes
    a_lo, b_hi, off_2310, rel_2310 = count_b22_relaxed_and_official(2310, is_p)
    assert (a_lo, b_hi, off_2310, rel_2310) == (7, 13, 0, 0)
    rads_2310 = [radical(math.gcd(x, 2310)) for x in range(7, 14)]
    assert rads_2310 == [7, 2, 3, 10, 11, 6, 1] and len(set(rads_2310)) == 7
    print("  PASS: 5 even centers & 5 odd controls verified; 2310 has 0 relaxed prime pairs (7 singleton fibers).")
    return cached_even


# =============================================================================
# SECTION 6: Held-Out Centers (32768, 60060, 70046, [1600000, 1605000])
# =============================================================================

def verify_held_out_p2_p5(mu, lam, is_p, vm, pp_list, logs, cached_even: dict[int, dict]) -> None:
    print("[SECTION 6] Held-Out Centers (32768, 60060, 70046, [1600000, 1605000])")

    # --- P2: Oldform Gram Operator Norm Dichotomy ---
    assert is_prime_int(35023)
    assert factorize_int(32768) == {2: 15}
    assert factorize_int(60060) == {2: 2, 3: 1, 5: 1, 7: 1, 11: 1, 13: 1}
    assert factorize_int(70046) == {2: 1, 35023: 1}

    p2_res = {}
    for Q in (16384, 32768, 60060, 70046):
        fac = factorize_int(Q)
        n0 = n_ram = n_ks = 1.0
        for p, a in fac.items():
            n0 *= gram_b0_opnorm_float(p, a, 0.0)
            n_ram *= gram_b0_opnorm_float(p, a, 2.0)
            n_ks *= gram_b0_opnorm_float(p, a, p ** (7.0 / 64.0) + p ** (-7.0 / 64.0))
        p2_res[Q] = (n0, n_ram, n_ks)

    # Exact plateau 2^15 == 2^14 at lam=0
    assert abs(p2_res[32768][0] - p2_res[16384][0]) < 1e-12
    assert 99.90 <= p2_res[32768][1] <= 99.96
    assert 105.01 <= p2_res[32768][2] <= 105.09
    assert abs(p2_res[60060][0] - 2.0) < 1e-12
    assert 20200.0 <= p2_res[60060][1] <= 20240.0
    assert 26640.0 <= p2_res[60060][2] <= 26690.0
    assert abs(p2_res[70046][0] - 1.0) < 1e-12
    assert 17.65 <= p2_res[70046][1] <= 17.70
    assert 18.68 <= p2_res[70046][2] <= 18.73
    ratio_ram = p2_res[60060][1] / p2_res[32768][1]
    ratio_ks = p2_res[60060][2] / p2_res[32768][2]
    assert ratio_ram > 200.0 and ratio_ks > 250.0
    print(f"  PASS [P2]: 32768=({p2_res[32768][0]:.4f},{p2_res[32768][1]:.3f},{p2_res[32768][2]:.3f}) "
          f"60060=({p2_res[60060][0]:.4f},{p2_res[60060][1]:.2f},{p2_res[60060][2]:.2f}) "
          f"70046=({p2_res[70046][0]:.4f},{p2_res[70046][1]:.3f},{p2_res[70046][2]:.3f}) "
          f"ratios=({ratio_ram:.2f}x, {ratio_ks:.2f}x)")

    # --- P3: Class 2 vs Class 0 Parity Cliff & Diagonal Scaling ---
    p3_c_cliffs_rnd = {}
    p3_c_cliffs_flr = {}
    W_bump_cache: dict[int, list[float]] = {}
    for N in (32768, 60060, 70046):
        inv_N = 1.0 / N
        W_arr = [W_bump(t * inv_N) for t in range(N + 1)]
        W_bump_cache[N] = W_arr
        rA = eval_p3_regime(N, 0.30, 0.40, mu, lam, W_arr, use_round=True)
        rB = eval_p3_regime(N, 0.44, 0.78, mu, lam, W_arr, use_round=True)
        rC = eval_p3_regime(N, 0.51, 0.51, mu, lam, W_arr, use_round=True)
        rC_flr = eval_p3_regime(N, 0.51, 0.51, mu, lam, W_arr, use_round=False)
        assert rA["cliff"] > 1000.0
        assert rA["el2_n"] < (2e-5 if N == 32768 else 1e-5)
        assert rA["el2_lam_n"] > 1.5e-2
        assert 0.55 <= rB["scaled"] <= 0.70
        assert 0.92 <= rB["cliff"] <= 1.25
        assert rB["rcs_sqrtM2"] < 3.0 and rB["rcs"] < 0.055
        assert 0.43 <= rC["scaled"] <= 0.60
        p3_c_cliffs_rnd[N] = rC["cliff"]
        p3_c_cliffs_flr[N] = rC_flr["cliff"]
        print(f"  [P3] N={N}: A(EL2={rA['el2_n']:.2e}, cliff={rA['cliff']:.1f}) "
              f"B(sc={rB['scaled']:.4f}, cliff={rB['cliff']:.3f}, RCS={rB['rcs']:.4f}) "
              f"C(sc={rC['scaled']:.4f}, cliff_rnd={rC['cliff']:.4f}, cliff_flr={rC_flr['cliff']:.4f})")
    assert p3_c_cliffs_rnd[60060] > p3_c_cliffs_rnd[70046] > p3_c_cliffs_rnd[32768]
    assert p3_c_cliffs_flr[60060] > p3_c_cliffs_flr[70046] > p3_c_cliffs_flr[32768]
    assert 1.30 < p3_c_cliffs_rnd[60060] < 1.35
    assert p3_c_cliffs_flr[60060] > 1.35
    assert 1.25 < p3_c_cliffs_rnd[70046] < 1.28

    # --- P4: Vaughan w_evil Blindness & Primorial Sign Inversion ---
    for N in (32768, 60060, 70046):
        inv_N = 1.0 / N
        W_b_arr = W_bump_cache[N]
        W_p_arr = [W_poly(t * inv_N) for t in range(N + 1)]
        res_13 = eval_vaughan_on_windows(
            N, int(N ** (1.0 / 3.0)),
            [("bump", W_b_arr, W0_BUMP), ("poly", W_p_arr, 1.0)],
            mu, lam, is_p, vm, pp_list, logs,
        )
        st_b, st_p = res_13["bump"], res_13["poly"]
        cached_even[N] = st_b
        st_m1 = eval_vaughan_on_windows(
            N, int(N ** (9.0 / 40.0)),
            [("bump", W_b_arr, W0_BUMP)],
            mu, lam, is_p, vm, pp_list, logs,
        )["bump"]
        assert st_b["d22"] == 0.0 and st_p["d22"] == 0.0 and st_m1["d22"] == 0.0
        assert st_b["d12"] < (-4.0 if N == 60060 else -1.4)
        assert st_b["G22_lam"] > 0.0 and st_p["G22_lam"] > 0.0
        if N == 60060:
            assert st_b["G22_tr"] > 1.0 and st_m1["G22_tr"] > 1.0
        else:
            assert -0.65 <= st_b["G22_tr"] <= -0.10 and st_m1["G22_tr"] < 0.0
            assert 0.45 <= st_p["G22_lam"] <= 0.90
        print(f"  [P4] N={N}: d22=0.0, d12={st_b['d12']:+.4f}, "
              f"G22tr(bump)={st_b['G22_tr']:+.4f}, G22lam(bump)={st_b['G22_lam']:+.4f}, "
              f"G22lam(poly)={st_p['G22_lam']:+.4f}")
    assert 0.91 < cached_even[70046]["G22_lam"] < 0.93

    # --- P5 & Sawtooth / Weighted Non-Emptiness + Relaxed Primorial Suppression ---
    def i_sep_pairs(N: int) -> list[tuple[int, int]]:
        R = math.exp(math.log(N) ** (3.0 / 50.0))
        a_lo = int(N ** 0.25)
        while a_lo ** 4 <= N:
            a_lo += 1
        while (a_lo - 1) ** 4 > N:
            a_lo -= 1
        b_hi = int(round(N ** (1.0 / 3.0)))
        while (b_hi + 1) ** 3 <= N:
            b_hi += 1
        while b_hi ** 3 > N:
            b_hi -= 1
        out = []
        for a in range(a_lo, b_hi + 1):
            b0 = int(math.floor(a * R)) + 1
            for b in range(b0, b_hi + 1):
                if b > a * R:
                    out.append((a, b))
        return out

    # Exhaustive check across [1600000, 1605000] even N
    for N in range(1600000, 1601613, 2):
        assert i_sep_pairs(N) == []
    for N in range(1601614, 1605001, 2):
        assert i_sep_pairs(N) == [(36, 117)]

    # Exact sawtooth island & dead-zone boundary verification
    assert i_sep_pairs(1330999) == [] and i_sep_pairs(1331000) == [(34, 110)]
    assert i_sep_pairs(1336335) == [(34, 110)] and i_sep_pairs(1336336) == []
    assert i_sep_pairs(1481543) == [] and i_sep_pairs(1481544) == [(35, 114)]
    assert i_sep_pairs(1500624) == [(35, 114)] and i_sep_pairs(1500625) == []
    assert i_sep_pairs(1601612) == [] and i_sep_pairs(1601613) == [(36, 117)]
    assert i_sep_pairs(1643031) == [(36, 117)] and i_sep_pairs(1643032) == [(36, 117), (36, 118)]
    assert i_sep_pairs(1679615) == [(36, 117), (36, 118)] and i_sep_pairs(1679616) == []
    assert i_sep_pairs(1727999) == [] and i_sep_pairs(1728000) == [(37, 120)]
    # Honest P5(3) correction: [1874161, 1906623] is NOT empty; (38, 123) is alive throughout!
    assert i_sep_pairs(1874161) == [(38, 123)] and i_sep_pairs(1906623) == [(38, 123)]
    assert i_sep_pairs(1906624) == [(38, 123), (38, 124)]

    # Exact piecewise-monotonicity proof that I_sep(N) != empty for all N in [1728000, 50000000]
    crit = sorted(
        {1728000, 50000000}
        | {k ** 4 for k in range(37, 85) if 1728000 <= k ** 4 <= 50000000}
        | {m ** 3 for m in range(120, 369) if 1728000 <= m ** 3 <= 50000000}
    )
    for i in range(len(crit) - 1):
        # On [crit[i], crit[i+1]-1], a_lo and b_hi are constant while R(N) increases,
        # so checking the right endpoint proves non-emptiness on the whole interval!
        assert len(i_sep_pairs(crit[i + 1] - 1)) >= 1

    # Weighted c(a)c(b) != 0 (U = floor(N^{1/16}) = 2 => both a, b odd):
    # Exact proof no odd-odd pair exists before 121^3 = 1,771,561
    crit_w = sorted(
        {1280274, 1771561}
        | {k ** 4 for k in range(34, 38) if 1280274 <= k ** 4 <= 1771561}
        | {m ** 3 for m in range(109, 122) if 1280274 <= m ** 3 <= 1771561}
    )
    for i in range(len(crit_w) - 1):
        # On [crit_w[i], crit_w[i+1]-1], a_odd and b_odd are constant while R(N) increases,
        # so checking the left endpoint proves emptiness on the whole interval!
        N_lo = crit_w[i]
        odd_ps = [(a, b) for (a, b) in i_sep_pairs(N_lo) if (a & 1) and (b & 1)]
        assert odd_ps == [], (N_lo, odd_ps)
    odd_1771561 = [(a, b) for (a, b) in i_sep_pairs(1771561) if (a & 1) and (b & 1)]
    odd_1771562 = [(a, b) for (a, b) in i_sep_pairs(1771562) if (a & 1) and (b & 1)]
    assert odd_1771561 == [(37, 121)] and odd_1771562 == [(37, 121)]

    # Relaxed b > a prime pairs & official B22 emptiness on held-out 32768, 60060, 70046
    rel_counts = {}
    for N in (32768, 60060, 70046):
        a_lo, b_hi, off_c, rel_p = count_b22_relaxed_and_official(N, is_p)
        assert off_c == 0
        rel_counts[N] = (a_lo, b_hi, rel_p)
    assert rel_counts[32768] == (14, 32, 165)
    assert rel_counts[60060] == (16, 39, 224)
    assert rel_counts[70046] == (17, 41, 468)
    # 60060 radical fiber compression: only 24/276 = 8.70% of (a<b) pairs match radicals
    fibers: dict[int, int] = {}
    for x in range(16, 40):
        rf = radical(math.gcd(x, 60060))
        fibers[rf] = fibers.get(rf, 0) + 1
    matched_pairs = sum(c * (c - 1) // 2 for c in fibers.values())
    assert matched_pairs == 24 and 24 * 23 // 2 == 276
    print(f"  PASS [P5 & B22]: [1600000,1601612] empty, [1601614,1605000]={{(36,117)}}, "
          f"true N_perm=1728000 (1874161 non-empty: [(38,123)]), weighted first=1771561/1771562, "
          f"relaxed primes={{32768:165, 60060:224, 70046:468}}.")


# =============================================================================
# SECTION 7: 4 Explicit Failure Injections (Each Must Trigger Crisp Detection)
# =============================================================================

def verify_four_failure_injections(cached_even: dict[int, dict]) -> None:
    print("[SECTION 7] 4 Explicit Failure Injections")

    # Injection 1 (SV-76 BUG-31): omitting Q^1 * (1 + N0/Q)^{1/2} flips all 7 corners < 0 -> > 0
    theta = F(7, 64)
    corners = [
        (F(2, 3), F(2, 3), F(1, 4)),
        (F(2, 3), F(2, 3), F(1, 3)),
        (F(2, 3), F(3, 4), F(1, 3)),
        (F(3, 4), F(2, 3), F(1, 3)),
        (F(3, 4), F(2, 3), F(3, 8)),
        (F(3, 4), F(3, 4), F(3, 8)),
        (F(13, 16), F(13, 16), F(13, 32)),
    ]
    flipped = 0
    for m1, m2, u1 in corners:
        v1 = m1 - u1
        h = m1 + m2 - 1
        q = 2 * u1
        k = m2 - v1
        Pr = F(1, 4) * max(F(0), F(1, 2) - q) + F(1, 4) * max(F(0), 2 * k - q) + max(F(0), h - u1) + theta / 2
        true_m = (h + (m2 + v1) / 2 - u1 - Pr) / 2 - h
        buggy_m = true_m + u1 + max(F(0), h - u1) / 4
        if true_m < 0 < buggy_m:
            flipped += 1
    assert flipped == 7

    # Injection 2 (SV-78 BUG-60): (51/64, 51/64, 1/3) triggers Delta = -25/192 < 0
    assert F(51, 64) + F(51, 64) < F(13, 8)
    assert 1 - F(51, 64) - F(1, 3) == F(-25, 192) < 0

    # Injection 3 (Spectral Repairs 1 & 2): removing d21|j1, d22|j2 breaks (1,1,0); Bound B alone breaks 6/16
    ok_r1_inj, tup_r1 = eval_maass_corner(1, 1, 1, 0, cancel_d2=False, small_mode="none")
    assert (not ok_r1_inj) and tup_r1[2] == F(-3, 4) > -1
    b_fail_count = sum(
        0 if eval_maass_corner(eb, b1, b2, b3, cancel_d2=True, small_mode="B_alone")[0] else 1
        for eb in (0, 1) for b1 in (0, 1) for b2 in (0, 1) for b3 in (0, 1)
    )
    assert b_fail_count == 6

    # Injection 4 (Parity Adversaries w_evil & w_-): r_{P,W}(N) drops to exact 0 on all 8 even centers
    # while Dual Type II (w_evil) and ||a_U||_2^2 (w_-) are 100% invariant
    for N in (128, 2038, 2310, 4096, 16384, 32768, 60060, 70046):
        st = cached_even[N]
        assert st["r_pw"] > 0.0
        assert st["r_pw_wm"] == 0.0 and st["r_pw_ev"] == 0.0
        assert st["d22"] == 0.0
    print("  PASS: All 4 failure injections triggered crisp, exact assertions.")


# =============================================================================
# Main Entrypoint
# =============================================================================

def main() -> None:
    tracemalloc.start()
    t0 = time.perf_counter()

    verify_cert1_errata()
    verify_cert2_polygons()
    verify_cert3_repairs()
    verify_cert4_gram_p1()

    mu, lam, is_p, vm, pp_list, logs = build_arith_tables(70046)
    cached_even = verify_standard_and_odd(mu, lam, is_p, vm, pp_list, logs)
    verify_held_out_p2_p5(mu, lam, is_p, vm, pp_list, logs, cached_even)
    verify_four_failure_injections(cached_even)

    elapsed = time.perf_counter() - t0
    cur_mem, peak_mem = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    peak_mib = peak_mem / (1024.0 * 1024.0)
    print(f"\nALL ASSERTIONS PASSED | runtime={elapsed:.2f}s | peak_mem={peak_mib:.2f} MiB | py={sys.version.split()[0]}")
    assert peak_mib < 80.0, f"Memory budget exceeded: {peak_mib:.2f} MiB >= 80 MiB"


if __name__ == "__main__":
    main()
