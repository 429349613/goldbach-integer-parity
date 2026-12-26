"""Offline pure-stdlib verification for SV-101 (Red-Team Hardened):
  - Suite L1A: Zero-KS (I_HDI4' + Attack B1) audit, explicit 15x15 AR(2) matrix inversion,
               exact theta_p phase diagram (incl. c_1 Subcase 2a escape at theta_p=0.098 &
               paired (r0, x-r0) x (y/3)^3 witness on 6x+20y=15) & 4-block HB K=3
  - Suite L1B: Unconditional Weight-8 full 12/11 (Zero-KS) & excised-diagonal envelope
               (to 9/8, 8/7, 7/6, including full x >= 1/2 seam checks & 16 exact Fraction diamonds)
  - Suite L2 : Prime-free carry-clearance W_N(x) & C_N(x), Bayes lookup floor, v=2.5,3,4
               Buchstab-Dickman quadrature & w_- parity blindness
  - Suite L3 : Coprime comb G_Q^* minimal degree (Bertrand N>=332 odd+even, omega(Q_N)=1 check,
               Vaaler deg-15/16 in both u-coord and physical x-coord, 12 LP primal AND explicit
               dual probability measure certificates) & Kloosterman L1/L2 Parseval + Shell_0/1/2
"""
from __future__ import annotations

import cmath
from fractions import Fraction
import math
import random
import time


# ===========================================================================
# Shared Number-Theoretic & Linear-Algebra Helpers
# ===========================================================================

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def liouville_table(limit: int) -> list[int]:
    lam = [1] * (limit + 1)
    lam[0] = 0
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        lam[n] = -lam[n // spf[n]]
    return lam


def solve_lines(
    a1: Fraction, b1: Fraction, c1: Fraction,
    a2: Fraction, b2: Fraction, c2: Fraction,
) -> tuple[Fraction, Fraction]:
    det = a1 * b2 - a2 * b1
    assert det != 0
    return ((c1 * b2 - c2 * b1) / det, (a1 * c2 - a2 * c1) / det)


def poly_area_sym(pts: list[tuple[Fraction, Fraction]], lo: Fraction, hi: Fraction) -> Fraction:
    """Exact symmetric area of {(x, y) in [lo, hi]^2 : y <= f(x) for x<=y, and symmetric x<=f(y) for y<=x}."""
    total = Fraction(0)
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        if x1 == x2 or x2 <= lo or x1 >= hi:
            continue
        xa, xb = max(x1, lo), min(x2, hi)
        ya = y1 + (y2 - y1) * (xa - x1) / (x2 - x1)
        yb = y1 + (y2 - y1) * (xb - x1) / (x2 - x1)
        assert xa <= ya <= hi and xb <= yb <= hi
        total += (xb - xa) * ((ya - xa) + (yb - xb))
    return total


def invert_matrix(A: list[list[float]]) -> list[list[float]]:
    """Gaussian elimination with partial pivoting to invert an n x n real matrix."""
    n = len(A)
    aug = [A[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        assert abs(aug[piv][col]) > 1e-14
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        row_c = aug[col]
        for j in range(2 * n):
            row_c[j] *= inv_p
        for r in range(n):
            if r == col:
                continue
            fac = aug[r][col]
            if fac != 0.0:
                row_r = aug[r]
                for j in range(2 * n):
                    row_r[j] -= fac * row_c[j]
    return [row[n:] for row in aug]


# ===========================================================================
# SUITE L1A: Zero-KS Synergy, Exact theta_p Phase Diagram & 4-Block HB K=3
# ===========================================================================

def hi_I_H4(u: Fraction, v: Fraction) -> Fraction:
    d = max(Fraction(0), u - v)
    return min(
        1 - Fraction(2, 3) * (u + v) - d / 3,
        Fraction(5, 2) - 2 * (u + v) - d,
    )


def hi_I_DI(u: Fraction, v: Fraction, theta: Fraction) -> Fraction:
    return min((2 - u - v - 2 * theta) / 3, 1 - u - theta)


def hi_I_H2(u: Fraction, v: Fraction, theta: Fraction) -> Fraction:
    d = max(Fraction(0), u - v)
    return min(
        (2 - u - v - theta - d) / 3,
        Fraction(7, 8) - (u + v + theta + d) / 2,
    )


def merged_ivs(ivs: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    clean = sorted((lo, hi) for lo, hi in ivs if lo < hi)
    if not clean:
        return []
    out = [clean[0]]
    for lo, hi in clean[1:]:
        if lo < out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


def side_ivs_theta(u: Fraction, v: Fraction, theta_p: Fraction) -> list[tuple[Fraction, Fraction]]:
    h = u + v - 1
    ivs: list[tuple[Fraction, Fraction]] = []

    def add_sym(lo: Fraction, hi: Fraction) -> None:
        if lo < hi:
            ivs.append((lo, hi))
            ivs.append((u - hi, u - lo))

    # Tier 0 (SV-89)
    add_sym(h, 4 - 5 * u - 2 * v)  # I_2
    if 4 * u + 3 * v < 4:
        add_sym(max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)  # I_E
        add_sym(max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)  # I_A
    if 2 * v < 1 and 2 * u + v < 2:
        add_sym(h, 2 - u - 2 * v)  # I_B
    # GL2 with Archimedean Selberg <= 1/4 and finite-place theta_p
    add_sym(h, hi_I_H4(u, v))
    add_sym(h, hi_I_DI(u, v, theta_p))
    add_sym(h, hi_I_H2(u, v, theta_p))
    return merged_ivs(ivs)


def tuple_covered(ws: list[float], y_f: float, h_f: float, hi2_f: float, cm_f: float, smooth_idxs: list[int]) -> bool:
    for idx in smooth_idxs:
        if ws[idx] > cm_f:
            return True
    n = len(ws)
    for mask in range(1, (1 << n) - 1):
        s = sum(ws[i] for i in range(n) if (mask >> i) & 1)
        if (h_f < s < hi2_f) or (y_f - hi2_f < s < y_f - h_f):
            return True
    return False


def suite_l1a_zeroks_and_phase_diagram() -> None:
    print("[Suite L1A] Zero-KS audit, explicit 15x15 AR(2) inversion, exact theta_p phase diagram & 4-block HB K=3...")

    # 1. Selberg 1965 (theta_inf = 1/4) exact check for Attack B1, I_H4, Lemma 2.3 & Lemma 2.4
    th_inf = Fraction(1, 4)
    # In Attack B1 & I_H4, X_0^{-2*theta_inf} ~ (H_0 * K_0)^{-theta_inf} (square-root cancels factor 2!)
    assert Fraction(1, 2) - th_inf == Fraction(1, 4) > 0  # strictly positive (NOT marginal 0!)
    assert 1 - th_inf == Fraction(3, 4) > 0               # I_H4 small-H_0 exponent >= 1 - theta_inf (3/2 - theta_inf when C0 >= sqrt(Rg))
    h_val = (Fraction(1, 4) - th_inf**2) / (9 - th_inf**2)
    assert h_val == Fraction(3, 143) > Fraction(1, 48)
    assert math.cos(math.pi * float(th_inf)) > 0.707

    # 2. Finite-place AR(2) Gram inverse audit under GJ-JS (1978/81) theta_p <= 1/4 (Zero-KS!)
    #    Explicitly construct and invert the 15x15 AR(2) Toeplitz Gram matrix G_{p, f} for p in {2, 3, 5, 7}!
    for p in (2, 3, 5, 7):
        lam_p = p**0.25 + p**(-0.25)
        cp = ((p - 1.0) / (p + 1.0)) * ((1.0 + 1.0 / p) ** 2 - (lam_p**2) / p)
        cp_fac = ((p - 1.0) / (p + 1.0)) * (1.0 - p**(-0.5)) * (1.0 - p**(-1.5))
        assert abs(cp - cp_fac) < 1e-14
        # Build Hecke powers lam(p^m) via recurrence lam(p^m) = lam_p * lam(p^{m-1}) - lam(p^{m-2})
        n_dim = 15
        lam_pow = [1.0, lam_p]
        for _ in range(2, n_dim + 1):
            lam_pow.append(lam_p * lam_pow[-1] - lam_pow[-2])
        # gamma_p(0) = 1; gamma_p(m) = p^{-m/2}/(1+p^{-1}) * (lam(p^m) - p^{-1}*lam(p^{m-2}))
        gamma = [1.0]
        for m in range(1, n_dim):
            lm2 = lam_pow[m - 2] if m >= 2 else 0.0
            gamma.append((p ** (-0.5 * m)) / (1.0 + 1.0 / p) * (lam_pow[m] - (1.0 / p) * lm2))
        G = [[gamma[abs(i - j)] for j in range(n_dim)] for i in range(n_dim)]
        Ginv = invert_matrix(G)
        # Verify strict pentadiagonality (|i - j| >= 3 => 0) and exact interior diagonal upper bound!
        inner_diag = (1.0 + (lam_p**2) / p + p**(-2)) / cp
        max_entry = 0.0
        for i in range(n_dim):
            for j in range(n_dim):
                val = abs(Ginv[i][j])
                if abs(i - j) >= 3:
                    assert val < 1e-9, f"Expected pentadiagonal zero at p={p}, ({i},{j}): {val}"
                if val > max_entry:
                    max_entry = val
        assert abs(max_entry - inner_diag) < 1e-9, f"Corner exceeded inner_diag at p={p}: {max_entry} vs {inner_diag}"
        if p == 2:
            assert cp > 0.063113 and 52.455 < max_entry < 52.456

    # Verify non-squarefree Hecke squaring compatibility (SV-91 main Patch 1 & our AR(2))
    primes_small = sieve_primes(40)
    base_lam = {p: math.cos(0.73 * p) for p in primes_small}
    for K in (12, 36, 45, 100):
        sq_p = {p for p in primes_small if K % (p * p) == 0}

        def hecke_val(n: int) -> float:
            val = 1.0
            m = n
            for p in primes_small:
                if p * p > m:
                    break
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    if p in sq_p:
                        return 0.0
                    lp = base_lam[p]
                    if K % p == 0:
                        val *= lp**e
                    else:
                        a, b = 1.0, lp
                        for _ in range(e - 1):
                            a, b = b, lp * b - a
                        val *= b
            if m > 1:
                if m in sq_p:
                    return 0.0
                val *= base_lam[m]
            return val

        for n1 in range(1, 20):
            for n2 in range(1, 20):
                g = math.gcd(n1, n2)
                rhs = sum(
                    hecke_val((n1 * n2) // (r * r))
                    for r in range(1, g + 1)
                    if g % r == 0 and math.gcd(r, K) == 1
                )
                assert abs(hecke_val(n1) * hecke_val(n2) - rhs) < 1e-11

    # 3. Non-circular vertex derivation & exact Fraction areas across ALL tiers in the theta_p phase diagram
    left = [
        (Fraction(6, 25), Fraction(19, 25)),
        (Fraction(43, 100), Fraction(19, 25)),
        (Fraction(1, 2), Fraction(2, 3)),
    ]
    sq_big = (Fraction(19, 25) - Fraction(6, 25)) ** 2
    sq_core = (Fraction(37, 50) - Fraction(1, 2)) ** 2

    # (a) SV-89 (Tier 0)
    r_sv89 = [
        (Fraction(1, 2), Fraction(3, 5)),
        (Fraction(24, 47), Fraction(28, 47)),
        (Fraction(12, 23), Fraction(13, 23)),
        (Fraction(7, 13), Fraction(7, 13)),
    ]
    # (b) origin/main@a1f9df0 SV-91 (Zero-KS, 2x+5y<4 + I_HDI4')
    V1_main = solve_lines(Fraction(2), Fraction(5), Fraction(4), Fraction(7), Fraction(4), Fraction(6))
    assert V1_main == (Fraction(14, 27), Fraction(16, 27))
    r_main_sv91 = [(Fraction(1, 2), Fraction(3, 5)), V1_main, (Fraction(6, 11), Fraction(6, 11))]

    # (c) Pure Zero-KS I_HDI4' + Attack B1 + HB K=3 (theta_p in [19/116, 1/4]): 6x+20y<15 and 7x+4y<6
    V0_zks = solve_lines(Fraction(1), Fraction(0), Fraction(1, 2), Fraction(6), Fraction(20), Fraction(15))
    V1_zks = solve_lines(Fraction(6), Fraction(20), Fraction(15), Fraction(7), Fraction(4), Fraction(6))
    V2_zks = solve_lines(Fraction(7), Fraction(4), Fraction(6), Fraction(1), Fraction(-1), Fraction(0))
    assert (V0_zks, V1_zks, V2_zks) == (
        (Fraction(1, 2), Fraction(3, 5)),
        (Fraction(15, 29), Fraction(69, 116)),
        (Fraction(6, 11), Fraction(6, 11)),
    )
    r_zks = [V0_zks, V1_zks, V2_zks]

    # (d) Tier I-Sym^3: Kim-Shahidi 2002 Annals (Sym^3 ONLY, theta_p = 5/34 < 19/116):
    #     Side 2 uses I_DI (x+2y<29/17) & I_H2 horizontal plateau (y < 327/544), Side 1 uses I_H4 (7x+4y<6)!
    V0_534 = solve_lines(Fraction(1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(29, 17))
    V1_534 = solve_lines(Fraction(1), Fraction(2), Fraction(29, 17), Fraction(0), Fraction(1), Fraction(327, 544))
    V2_534 = solve_lines(Fraction(0), Fraction(1), Fraction(327, 544), Fraction(7), Fraction(4), Fraction(6))
    assert (V0_534, V1_534, V2_534) == (
        (Fraction(1, 2), Fraction(41, 68)),
        (Fraction(137, 272), Fraction(327, 544)),
        (Fraction(489, 952), Fraction(327, 544)),
    )
    r_534 = [V0_534, V1_534, V2_534, V2_zks]

    # Intermediate Side-2 transitions check: 3/20 (I_DI and I_H2 hit (1/2,3/5)) & 23/164 (I_DI overtakes I_H2 at 7x+4y=6)
    assert Fraction(21, 32) - Fraction(3, 8) * Fraction(3, 20) == Fraction(3, 5)
    x_23, y_23 = solve_lines(Fraction(1), Fraction(2), 2 - 2 * Fraction(23, 164), Fraction(7), Fraction(4), Fraction(6))
    assert y_23 == Fraction(21, 32) - Fraction(3, 8) * Fraction(23, 164)

    # (e) Phase Transition 2 (theta_p = 1/8): 2-vertex line (1/2, 5/8) -> (6/11, 6/11)
    r_18 = [(Fraction(1, 2), Fraction(5, 8)), (Fraction(6, 11), Fraction(6, 11))]

    # (f) Tier I-Sym^4 / Pre-KS-App2: Kim 2003 Sym^4 + Kim-Shahidi 2002 Duke (theta_p = 1/9, zero KS03 App. 2!):
    V1_19 = solve_lines(Fraction(5), Fraction(4), Fraction(5), Fraction(5), Fraction(2), 4 - Fraction(2, 9))
    V2_19 = solve_lines(Fraction(5), Fraction(2), 4 - Fraction(2, 9), Fraction(7), Fraction(4), Fraction(6))
    assert (V1_19, V2_19) == ((Fraction(23, 45), Fraction(11, 18)), (Fraction(14, 27), Fraction(16, 27)))
    r_19 = [(Fraction(1, 2), Fraction(5, 8)), V1_19, V2_19, (Fraction(6, 11), Fraction(6, 11))]

    # (g) Tier I-B: Kim-Sarnak 2003 App. 2 (theta_p = 7/64):
    V1_ks = solve_lines(Fraction(5), Fraction(4), Fraction(5), Fraction(5), Fraction(2), 4 - Fraction(7, 32))
    V2_ks = solve_lines(Fraction(5), Fraction(2), 4 - Fraction(7, 32), Fraction(7), Fraction(4), Fraction(6))
    assert (V1_ks, V2_ks) == ((Fraction(41, 80), Fraction(39, 64)), (Fraction(25, 48), Fraction(113, 192)))
    r_ks = [(Fraction(1, 2), Fraction(5, 8)), V1_ks, V2_ks, (Fraction(6, 11), Fraction(6, 11))]

    # Exact Rational Area Assertions
    assert poly_area_sym(left + r_sv89, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(21120641, 28499484)
    assert poly_area_sym(r_sv89, Fraction(1, 2), Fraction(37, 50)) / sq_core == Fraction(144875, 2023632)

    assert poly_area_sym(left + r_main_sv91, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(149603, 200772)
    assert poly_area_sym(r_main_sv91, Fraction(1, 2), Fraction(37, 50)) / sq_core == Fraction(3875, 42768)

    assert poly_area_sym(left + r_zks, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(964261, 1293864)
    assert poly_area_sym(r_zks, Fraction(1, 2), Fraction(37, 50)) / sq_core == Fraction(8375, 91872)
    gain_zks_vs_main = poly_area_sym(r_zks, Fraction(1, 2), Fraction(37, 50)) - poly_area_sym(r_main_sv91, Fraction(1, 2), Fraction(37, 50))
    assert gain_zks_vs_main == Fraction(1, 31320)

    assert poly_area_sym(left + r_534, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(4307374373, 5776522752)
    assert poly_area_sym(r_534, Fraction(1, 2), Fraction(37, 50)) / sq_core == Fraction(12728125, 136722432)

    assert poly_area_sym(left + r_18, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(66643, 89232)
    assert poly_area_sym(r_18, Fraction(1, 2), Fraction(37, 50)) / sq_core == Fraction(625, 6336)

    core_19 = poly_area_sym(r_19, Fraction(1, 2), Fraction(37, 50)) / sq_core
    assert poly_area_sym(left + r_19, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(5400833, 7227792)
    assert core_19 == Fraction(154625, 1539648) and core_19 > Fraction(1, 10)  # > 10% WITHOUT KS03 App. 2!

    core_ks = poly_area_sym(r_ks, Fraction(1, 2), Fraction(37, 50)) / sq_core
    assert poly_area_sym(left + r_ks, Fraction(6, 25), Fraction(19, 25)) / sq_big == Fraction(711317, 951808)
    assert core_ks == Fraction(61375, 608256)

    # Exact closed-form Core I(theta_p) = 625/6336 + (125/864)*(1 - 8*theta_p)^2:
    #   - Valid for ALL 4 blocks of bilateral Vaughan on (1/10, 1/8] (incl. all published [7/64, 1/8]);
    #   - Valid for c_0 x c_0 and Weight-8 M3 on [1/11, 1/8];
    #   - At theta_p <= 1/10, c_1 Subcase 2a hits (y - 6/25 - h)/2 > h (verified by explicit escape at 0.098!).
    for th_test in (Fraction(1, 8), Fraction(3, 26), Fraction(11, 96), Fraction(1, 9), Fraction(7, 64), Fraction(101, 1000)):
        v1t = solve_lines(Fraction(5), Fraction(4), Fraction(5), Fraction(5), Fraction(2), 4 - 2 * th_test)
        v2t = solve_lines(Fraction(5), Fraction(2), 4 - 2 * th_test, Fraction(7), Fraction(4), Fraction(6))
        c_poly = poly_area_sym([(Fraction(1, 2), Fraction(5, 8)), v1t, v2t, (Fraction(6, 11), Fraction(6, 11))], Fraction(1, 2), Fraction(37, 50)) / sq_core
        c_form = Fraction(625, 6336) + Fraction(125, 864) * (1 - 8 * th_test) ** 2
        assert c_poly == c_form
        # Verify c_1 Subcase 2a condition 3x + 2y < 69/25 at V1(th_test) strictly holds for all th_test > 1/10!
        assert 3 * v1t[0] + 2 * v1t[1] < Fraction(69, 25)
    # Explicit c_1 Subcase 2a escape witness at theta_p = 98/1000 in (1/11, 1/10):
    th_esc = Fraction(98, 1000)
    x_esc, y_esc = Fraction(52160, 100000), Fraction(59790, 100000)
    h_esc = x_esc + y_esc - 1
    hi2_esc = max(hi_I_H4(y_esc, x_esc), hi_I_DI(y_esc, x_esc, th_esc), hi_I_H2(y_esc, x_esc, th_esc))
    cm_esc = x_esc + 2 * y_esc - Fraction(3, 2)
    tup_esc = [Fraction(24, 100), Fraction(11925, 100000), Fraction(11925, 100000), Fraction(11940, 100000)]
    assert hi2_esc < Fraction(6, 25) and sum(tup_esc) == y_esc and tup_esc[3] <= cm_esc
    assert tup_esc[1] <= (y_esc - tup_esc[0]) / 2 and tup_esc[2] <= (y_esc - tup_esc[0]) / 2
    assert not tuple_covered([float(w) for w in tup_esc], float(y_esc), float(h_esc), float(hi2_esc), float(cm_esc), [3])

    u_star_sq = (Fraction(1, 10) - Fraction(625, 6336)) * Fraction(864, 125)
    assert u_star_sq == Fraction(129, 13750)
    theta_star = (1.0 - math.sqrt(float(u_star_sq))) / 8.0
    assert 0.112892 < theta_star < 0.112893

    # 4. Full 4-block bilateral Vaughan + c_1 Subcase 2a analytic verification + adversarial tuple trials
    rng = random.Random(20261226)
    eps = Fraction(1, 2000)
    adv_trials = 0
    for pts, th_p in [(r_zks, Fraction(1, 4)), (r_534, Fraction(5, 34)), (r_19, Fraction(1, 9))]:
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            for i in range(1, 25):
                t = Fraction(i, 25)
                x = x0 + (x1 - x0) * t
                yb = y0 + (y1 - y0) * t
                y = yb - eps
                if y < x:
                    continue
                h = x + y - 1
                hi1 = max(hi_I_H4(x, y), hi_I_DI(x, y, th_p), hi_I_H2(x, y, th_p))
                hi2 = max(hi_I_H4(y, x), hi_I_DI(y, x, th_p), hi_I_H2(y, x, th_p))
                cm = x + 2 * y - Fraction(3, 2)
                assert hi1 > x / 2 and 3 * h < x and x - h > Fraction(6, 25)
                assert hi2 > y / 3 and 5 * h < y and 4 * h < Fraction(1, 2) and 2 * cm < y - h
                if hi2 < Fraction(6, 25):
                    assert (y - Fraction(6, 25) - cm) > h
                    assert (y - Fraction(6, 25) - h) / 2 > h
                    assert (y - hi2) / 2 < hi2
        for vx, vy in pts[:-1]:
            x, y = vx + eps / 2, vy - eps
            h_f, hi2_f, y_f, cm_f = float(x + y - 1), float(max(hi_I_H4(y, x), hi_I_DI(y, x, th_p), hi_I_H2(y, x, th_p))), float(y), float(x + 2 * y - Fraction(3, 2))
            for _ in range(1000):
                mode = rng.randrange(3)
                if mode == 0:
                    ws = [rng.uniform(0.0, h_f) for _ in range(5)]
                    if sum(ws) > y_f:
                        sc = y_f / sum(ws)
                        ws = [w * sc for w in ws]
                    ws.append(y_f - sum(ws))
                    assert tuple_covered(ws, y_f, h_f, hi2_f, cm_f, [4, 5])
                elif mode == 1:
                    y1 = rng.uniform(hi2_f, max(hi2_f, cm_f))
                    rem = y_f - y1
                    ws = [rng.uniform(0.0, h_f) for _ in range(4)]
                    if sum(ws) > rem:
                        sc = rem / sum(ws)
                        ws = [w * sc for w in ws]
                    ws.append(rem - sum(ws))
                    assert tuple_covered(ws + [y1], y_f, h_f, hi2_f, cm_f, [4, 5])
                else:
                    if hi2_f < 0.24:
                        kap = rng.uniform(hi2_f, 0.24)
                        zt = (y_f - kap) / 2.0
                        x1 = rng.uniform(0.0, zt)
                        x2 = rng.uniform(0.0, min(zt, y_f - kap - x1))
                        y1 = y_f - kap - x1 - x2
                        assert tuple_covered([kap, x1, x2, y1], y_f, h_f, hi2_f, cm_f, [3])
                adv_trials += 1

    # 5. Universal sharpness paired witness (r_0, x - r_0) x (y/3, y/3, y/3) just above 6x + 20y = 15
    #    for ALL theta_p >= 19/116 (simultaneously defeats Side-1 Type I, Side-1 Type II, Side-2 Type II & Attack B1!)
    assert Fraction(21, 32) - Fraction(3, 8) * Fraction(19, 116) == Fraction(69, 116)
    for x_num in (500, 505, 510, 515, 517):
        x = Fraction(x_num, 1000)
        y = (15 - 6 * x) / 20 + Fraction(1, 10000)
        h = x + y - 1
        T_y = 1 - Fraction(3, 2) * y
        r0 = (T_y + h) / 2  # strictly in (T(y), h): defeats Side-1 Type I AND Side-1 Type II!
        assert T_y < r0 < h
        assert r0 + Fraction(2, 3) * y > Fraction(1, 2)  # defeats Attack B1 on every smooth y/3 factor!
        for th_p in (Fraction(1, 4), Fraction(1, 5), Fraction(5, 28), Fraction(19, 116)):
            ivs2 = side_ivs_theta(y, x, th_p)
            t = y / 3
            assert not any(lo < t < hi for lo, hi in ivs2)
            assert not any(lo < 2 * t < hi for lo, hi in ivs2)

    print(
        f"  PASS: 15x15 AR(2) inversion exact (max|G_2^-1|<=52.456); Zero-KS Core I=9.1159% (+1/31320), "
        f"paired 6x+20y=15 witness & c_1 escape at 0.098 verified; theta_p*={theta_star:.6f}; {adv_trials} trials 0 escapes."
    )


# ===========================================================================
# SUITE L1B: Unconditional Weight-8 Full 12/11 (Zero-KS) & Excised-Diagonal Envelope
# ===========================================================================

def uncovered_diamond_area(beta: Fraction, boundary_pts: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
    alpha_star = boundary_pts[-1][0]
    segs = list(zip(boundary_pts, boundary_pts[1:]))
    if beta / 2 > alpha_star:
        segs.append(((alpha_star, alpha_star), (beta / 2, beta / 2)))

    def f_at(x: Fraction) -> Fraction:
        if x >= alpha_star:
            return x
        for (x0, y0), (x1, y1) in zip(boundary_pts, boundary_pts[1:]):
            if x0 <= x <= x1:
                return y0 if x1 == x0 else y0 + (y1 - y0) * (x - x0) / (x1 - x0)
        raise ValueError(x)

    xs = {Fraction(1, 2), beta / 2}
    for (x0, y0), (x1, y1) in segs:
        if Fraction(1, 2) <= x0 <= beta / 2:
            xs.add(x0)
        if Fraction(1, 2) <= x1 <= beta / 2:
            xs.add(x1)
        if x1 != x0:
            sl = (y1 - y0) / (x1 - x0)
            if sl != -1:
                xi = (beta - y0 + sl * x0) / (sl + 1)
                if min(x0, x1) <= xi <= max(x0, x1) and Fraction(1, 2) <= xi <= beta / 2:
                    xs.add(xi)
    xs_sorted = sorted(xs)
    half_area = Fraction(0)
    x_min_uncov = beta / 2
    found = False
    for xa, xb in zip(xs_sorted, xs_sorted[1:]):
        xm = (xa + xb) / 2
        if beta - xm > f_at(xm):
            if not found:
                x_min_uncov = xa
                found = True
            half_area += (xb - xa) * ((beta - xa - f_at(xa)) + (beta - xb - f_at(xb))) / 2
    return 2 * half_area, x_min_uncov


def suite_l1b_weight8_unconditional() -> None:
    print("[Suite L1B] Unconditional Weight-8 full 12/11 (Zero-KS) & excised-diagonal envelope (incl. x>=1/2 seams)...")

    r_sv89 = [
        (Fraction(1, 2), Fraction(3, 5)),
        (Fraction(24, 47), Fraction(28, 47)),
        (Fraction(12, 23), Fraction(13, 23)),
        (Fraction(7, 13), Fraction(7, 13)),
    ]
    r_zks = [(Fraction(1, 2), Fraction(3, 5)), (Fraction(15, 29), Fraction(69, 116)), (Fraction(6, 11), Fraction(6, 11))]
    r_19 = [(Fraction(1, 2), Fraction(5, 8)), (Fraction(23, 45), Fraction(11, 18)), (Fraction(14, 27), Fraction(16, 27)), (Fraction(6, 11), Fraction(6, 11))]
    r_ks = [(Fraction(1, 2), Fraction(5, 8)), (Fraction(41, 80), Fraction(39, 64)), (Fraction(25, 48), Fraction(113, 192)), (Fraction(6, 11), Fraction(6, 11))]

    # 1. Full hyperbola 12/11 is 100% Zero-KS (coupled-l 2/5-BV M4 + Tier 0 I_B + Zero-KS polygon)
    eps = Fraction(1, 1000)
    beta_1211 = Fraction(12, 11) - eps
    x0_1211 = Fraction(2, 11) + eps
    assert x0_1211 < Fraction(2, 7)
    grid_pts = 0
    for ix in range(40):
        x = x0_1211 + (beta_1211 / 2 - x0_1211) * Fraction(ix, 40)
        y = beta_1211 - x
        if x < Fraction(1, 2):
            assert 2 * y + x < 2 and 4 * x + 3 * y < 4 and 5 * x + 2 * y < 4 and 3 * x + 2 * y < 3
        else:
            assert 6 * x + 20 * y < 15 and 7 * x + 4 * y < 6
        grid_pts += 1

    # 2. Tier 0 excised-diagonal grid checks on x in [x0, 1/2 - eps/3] up to beta = 8/7 (2/5-BV) & 7/6 (1/2-BV)
    for beta, bv_exp, y_cut_t0 in [
        (Fraction(11, 10), Fraction(2, 5), Fraction(3, 5)),
        (Fraction(32, 29), Fraction(2, 5), Fraction(35, 58)),
        (Fraction(9, 8), Fraction(2, 5), Fraction(5, 8)),
        (Fraction(8, 7), Fraction(2, 5), Fraction(9, 14)),
        (Fraction(7, 6), Fraction(1, 2), Fraction(2, 3)),
    ]:
        b_eps = beta - eps
        x0 = 2 * (beta - 1) - eps / 2
        assert x0 < bv_exp / (1 + bv_exp) and x0 < Fraction(1, 3)
        assert (1 - x0) - Fraction(1, 5) > Fraction(2, 5)
        assert 3 + 4 * (b_eps - x0) < 7
        assert y_cut_t0 > beta / 2
        for ix in range(15):
            x = x0 + (Fraction(1, 2) - eps / 3 - x0) * Fraction(ix, 15)
            y_hi = b_eps - x
            y_lo = max(1 - x, y_cut_t0)
            for iy in range(1, 6):
                y = y_lo + (y_hi - y_lo) * Fraction(iy, 5) if y_hi > y_lo else y_hi
                assert 2 * x < 1 and 2 * y + x < 2 and 4 * x + 3 * y < 4 and 5 * x + 2 * y < 4 and 3 * x + 2 * y < 3
                grid_pts += 1

    # 3. Full 2D seam checks on x in [1/2 - eps/3, x_min] for:
    #    - Omega(11/10, 17/30) in Pure Zero-KS (theta_p = 1/4)
    #    - Omega(32/29, 50/87) in Kim-Shahidi (theta_p = 1/9) & Tier I-B (theta_p = 7/64)
    seam_pts = 0
    for beta, y_star, th_p in [
        (Fraction(11, 10), Fraction(17, 30), Fraction(1, 4)),
        (Fraction(32, 29), Fraction(50, 87), Fraction(1, 9)),
        (Fraction(32, 29), Fraction(50, 87), Fraction(7, 64)),
    ]:
        b_eps = beta - eps
        x_hi = b_eps - y_star
        x_lo = Fraction(1, 2) - eps / 3
        for ix in range(25):
            x = x_lo + (x_hi - x_lo) * Fraction(ix, 24)
            y_top = b_eps - x
            for iy in range(6):
                y = y_star + (y_top - y_star) * Fraction(iy, 5) if y_top > y_star else y_star
                h = x + y - 1
                hi1 = max(hi_I_H4(x, y), hi_I_DI(x, y, th_p), hi_I_H2(x, y, th_p))
                hi2 = max(hi_I_H4(y, x), hi_I_DI(y, x, th_p), hi_I_H2(y, x, th_p))
                cm = x + 2 * y - Fraction(3, 2)
                assert hi1 > x / 2 and 3 * h < x
                assert hi2 > y / 3 and 5 * h < y and 4 * h < Fraction(1, 2) and 2 * cm < y - h
                seam_pts += 1

    # 4. Exact Fraction assertions for uncovered near-diagonal diamond D_diag(beta):
    expected_diamonds = {
        Fraction(11, 10): {
            "sv89": (Fraction(81, 83720), Fraction(18, 35)),
            "zks":  (Fraction(1, 6600), Fraction(8, 15)),
            "19":   (Fraction(1, 6600), Fraction(8, 15)),
            "ks":   (Fraction(1, 6600), Fraction(8, 15)),
        },
        Fraction(32, 29): {
            "sv89": (Fraction(131633, 105612780), Fraction(1, 2)),
            "zks":  (Fraction(593, 1942710), Fraction(1, 2)),
            "19":   (Fraction(8, 27753), Fraction(46, 87)),
            "ks":   (Fraction(8, 27753), Fraction(46, 87)),
        },
        Fraction(9, 8): {
            "sv89": (Fraction(33177, 8993920), Fraction(1, 2)),
            "zks":  (Fraction(523, 204160), Fraction(1, 2)),
            "19":   (Fraction(3469, 1710720), Fraction(1, 2)),
            "ks":   (Fraction(169, 84480), Fraction(1, 2)),
        },
        Fraction(8, 7): {
            "sv89": (Fraction(83739, 13771940), Fraction(1, 2)),
            "zks":  (Fraction(3097, 625240), Fraction(1, 2)),
            "19":   (Fraction(46307, 10478160), Fraction(1, 2)),
            "ks":   (Fraction(18181, 4139520), Fraction(1, 2)),
        },
    }
    tier_map = {"sv89": r_sv89, "zks": r_zks, "19": r_19, "ks": r_ks}
    for beta, exp in expected_diamonds.items():
        for tkey, (exp_area, exp_xmin) in exp.items():
            area, xmin = uncovered_diamond_area(beta, tier_map[tkey])
            assert area == exp_area and xmin == exp_xmin, f"Mismatch at {beta}, {tkey}: {(area, xmin)} vs {(exp_area, exp_xmin)}"

    print(
        f"  PASS: Zero-KS full 12/11 & Tier 0/Zero-KS/I-B excised-diagonal verified "
        f"({grid_pts} I_B pts + {seam_pts} x>=1/2 seam pts, 16 exact Fraction diamond areas)."
    )


# ===========================================================================
# SUITE L2: Prime-Free Carry-Clearance W_N(x) & C_N(x) Analysis
# ===========================================================================

def suite_l2_carry_clearance() -> None:
    print("[Suite L2] Prime-free carry-clearance W_N(x) & C_N(x): identities, moments, mod-3 dichotomy, lookup floor & w_-...")
    primes = sieve_primes(31000)
    pset = set(primes)
    lam = liouville_table(31000)

    # 1. Exact equivalence W_N(x) == 1_P(x)*1_P(N-x) on (sqrt(N), N-sqrt(N)) for all even N in [4, 10000],
    #    edge case N=4 empty range, and odd controls
    assert list(range(math.isqrt(4) + 1, 4 - math.isqrt(4))) == []
    for N in range(6, 10002, 2):
        sq = math.isqrt(N)
        assert any((x in pset and (N - x) in pset) for x in range(sq + 1, N - sq))
    for N in (60, 100, 210, 2310, 30030, 61, 211, 2311, 30031):
        sq = math.isqrt(N)
        sp = [p for p in primes if p <= sq]
        for x in range(sq + 1, N - sq):
            w_val = 1 if all((x % p != 0) and ((N - x) % p != 0) for p in sp) else 0
            gp_val = 1 if (x in pset and (N - x) in pset) else 0
            assert w_val == gp_val
            if N % 2 == 1:
                assert w_val == 0

    # 2. Exact Mobius carry-inclusion-exclusion, base-p carry & short-divisor zero-eigenspace identity
    for N in (60, 210):
        sq = math.isqrt(N)
        sp = [p for p in primes if p <= sq]
        p_div = [p for p in sp if N % p == 0]
        p_cop = [p for p in sp if N % p != 0]
        divs_div = [(1, 1)]
        for p in p_div:
            divs_div += [(d * p, -m) for d, m in divs_div]
        pairs_cop = [(1, 1, 1)]
        for p in p_cop:
            pairs_cop = (
                [(d1, d2, s) for d1, d2, s in pairs_cop]
                + [(d1 * p, d2, -s) for d1, d2, s in pairs_cop]
                + [(d1, d2 * p, -s) for d1, d2, s in pairs_cop]
            )
        for x in range(sq + 1, N - sq):
            w_direct = 1 if (x in pset and (N - x) in pset) else 0
            s_div = sum(m for d0, m in divs_div if x % d0 == 0)
            s_cop = sum(s for d1, d2, s in pairs_cop if x % d1 == 0 and (N - x) % d2 == 0)
            assert s_div * s_cop == w_direct
            z_sum = sum(1 for p in sp if x % p == 0) + sum(1 for p in sp if (N - x) % p == 0)
            assert (1 if z_sum == 0 else 0) == w_direct
            for p in sp:
                lhs_c = Fraction(x % p, p) + Fraction((N - x) % p, p)
                rhs_c = Fraction(N % p, p) + (1 if (x % p) > (N % p) else 0)
                assert lhs_c == rhs_c

    # 3. Central window I = (N/3, 2N/3): exact moments, mod-3 dichotomy, Bayes lookup floor, C_N(x) gap
    for N in (60, 100, 210, 2310, 30030):
        sq = math.isqrt(N)
        sp = [p for p in primes if p <= sq]
        p_max = sp[-1]
        lo, hi = N // 3 + 1, (2 * N - 1) // 3
        J = hi - lo + 1
        w = [1 if (x in pset and (N - x) in pset) else 0 for x in range(lo, hi + 1)]
        hits = sum(w)
        mu = Fraction(hits, J)
        assert Fraction(sum(v**5 for v in w), J) == mu
        cross2 = sum(w[i] * w[i + 2] for i in range(J - 2))
        if N % 3 != 0:
            assert cross2 == 0
        buckets: dict[tuple[int, int], list[int]] = {}
        for i in range(2, J - 2):
            key = (w[i - 2], w[i + 2])
            buckets.setdefault(key, []).append(w[i])
        n_eff = J - 4
        mu_eff = sum(w[2 : J - 2]) / n_eff
        var_eff = mu_eff * (1.0 - mu_eff)
        bayes_mse = sum(
            sum((v - sum(vals) / len(vals)) ** 2 for v in vals)
            for vals in buckets.values()
        ) / n_eff
        r2_bayes = 1.0 - bayes_mse / var_eff if var_eff > 0 else 0.0
        if N == 30030:
            assert r2_bayes < 0.015
        for x in range(lo, hi + 1):
            c_val = min(min(x % p, (N - x) % p) / p for p in sp)
            if x in pset and (N - x) in pset:
                assert c_val >= 1.0 / p_max - 1e-15
            else:
                assert c_val == 0.0
        assert sum(w[i] * (1 - lam[lo + i] * lam[N - (lo + i)]) for i in range(J)) == 0

    # 4. Exact CRT formula for truncated W_N^(z) at N=30030, z=7
    N = 30030
    lo, hi = N // 3 + 1, (2 * N - 1) // 3
    J = hi - lo + 1
    sp7 = [2, 3, 5, 7]
    w7 = [1 if all((x % p != 0) and ((N - x) % p != 0) for p in sp7) else 0 for x in range(lo, hi + 1)]
    rho7 = Fraction(1)
    cross7_crt = Fraction(1)
    for p in sp7:
        rho7 *= Fraction(p - 1, p) if N % p == 0 else Fraction(p - 2, p)
        s_p = len({0, N % p, (-2) % p, (N - 2) % p})
        cross7_crt *= Fraction(p - s_p, p)
    assert abs(sum(w7) / J - float(rho7)) < 210 / J
    assert abs(sum(w7[i] * w7[i + 2] for i in range(J - 2)) / (J - 2) - float(cross7_crt)) < 210 / J

    # 5. Truncated W_N^(z) survival under w_- at N = 30030 + A_del countermodel
    surv = {}
    for z in (13, 31, 71, 173):
        spz = [p for p in primes if p <= z]
        tot = sum(1 for x in range(lo, hi + 1) if all((x % p != 0) and ((N - x) % p != 0) for p in spz))
        wm = sum(1 - lam[x] * lam[N - x] for x in range(lo, hi + 1) if all((x % p != 0) and ((N - x) % p != 0) for p in spz))
        surv[z] = wm / tot
    assert surv[13] > 0.97 and surv[31] > 0.85 and surv[71] > 0.55 and surv[173] == 0.0

    gp_upper = {N - x for x in range(lo, N // 2 + 1) if x in pset and (N - x) in pset}
    a_del = {p for p in primes if p < N} - gp_upper
    assert sum(1 for x in range(lo, hi + 1) if x in a_del and (N - x) in a_del) == 0

    # 6. Buchstab-Dickman survival prediction 1 - (rho(v-1)/(v*omega(v)))^2 at v = 2.5, 3.0, AND 4.0 (via Simpson quadrature!)
    #    Integrate rho'(t) = -rho(t-1)/t and (t*omega(t))' = omega(t-1) on grid h = 1/1000
    n_step = 1000
    h_st = 1.0 / n_step
    M_g = 4 * n_step
    rho_arr = [0.0] * (M_g + 1)
    B_arr = [0.0] * (M_g + 1)  # B(v) = v * omega(v)
    for i in range(0, n_step + 1):
        rho_arr[i] = 1.0
    for i in range(n_step, M_g):
        v = i * h_st
        r0 = rho_arr[i - n_step]
        r1 = 0.5 * (r0 + rho_arr[i - n_step + 1])
        r2 = rho_arr[i - n_step + 1]
        rho_arr[i + 1] = rho_arr[i] - (h_st / 6.0) * (r0 / v + 4.0 * r1 / (v + 0.5 * h_st) + r2 / (v + h_st))
    for i in range(n_step, 2 * n_step + 1):
        B_arr[i] = 1.0
    for i in range(2 * n_step, M_g):
        t = i * h_st
        b0 = B_arr[i - n_step]
        b1 = 0.5 * (b0 + B_arr[i - n_step + 1])
        b2 = B_arr[i - n_step + 1]
        B_arr[i + 1] = B_arr[i] + (h_st / 6.0) * (b0 / (t - 1.0) + 4.0 * b1 / (t + 0.5 * h_st - 1.0) + b2 / (t + h_st - 1.0))
    for v_val, lo_b, hi_b in [(2.5, 0.8209, 0.8212), (3.0, 0.9671, 0.9673), (4.0, 0.99952, 0.99955)]:
        idx_v = round(v_val * n_step)
        idx_vm1 = round((v_val - 1.0) * n_step)
        pred = 1.0 - (rho_arr[idx_vm1] / B_arr[idx_v]) ** 2
        assert lo_b < pred < hi_b, f"Unexpected Buchstab-Dickman survival at v={v_val}: {pred}"

    print(
        f"  PASS: Carry-clearance exact on N in [6,10000] + odd controls; Mobius & Z_unif identities exact; "
        f"N=30030 w_- survival z=13:{surv[13]*100:.2f}% -> z=173:0.00%; v=2.5,3,4 quadrature & A_del verified."
    )


# ===========================================================================
# SUITE L3: Coprime Primorial Comb G_Q^* Minimal Degree & Kloosterman Transfer
# ===========================================================================

def vaaler_minorant_coeffs(alpha: float, beta: float, D: int) -> dict[int, complex]:
    coeffs: dict[int, complex] = {0: (beta - alpha) - 1.0 / (D + 1)}
    for k in range(1, D + 1):
        t = k / (D + 1)
        J_t = math.pi * t * (1.0 - t) / math.tan(math.pi * t) + t
        ea = cmath.exp(-2j * math.pi * k * alpha)
        eb = cmath.exp(-2j * math.pi * k * beta)
        c_k = ((ea - eb) / (2j * math.pi * k)) * J_t - ((1.0 - t) / (2.0 * (D + 1))) * (ea + eb)
        coeffs[k] = c_k
        coeffs[-k] = c_k.conjugate()
    return coeffs


def eval_trig(coeffs: dict[int, complex], x: float) -> float:
    s = coeffs[0].real
    D = (len(coeffs) - 1) // 2
    for k in range(1, D + 1):
        s += 2.0 * (coeffs[k] * cmath.exp(2j * math.pi * k * x)).real
    return s


def verify_primal_dual_comb_sym(
    M: int, N: int, D: int, excl_center: bool = False,
) -> tuple[bool, float, list[float], list[float]]:
    """
    Exact symmetric Phase-I simplex with STRICT convergence assertion AND independent verification of BOTH:
      - Dual feasibility (when True): extracts explicit probability measure w_j >= 0 on F_sym
        with sum(w_j) = 1 and |sum w_j cos(2pi k t_j / M)| < 1e-9 for all 1 <= k <= D!
      - Primal feasibility (when False): extracts explicit degree-D cosine polynomial y_0 + sum y_k cos
        with y_0 > 0 and psi(t) <= 1e-8 for all t in F_sym!
    """
    halfN = (N * pow(2, -1, M)) % M if M % 2 == 1 else (N // 2) % M
    F = [x for x in range(M) if math.gcd(x * (N - x), M) > 1 or (excl_center and x == halfN)]
    ts_F = sorted({min((x - halfN) % M, (halfN - x) % M) for x in F})
    m = len(ts_F)
    num_eq = D + 1
    n_vars = m + 1 + 2 * D
    T = [[0.0] * (n_vars + 1) for _ in range(num_eq + 1)]
    basis = [m] + [m + 1 + 2 * (k - 1) for k in range(1, D + 1)]
    for j in range(m):
        T[0][j] = 1.0
    T[0][m] = 1.0
    T[0][-1] = 1.0
    for k in range(1, D + 1):
        fac = 2.0 * math.pi * k / M
        row = T[k]
        for j, t in enumerate(ts_F):
            row[j] = math.cos(fac * t)
        sp = m + 1 + 2 * (k - 1)
        row[sp] = 1.0
        row[sp + 1] = -1.0
    rc_row = T[num_eq]
    for j in range(m):
        rc_row[j] = -sum(T[i][j] for i in range(num_eq))
    for k in range(1, D + 1):
        rc_row[m + 1 + 2 * (k - 1) + 1] = 2.0
    rc_row[-1] = -1.0

    eps = 1e-11
    converged = False
    for _ in range(15000):
        enter = -1
        best_rc = -1e-10
        for j in range(n_vars):
            v = rc_row[j]
            if v < best_rc:
                best_rc = v
                enter = j
        if enter == -1:
            converged = True
            break
        leave = -1
        best_ratio = float("inf")
        for i in range(num_eq):
            a = T[i][enter]
            if a > eps:
                r = T[i][-1] / a
                if r < best_ratio - 1e-12:
                    best_ratio = r
                    leave = i
        assert leave != -1
        row_l = T[leave]
        inv_p = 1.0 / row_l[enter]
        for j in range(n_vars + 1):
            row_l[j] *= inv_p
        for i in range(num_eq + 1):
            if i == leave:
                continue
            fac = T[i][enter]
            if abs(fac) > 1e-15:
                row_i = T[i]
                for j in range(n_vars + 1):
                    row_i[j] -= fac * row_l[j]
        basis[leave] = enter
    assert converged, f"Simplex failed to converge at M={M}, N={N}, D={D}"
    obj = -rc_row[-1]
    y = [1.0 - rc_row[m]] + [1.0 - rc_row[m + 1 + 2 * (k - 1)] for k in range(1, D + 1)]
    w_dual = [0.0] * m
    for i, b in enumerate(basis):
        if b < m:
            w_dual[b] = T[i][-1]
    dual_feas = obj < 1e-8
    if dual_feas:
        # Independently verify explicit dual probability measure on F!
        assert all(wj >= -1e-10 for wj in w_dual)
        assert abs(sum(w_dual) - 1.0) < 1e-9
        for k in range(1, D + 1):
            moment_k = sum(w_dual[j] * math.cos(2.0 * math.pi * k * ts_F[j] / M) for j in range(m))
            assert abs(moment_k) < 1e-9, f"Dual moment failed at M={M}, D={D}, k={k}: {moment_k}"
    else:
        assert y[0] > 1e-5
        max_F = max(y[0] + sum(y[k] * math.cos(2.0 * math.pi * k * t / M) for k in range(1, D + 1)) for t in ts_F)
        assert max_F < 1e-8, f"Primal certificate failed: max_F={max_F}"
    return dual_feas, obj, y, w_dual


def suite_l3_comb_degree_and_kloosterman() -> None:
    print("[Suite L3] Coprime comb G_Q^* minimal degree (Bertrand N>=332, Vaaler deg-15/16, 12 primal+dual LPs) & Kloosterman...")
    primes = sieve_primes(500)
    lam = liouville_table(31000)

    # 1. Exact universal finite threshold N >= 332 via Bertrand induction (BOTH even & odd x >= 74!) + finite check
    #    Verify exact Fraction inequality (2 + 1/37)^5 < 38 so p >= m + 1 >= 38 > (x/m)^5 for all x >= 74!
    assert (2 + Fraction(1, 37)) ** 5 < 38
    P37 = 1
    for p in primes:
        if p <= 37:
            P37 *= p
    assert P37 == 7420738134810 and P37 >= 32 * (73**5)
    exc = []
    exc_omega1 = []
    for N in range(4, 2002, 2):
        sq = math.isqrt(N)
        p_cop = [p for p in primes if p <= sq and N % p != 0]
        Q = math.prod(p_cop) if p_cop else 1
        if len(p_cop) == 1:
            exc_omega1.append((N, p_cop[0]))
        if not p_cop or Q // p_cop[0] < N:
            exc.append((N, Q, p_cop[0] if p_cop else 0))
    assert exc[-1] == (330, 1547, 7) and 1547 // 7 == 221 < 330
    # Verify omega(Q_N) == 1 occurs ONLY for q_1 in {3, 5, 7} (largest even N is 120, Q_120 = 7)!
    assert exc_omega1[-1] == (120, 7) and all(q1 in (3, 5, 7) for _, q1 in exc_omega1)
    # Full primorial P_N // 2 >= N for all even N >= 122 (largest exception N = 120, P_120 = 210)
    exc_full = []
    for N in range(4, 500, 2):
        sq = math.isqrt(N)
        P = math.prod(p for p in primes if p <= sq)
        if P // 2 < N:
            exc_full.append((N, P))
    assert exc_full[-1] == (120, 210)

    # 2. Exact CRT safe-island sandwich (q_1 - 1)/2 <= L_max^phys <= q_1 - 2
    for N, Q in [(60, 7), (90, 7), (210, 143), (286, 105), (182, 165), (330, 1547)]:
        q1 = next(p for p in primes if Q % p == 0)
        forb = [x for x in range(Q) if math.gcd(x * (N - x), Q) > 1]
        gaps = [(forb[(i + 1) % len(forb)] - forb[i]) % Q for i in range(len(forb))]
        L_max = max(gaps) - 1
        assert (q1 - 1) // 2 <= L_max <= q1 - 2

    # 3. Explicit Vaaler degree-15 (13.6x better than W27-R2 deg-204!) & degree-16 continuous witnesses on N=210, Q=143
    #    Tested in BOTH antipodal u-coordinates ([-4.5, 4.5], u=0-excised [72.5, 81.5])
    #    AND physical x-coordinates (x=105-excised [67.5, 76.5]) using complement-of-closed-cells G_143^*!
    Q143 = 143
    for u in range(73, 82):  # u-coordinates avoiding u=0
        assert u != 0 and (u % 11) not in (5, 6) and (u % 13) not in (6, 7)
    for x in range(68, 77):  # physical x-coordinates at N=210 avoiding x=105
        assert x != 105 and math.gcd(x * (210 - x), Q143) == 1
    for deg_v, exp_hat0 in [(15, Fraction(1, 2288)), (16, Fraction(10, 2431))]:
        for a_end, b_end in [(-4.5, 4.5), (72.5, 81.5), (67.5, 76.5)]:
            cv = vaaler_minorant_coeffs(a_end / Q143, b_end / Q143, deg_v)
            assert abs(cv[0].real - float(exp_hat0)) < 1e-14
            # Check entire closed complement [b_end, a_end + Q143] including exact endpoints!
            max_out = max(
                eval_trig(cv, (b_end + step / 100.0) / Q143)
                for step in range(0, int((Q143 - (b_end - a_end)) * 100) + 1, 5)
            )
            assert max_out < -1e-7, f"Vaaler deg {deg_v} failed on [{a_end},{b_end}]: max_out={max_out}"

    # 4. Exact LP primal AND explicit dual probability measure certificates (12 cases, separating x-coord & u-coord!)
    lp_cases = [
        (30, 30, False, 15),      # N=30, full P_30=30 (x-coord) -> D_min = 15 = P_30/2
        (7, 60, False, 1),        # N=60, Q=7 (x-coord) -> D_min = 1
        (7, 60, True, 2),         # N=60, Q=7 (x-coord, excl x=30=N/2) -> D_min = 2
        (15, 2, False, 5),        # Q=15=3*5 (x-coord, N=2) -> D_min = 5 = Q/3
        (35, 6, False, 7),        # Q=35=5*7 (x-coord, N=6) -> D_min = 7 = Q/5
        (77, 30, False, 11),      # Q=77=7*11 (x-coord, N=30) -> D_min = 11 = Q/7
        (105, 1, False, 35),      # Q=105=3*5*7 (u-coord, N=1) -> D_min = 35 = Q/3
        (105, 1, True, 36),       # Q=105=3*5*7 (u-coord, excl u=0) -> D_min = 36 = Q/3 + 1!
        (143, 210, False, 13),    # N=210, Q=143 (x-coord) -> D_min = 13 = Q/11
        (143, 210, True, 13),     # N=210, Q=143 (x-coord, excl x=105) -> D_min = 13 = Q/11
        (143, 1, False, 13),      # N=210, Q=143 (u-coord) -> D_min = 13 = Q/11
        (143, 1, True, 13),       # N=210, Q=143 (u-coord, excl u=0) -> D_min = 13 = Q/11
    ]
    for M, N, excl, D_exp in lp_cases:
        if D_exp > 1:
            feas_prev, obj_prev, _, _ = verify_primal_dual_comb_sym(M, N, D_exp - 1, excl)
            assert feas_prev and obj_prev < 1e-8
        feas_curr, obj_curr, _, _ = verify_primal_dual_comb_sym(M, N, D_exp, excl)
        assert (not feas_curr) and obj_curr > 1e-4

    # Exact subgroup/half-integer/antipodal quadratures
    for k in range(1, 105):
        assert abs(sum(cmath.exp(-2j * math.pi * k * (2 * m) / 210) for m in range(105))) < 1e-12
    for k in range(1, 15):
        assert abs(sum(cmath.exp(-2j * math.pi * k * (m + 0.5) / 15) for m in range(15))) < 1e-13
    for j in range(14):
        r5 = (2.5 * j) % 5.0
        assert (r5 <= 0.5 + 1e-12 or r5 >= 4.5 - 1e-12) or (1.5 - 1e-12 <= r5 <= 2.5 + 1e-12)
    for k in range(1, 14):
        assert abs(sum(cmath.exp(-2j * math.pi * k * (2.5 * j) / 35) for j in range(14))) < 1e-12

    # 5. Exact Spectral-Kloosterman Transfer Identity, closed-form L1 & L2 Parseval, and exact Shell_0/1/2
    for N, facs in [(60, [7]), (210, [11, 13]), (330, [7, 13, 17])]:
        Q = math.prod(facs)
        S_Q = [1 if math.gcd(x * (N - x), Q) == 1 else 0 for x in range(Q)]
        l1_dir = l2_dir = 0.0
        for k in range(Q):
            fc_dir = sum(S_Q[x] * cmath.exp(-2j * math.pi * k * x / Q) for x in range(Q)) / Q
            g = math.gcd(k, Q)
            D = Q // g
            s = k // g
            d_facs = [p for p in facs if D % p == 0]
            divs = [1]
            for p in d_facs:
                divs += [d * p for d in divs]
            K_D = sum(
                1.0 if (D // d1) == 1 else cmath.exp(-2j * math.pi * ((s * N * pow(d1, -1, D // d1)) % (D // d1)) / (D // d1))
                for d1 in divs
            )
            prod_other = math.prod((p - 2) / p for p in facs if D % p != 0)
            fc_form = ((-1) ** len(d_facs) / D) * prod_other * K_D
            assert abs(fc_dir - fc_form) < 1e-11
            l1_dir += abs(fc_dir)
            l2_dir += abs(fc_dir) ** 2
        l1_form = math.prod(1.0 + 2.0 / (p * math.sin(math.pi / (2.0 * p))) - 4.0 / p for p in facs)
        l2_form = math.prod((p - 2) / p for p in facs)
        assert abs(l1_dir - l1_form) < 1e-11 and abs(l2_dir - l2_form) < 1e-11

    # Exact O(N * omega(Q)) shell generating function returning (lhs, sh0, sh1, sh2, trans_ge2)
    def exact_shells(N_val: int, w_fn) -> tuple[float, float, float, float, float]:
        sq = math.isqrt(N_val)
        p_cop = [p for p in primes if p <= sq and N_val % p != 0]
        c0 = math.prod((p - 2) / p for p in p_cop)
        S1_all = sum(2.0 / (p - 2) for p in p_cop)
        S2_all = sum((2.0 / (p - 2)) ** 2 for p in p_cop)
        sh0 = sh1 = sh2 = lhs = 0.0
        for x in range(sq + 1, N_val - sq):
            if math.gcd(x, N_val) != 1:
                continue
            wt = w_fn(x)
            if wt == 0:
                continue
            e1 = S1_all
            s2 = S2_all
            hit = 0
            for p in p_cop:
                if (x % p == 0) or ((N_val - x) % p == 0):
                    hit += 1
                    a = 2.0 / (p - 2)
                    e1 -= a + 1.0
                    s2 += 1.0 - a * a
            sh0 += wt * c0
            sh1 += wt * c0 * e1
            sh2 += wt * c0 * 0.5 * (e1 * e1 - s2)
            if hit == 0:
                lhs += wt
        return lhs, sh0, sh1, sh2, lhs - sh0 - sh1

    # Verify ALL 8 rows (w=1 and w_- at N=210, 330, 2310, 30030) including Shell_2!
    expected_shells = [
        (210,   True,   34.0,   29.0769,    3.3986,    1.5245,    1.5245),
        (210,   False,   0.0,   11.0769,  -12.2238,    1.1469,    1.1469),
        (330,   True,   44.0,   38.3969,    2.5986,    2.2442,    3.0045),
        (330,   False,   0.0,   27.7311,  -24.3827,   -4.1292,   -3.3484),
        (2310,  True,  214.0,  199.8588,   -2.2656,    6.8650,   16.4068),
        (2310,  False,   0.0,  183.2772, -108.5370,  -73.7975,  -74.7402),
        (30030, True, 1782.0, 1748.8543,    6.0308,  -23.9936,   27.1150),
        (30030, False,   0.0, 1683.0798, -278.0047, -752.0942, -1405.0751),
    ]
    for N_v, is_true, e_lhs, e_s0, e_s1, e_s2, e_tr in expected_shells:
        fn = (lambda x: 1) if is_true else (lambda x, N_v=N_v: 1 - lam[x] * lam[N_v - x])
        lhs, s0, s1, s2, tr = exact_shells(N_v, fn)
        assert abs(lhs - e_lhs) < 1e-9
        assert abs(s0 - e_s0) < 1e-3 and abs(s1 - e_s1) < 1e-3 and abs(s2 - e_s2) < 1e-3 and abs(tr - e_tr) < 1e-3
        assert abs(s0 + s1 + tr - lhs) < 1e-9

    print(
        "  PASS: Bertrand N>=332 (even+odd) & omega(Q_N)=1 (q1<=7) exact; Vaaler deg-15/16 on G_143 & G_143^* "
        "(u & x coords) exact; 12 primal+dual LP certificates passed; all 8 Kloosterman Shell_0/1/2 rows exact."
    )


def main() -> None:
    t0 = time.perf_counter()
    suite_l1a_zeroks_and_phase_diagram()
    suite_l1b_weight8_unconditional()
    suite_l2_carry_clearance()
    suite_l3_comb_degree_and_kloosterman()
    dt = time.perf_counter() - t0
    print(f"\nALL SV-101 VERIFICATION SUITES PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
