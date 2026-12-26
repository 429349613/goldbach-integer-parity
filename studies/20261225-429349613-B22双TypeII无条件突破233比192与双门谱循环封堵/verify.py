#!/usr/bin/env python3
"""SV-76 numerical kernel samples, exponent models and exact finite counterexamples.
No estimate for all smooth weights or all twists follows from these tests.
"""
from pathlib import Path
import runpy
from fractions import Fraction as F
import cmath
import math

THETA_KS = F(7, 64)
MODEL = runpy.run_path(str(Path(__file__).resolve().parents[2] /
                           'certificates' / 'finite' / 'geometry' / 'spectral.py'))
s2_exact = MODEL['s2_exact']


def cgamma(z: complex) -> complex:
    p = [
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
    if z.real < 0.5:
        return cmath.pi / (cmath.sin(cmath.pi * z) * cgamma(1.0 - z))
    z -= 1.0
    x = complex(p[0], 0.0)
    for i in range(1, 9):
        x += p[i] / (z + i)
    t = z + 7.5
    return cmath.sqrt(2.0 * cmath.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


def bessel_j_series(nu: complex, x: float) -> complex:
    hx = 0.5 * x
    nq = -(hx * hx)
    term = (hx ** nu) / cgamma(nu + 1.0)
    tot = term
    for k in range(1, 130):
        term *= nq / (k * (nu + k))
        tot += term
        if k > 10 and abs(term) < 1e-16 * max(1.0, abs(tot)):
            break
    return tot


def bessel_j_hankel(nu: complex, x: float) -> complex:
    mu = 4.0 * nu * nu
    p_sum, q_sum, prod, prev = 1.0 + 0j, 0j, 1.0 + 0j, float("inf")
    for m in range(1, 25):
        nxt = prod * (mu - (2 * m - 1) ** 2) / (m * 8.0 * x)
        if m >= 3 and abs(nxt) > prev:
            break
        prod, prev = nxt, abs(nxt)
        if m % 2 == 1:
            q_sum += (1.0 if ((m - 1) // 2) % 2 == 0 else -1.0) * prod
        else:
            p_sum += (1.0 if (m // 2) % 2 == 0 else -1.0) * prod
    chi = x - (0.5 * nu + 0.25) * math.pi
    return math.sqrt(2.0 / (math.pi * x)) * (p_sum * cmath.cos(chi) - q_sum * cmath.sin(chi))


def bessel_j(nu: complex, x: float) -> complex:
    return bessel_j_series(nu, x) if x <= 14.5 else bessel_j_hankel(nu, x)


def h_test(t: complex) -> complex:
    return (t * t + 0.25) * cmath.exp(-(t * t))


def phi_plus(x: float, shift_im: float = 0.0, r_max: float = 6.0, n_steps: int = 320) -> complex:
    dr = (2.0 * r_max) / n_steps
    tot = 0j
    for k in range(n_steps + 1):
        r = complex(-r_max + k * dr, shift_im)
        wt = 0.5 if k in (0, n_steps) else 1.0
        tot += wt * bessel_j(2j * r, x) * r * h_test(r) / cmath.cosh(math.pi * r)
    return (2j / math.pi) * tot * dr


# =============================================================================
# SUITE 1: LEMMA S1 PURE-MAASS KUZNETSOV-WEIL & HOLOMORPHIC BLOWUP EXPOSURE
# =============================================================================
def suite1_lemma_s1():
    print("[1/5] Lemma S1 pure-Maass Kuznetsov-Weil kernel Phi_+(x) & Petersson blowup check...")
    assert h_test(0.0).real == 0.25
    assert h_test(1j * 7.0 / 64.0).real > 0.24
    assert abs(h_test(0.5j)) < 1e-15
    max_x2 = max_xh = 0.0
    for x in (0.05, 0.2, 1.0, 4.0, 25.0):
        v0 = phi_plus(x, 0.0)
        assert abs(v0.imag) < 1e-9
        val = v0.real
        if x <= 4.0:
            vs = phi_plus(x, -1.0)
            assert abs(v0 - vs) < 1e-9
        if x <= 1.0:
            max_x2 = max(max_x2, abs(val) / (x * x))
        if x >= 1.0:
            max_xh = max(max_xh, abs(val) * math.sqrt(x))
    assert max_x2 < 0.25 and max_xh < 0.70
    # Shift to -2i. The simple pole at -3i/2 contributes 12 exp(9/4) J_3(x)/pi.
    for x in (.01, .05, .2, 1.0):
        real_axis = phi_plus(x, 0, 7, 800)
        residue = 12 * math.exp(9/4) * bessel_j_series(3, x) / math.pi
        assert abs(real_axis - phi_plus(x, -2, 7, 800) - residue) < 1e-9
        if x == .01:
            assert .75 < real_axis.real/x**3 < .76
    h12 = h_test(1j * 5.5).real
    assert h12 < -4.0e14
    print(f"  PASS (Im=-1 and Im=-2 plus residue, sampled discrepancy <1e-9; sampled max ratios {max_x2:.4f}, {max_xh:.4f}; h(11i/2)={h12:.2e})")


# =============================================================================
# SUITE 2: S2 EXPONENT MODEL (233/192 & r>=3 THRESHOLDS, GRAM-SCHMIDT G_f^{-1}, SCOPE)
# =============================================================================
def invert_4x4(M):
    n = 4
    A = [list(map(float, row)) + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        A[col] = [x / d for x in A[col]]
        for r in range(n):
            if r != col:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def suite2_theorem_s2():
    print("[2/5] S2 exponent model and four sample oldform matrices...")
    MODEL['check_s2']()
    # 2D. Floating-point corner checks on the pentadiagonal Gram-Schmidt oldform matrix G_f^{-1} for L = p^3 under extreme Kim-Sarnak
    for p in (2, 5, 11, 29):
        lam = p ** float(THETA_KS)
        r_p = lam / (math.sqrt(p) * (1.0 + 1.0 / p))
        c_p = (lam / math.sqrt(p)) * r_p - 1.0 / p
        t_p = (lam / math.sqrt(p)) * c_p - r_p / p
        G = [
            [1.0, r_p, c_p, t_p],
            [r_p, 1.0, r_p, c_p],
            [c_p, r_p, 1.0, r_p],
            [t_p, c_p, r_p, 1.0],
        ]
        Ginv = invert_4x4(G)
        assert abs(Ginv[0][3]) < 1e-13 and abs(Ginv[3][0]) < 1e-13
    # Test the supplied d and g1 exponents. Their derivation is separate.
    assert F(-3, 2) < -1 and F(-151, 128) < -1 and F(-151, 256) < F(-1, 2)
    print("  PASS (inverse Gram corners <1e-13; inequalities on supplied exponents)")


def suite3_theorem_s3_and_case_c2():
    print("[3/5] S3 model, resonance ratios, Case C2 constant comparison")
    ratios = MODEL['check_s3']()
    def poisson_modes(u1, u1p, H, R, t_j, n0):
        a = u1p / u1
        x = n0 / (R * H * u1)
        A_g = 1.0 + a * a
        h0 = (n0 * pow(u1p, -1, u1)) % u1
        modes = {}
        for r in range(-10, 11):
            xi_r = R * (r * (H / u1) - t_j * (u1 - u1p) / u1)
            modes[r] = ((R * H / u1) * cmath.exp(-2j * math.pi * r * h0 / u1)
                        * cmath.exp(-2j * math.pi * t_j * n0 / (H * u1))
                        * (1.0 / math.sqrt(A_g))
                        * cmath.exp(-math.pi * (x * x + xi_r * xi_r) / A_g + 2j * math.pi * a * x * xi_r / A_g))
        return modes

    bad_modes = poisson_modes(53, 105, 52.0, 8.0, 1.0, 17)
    assert abs(bad_modes[-1]) > 1.0 and abs(bad_modes[0]) < 1e-15
    for scale, expected in zip((10, 1, .1, .01), ratios, strict=True):
        pm = poisson_modes(101, 102, 101.0, scale, 2.0, 19)
        ratio = abs(pm[-1]) / abs(pm[0])
        assert math.isclose(ratio, expected, rel_tol=1e-12, abs_tol=0.0)
        assert max(abs(pm[r]) for r in pm if r) == abs(pm[-1])
    assert F(4, 3) < F(97, 64) < F(13, 8)
    print(f"  PASS (resonant ratio={abs(bad_modes[-1])/abs(bad_modes[0]):.2e}; "
          "W=H does not suppress the mode; 97/64 is a comparison only)")


def suite4_door_f1_conservation():
    print("[4/5] F1 cusp matrix examples and delta_0 thresholds...")
    # Direct integer SL_2(Z) verification of Gamma_0(Q) cusp-(inf, 1/u1) scaling matrix sigma_{1/u1}
    checks = 0
    for u1, u1p in [(3, 5), (5, 7), (7, 11), (11, 13)]:
        Q = u1 * u1p
        for d in range(1, Q):
            if math.gcd(d, Q) != 1:
                continue
            for c in (1, 2):
                if math.gcd(d, c * Q) != 1:
                    continue
                # Solve a*d - b*c*Q = 1 in Z
                a = pow(d, -1, c * Q)
                b = (a * d - 1) // (c * Q)
                assert a * d - b * c * Q == 1
                q1 = c * u1p + d
                assert math.gcd(q1, u1p) == 1
                A_scaled = a + b * u1  # top-left entry / sqrt(u1') = A_scaled * sqrt(u1')
                # Exact cusp Kloosterman congruence: A_scaled * d == 1 (mod q1*u1)
                # (a + b*u1)*d = a*d + b*d*u1 = 1 + b*c*u1*u1p + b*d*u1 = 1 + b*u1*(c*u1p + d) = 1 + b*u1*q1!
                assert (A_scaled * d - 1) % (q1 * u1) == 0
                # Exact Atkin-Lehner W_{u1'} matrix satisfies u1' * A' * D' == 1 mod (q1 * u1):
                x0 = pow(u1p, -1, u1)
                y0 = (u1p * x0 - 1) // u1
                # gamma * W_{u1'} has bottom-left = (c*Q*u1p*x0 + d*Q) / sqrt(u1') = Q * (c*u1p*x0 + d) / sqrt(u1')
                # and bottom-right = (c*Q*y0 + d*u1p) / sqrt(u1') = u1p*(c*u1*y0 + d) / sqrt(u1')
                A_al = a * u1p * x0 + b * Q
                D_al = c * u1 * y0 + d  # scaled by sqrt(u1')
                q1_al = c * u1p * x0 + d
                # Check A_al * (u1p * D_al) - B_al * Q * q1_al == u1p (det = 1 after /u1p):
                B_al = a * y0 + b * u1p
                assert A_al * (u1p * D_al) - B_al * (Q * q1_al) == u1p
                assert ((A_al // u1p) * u1p * D_al - 1) % (q1_al * u1) == 0
                checks += 1
    assert checks == 318
    assert F(1, 2) + 3 * THETA_KS == F(53, 64)
    assert F(1, 2) + F(3, 2) * THETA_KS == F(85, 128)
    print(f"  PASS ({checks} exact SL_2(Z) cusp-(inf,1/u1) & W_{{u1'}} matrix identities; supplied 4/3 delta_0 thresholds: 53/64 -> 85/128)")


# =============================================================================
# SUITE 5: DOOR F2 HOLISTIC CYCLE-TRACE (F2-A/B/C) & BONAMI-BECKNER U4 (8/5<13/8)
# =============================================================================
def suite5_door_f2_and_u4():
    print("[5/5] F2 finite traces, Ehrhart polynomial and exponent comparisons")
    MODEL['check_cycles']()
    # Compare the supplied chain. This does not enumerate a partition family.
    chain = [
        F(1, 1), F(16, 15), F(10, 9), F(9, 8), F(7, 6), F(19, 16),
        F(153, 128), F(6, 5), F(11, 9), F(16, 13), F(5, 4), F(4, 3), F(11, 8),
    ]
    for i in range(len(chain) - 1):
        assert chain[i] < chain[i + 1]
    master = lambda eta, k: 1 + eta * k / (2 * (k + 1))
    assert master(F(75, 128), 2) == F(153, 128) and master(F(25, 48), 3) == F(153, 128)
    assert master(F(1, 1), 2) == F(4, 3) and master(F(8, 9), 3) == F(4, 3)
    # Numerical comparison for the proposed U4 step: 8/5 < 13/8
    assert F(8, 5) < F(13, 8)
    print("  PASS (local counterexamples, 13-term chain, master formula, 8/5<13/8)")


if __name__ == "__main__":
    suite1_lemma_s1()
    suite2_theorem_s2()
    suite3_theorem_s3_and_case_c2()
    suite4_door_f1_conservation()
    suite5_door_f2_and_u4()
    print("\nSV-76: 5 finite suites passed. No uniform spectral estimate is certified.")
