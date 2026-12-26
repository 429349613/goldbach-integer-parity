#!/usr/bin/env python3
"""Standalone finite checks for SV-77.

The analytic input estimates, the existence of admissible factorizations and
uniformity in growing residue classes are not certified by these examples.
"""

from __future__ import annotations

import cmath
import math
from itertools import combinations
from fractions import Fraction


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def mobius_liouville_spf(limit: int) -> tuple[list[int], list[int], list[int]]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam, spf


def euler_phi(n: int) -> int:
    res = n
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def tau_divisors(n: int) -> int:
    cnt = 1
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            cnt *= (e + 1)
        d += 1
    if x > 1:
        cnt *= 2
    return cnt


def clo_sum(m: int, b: int, mod: int) -> complex:
    total = 0j
    for x in range(1, mod + 1):
        if math.gcd(x, mod) == 1:
            inv_x = pow(x, -1, mod)
            total += cmath.exp(2j * math.pi * ((m * x + b * inv_x) % mod) / mod)
    return total


# =============================================================================
# SUITE 1: D1 exponent arithmetic for separated coefficients, D2 thresholds
# =============================================================================
def suite1_b22_exact_5_4() -> None:
    print("[Suite 1] D1 arithmetic on a prescribed split, D2 thresholds")

    # 1A. Patch #1: Non-squarefree crash counterexample & s=sq(u1) exact rescue
    u1_bad, u1p_bad, a_bad, m0_bad = 3, 25, 5, 5
    d_bad = math.gcd(u1_bad, u1p_bad)
    del_bad = math.gcd(u1p_bad // d_bad, m0_bad)
    u1pp_bad = (u1p_bad // d_bad) // del_bad
    assert math.gcd(u1pp_bad, a_bad * u1_bad) == 5  # confirms crash when u1' non-sqf

    # Exact s=sq(u1) rescue: s=4, d*=3, delta'=5, u1''=7 => u1=4*3*11=132, u1'=4*3*5*7=420
    s, d_star, delta_p, u1pp = 4, 3, 5, 7
    u1_tilde = 11
    u1 = s * d_star * u1_tilde
    u1p = s * d_star * delta_p * u1pp
    a_tilde = 2
    a = delta_p * a_tilde
    # Pick m0 = s * d_star * delta_p * m0_t with gcd(m0_t, u1pp)=1
    m0_t = 3
    m0 = s * d_star * delta_p * m0_t
    assert math.gcd(u1pp, a * u1) == 1
    # Verify exact q-Poisson identity modulo u1pp * a * u1 for smooth Gaussian weight
    N_val, k_val = 997, 1
    assert math.gcd(N_val, u1 * u1p) == 1
    # Congruence: m0_t * q == a_tilde * u1_tilde (mod u1pp), gcd(q, a*u1)=1
    q0 = (a_tilde * u1_tilde * pow(m0_t, -1, u1pp)) % u1pp
    mod_Q = u1pp * a * u1
    M_scale = 10000.0
    sig = 1100.0
    lhs = 0j
    for q in range(1, 22000):
        if q % u1pp == q0 and math.gcd(q, a * u1) == 1:
            w = math.exp(-((q - M_scale) ** 2) / (2.0 * sig * sig))
            inv_q = pow(q, -1, a * u1)
            lhs += w * cmath.exp(2j * math.pi * ((k_val * N_val * inv_q) % (a * u1)) / (a * u1))
    # Dual Poisson sum with a fixed CRT residue.
    inv_au1_mod_u1pp = pow(a * u1, -1, u1pp)
    inv_u1pp_mod_au1 = pow(u1pp, -1, a * u1)
    # Exact check via CRT over residue classes mod mod_Q
    rhs = 0j
    for mp in range(-60, 61):
        # Gauss-Fourier transform of w(q) e(-mp q / mod_Q)
        xi = mp / mod_Q
        w_hat = sig * math.sqrt(2.0 * math.pi) * math.exp(-2.0 * (math.pi * sig * xi) ** 2) * cmath.exp(-2j * math.pi * xi * M_scale)
        # Complete exponential sum over q mod mod_Q with q == q0 (mod u1pp), (q, a*u1)=1:
        phase_q0 = cmath.exp(2j * math.pi * ((mp * q0 * inv_au1_mod_u1pp) % u1pp) / u1pp)
        # Note q == q0 (mod u1pp) & q == y (mod a*u1) => q == q0*(a*u1)*inv_au1 + y*u1pp*inv_u1pp (mod mod_Q)
        # So e(mp*q/mod_Q) = e(mp*q0*inv_au1/u1pp) * e(mp*y*inv_u1pp/(a*u1))
        # Substitute y = z * u1pp (mod a*u1): mp*y*inv_u1pp/(a*u1) = mp*z/(a*u1), inv_y = inv_z * inv_u1pp
        kl = clo_sum(mp, (k_val * N_val * inv_u1pp_mod_au1) % (a * u1), a * u1)
        rhs += (1.0 / mod_Q) * w_hat * phase_q0 * kl
    err_qpois = abs(lhs - rhs)
    assert err_qpois < 1e-10, f"q-Poisson rescue error too large: {err_qpois}"

    # 1B. Patch #2: Extreme-asymmetric capped delta_u across all (m1,m2) in (0,1)^2, 1 < m1+m2 < 5/4
    def d1_exponents(m1: Fraction, m2: Fraction, du: Fraction) -> dict[str, Fraction]:
        h = m1 + m2 - 1
        u1_e = h + du
        ex_diag = h - u1_e
        ex_k0 = max(u1_e - m2, h - u1_e)
        ex_t1 = Fraction(5, 2) * u1_e - Fraction(1, 2) * h - Fraction(1, 2)
        ex_t2 = Fraction(3, 2) * u1_e - Fraction(1, 2) * h - Fraction(1, 4)
        ex_hol = 2 * u1_e - Fraction(1, 2)
        ex_m0_zero = (3 * m2 - 2 + du) / 2
        v1_e = m1 - u1_e
        ex_cross = (1 - 3 * v1_e) / 2
        return {
            "diag": ex_diag,
            "k0": ex_k0,
            "t1": ex_t1,
            "t2": ex_t2,
            "hol": ex_hol,
            "m0_zero": ex_m0_zero,
            "cross": ex_cross,
            "mprime0": m2 - 1,
        }

    # Verify old uncapped formula fails at (99/100, 11/50)
    m1_cx, m2_cx = Fraction(99, 100), Fraction(11, 50)
    h_cx = m1_cx + m2_cx - 1
    du_old = Fraction(2, 5) * (Fraction(1, 4) - h_cx)
    assert d1_exponents(m1_cx, m2_cx, du_old)["k0"] == Fraction(3, 500) > 0

    # Verify patched delta_u succeeds across full 100-grid triangle
    tested = strict = 0
    for i in range(1, 100):
        for j in range(1, i + 1):
            m1, m2 = Fraction(i, 100), Fraction(j, 100)
            if 1 < m1 + m2 < Fraction(5, 4):
                h = m1 + m2 - 1
                du = min(Fraction(2, 5) * (Fraction(1, 4) - h), (1 - m1) / 2)
                ex = d1_exponents(m1, m2, du)
                assert len(ex) == 8
                worst = max(ex.values())
                assert ex["hol"] <= -3 * du
                strict += ex["hol"] < -3 * du
                phys_sav = -worst / 2
                expected = min(Fraction(1, 5) * (Fraction(5, 4) - m1 - m2), (1 - m1) / 4)
                assert phys_sav == expected and phys_sav > 0, (m1, m2, phys_sav, expected)
                tested += 1
    assert (tested, strict) == (1044, 226)
    assert d1_exponents(m1_cx, m2_cx, (1 - m1_cx) / 2)["hol"] == Fraction(-7, 100)
    m1_2 = Fraction(9, 10)
    old_du = Fraction(2, 5) * (Fraction(5, 4) - m1_2 - m2_cx)
    assert -max(d1_exponents(m1_2, m2_cx, old_du).values()) / 2 == Fraction(3, 125)
    assert -max(d1_exponents(m1_2, m2_cx, (1 - m1_2) / 2).values()) / 2 == Fraction(1, 40)

    # Explicit symmetric witness m1 = m2 = 31/50
    m1_w = m2_w = Fraction(31, 50)
    h_w = Fraction(6, 25)
    du_w = Fraction(1, 250)
    ex_w = d1_exponents(m1_w, m2_w, du_w)
    assert max(ex_w.values()) == Fraction(-1, 250)  # phys saving = +1/500!

    assert d1_exponents(m1_w, m2_w, m1_w / 2 - h_w)["t1"] == Fraction(31, 200)
    components = (Fraction(21, 100), Fraction(21, 100), Fraction(1, 5))
    upper = min((1 + h_w) / 5, (1 + 2 * h_w) / 6)
    assert upper == Fraction(37, 150) and sum(components) == m1_w
    assert all(not h_w < sum(part) < upper for k in (1, 2) for part in combinations(components, k))
    fixed_level = -Fraction(1, 2) + 3 * Fraction(1, 4)
    assert fixed_level == Fraction(1, 4) and fixed_level - 1 == -Fraction(3, 4)

    # 1C. The corrected v1-Poisson density, including the unit constraint.
    exact_pairs = 0
    naive_fails = 0
    for N_t in [12, 30, 60, 210, 420]:
        for q_t in range(2, 50):
            g_q = math.gcd(q_t, N_t)
            q_tilde = q_t // g_q
            # Exact count of v mod q_t with (v, q_t) == 1 and v == 1 (mod q_tilde)
            # In v_1-Poisson: sum_{e | g_q, (e, q_tilde)=1} mu(e) / (e * q_tilde)
            mu_small, _, _ = mobius_liouville_spf(60)
            exact_cnt = sum(1 for v in range(1, q_t + 1) if math.gcd(v, q_t) == 1 and v % q_tilde == 1 % q_tilde)
            exact_dens = Fraction(exact_cnt, q_t)
            patched_dens = sum(Fraction(mu_small[e], e * q_tilde) for e in range(1, g_q + 1) if g_q % e == 0 and math.gcd(e, q_tilde) == 1)
            naive_dens = sum(Fraction(mu_small[e], e * q_tilde) for e in range(1, g_q + 1) if g_q % e == 0)
            assert exact_dens == patched_dens
            if naive_dens != exact_dens:
                naive_fails += 1
            exact_pairs += 1
    assert (exact_pairs, naive_fails) == (240, 71)

    # 1D. Patch #4c: Square-primorial (P_r#)^2 decay under true (g_q, e, c, r) exponents
    primes = sieve_primes(600)
    eff_exps = []
    for r_cnt in [9, 25, 50, 100]:
        log_N = 2.0 * sum(math.log(p) for p in primes[:r_cnt])
        log_sum = 0.0
        for p in primes[:r_cnt]:
            t_g1 = 2.0 + p ** (-0.25)
            t_gp = (p ** (-0.5)) * (1.0 + p ** 0.25) * (2.0 + p ** (-0.25))
            t_gp2 = (p ** (-1.0)) * (1.0 + p ** 0.25)
            log_sum += math.log(t_g1 + t_gp + t_gp2)
        eff_exps.append(log_sum / log_N)
    assert eff_exps[0] > eff_exps[1] > eff_exps[2] > eff_exps[3] and eff_exps[3] < 0.12

    # 1E. Patch #7: Elementary ||c^(2)||_2^2 & Theorem D2 exact thresholds 7/82, 7/41
    M_test = 60
    c2: dict[int, int] = {}
    gcd_only: dict[int, int] = {}
    for i in range(1, M_test + 1):
        for j in range(1, M_test + 1):
            g = math.gcd(i, j)
            old_m = i * j // (g * g)
            gcd_only[old_m] = gcd_only.get(old_m, 0) + 1
            for d in range(1, g + 1):
                if g % d == 0:
                    m = i * j // (d * d)
                    c2[m] = c2.get(m, 0) + 1
    assert (gcd_only[4], c2[4]) == (30, 60)
    for m, val in c2.items():
        assert m * val**2 <= (2 * M_test * tau_divisors(m))**2

    th_ks = Fraction(7, 64)
    beta_crit = (2 * th_ks) / (3 - 4 * th_ks)
    gamma6_crit = 2 * beta_crit
    assert beta_crit == Fraction(7, 82) and gamma6_crit == Fraction(7, 41)
    def h_max(s: Fraction, beta: Fraction) -> Fraction:
        return ((Fraction(1, 4) + s * (Fraction(1, 2) - 2 * th_ks))
                / (1 + 2 * beta + 2 * s * (1 - 4 * beta)))

    assert h_max(Fraction(1, 4), Fraction(1, 6)) == Fraction(41, 192)
    # A sixth moment would be needed to use s=1/3.
    assert h_max(Fraction(1, 3), Fraction(1, 6)) == Fraction(99, 448) > Fraction(41, 192)
    print(f"  PASS: q-Poisson residual={err_qpois:.2e}, eight exponents at {tested} splits, "
          f"strict cap={strict}, sym=1/500, density mismatches={naive_fails}/{exact_pairs}, "
          f"full c2[4]={c2[4]}, square-primorial exponents={eff_exps}, D2=(7/82, 7/41)")


# =============================================================================
# SUITE 2: SR phase, Heath-Brown identity, support obstructions and geometric area
# =============================================================================
def suite2_phase_and_geometry() -> None:
    print("[Suite 2] SR finite identities and candidate polygon. No coverage inference.")

    # 2A. Non-squarefree HB box mod-1 phase identity (gcd(u_i, v) > 1, gcd(u_1, u_2) > 1)
    checked_nsqf = shared = 0
    for u1 in range(2, 20):
        for u2 in range(u1 + 1, 22):
            g = math.gcd(u1, u2)
            u1p, u2p = u1 // g, u2 // g
            for v in range(2, 16):
                if math.gcd(u1, v) == 1 and math.gcd(u2, v) == 1:
                    continue
                Mq = g * v * u1p * u2p
                for q in [11, 13, 17, 19, 23]:
                    if math.gcd(q, Mq) == 1:
                        inv1 = pow(q, -1, u1 * v)
                        inv2 = pow(q, -1, u2 * v)
                        invM = pow(q, -1, Mq)
                        lhs = Fraction(inv1, u1 * v) - Fraction(inv2, u2 * v)
                        rhs = Fraction((u2p - u1p) * invM, Mq)
                        assert (lhs - rhs).denominator == 1
                        checked_nsqf += 1
                        shared += g > 1
    assert (checked_nsqf, shared) == (7644, 3325)

    # 2B. Finite Estermann samples on powers of 2 and squarefull moduli.
    max_est_ratio = 0.0
    for M in [2, 4, 8, 16, 32, 9, 27, 36, 72]:
        tM = tau_divisors(M)
        for m in range(0, min(M, 12)):
            for b in range(0, min(M, 12)):
                val = abs(clo_sum(m, b, M))
                g_mb = math.gcd(math.gcd(m, b), M)
                bound = tM * math.sqrt(M * g_mb)
                max_est_ratio = max(max_est_ratio, val / bound)
    assert max_est_ratio <= 1.0 + 1e-12

    # 2C. Patch A2-1: Exact 3-variable K=2 Heath-Brown identity for mu(a) (1 <= n < 1600)
    mu, _, _ = mobius_liouville_spf(1600)
    z = 40
    for a in range(1, z * z):
        rhs_hb = 2 * mu[a] if a <= z else 0
        for d1 in range(1, z + 1):
            if a % d1 != 0 or mu[d1] == 0:
                continue
            rem = a // d1
            for d2 in range(1, z + 1):
                if rem % d2 == 0 and mu[d2] != 0:
                    rhs_hb -= mu[d1] * mu[d2]
        assert rhs_hb == mu[a], f"K=2 HB failed at a={a}: {rhs_hb} vs {mu[a]}"

    # The identity alone does not provide a suitable subproduct.
    A, a = 1000, 1009
    z_a = math.isqrt(2 * A)
    triples = [(d, e, a // (d * e)) for d in range(1, z_a + 1) for e in range(1, z_a + 1)
               if a % (d * e) == 0 and mu[d] * mu[e]]
    assert triples == [(1, 1, 1009)] and mu[a] == -1
    assert all(math.prod(part) == 1 or math.prod(part)**2 > A
               for k in range(4) for part in combinations(triples[0], k))

    # 2D. Geometric areas only. The rescaling is not coordinatewise decreasing.
    # Candidate vertices (alpha, beta) in the ordered triangle.
    # T = {(a,b): 0<=a<=b<=1}, area(T) = 1/2
    V = [
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(2, 5), Fraction(4, 5)),
        (Fraction(4, 9), Fraction(2, 3)),
        (Fraction(1, 2), Fraction(4, 7)),
        (Fraction(32, 61), Fraction(34, 61)),
        (Fraction(8, 15), Fraction(8, 15)),
    ]
    # Check downward-closure: strictly decreasing beta with strictly increasing alpha
    for k in range(len(V) - 1):
        assert V[k + 1][0] > V[k][0] and V[k + 1][1] < V[k][1]
    # Check edges: V2-V3*: 12a+7b=10; V3*-V4*: 4a+7b=6; V4*-V5*: 11a+4b=8
    assert 12 * V[2][0] + 7 * V[2][1] == 10 and 12 * V[3][0] + 7 * V[3][1] == 10
    assert 4 * V[3][0] + 7 * V[3][1] == 6 and 4 * V[4][0] + 7 * V[4][1] == 6
    assert 11 * V[4][0] + 4 * V[4][1] == 8 and 11 * V[5][0] + 4 * V[5][1] == 8
    # Area of polygon with origin (0,0) and vertices V[0]..V[5]:
    pts = [(Fraction(0, 1), Fraction(0, 1))] + list(reversed(V))
    area2 = Fraction(0, 1)
    for i in range(len(pts)):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % len(pts)]
        area2 += x1 * y2 - x2 * y1
    alpha, beta, rb = Fraction(524, 1000), Fraction(555, 1000), Fraction(15, 1000)
    new_a, new_b = alpha / (1 - rb), (beta - rb) / (1 - rb)
    assert V[3][0] < alpha < V[4][0] and 4 * alpha + 7 * beta < 6
    assert V[4][0] < new_a < V[5][0] and new_a < new_b
    assert 11 * alpha + 4 * beta == Fraction(998, 125) < 8
    assert 11 * new_a + 4 * new_b == Fraction(7924, 985) > 8
    # Adjoin the hypothetical strip alpha < 1/2.
    V_grh = [
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(8, 15), Fraction(8, 15)),
        (Fraction(32, 61), Fraction(34, 61)),
        (Fraction(1, 2), Fraction(4, 7)),
        (Fraction(1, 2), Fraction(1, 1)),
        (Fraction(0, 1), Fraction(1, 1)),
    ]
    area2_grh = sum(V_grh[i][0] * V_grh[(i + 1) % len(V_grh)][1] - V_grh[(i + 1) % len(V_grh)][0] * V_grh[i][1] for i in range(len(V_grh)))
    frac_grh = abs(area2_grh)  # divided by 2*area(T)=1
    frac_base = abs(area2)   # divided by 2*area(T)=1
    assert frac_grh == Fraction(4822, 6405), f"Got {frac_grh}"
    assert frac_base == Fraction(2332, 3843), f"Got {frac_base}"
    assert V[5][0] + V[5][1] == Fraction(16, 15)
    assert V[4][0] + V[4][1] == Fraction(66, 61)
    # Only the crossing of two exponents. BFI needs a separate analytic input.
    assert Fraction(8, 15) / 8 == 2 * Fraction(8, 15) - 1
    print(f"  PASS: phases={checked_nsqf}, shared factors={shared}, max_Est={max_est_ratio:.4f}, "
          f"HB n=1..1599, missing split={triples}, rescaled facet=7924/985, "
          f"geometric areas={frac_base} and {frac_grh}")


def selberg_weights(Q: int, restriction: int = 1) -> tuple[Fraction, dict[int, Fraction]]:
    """A condition on the divisors must also be imposed on the sifted integers."""
    mu, _, _ = mobius_liouville_spf(Q)
    inv_phi = {r: Fraction(1, euler_phi(r)) for r in range(1, Q + 1)
               if mu[r] and math.gcd(r, restriction) == 1}
    G = sum(inv_phi.values(), Fraction(0))
    weights = {}
    for d in inv_phi:
        # This sum over multiples of d already includes 1/phi(d).
        sub = sum(inv_phi[r] for r in range(d, Q + 1, d) if r in inv_phi)
        weights[d] = mu[d] * d * sub / G
    assert weights[1] == 1 and all(abs(a) <= 1 for a in weights.values())
    assert sum(a * b / math.lcm(d, e) for d, a in weights.items()
               for e, b in weights.items()) == 1 / G
    return G, weights


def suite3_selberg_l1_rh_l2_hk() -> None:
    print("[Suite 3] Selberg identities, Gaussian Mellin samples and the half-divisor tower")

    # 3A. The pointwise identity and its reflected product use the same support.
    Q_s, N_s = 120, 2310
    _, rho = selberg_weights(Q_s, N_s)
    primes_set = set(sieve_primes(N_s))
    f = [0] * (N_s + 1)
    b = [Fraction(0)] * (N_s + 1)
    for n in range(Q_s + 1, N_s - Q_s):
        if math.gcd(n, N_s) == 1:
            f[n] = int(n in primes_set)
            b[n] = sum(a for d, a in rho.items() if n % d == 0)**2
        assert abs(f[n] - b[n] / 4) == b[n] / 4 + Fraction(f[n], 2)
    h = [abs(x - y / 4) for x, y in zip(f, b)]

    def pair(x, y):
        return sum(a * b0 for a, b0 in zip(x, reversed(y)))

    assert 16 * pair(h, h) == pair(b, b) + 4 * pair(f, b) + 4 * pair(f, f)

    # 3B. Thm E2: Intermediate tail bug demonstration & Log-Gaussian Mellin Patch B2-1
    # Bug demo: k=10, C1=2 at logN=1e10 => E_+(t*) > E_-(t*)
    k_fix, C1 = 10, 2.0
    for logN in [1e10, 1e100]:
        llN = math.log(logN)
        lllN = math.log(llN)
        E_plus = 4.0 * C1 * (llN ** 2) / lllN
        E_minus = 2.0 * k_fix * llN
        assert E_plus > E_minus  # This fixed-order decay estimate is insufficient.

    # Patch B2-1: Log-Gaussian exact Mellin transform verification (numerical vs closed form)
    logN_test = 20.0
    eta = 1.0 / (logN_test ** 2)
    Delta = eta / (10.0 * math.sqrt(logN_test))
    u1_l, u2_l = math.log(eta / 2.0), math.log1p(eta)
    scale = 1 + math.exp(-10 * logN_test)
    # The increment N^-10 is below the resolution of float, so compare logs too.
    assert min(math.log(2), u2_l) / Delta >= 5 * math.sqrt(logN_test)
    assert math.log(4) - 25 * logN_test / 2 < -10 * logN_test
    assert Fraction(20**6, 200 * 20**5) == Fraction(20, 200)

    def phi_lg(x: float) -> float:
        lx = math.log(x)
        return scale * 0.5 * (math.erf((lx - u1_l) / (math.sqrt(2.0) * Delta)) - math.erf((lx - u2_l) / (math.sqrt(2.0) * Delta)))

    # Check majorization on [eta, 1]
    for x in [eta, 0.01, 0.25, 0.75, 1.0]:
        assert phi_lg(x) >= 1.0 - 1e-10
    # Integrate in log x at the stated Delta, sampling the transition at 4+ points per Delta.
    s_test = 0.5 + 1 / logN_test + 3.0j
    exact_mellin = (scale * ((1.0 + eta)**s_test - (eta / 2.0)**s_test) / s_test
                    * cmath.exp(0.5 * Delta**2 * s_test**2))
    v_lo, v_hi = u1_l - 12.0 * Delta, u2_l + 12.0 * Delta
    steps = math.ceil(4 * (v_hi - v_lo) / Delta)
    dv = (v_hi - v_lo) / steps
    num_mellin = 0j
    for i in range(steps + 1):
        v = v_lo + i * dv
        wt = 0.5 if i in (0, steps) else 1.0
        num_mellin += wt * cmath.exp(s_test * v) * phi_lg(math.exp(v)) * dv
    mellin_err = abs(num_mellin - exact_mellin)
    assert mellin_err < 1e-10, f"Log-Gaussian Mellin err={mellin_err}"
    # Compare exponents at two sample heights only.
    for logN in [1e6, 1e10, 1e100]:
        llN = math.log(logN)
        lllN = math.log(llN)
        for t_pow in [3, 4]:
            # Delta^2 * t^2 / 2 = (t^2) / (200 * (logN)^5)
            gauss_dec = (logN ** (2 * t_pow - 5)) / 200.0
            rh_exp = 4.0 * C1 * (llN ** 2) / lllN
            assert gauss_dec > 4.0 * rh_exp

    # Signed Liouville polynomial: lambda applies to lcm(d,e), not to d*e.
    Q_p = 48
    _, rho_std = selberg_weights(Q_p)
    _, lam_p, _ = mobius_liouville_spf(Q_p * Q_p)
    assert (1 + rho_std[2])**2 == Fraction(36756174961, 11179767955456) < 1
    assert selberg_weights(2)[1][2] == -1
    ratios = []
    for sigma in (0.5, 0.5 + 1 / logN_test):
        values = []
        for t_v in (0.0, 1.5, 7.3, 19.1):
            s_v = sigma + 1j * t_v
            total = 0j
            for d, a in rho_std.items():
                for e, b0 in rho_std.items():
                    multiple = math.lcm(d, e)
                    total += float(a * b0) * lam_p[multiple] * multiple**(-s_v)
            values.append(abs(total) / Q_p)
        ratios.append(max(values))
    assert abs(ratios[0] - 0.2505203955) < 1e-9 and max(ratios) < 4 * 2.61238

    # Small primes require a separate term. Direct finite losses, no asymptotic inference.
    N_l, Q_l = 20000, 70
    _, rho_l = selberg_weights(Q_l)
    _, lam_l, _ = mobius_liouville_spf(N_l)
    primes_l = set(sieve_primes(N_l))
    scale_l = math.lcm(*(w.denominator for w in rho_l.values()))
    coeff = [0] * (N_l + 1)
    for d, weight in rho_l.items():
        for n in range(d, N_l + 1, d):
            coeff[n] += int(weight * scale_l)
    raw = patched = 0
    for n in range(1, N_l + 1):
        target = int(n in primes_l) * scale_l**2
        weight = min(scale_l**2, coeff[n]**2) if lam_l[n] == -1 else 0
        if n > Q_l:
            assert target <= weight
        raw += (weight - target)**2
        if not (n <= Q_l and target):
            patched += (weight - target)**2
    assert 0 < raw - patched <= len(sieve_primes(Q_l)) * scale_l**4

    # 3C. Floating residuals. The independent certificate checks formal polynomials.
    def H_k(n: int, k: int) -> float:
        rt = math.isqrt(n)
        half_log = 0.5 * math.log(n)
        tot = 0.0
        for d in range(1, rt + 1):
            if n % d == 0:
                # squarefree mu(d)
                x = d
                m_val = 1
                p = 2
                while p * p <= x:
                    if x % p == 0:
                        x //= p
                        if x % p == 0:
                            m_val = 0
                            break
                        m_val = -m_val
                    p += 1
                if m_val != 0 and x > 1:
                    m_val = -m_val
                if m_val != 0:
                    tot += m_val * ((half_log - math.log(d)) ** k)
        return tot

    assert abs(H_k(2 * 3 * 5, 1)) < 1e-13         # P_3 killed by H_1
    assert abs(H_k(2 * 3 * 5 * 7, 2)) < 1e-13     # P_4 killed by H_2
    assert abs(H_k(2 * 3 * 5 * 7 * 11, 3)) < 1e-13  # P_5 killed by H_3
    assert abs(H_k(30030, 4)) < 1e-12             # P_6 = 30030 killed by H_4!
    assert abs(H_k(7, 1) - 0.5 * math.log(7)) < 1e-13
    print(f"  PASS: Mellin residual={mellin_err:.2e}, signed maxima / Q={ratios}, "
          f"finite raw/patched losses={raw / scale_l**4:.6f}/{patched / scale_l**4:.6f}, "
          f"H_4(30030) floating residual={H_k(30030, 4):.2e}")


# =============================================================================
# SUITE 4: conditional exponent arithmetic and a finite rough Fermat count
# =============================================================================
def suite4_prop52_and_fermat() -> None:
    print("[Suite 4] Reciprocity, formal spectral exponents and rough Fermat count")

    # 4A. Exact single-fraction reciprocity on the coprime tuples below.
    cnt_rec = 0
    for q1 in [2, 3, 5]:
        for q2 in [7, 11]:
            for q3 in [13]:
                for q2p in [17, 19]:
                    for q3p in [23]:
                        for m2 in [29, 31]:
                            for ell in range(1, 10):
                                m1 = m2 + q1 * ell
                                if math.gcd(m1, q1 * q2 * q3 * q2p * q3p) != 1:
                                    continue
                                if math.gcd(m2, q1 * q2 * q3 * q2p * q3p) != 1:
                                    continue
                                hN = 37
                                Q123 = q1 * q2 * q3
                                Q23p = q2p * q3p
                                lhs = Fraction(hN * pow(m1 * Q23p, -1, Q123), Q123) + Fraction(hN * pow(m2 * Q123, -1, Q23p), Q23p)
                                rhs = Fraction(hN * ell * pow(m2 * q2 * q3, -1, m1 * Q23p), m1 * Q23p) + Fraction(hN, m1 * Q123 * Q23p)
                                assert (lhs - rhs).denominator == 1
                                cnt_rec += 1
    assert cnt_rec >= 80

    # 4B. Formal candidate constraints only. No spectral transfer is asserted.
    th_L = Fraction(7, 32)
    u, A, B, C = Fraction(1, 3), Fraction(1, 3), Fraction(25, 128), Fraction(53, 768)
    assert 4 * B + th_L - 1 == 0
    assert th_L + u + A + 5 * B + 2 * C - 2 == 0
    assert 2 * th_L * (u + C - B) + u + A + 5 * B + 2 * C - 2 == Fraction(-525, 4096)
    assert A + B + C == Fraction(153, 256)

    # Intersection of two boundary lines, not subtraction of two strict inequalities.
    # At A=u set 2u+4B+2C=105/64 and 2u+B+2C=1.
    B_star = Fraction(41, 192)
    th_star = (1 + B_star) / 2
    assert th_star == Fraction(233, 384)
    assert th_star - Fraction(153, 256) == Fraction(7, 768)
    C_star = (1 - 2 * u - B_star) / 2
    assert 2 * u + 4 * B_star + 2 * C_star == Fraction(105, 64)
    assert 2 * u + B_star + 2 * C_star == 1
    assert 2 * B_star > Fraction(9, 32)
    old_rho = Fraction(105, 512)
    assert (1 + old_rho) / 2 - 3 * old_rho == -Fraction(13, 1024)
    # The old six-mark values are both below elementary lower bounds in their model.
    z = Fraction(3, 50)
    low = 2 * sum(z**(2*j + 1) / (2*j + 1) for j in range(10))
    assert 4 * low / Fraction(153, 256) > Fraction(80410310, 10**8) > Fraction(80121, 10**5)
    assert 4 * low / th_star > Fraction(79202429, 10**8) > Fraction(79168, 10**5)

    # 4C. Thm F1: Rough Fermat base-2 pseudoprimes on S_{1/3}(N) for N = 100000
    N_f = 100000
    lo = int(N_f ** (1.0 / 3.0)) + 1
    ps = [p for p in sieve_primes(N_f // lo) if p >= lo]
    fermat_hits = 0
    for i, p1 in enumerate(ps):
        for p2 in ps[i:]:
            m = p1 * p2
            if m >= N_f:
                break
            if pow(2, m - 1, m) == 1:
                fermat_hits += 1
    # Check far below N^{3/4} (log N)^{1/4}
    asymp_scale = (N_f ** 0.75) * (math.log(N_f) ** 0.25)
    assert fermat_hits == 22 and fermat_hits < 0.01 * asymp_scale
    print(f"  PASS: reciprocity={cnt_rec} tuples, formal intersection=233/384, old rho rejected, Fermat S_{{1/3}}(10^5) hits={fermat_hits} << {asymp_scale:.1f}")


def main() -> None:
    suite1_b22_exact_5_4()
    suite2_phase_and_geometry()
    suite3_selberg_l1_rh_l2_hk()
    suite4_prop52_and_fermat()
    print("PASS: SV-77 finite checks only.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
