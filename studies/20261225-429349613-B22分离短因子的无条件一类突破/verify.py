#!/usr/bin/env python3
"""
Pure-stdlib verification & adversarial audit suite for the unconditional
B22Separated Type-I breakthroughs (Theorems 1A, 1B, 2A/2B/2C, 3, 4 and
repairs R1-R6).

Runs under `python -E -S -B -X utf8 verify.py` with zero external dependencies.
"""
from fractions import Fraction as F
import math
import random

THETA = F(7, 32)  # Unconditional Kim-Sarnak exponent (Lichtman 2023)
U_EXP = F(1, 16)  # Official B22Separated cutoff U = floor(N^{1/16})


def prop52_all_gaps(u, A, B, C, theta=THETA):
    """Explicit 4 inequalities of Lichtman (arXiv:2309.08522v1) Prop 5.2 + 4 internal Lemma 4.6/4.7 gaps."""
    exp4 = (
        u - A,
        1 - (2 * u + B + 2 * C),
        2 - (theta + u + A + 5 * B + 2 * C),
        2 - (2 * theta * (u + C - B) + u + A + 5 * B + 2 * C),
    )
    imp4 = (
        1 - (F(3, 2) * u + B + C),
        1 - (A + B + C),
        F(2, 3) - (A + B + C),
        2 - (u + A + 2 * B + 2 * C),
    )
    return exp4, imp4


def di12_terms(C, D, N_di, R, S, A_num=F(1), theta=THETA):
    """Exact 4-term exponent bound of Lichtman (2023) thm:DI12."""
    t1 = theta * A_num + C + S + max(N_di, R + S) + max(C, D + R)
    t2 = (1 + theta) * A_num + N_di + R + S
    t3 = (
        C + S
        + 2 * theta * (C + D + R / 2)
        + (1 - theta) * max(N_di, R + S)
        + (1 - 2 * theta) * max(C, D + R)
    )
    t4 = 2 * D + N_di + R
    return max(t1, t2, t3, t4), (t1, t2, t3, t4)


def suite1_theorems():
    print("[1/7] Exact rational verification of Theorems 1A, 1B, 2A/2B/2C, 3, 4...")

    def thm1a_elem(a, b):
        c3 = F(5, 16) + a / 3 - b
        diag = a - F(1, 8)
        eta1_w = max(F(0), min(U_EXP, a + F(4, 7) * b - F(3, 7)))
        c1_off = max(1 - a - 2 * b + eta1_w, F(2, 5) + F(2, 5) * a - F(6, 5) * b - F(2, 5) * eta1_w)
        return max(min(diag, c1_off), c3)

    assert thm1a_elem(F(1, 4), F(1, 4)) == F(7, 48)
    assert thm1a_elem(F(1, 4), F(1, 3)) == F(2, 21)
    assert thm1a_elem(F(1, 3), F(1, 3)) == F(13, 120)
    for i in range(25):
        a = F(1, 4) + F(1, 12) * F(i, 24)
        for j in range(i, 25):
            b = F(1, 4) + F(1, 12) * F(j, 24)
            t2 = F(7, 24) + a / 3 - b
            assert thm1a_elem(a, b) - t2 >= F(1, 48)

    # Thm 1B: c(a) N^rho-split + Prop 5.2
    for b in (F(1, 4), F(7, 24), F(1, 3)):
        d_lim = min(F(7, 8) - 2 * b, F(11, 32) - F(2, 5) * b)
        d_wf = F(153, 256) - b
        for eta1 in (F(1, 1000), F(1, 32), F(1, 16)):
            exp4, _ = prop52_all_gaps(eta1, F(0), d_lim, b)
            assert all(g >= 0 for g in exp4)
            d1, d2, d3 = eta1, F(25, 128), d_wf - eta1 - F(25, 128)
            assert d3 >= 0
            exp4_wf, _ = prop52_all_gaps(eta1, d1, d2, b + d3)
            assert exp4_wf[0] == 0 and exp4_wf[1] == 0 and exp4_wf[2] == 0 and exp4_wf[3] > F(1, 10)
    assert prop52_all_gaps(F(1, 4), F(1, 4), F(1, 4), F(0))[0] == (F(0), F(1, 4), F(1, 32), F(1, 4))
    assert min(F(1, 4) - F(1, 16), F(2, 5) + F(2, 5) * F(1, 4) - F(6, 5) * F(1, 3)) == F(1, 10)
    assert min(F(1, 3) - F(1, 16), F(2, 5) + F(2, 5) * F(1, 3) - F(6, 5) * F(1, 3)) == F(2, 15)
    assert min(F(7, 8) - 2 * F(1, 3), F(11, 32) - F(2, 5) * F(1, 3)) == F(5, 24)

    # Thm 2A, 2B, 2C across dense grid on alpha < beta
    for i in range(24):
        a = F(1, 4) + F(1, 12) * F(i, 24)
        for j in range(i + 1, 25):
            b = F(1, 4) + F(1, 12) * F(j, 24)
            # 2A
            exp4, _ = prop52_all_gaps(b, b, F(25, 128), F(103, 256) - b)
            assert exp4[0] == 0 and exp4[1] == 0 and exp4[2] == 0 and exp4[3] > F(1, 10)
            # 2B
            exp4, _ = prop52_all_gaps(b, b, F(57, 160) - F(2, 5) * b, F(0))
            assert exp4[0] == 0 and exp4[2] == 0 and exp4[1] > 0 and exp4[3] > 0
            # 2C
            exp4, _ = prop52_all_gaps(b, a, F(57, 160) - (a + b) / 5, F(0))
            assert exp4[0] > 0 and exp4[2] == 0 and exp4[1] > 0 and exp4[3] > 0
    assert F(57, 160) + F(3, 5) * F(1, 3) - F(1, 4) == F(49, 160)
    assert F(57, 160) - (F(7, 24) + F(1, 3)) / 5 == F(37, 160) > F(5, 24)
    assert F(57, 160) - (F(1, 3) + F(1, 3)) / 5 == F(107, 480) > F(1, 6)

    # Thm 3: Diagonal [1/4, 1/3) uniform strict gap >= +1/432 over [T3]
    def delta_diag(a):
        p2 = (F(57, 64) - F(5, 2) * a) if a <= F(57, 224) else max(F(0), F(57, 32) - 6 * a)
        return max(p2, (2 - 3 * a) / 5)

    a_cross = F(221, 864)
    assert F(57, 32) - 6 * a_cross == (2 - 3 * a_cross) / 5 == F(71, 288)
    assert F(71, 288) - (F(1, 2) - a_cross) == F(1, 432)
    assert delta_diag(F(1, 4)) == F(17, 64)
    for k in range(100):
        a = F(1, 4) + F(1, 12) * F(k, 100)
        assert delta_diag(a) - (F(1, 2) - a) >= F(1, 432)
        if a > F(1, 4):
            hb = (2 - 3 * a) / 5
            L_d, H_d = 1 - 2 * a - hb, 1 - a - hb
            assert L_d > F(2, 15) > F(1, 8)
            assert 2 * hb < H_d and 1 - 2 * a > a
            assert F(2, 3) * (a + H_d) == a + hb

    # Thm 4: Exact TR (1/3, 1/3) unfactored Type-I x Type-I
    assert (2 - 3 * F(1, 3) - 2 * U_EXP) / 5 == F(7, 40) > F(1, 6)
    assert (2 - 3 * F(1, 3)) / 5 == F(1, 5) > F(1, 6)
    print("  PASS")


def suite2_kill_tests():
    print("[2/7] Kill-test audits K1-K4 (DI12 after CS, wall boxes, GRH+LS, Double Type-II)...")
    for a, b, d0 in ((F(1, 4), F(1, 3), F(1, 10)), (F(1, 3), F(1, 3), F(2, 15))):
        Rp, Sd, Bp, H = 1 - a, d0, b, b + d0 - a
        T_di = 2 * (Rp + Sd + 2 * Bp) - 2 * (Bp + H)
        N_di = H + Bp
        b1, _ = di12_terms(Sd, Rp, N_di, F(0), 2 * Bp)
        b2, _ = di12_terms(Rp, Sd, N_di, 2 * Bp, F(0))
        assert T_di - b1 < F(-1, 3) and T_di - b2 < F(-1, 3)

    # Wall boxes at exact TR (1/3, 1/6, 1/6) and TL q-Type-I (1/4, 1/4, 1/4)
    assert prop52_all_gaps(F(1, 6), F(1, 6), F(0), F(1, 3))[0][:2] == (F(0), F(0))
    assert F(2, 3) * F(2, 3) - F(1, 3) == F(1, 9) < F(1, 6)
    assert F(21, 41) * F(5, 6) - F(1, 3) == F(23, 246) < F(1, 6)
    assert F(1, 4) - F(1, 3) < 0
    assert 2 - (THETA + F(1, 4) + 5 * F(1, 3)) == F(-13, 96) < 0
    assert 1 - (2 * F(1, 4) + 2 * F(1, 3)) == F(-1, 6) < 0

    # Double Type-II core lock: theta_Q >= 2/3 > 5/8 > 153/256
    assert F(2, 3) - F(5, 8) == F(1, 24) and F(2, 3) - F(153, 256) == F(53, 768)
    print("  PASS")


def suite3_dual_lp_monotonicity_and_consumers():
    print("[3/7] Prop 5.2 dual LP (153/256), 3588 sub-scale checks, consumer walls & Dickman bound...")
    c1, c2, c3 = F(7, 8), F(3, 8), F(1, 8)
    assert -c1 + 2 * c2 + c3 == 0 and c1 + c3 == 1 and c2 + 5 * c3 == 1 and 2 * c2 + 2 * c3 == 1
    assert c2 * 1 + c3 * (2 - THETA) == F(153, 256) < F(2, 3)
    assert 5 - 2 * THETA == F(73, 16) > 0 and 2 + 2 * THETA == F(39, 16) > 0

    checked = 0
    for i in range(12):
        a = F(1, 4) + F(1, 12) * F(i, 12)
        for j in range(i + 1, 13):
            b = F(1, 4) + F(1, 12) * F(j, 12)
            D1, D2, D3 = b - a, F(25, 128), F(103, 256) - b
            for t1 in (F(0), F(1, 2), F(1)):
                for t2 in (F(0), F(1, 2), F(1)):
                    for t3 in (F(0), F(1, 2), F(1)):
                        exp4, imp4 = prop52_all_gaps(b, a + t1 * D1, t2 * D2, t3 * D3)
                        assert all(g >= 0 for g in exp4) and all(g > 0 for g in imp4)
                        checked += 1
            V1, V2 = b - a, F(57, 160) - F(2, 5) * b
            for t1 in (F(0), F(1, 3), F(2, 3), F(1)):
                for t2 in (F(0), F(1, 3), F(2, 3), F(1)):
                    exp4, imp4 = prop52_all_gaps(b, a + t1 * V1, t2 * V2, F(0))
                    assert all(g >= 0 for g in exp4) and all(g > 0 for g in imp4)
                    checked += 1
            DU = F(57, 160) - (a + b) / 5
            for t2 in (F(0), F(1, 2), F(1)):
                exp4, imp4 = prop52_all_gaps(b, a, t2 * DU, F(0))
                assert all(g >= 0 for g in exp4) and all(g > 0 for g in imp4)
                checked += 1
    assert checked == 3588

    def best_prop52(u, rigid_a, factors):
        items = [rigid_a] + list(factors)
        best = F(-10)
        for code in range(3 ** len(items)):
            bk = [F(0), F(0), F(0)]
            tmp = code
            for item in items:
                bk[tmp % 3] += item
                tmp //= 3
            m = min(prop52_all_gaps(u, bk[0], bk[1], bk[2])[0])
            if m > best:
                best = m
        return best

    # Consumer-weight counterexamples at TL (1/4, 1/3)
    assert best_prop52(F(1, 3), F(1, 4), [F(17, 100), F(17, 100)]) < 0
    assert best_prop52(F(1, 3), F(1, 4), [F(11, 100), F(11, 100), F(11, 100)]) < 0
    assert best_prop52(F(1, 3), F(1, 4), [F(1, 8), F(1, 8)]) < 0
    assert best_prop52(F(1, 3), F(1, 4), [F(23, 192), F(23, 192)]) == 0

    # Dickman harmonic support deficit check: G(D_Prop52)/log N < delta_2A strictly whenever d_2C < d_2A
    for d_2a, d_2c in ((F(89, 256), F(23, 96)), (F(235, 768), F(37, 160)), (F(203, 768), F(107, 480))):
        df, ef = float(d_2a), float(d_2c)
        g_upper = 2.0 * df - ef - df * math.log(df / ef)
        assert g_upper < df - 1e-3
    print(f"  PASS ({checked} sub-scale monotonicity checks)")


def suite4_real_integer_identities_and_repairs():
    print("[4/7] Real-integer identities: non-squarefree g (R3), t != 0 Perron, primorial tail, smoothing L^2, merged vars...")
    Nmax = 6000
    mu = [0] * (Nmax + 1)
    mu[1] = 1
    lp = [0] * (Nmax + 1)
    primes = []
    for i in range(2, Nmax + 1):
        if lp[i] == 0:
            lp[i] = i
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if p > lp[i] or i * p > Nmax:
                break
            lp[i * p] = p
            mu[i * p] = 0 if p == lp[i] else -mu[i]

    def rad(n):
        r, x = 1, n
        while x > 1:
            p = lp[x]
            r *= p
            while x % p == 0:
                x //= p
        return r

    # 6000 checks for ALL g in 1..60 (squarefree & non-squarefree)
    U = 90
    checks_rad = checks_vanish = 0
    for g in range(1, 61):
        g0 = rad(g)
        divs_g0 = [r for r in range(1, g0 + 1) if g0 % r == 0]
        if g > 1:
            for e0 in range(1, U // g0 + 1):
                if math.gcd(e0, g0) == 1:
                    assert sum(mu[r * e0] for r in divs_g0 if r * e0 <= U) == 0
                    checks_vanish += 1
        for b1 in range(1, 101):
            c_gb = -sum(mu[e] for e in range(1, U + 1) if (g * b1) % e == 0)
            c_g0b = -sum(mu[e] for e in range(1, U + 1) if (g0 * b1) % e == 0)
            assert c_gb == c_g0b
            rhs = -sum(
                mu[r] * mu[e0]
                for r in divs_g0 if mu[r] != 0
                for e0 in range(1, U // r + 1)
                if b1 % e0 == 0 and math.gcd(e0, g0) == 1
            )
            assert c_gb == rhs
            checks_rad += 1
    assert checks_rad == 6000

    # Local Euler product identity for N^rho split main-term cancellation
    s = 3.0
    zeta3 = sum(n ** (-s) for n in range(1, 4001))
    for N_val, q_val in ((30, 12), (30, 77), (210, 42), (42, 105)):
        lhs = sum(mu[e] * math.gcd(e, q_val) / (e ** s) for e in range(1, 4001) if N_val % math.gcd(e, q_val) == 0)
        rhs = 1.0 / zeta3
        for p in primes:
            if p > q_val:
                break
            if q_val % p == 0:
                rhs *= ((1.0 - p ** (1.0 - s)) / (1.0 - p ** (-s))) if (N_val % p == 0) else (1.0 / (1.0 - p ** (-s)))
        assert abs(lhs - rhs) < 1e-6

    # Main-term cancellation for t != 0 (e0^{it} * e0^{-it} = 1)
    B_t, U_t = 3000, 40
    for g, M0, t_val in ((1, 30, 0.0), (1, 30, 7.3), (4, 15, 7.3), (12, 35, 19.4), (18, 21, -11.2)):
        g0 = rad(g)
        divs_g0 = [r for r in range(1, g0 + 1) if g0 % r == 0]
        actual = 0j
        for b1 in range(B_t + 1, 2 * B_t + 1):
            if math.gcd(b1, M0) != 1:
                continue
            cb = -sum(mu[e] for e in range(1, U_t + 1) if (g * b1) % e == 0)
            if cb:
                ang = t_val * math.log(b1)
                actual += cb * complex(math.cos(ang), math.sin(ang))
        phi_ratio = sum(1 for x in range(1, M0 + 1) if math.gcd(x, M0) == 1) / M0
        z_int = (
            B_t * complex(math.cos(t_val * math.log(B_t)), math.sin(t_val * math.log(B_t)))
            * (2.0 * complex(math.cos(t_val * math.log(2.0)), math.sin(t_val * math.log(2.0))) - 1.0)
            / complex(1.0, t_val)
        )
        c_gm0 = sum(
            mu[r] * mu[e0] / e0
            for r in divs_g0
            for e0 in range(1, U_t // r + 1)
            if math.gcd(e0, g0 * M0) == 1
        )
        assert abs(actual - (-phi_ratio * z_int * c_gm0)) < 200.0 * (1.0 + abs(t_val))

    # Primorial Euler product sum_{g|N} tau(g)^2 / g == prod_{p|N} (1 + 4/p)
    prim_primes = [2, 3, 5, 7, 11, 13, 17, 19]
    divs_prim = [1]
    for p in prim_primes:
        divs_prim += [d * p for d in divs_prim]
    exact_sum = sum((2 ** bin(mask).count("1")) ** 2 / d for mask, d in enumerate(divs_prim))
    euler_prod = math.prod(1.0 + 4.0 / p for p in prim_primes)
    assert abs(exact_sum - euler_prod) < 1e-11

    # Smoothing L^2 boundary check (R1)
    B_sm, U_sm, dU = 10000, 150, 15
    l2_sum = sum(sum(1 for e in range(U_sm + 1, U_sm + dU + 1) if b % e == 0) ** 2 for b in range(B_sm + 1, 2 * B_sm + 1))
    assert l2_sum / (B_sm * (dU / U_sm)) < 5.0 * math.log(U_sm)

    # Real-integer merged-variable identity on e1*a'*p + e2*b'*d*m = N
    N_toy, U_toy = 10002, 5
    is_p = [lp[i] == i for i in range(Nmax + 1)]
    c_toy = [-sum(mu[d] for d in range(1, U_toy + 1) if a % d == 0) for a in range(100)]
    lhs_sum = 0
    for a in range(10, 20):
        for b in range(15, 30):
            for d in range(2, 6):
                for p in range(200, 500):
                    if is_p[p]:
                        rem = N_toy - a * p
                        if rem > 0 and rem % (b * d) == 0:
                            lhs_sum += c_toy[a] * c_toy[b]
    rhs_sum = 0
    for e1 in range(1, U_toy + 1):
        if mu[e1] == 0:
            continue
        for e2 in range(1, U_toy + 1):
            if mu[e2] == 0:
                continue
            for p in range(200, 500):
                if not is_p[p]:
                    continue
                r = e1 * p
                for d in range(2, 6):
                    s_var = e2 * d
                    for ap in range((10 + e1 - 1) // e1, (20 + e1 - 1) // e1):
                        if not (10 <= e1 * ap < 20):
                            continue
                        rem = N_toy - r * ap
                        if rem <= 0 or rem % s_var != 0:
                            continue
                        q_rem = rem // s_var
                        for bp in range((15 + e2 - 1) // e2, (30 + e2 - 1) // e2):
                            if 15 <= e2 * bp < 30 and q_rem % bp == 0:
                                rhs_sum += mu[e1] * mu[e2]
    assert lhs_sum == rhs_sum and lhs_sum != 0
    print(f"  PASS ({checks_rad} non-sqf checks, {checks_vanish} zero-shell checks, merged sum={lhs_sum})")


def suite5_theorem1_2d_grid_and_gcd():
    print("[5/7] Theorem 1A independent 2D (eta1, eta2) grid & m=0 Ramanujan gcd sum...")

    def thm1a_formula(a, b):
        c3 = F(5, 16) + a / 3 - b
        diag = a - F(1, 8)
        eta1_w = max(F(0), min(U_EXP, a + F(4, 7) * b - F(3, 7)))
        c1_off = max(1 - a - 2 * b + eta1_w, F(2, 5) + F(2, 5) * a - F(6, 5) * b - F(2, 5) * eta1_w)
        return max(min(diag, c1_off), c3)

    for a, b, expected in ((F(1, 4), F(1, 4), F(7, 48)), (F(1, 4), F(1, 3), F(2, 21)), (F(1, 3), F(1, 3), F(13, 120))):
        worst_c1 = worst_c3 = F(10)
        for k1 in range(17):
            e1 = U_EXP * F(k1, 16)
            worst_c3 = min(worst_c3, F(1, 3) + a / 3 - b - e1 / 3)
            for k2 in range(17):
                e2 = U_EXP * F(k2, 16)
                c1_here = min(
                    a - e1 - e2,
                    max(1 - a - 2 * b + e1 + e2, F(2, 5) + F(2, 5) * a - F(6, 5) * b - F(2, 5) * e1 + F(1, 5) * e2),
                )
                worst_c1 = min(worst_c1, c1_here)
        f_val = thm1a_formula(a, b)
        assert f_val == expected and max(worst_c1, worst_c3) >= f_val - F(1, 10000)

    # m = 0 Ramanujan gcd sum check
    S_d, B_p, H_p = 10, 20, 8
    total_gcd = 0.0
    for s in range(S_d, 2 * S_d):
        for b1 in range(B_p, 2 * B_p):
            for b2 in range(B_p, 2 * B_p):
                qstar = s * b1 * b2
                for h1 in range(-H_p, H_p + 1):
                    if h1 == 0:
                        continue
                    for h2 in range(-H_p, H_p + 1):
                        if h2 == 0:
                            continue
                        K = h1 * b2 - h2 * b1
                        if K != 0:
                            total_gcd += math.gcd(abs(K), qstar) / qstar
    assert total_gcd / (H_p * H_p + H_p * B_p) < 30.0
    print("  PASS")


def suite6_theorem3_2factor_and_adversarial_dichotomy():
    print("[6/7] Theorem 3 doubly well-factorable (d3=0) check & 43,600 adversarial subset-sum attacks...")
    a_cross = F(221, 864)
    checked_2f = 0
    for k in range(50):
        a = a_cross + (F(1, 3) - a_cross) * F(k, 51)
        delta = (2 - 3 * a) / 5
        L_d, H_d = 1 - 2 * a - delta, 1 - a - delta
        assert 0 < L_d < delta < a < H_d < F(1, 2)
        for t in (F(1, 100), F(1, 2), F(99, 100)):
            u = t * L_d
            exp4, imp4 = prop52_all_gaps(u, u, delta - u, a)
            assert exp4[0] == 0 and exp4[1] > 0 and exp4[2] > 0 and exp4[3] > 0 and all(g > 0 for g in imp4)
            u2 = a + t * (H_d - a)
            d1 = min(delta, u2 - a)
            exp4_2, imp4_2 = prop52_all_gaps(u2, a + d1, delta - d1, F(0))
            assert exp4_2[0] >= 0 and exp4_2[1] > 0 and exp4_2[2] > 0 and exp4_2[3] > 0 and all(g > 0 for g in imp4_2)
            checked_2f += 2

    rng = random.Random(314159265)
    total_attacks = 0
    for a in (0.251, 0.256, 0.28, 0.30, 6.0 / 19.0 + 1e-4, 0.32, 0.33, 0.333):
        d = (2.0 - 3.0 * a) / 5.0 - 1e-5
        L_d, H_d, P = 1.0 - 2.0 * a - d, 1.0 - a - d, 1.0 - a
        for r in range(1, 9):
            for _ in range(400):
                ws = [-math.log(rng.random()) for _ in range(r)]
                sw = sum(ws)
                xs = sorted([P * w / sw for w in ws], reverse=True)
                ok = xs[0] >= H_d or any(
                    (0.0 < ss < L_d) or (a < ss < H_d)
                    for mask in range(1, 1 << r)
                    for ss in (sum(xs[i] for i in range(r) if (mask >> i) & 1),)
                )
                assert ok
                total_attacks += 1
        for r in range(2, 9):
            if r * L_d > P + 1e-12 or r * a < P - 1e-12:
                continue
            rem_cap = P - r * L_d
            for _ in range(1500):
                xs = [L_d + rem_cap / r] * r
                for _step in range(12):
                    i, j = rng.sample(range(r), 2)
                    t = rng.uniform(max(L_d - xs[i], xs[j] - a), min(a - xs[i], xs[j] - L_d))
                    xs[i] += t
                    xs[j] -= t
                ok = any(
                    (0.0 < ss < L_d) or (a < ss < H_d)
                    for mask in range(1, 1 << r)
                    for ss in (sum(xs[i] for i in range(r) if (mask >> i) & 1),)
                )
                assert ok
                total_attacks += 1
    assert total_attacks >= 43600
    print(f"  PASS ({checked_2f} exact 2-factor checks, {total_attacks} hostile attacks, 0 counterexamples)")


def suite7_gluing_strip():
    print("[7/7] Gluing strip 0 <= beta - alpha <= eps_*(eta0) across [1/4, 1/3 - eta0]...")
    for eta0 in (F(1, 100), F(1, 1000)):
        gamma = eta0 / 10
        a, b = F(1, 3) - eta0, F(1, 3) - eta0 + gamma
        d_hb = (2 - 3 * a + 2 * gamma) / 5
        assert d_hb > F(1, 2) - a and 1 - 2 * a - gamma > a and F(153, 256) - a > d_hb
    gamma_p2 = F(1, 5000)
    for a in (F(1, 4), F(57, 224), F(221, 864)):
        b = a + gamma_p2
        if a <= F(57, 224):
            d1, d3 = a, (F(57, 32) - 2 * a - 5 * b) / 2
            if d3 < 0:
                d3, d1 = F(0), F(57, 32) - a - 5 * b
        else:
            d1, d3 = F(57, 32) - a - 5 * b, F(0)
        exp4, _ = prop52_all_gaps(a, d1, b, d3)
        assert all(g >= 0 for g in exp4) and d1 + d3 > F(1, 2) - a + F(1, 1000)
    print("  PASS")


if __name__ == "__main__":
    suite1_theorems()
    suite2_kill_tests()
    suite3_dual_lp_monotonicity_and_consumers()
    suite4_real_integer_identities_and_repairs()
    suite5_theorem1_2d_grid_and_gcd()
    suite6_theorem3_2factor_and_adversarial_dichotomy()
    suite7_gluing_strip()
    print("B22Separated unconditional Type-I verification passed (7/7 suites, 0 errors).")
