#!/usr/bin/env python3
"""
Five finite checks for IP-31. No Stokes jump, family-wide GRH conclusion,
least splitting prime estimate or unbounded conductor result is tested here.
"""
from fractions import Fraction as F
import cmath
import math

EULER_GAMMA = 0.5772156649015328606
THETA_L = F(7, 32)


def sieve(limit):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = [False] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    omega_big = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_p[n] = True
            mu[n] = lam[n] = -1
            omega_big[n] = 1
        else:
            m = n // p
            lam[n] = -lam[m]
            omega_big[n] = omega_big[m] + 1
            mu[n] = 0 if m % p == 0 else -mu[m]
    return spf, is_p, mu, lam, omega_big


def suite1_prefactor_and_means(lam, omega_big):
    print("[1/5] Gibbs prefactor, two-level negative power means, I_{2,2}")
    c_inst = math.exp(4.0 * EULER_GAMMA)
    assert 10.062972 < c_inst < 10.062974
    # Positive powers have the opposite ordering. The density hypothesis is essential.
    assert F(45,100) + F(55,200) == F(29,40) > 2**(-0.5)
    assert 1/(1+math.log(2)) > 0.5
    theta_y = 2.0 ** (-0.5)
    for delta in (0.01, 0.1, 0.25, 0.49, 0.499):
        gm = 2.0 ** (-(1.0 - delta))
        assert gm < theta_y
        for beta in (0.1, 0.5, 1.0, 2.0):
            # Power mean M_{-beta} <= GM < theta_y for all beta > 0!
            m_neg_beta = (delta * (1.0 ** (-beta)) + (1.0 - delta) * (0.5 ** (-beta))) ** (-1.0 / beta)
            assert m_neg_beta <= gm + 1e-15 < theta_y
    # 1C. Key B I_{2,2}(N) = #{p1*p2 + q1*q2 = N} vanishes identically under w_- = 1 - lam(m)*lam(n)
    for N in (128, 2018):
        i22_true = 0
        i22_wminus = 0
        for m in range(4, N - 3):
            n = N - m
            if omega_big[m] == 2 and omega_big[n] == 2:
                i22_true += 1
                i22_wminus += 1 - lam[m] * lam[n]
        assert i22_true > 0 and i22_wminus == 0
    print(f"  e^(4 gamma)={c_inst:.6f}, M1(0.45)=0.725, negative orders below GM in samples, I22(w-)=0")


def prop52_ok(u, A, B, C):
    th = THETA_L
    if u <= 0 or A < 0 or B < 0 or C < 0:
        return False
    return all(x > 0 for x in (
        u - A, 1 - (2 * u + B + 2 * C), 2 - (th + u + A + 5 * B + 2 * C),
        2 - (2 * th * (u + C - B) + u + A + 5 * B + 2 * C),
        1 - (F(3, 2) * u + B + C), F(2, 3) - (A + B + C), 2 - (u + A + 2 * B + 2 * C),
    ))


def suite2_klr_and_jamedge_band():
    print("[2/5] Affine exponents and literal beta=1 two-factor gate")
    # 2A. Exact Kl_r ceilings: standard 4/(r+4), q-VdC strengthened 11/(4*(r+2))
    assert F(4, 3 + 4) == F(4, 7) > F(1, 2)
    for r in range(4, 9):
        assert F(4, r + 4) <= F(1, 2)
        assert F(11, 4 * (r + 2)) < F(1, 2)
    assert F(11, 4 * (4 + 2)) == F(11, 24)

    # 2B. Exact endpoint probes. The independent certificate solves all twelve branches.
    # For a = 1/2 + 1/1000, b = (1/5)^5 (u in {1/5, 2/5}), check all (A, B, C) assignments of (y1, a - y1, 0):
    a_val = F(1, 2) + F(1, 1000)
    def killed_by_p52(y1, b_u_list):
        y2 = a_val - y1
        for u in b_u_list:
            for A, B, C in (
                (F(0), y1, y2), (F(0), y2, y1),
                (y1, F(0), y2), (y2, F(0), y1),
                (y1, y2, F(0)), (y2, y1, F(0)),
            ):
                if prop52_ok(u, A, B, C):
                    return True
        return False
    # Balanced points for three lists and both endpoints of the fifth-power window.
    assert not killed_by_p52(a_val / 2, [F(1, 5), F(2, 5)])
    assert not killed_by_p52(a_val / 2, [F(1, 4), F(1, 2)])
    assert not killed_by_p52(a_val / 2, [F(1, 6), F(1, 3), F(1, 2)])
    assert not killed_by_p52(F(30, 100), [F(1, 5), F(2, 5)])
    assert killed_by_p52(F(31, 100), [F(1, 5), F(2, 5)])
    for j, expected in [(301, False), (302, True), (399, True), (400, False)]:
        assert killed_by_p52(F(j, 1000), [F(1,5), F(2,5)]) == expected
    print("  Kl4 <= 1/2, q-VdC bound 11/24. Strict .301 and .400 endpoints excluded, .302 accepted.")


def suite3_matrix_and_weight(is_p, mu, lam):
    print("[3/5] Jacobi matrix, singular series samples and finite w_evil identity")
    # 3A. Exact minimal polynomial (M_q^2 - I)(M_q - I/(q-1)) == 0 for non-principal Jacobi-Gauss matrix M_q
    for q in (5, 7, 11, 17, 23):
        N_val = 128
        # Find primitive root g mod q
        for g in range(2, q):
            if len({pow(g, k, q) for k in range(1, q)}) == q - 1:
                break
        dlog = {pow(g, k, q): k for k in range(q - 1)}
        # Characters chi_a (a = 1..q-2): chi_a(x) = exp(2*pi*i * a * dlog[x] / (q-1))
        m_dim = q - 2
        omega = [cmath.exp(2j * math.pi * k / (q - 1)) for k in range(q - 1)]
        # Jacobi sum J_q(bar_chi_a, chi_b) = sum_{x=2}^{q-1} bar_chi_a(x) chi_b(1 - x)
        M = [[0j] * m_dim for _ in range(m_dim)]
        n_idx = dlog[N_val % q]
        for i, a in enumerate(range(1, q - 1)):
            for j, b in enumerate(range(1, q - 1)):
                J_ab = 0j
                for x in range(2, q):
                    J_ab += omega[(-a * dlog[x] + b * dlog[(1 - x) % q]) % (q - 1)]
                pref = omega[(-a * n_idx + b * n_idx) % (q - 1)] / (q - 1)
                M[i][j] = pref * J_ab
        # Check Hermiticity & minimal polynomial (M^2 - I)(M - I/(q-1)) == 0
        def matmul(A, B):
            return [[sum(A[r][k] * B[k][c] for k in range(m_dim)) for c in range(m_dim)] for r in range(m_dim)]
        M2 = matmul(M, M)
        M2_mI = [[M2[r][c] - (1.0 if r == c else 0.0) for c in range(m_dim)] for r in range(m_dim)]
        M_m1 = [[M[r][c] - (1.0 / (q - 1) if r == c else 0.0) for c in range(m_dim)] for r in range(m_dim)]
        P = matmul(M2_mI, M_m1)
        max_poly_err = max(abs(P[r][c]) for r in range(m_dim) for c in range(m_dim))
        max_herm_err = max(abs(M[r][c] - M[c][r].conjugate()) for r in range(m_dim) for c in range(m_dim))
        tr_val = sum(M[r][r] for r in range(m_dim))
        assert max_poly_err < 1e-11 and max_herm_err < 1e-12 and abs(tr_val - 1.0 / (q - 1)) < 1e-11

        frob2 = sum(abs(x)**2 for row in M for x in row)
        target = F(q-3) + F(1, (q-1)**2)
        assert abs(frob2-float(target)) < 1e-11 and frob2 < m_dim
        print(f"  q={q} squared Frobenius={target}, annihilator error={max_poly_err:.2e}")
    # 3B. Evaluate the singular series formula only.
    C2 = 0.6601618158468696
    def singular_series(N):
        if N % 2 == 1:
            return 0.0
        val = 2.0 * C2
        tmp = N
        while tmp % 2 == 0:
            tmp //= 2
        p = 3
        while p * p <= tmp:
            if tmp % p == 0:
                val *= (p - 1.0) / (p - 2.0)
                while tmp % p == 0:
                    tmp //= p
            p += 2
        if tmp > 2:
            val *= (tmp - 1.0) / (tmp - 2.0)
        return val
    assert singular_series(105) == 0.0 and singular_series(1001) == 0.0
    assert abs(singular_series(2310) - 4.6946) < 5e-4

    # 3C. Exact Delta T_evil identity on N=2018 (e2'=1, a > sqrt(N)) & top-corner constant (zeta(2s)/zeta(s))''|_{s=1}
    N_ev = 2018
    sqN = math.isqrt(N_ev)
    # Direct difference between w_evil and true on a*e1' + p = N (e1' >= 2, a > sqN, p prime):
    # w_evil(m, p) = 1 - lam(m)*lam(p) = 1 + lam(a)*lam(e1') when m = a*e1' is composite, p is prime!
    # So w_evil - 1 = +lam(a)*lam(e1'), weighted by mu(a)*mu(p)*(log e1')^2 = -mu^2(a)*lam(e1')*(log e1')^2!
    diff_direct = 0.0
    diff_formula = 0.0
    for p in range(3, N_ev - 2):
        if not is_p[p]:
            continue
        m = N_ev - p
        if is_p[m]:
            continue
        for a in range(sqN + 1, m):
            if m % a == 0 and mu[a] != 0:
                e1 = m // a
                if e1 >= 2:
                    w = math.log(e1) ** 2
                    w_evil = (1 + int(is_p[m])*lam[p]) * (1 + int(is_p[p])*lam[m])
                    diff_direct += (w_evil - 1) * mu[a] * mu[p] * w
                    diff_formula += -(mu[a] ** 2) * lam[e1] * w
    assert abs(diff_direct - diff_formula) < 1e-11 and abs(diff_direct) > 1.0
    # Top-corner constant 4*zeta'(2) - 2*gamma*zeta(2) = -5.64916... != 0
    zeta2 = (math.pi ** 2) / 6.0
    M_tail = 200000
    zeta2_prime = -(math.fsum(math.log(n) / (n * n) for n in range(1, M_tail)) + (math.log(M_tail) + 1.0) / M_tail)
    top_const = 4.0 * zeta2_prime - 2.0 * EULER_GAMMA * zeta2
    width = 4*math.log(M_tail)/M_tail**2
    assert -5.649165 < top_const-width <= top_const < -5.649155
    print(f"  S(105)=0 S(2310)={singular_series(2310):.5f} Delta={diff_direct:.7f} top={top_const:.8f}")


def f2_rank(rows):
    """Exact Gaussian elimination over F_2 using Python arbitrary-precision int bitmasks."""
    basis = {}
    for x in rows:
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def is_prime_det(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n)+1))


def suite4_gamma_kfa_conductor_wall(spf, is_p):
    print("[4/5] Kummer ranks over F2 and explicit Legendre witnesses")
    def sqfree_mask(n, p_to_bit):
        mask = 0
        x = n
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            if e % 2 == 1:
                mask |= (1 << p_to_bit[p])
        return mask

    for N, exp_r_odd, exp_e12, exp_e13 in [(128, 6, 3, 4), (105, 0, 0, None), (2310, 228, 114, 148)]:
        primes_lt = [p for p in range(2, N) if is_p[p]]
        p_to_bit = {p: idx for idx, p in enumerate(primes_lt)}
        P_odd = [p for p in primes_lt if p > 2]
        r_odd = sum(1 for p in P_odd if is_p[N - p] and (N - p) > 2)
        assert r_odd == exp_r_odd
        # Theorem 1: E_{1/2}(N) = rank(L_N + K_{<=N/2}) - rank(K_{<=N/2})
        K_half = [1 << p_to_bit[p] for p in primes_lt if p <= N // 2]
        L_N = [sqfree_mask(N - p, p_to_bit) for p in P_odd]
        e12 = f2_rank(K_half + L_N) - len(K_half)
        assert e12 == exp_e12
        if exp_e13 is not None:
            K_third_odd = [1 << p_to_bit[p] for p in P_odd if p <= N // 3]
            e13 = f2_rank(K_third_odd + L_N) - len(K_third_odd)
            assert e13 == exp_e13
        if N == 2310:
            # Theorem 3: Primorial coprime Kummer wall p^*(2310) = 13 -> collapse 242 vs 35 = 6.91x!
            p_star = next(p for p in P_odd if N % p != 0)
            assert p_star == 13
            K_perp = [1 << p_to_bit[p] for p in P_odd if N % p != 0 and p <= N // p_star]
            L_perp = [sqfree_mask(N - p, p_to_bit) for p in P_odd if N % p != 0]
            dim_K_perp, dim_L_perp = len(K_perp), f2_rank(L_perp)
            assert dim_K_perp == 35 and dim_L_perp == 242

    # Theorem 4: Live external Frobenius witnesses strictly OUTSIDE [1, N]!
    # N = 128: ell_1 = 48,473,881 is prime, == 1 mod 8, (q/ell_1)=+1 for all q<=64, Sigma=24/30 => Delta=3 (certifies r_odd>=6!)
    ell_128 = 48473881
    assert ell_128 > 128 and ell_128 % 8 == 1 and is_prime_det(ell_128)
    for q in range(2, 65):
        if is_p[q]:
            assert legendre(q, ell_128) == 1
    P128 = [p for p in range(3, 128) if is_p[p]]
    sig_128 = sum(legendre(128 - p, ell_128) for p in P128)
    delta_128 = (len(P128) - sig_128) // 2
    assert len(P128) == 30 and sig_128 == 24 and delta_128 == 3

    # N = 105 (ODD): ell_105 = 9,257,329 is prime, totally split at all q<=52, Sigma=26/26 => Delta=0 (0 false positives!)
    ell_105 = 9257329
    assert ell_105 > 105 and ell_105 % 8 == 1 and is_prime_det(ell_105)
    for q in range(2, 53):
        if is_p[q]:
            assert legendre(q, ell_105) == 1
    P105 = [p for p in range(3, 105) if is_p[p]]
    sig_105 = sum(legendre(105 - p, ell_105) for p in P105)
    assert len(P105) == 26 and sig_105 == 26
    print("  ranks at 2310: 242 and 35. N=128: signs 24/30. N=105: signs 26/26.")


def suite5_odd_prime_counts():
    print("[5/5] Counts of small odd primes only")
    _, is_p_big, _, _, _ = sieve(10010)
    pi_672 = sum(1 for p in range(3, 2018 // 3 + 1) if is_p_big[p])
    pi_10010 = sum(1 for p in range(3, 30030 // 3 + 1) if is_p_big[p])
    assert pi_672 == 120 and pi_10010 == 1230
    print(f"  odd primes up to 672: {pi_672}, up to 10010: {pi_10010}. No least-prime bound.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    spf, is_p, mu, lam, omega_big = sieve(3000)
    suite1_prefactor_and_means(lam, omega_big)
    suite2_klr_and_jamedge_band()
    suite3_matrix_and_weight(is_p, mu, lam)
    suite4_gamma_kfa_conductor_wall(spf, is_p)
    suite5_odd_prime_counts()
    print("IP-31 finite checks passed.")
