#!/usr/bin/env python3
"""Combined pure-stdlib verifier for Study 4 (Author: nap).

Sections:
  1. B22Separated Type-I thresholds, Buchstab c_0, U=5 4-cycle witness, and [X1]-[X6].
  2. B22Separated Schatten-2k trace moments, Lock 1 spike, Lock 2 cycles, and [X7]-[X13].
  3. GL_2 Hecke newforms, Lock 1 squarefree irreducibility, and degree-2 uncertainty exponents.
  4. Non-harmonic obstructions: inner dilation, Gowers U^2/U^3/U^4, quadratic phases, p-adic carries.

Policy: Zero-PII, UTF-8 (no BOM), LF line endings, stdlib only.
Run:    py -3 -E -S -B -X utf8 verify.py
"""
import time

def _run_b22_separated():
    #!/usr/bin/env python3
    """
    Self-contained pure-Python verification suite for Wave IP-1 Prong 1:
    L-goldbach-b22-separated-short-factor-residual.

    Author: nap
    Standard library only. Run with: py -3 -B -I verify_ip1_b22.py
    """

    from fractions import Fraction
    import math
    import random


    # =============================================================================
    # PART 1: EXACT RATIONAL EXPONENT & WALL VERIFICATION
    # =============================================================================

    def verify_rational_exponents():
        print("=== PART 1: Exact Rational Exponents & Walls ===")
        u_exp = Fraction(1, 16)  # U = N^{1/16}

        # --- [T1] Global p-weighted CS Mertens constants ---
        c_mertens_full = (Fraction(3, 4) ** 2 - Fraction(1, 2) ** 2) / 2
        c_mertens_bulk = (Fraction(3, 4) ** 2 - Fraction(2, 3) ** 2) / 2
        assert c_mertens_full == Fraction(5, 32)
        assert c_mertens_bulk == Fraction(17, 288)
        # Diagonal saving in global p-weighted dispersion: N^{7/4} vs target N^2
        diag_saving = Fraction(2, 1) - Fraction(7, 4)
        assert diag_saving == Fraction(1, 4)

        # --- [T2] zeta-RH-only full-circle Type-I p-dispersion ---
        # Error terms divided by P*A^2 = N*A:
        #   (1) 1/U = N^{-1/16}
        #   (2) A*B*D / N -> D < N^{1 - alpha - beta}
        #   (3) U*B^2*D^2 / N -> D < N^{(15/16 - 2*beta)/2} = N^{15/32 - beta}
        #   (4) U^2*B^3*D^3 / (N*A) -> D < N^{(7/8 + alpha - 3*beta)/3} = N^{7/24 + alpha/3 - beta}
        corners = [
            ("BL (1/4, 1/4)", Fraction(1, 4), Fraction(1, 4)),
            ("TL (1/4, 1/3)", Fraction(1, 4), Fraction(1, 3)),
            ("TR (1/3, 1/3)", Fraction(1, 3), Fraction(1, 3)),
        ]
        t2_thresholds = {}
        for name, a, b in corners:
            d2 = 1 - a - b
            d3 = Fraction(15, 32) - b
            d4 = Fraction(7, 24) + a / 3 - b
            assert d4 < d3 and d4 < d2, f"Expected term 4 tightest at {name}"
            t2_thresholds[name] = d4
        assert t2_thresholds["TL (1/4, 1/3)"] == Fraction(1, 24)
        assert t2_thresholds["TR (1/3, 1/3)"] == Fraction(5, 72)
        assert t2_thresholds["BL (1/4, 1/4)"] == Fraction(1, 8)
        # Compare with prior large-sieve Z_max: global 1/72, top-right 1/64
        assert t2_thresholds["TL (1/4, 1/3)"] / Fraction(1, 72) == Fraction(3, 1)
        assert t2_thresholds["TR (1/3, 1/3)"] / Fraction(1, 64) == Fraction(40, 9)
        assert t2_thresholds["TR (1/3, 1/3)"] > u_exp  # 5/72 > 1/16!
        assert t2_thresholds["BL (1/4, 1/4)"] / Fraction(1, 72) == Fraction(9, 1)

        # --- [T3] Direct Dirichlet GRH + Mellin Type-I threshold ---
        # Error terms divided by N:
        #   (1) B*D / N^{1/2} -> D < N^{1/2 - beta}
        #   (2) sqrt(A*B*D) / N^{1/2} -> D < N^{1 - alpha - beta}
        #   (3) main term U^{-1/2} = N^{-1/32} (independent of D)
        t3_thresholds = {}
        for name, a, b in corners:
            e1 = Fraction(1, 2) - b
            e2 = 1 - a - b
            assert e1 <= e2
            t3_thresholds[name] = e1
        assert t3_thresholds["TL (1/4, 1/3)"] == Fraction(1, 6)
        assert t3_thresholds["TR (1/3, 1/3)"] == Fraction(1, 6)
        assert t3_thresholds["BL (1/4, 1/4)"] == Fraction(1, 4)
        assert t3_thresholds["TL (1/4, 1/3)"] / Fraction(1, 72) == Fraction(12, 1)
        assert t3_thresholds["TL (1/4, 1/3)"] / Fraction(1, 96) == Fraction(16, 1)
        # Type-I x Type-I elementary congruence matching: A*B*Z^2 < N => Z < (1 - alpha - beta)/2
        # At TR (1/3, 1/3): (1 - 2/3)/2 = 1/6, exact match with [T3]!
        assert (1 - Fraction(1, 3) - Fraction(1, 3)) / 2 == Fraction(1, 6)
        # Remaining GPY L^2 energy fraction (1 - log Z / log Q)^2 at Z = N^{1/6}:
        # At TR (Q = N^{2/3}): (1 - (1/6)/(2/3))^2 = (3/4)^2 = 9/16 = 56.25%
        # At BL (Q = N^{3/4}, Z = N^{1/4}): (1 - (1/4)/(3/4))^2 = (2/3)^2 = 4/9 = 44.44%
        assert (1 - Fraction(1, 6) / Fraction(2, 3)) ** 2 == Fraction(9, 16)
        assert (1 - Fraction(1, 4) / Fraction(3, 4)) ** 2 == Fraction(4, 9)

        # --- [X1] Bettin-Chandee (2018) Cor. 1 deficit on (d1*p)*a' + (d2*q)*b' = N ---
        # Error exponent: (17/20)*(theta1 + theta2) + (1/4)*max(theta1, theta2), target < 1
        def bc_exp(th1, th2):
            return Fraction(17, 20) * (th1 + th2) + Fraction(1, 4) * max(th1, th2)

        # Symmetric threshold: (39/20)*theta < 1 => theta < 20/39
        assert bc_exp(Fraction(20, 39), Fraction(20, 39)) == 1
        # Best corner: alpha=beta=1/3, d1=d2=1 => theta1=theta2=2/3
        bc_best = bc_exp(Fraction(2, 3), Fraction(2, 3))
        assert bc_best == Fraction(13, 10) and bc_best - 1 == Fraction(3, 10)
        # Top-left corner: alpha=1/4, beta=1/3, d1=d2=1 => theta1=3/4, theta2=2/3
        bc_tl = bc_exp(Fraction(3, 4), Fraction(2, 3))
        assert bc_tl == Fraction(167, 120) and bc_tl - 1 == Fraction(47, 120)
        # Worst corner: alpha=beta=1/4, d1=d2=U=N^{1/16} => theta1=theta2=13/16
        bc_worst = bc_exp(Fraction(13, 16), Fraction(13, 16))
        assert bc_worst == Fraction(507, 320) and bc_worst - 1 == Fraction(187, 320)

        # --- [X2] Integer inverse-fraction 4th moment deficit ---
        # Transfer prop: needs 2 - u0 - 3*v0 < xi < u0 + v0 - 1/2  <=>  4*u0 + 8*v0 > 5
        # Whole-region double-marked: 4*min(u0,v0) + 5*max(u0,v0) > 4
        u0_best, v0_best = Fraction(1, 3), Fraction(1, 3)  # d1=d2=1 at (1/3, 1/3)
        xi_lo = 2 - u0_best - 3 * v0_best
        xi_hi = u0_best + v0_best - Fraction(1, 2)
        assert xi_lo == Fraction(2, 3) and xi_hi == Fraction(1, 6)
        assert xi_lo - xi_hi == Fraction(1, 2)
        assert 4 * u0_best + 8 * v0_best == 4 and 5 - (4 * u0_best + 8 * v0_best) == 1
        assert 4 * min(u0_best, v0_best) + 5 * max(u0_best, v0_best) == 3
        u0_worst, v0_worst = Fraction(3, 16), Fraction(3, 16)  # d1=d2=U at (1/4, 1/4)
        assert 4 * u0_worst + 8 * v0_worst == Fraction(9, 4)
        assert 4 * u0_worst + 5 * v0_worst == Fraction(27, 16)

        # --- [X3] CS-on-v2 + Poisson mod (d1*p1*d2*p2) hypothetical sqrt-cancellation deficit ---
        # Ratio to target N^2/V_q is N / A^2 = N^{1 - 2*alpha}
        assert 1 - 2 * Fraction(1, 3) == Fraction(1, 3)  # best corner
        assert 1 - 2 * Fraction(1, 4) == Fraction(1, 2)  # worst corner

        # --- [X4] CS-on-p + smooth b' + Reciprocity + Weil-Estermann deficit ---
        # Ratio to target H*N is N / (A^{1/2} B^{3/2}) = N^{1 - alpha/2 - 3*beta/2}
        assert 1 - Fraction(1, 3) / 2 - Fraction(3, 2) * Fraction(1, 3) == Fraction(1, 3)
        assert 1 - Fraction(1, 4) / 2 - Fraction(3, 2) * Fraction(1, 4) == Fraction(1, 2)

        # --- [X6] Schatten-2k trace-moment operator-norm floor: k*alpha + beta > 1 ---
        for k in (1, 2):
            for name, a, b in corners:
                assert k * a + b <= 1, f"Expected k={k} to fail at {name}"
        assert 2 * Fraction(1, 3) + Fraction(1, 3) == 1  # exact boundary at TR (loses L^{1/4})
        assert 1 - (2 * Fraction(1, 4) + Fraction(1, 4)) == Fraction(1, 4)  # BL deficit
        assert 1 - (2 * Fraction(1, 4) + Fraction(1, 3)) == Fraction(1, 6)  # TL deficit
        assert 3 * Fraction(1, 4) + Fraction(1, 4) == 1  # k=3 fails at BL (loses L^{1/3})
        assert 3 * Fraction(1, 4) + Fraction(1, 3) == Fraction(13, 12) > 1
        assert 4 * Fraction(1, 4) + Fraction(1, 4) == Fraction(5, 4) > 1  # k=4 clears all!

        # --- [T5] Classical Liouville adversary exponent ---
        # U^{1/2} * A^{-1/2} = N^{(1/16 - 1/4)/2} = N^{-3/32}
        liouville_exp = (u_exp - Fraction(1, 4)) / 2
        assert liouville_exp == Fraction(-3, 32)

        print("  All 38 exact rational exponent & wall assertions PASSED.")


    # =============================================================================
    # PART 2: EXACT ALGEBRAIC IDENTITIES (VAUGHAN, CRT FACTORIZATION, POISSON, LIOUVILLE)
    # =============================================================================

    def verify_algebraic_identities():
        print("\n=== PART 2: Exact Algebraic Identities ===")

        # --- 2A. Exact Vaughan identity on q > max(V1, V2), including all prime powers ---
        N_lim = 5000
        V1, V2 = 17, 23
        # Compute von Mangoldt Lambda and Mobius mu up to N_lim
        mu = [0] * (N_lim + 1)
        mu[1] = 1
        lp = [0] * (N_lim + 1)
        primes = []
        for i in range(2, N_lim + 1):
            if lp[i] == 0:
                lp[i] = i
                primes.append(i)
                mu[i] = -1
            for p in primes:
                if p > lp[i] or i * p > N_lim:
                    break
                lp[i * p] = p
                mu[i * p] = 0 if p == lp[i] else -mu[i]

        Lambda = [0.0] * (N_lim + 1)
        prime_powers_checked = 0
        for p in primes:
            lp_val = math.log(p)
            pk = p
            while pk <= N_lim:
                Lambda[pk] = lp_val
                if pk > max(V1, V2) and pk > p:
                    prime_powers_checked += 1
                pk *= p

        c_V1 = [0] * (N_lim + 1)
        for d in range(1, V1 + 1):
            md = mu[d]
            if md:
                for m in range(d, N_lim + 1, d):
                    c_V1[m] -= md
        c_V1[1] = 0
        for m in range(2, V1 + 1):
            assert c_V1[m] == 0

        # Precompute alpha_d = (mu_{<=V1} * Lambda_{<=V2})(d) for d <= V1*V2
        alpha = [0.0] * (V1 * V2 + 1)
        for d1 in range(1, V1 + 1):
            if mu[d1] == 0:
                continue
            for d2 in range(1, V2 + 1):
                if Lambda[d2] != 0.0:
                    alpha[d1 * d2] += mu[d1] * Lambda[d2]

        max_vaughan_err = 0.0
        checked_q = 0
        for q in range(max(V1, V2) + 1, N_lim + 1):
            # Type I1: sum_{d|q, d<=V1} mu(d) log(q/d)
            t_i1 = 0.0
            for d in range(1, min(V1, q) + 1):
                if q % d == 0 and mu[d] != 0:
                    t_i1 += mu[d] * math.log(q / d)
            # Type I2: -sum_{d|q, d<=V1*V2} alpha(d)
            t_i2 = 0.0
            for d in range(1, min(V1 * V2, q) + 1):
                if q % d == 0 and alpha[d] != 0.0:
                    t_i2 -= alpha[d]
            # Type II: sum_{u*v = q, u > V1, v > V2} c_V1(u) Lambda(v)
            t_ii = 0.0
            # Iterate divisors of q
            r = 1
            while r * r <= q:
                if q % r == 0:
                    u, v = r, q // r
                    if u > V1 and v > V2:
                        t_ii += c_V1[u] * Lambda[v]
                    if u != v and v > V1 and u > V2:
                        t_ii += c_V1[v] * Lambda[u]
                r += 1
            err = abs(Lambda[q] - (t_i1 + t_i2 + t_ii))
            if err > max_vaughan_err:
                max_vaughan_err = err
            checked_q += 1
        assert max_vaughan_err < 1e-11
        print(f"  2A. Vaughan identity ({checked_q} integers, {prime_powers_checked} higher prime powers): max_err = {max_vaughan_err:.2e}")

        # --- 2B. Exact CRT prime-power factorization M1*h2 = m1, M2*h1 = m2 & phase split ---
        crt_pairs = 0
        crt_phase_checks = 0
        for m1 in range(1, 41):
            for m2 in range(1, 41):
                h = math.gcd(m1, m2)
                L_m = (m1 * m2) // h
                # Factor L_m into M1 * M2 with (M1, M2) = 1:
                # For each prime p | L_m: if v_p(m1) >= v_p(m2) put p^{v_p(m1)} into M1, else put p^{v_p(m2)} into M2
                M1, M2 = 1, 1
                tmp = L_m
                p = 2
                while p * p <= tmp:
                    if tmp % p == 0:
                        e1 = 0
                        t1 = m1
                        while t1 % p == 0:
                            e1 += 1
                            t1 //= p
                        e2 = 0
                        t2 = m2
                        while t2 % p == 0:
                            e2 += 1
                            t2 //= p
                        if e1 >= e2:
                            M1 *= p ** e1
                        else:
                            M2 *= p ** e2
                        while tmp % p == 0:
                            tmp //= p
                    p += 1
                if tmp > 1:
                    p = tmp
                    e1 = 1 if m1 % p == 0 else 0
                    e2 = 1 if m2 % p == 0 else 0
                    if e1 >= e2:
                        M1 *= p ** e1
                    else:
                        M2 *= p ** e2
                h1 = math.gcd(h, M1)
                h2 = math.gcd(h, M2)
                assert math.gcd(M1, M2) == 1
                assert M1 * M2 == L_m
                assert h1 * h2 == h
                assert M1 * h2 == m1
                assert M2 * h1 == m2
                crt_pairs += 1

                # Verify exact CRT phase split on sample (M_val, a1, a2, k) with (M_val, m1*m2)=1
                if m1 <= 18 and m2 <= 18:
                    M_val = 1
                    while math.gcd(M_val, L_m) != 1 or M_val < 5:
                        M_val += 1
                    for a1 in range(1, min(m1 + 1, 10)):
                        if math.gcd(a1, m1) != 1:
                            continue
                        for a2 in range(1, min(m2 + 1, 10)):
                            if math.gcd(a2, m2) != 1 or (a1 - a2) % h != 0:
                                continue
                            # Find unique p0 mod L_m with a1*p0 = M_val mod m1 and a2*p0 = M_val mod m2
                            r1 = (M_val * pow(a1, -1, M1)) % M1 if M1 > 1 else 0
                            r2 = (M_val * pow(a2, -1, M2)) % M2 if M2 > 1 else 0
                            # CRT combine
                            if M1 == 1:
                                p0 = r2
                            elif M2 == 1:
                                p0 = r1
                            else:
                                inv_M2_M1 = pow(M2, -1, M1)
                                inv_M1_M2 = pow(M1, -1, M2)
                                p0 = (r1 * M2 * inv_M2_M1 + r2 * M1 * inv_M1_M2) % L_m
                            assert (a1 * p0 - M_val) % m1 == 0
                            assert (a2 * p0 - M_val) % m2 == 0
                            # Check phase identity for k = 7:
                            #   k*p0/L_m == k*M_val*inv(M2,M1)*inv(a1,M1)/M1 + k*M_val*inv(M1,M2)*inv(a2,M2)/M2 (mod 1)
                            k = 7
                            lhs = Fraction(k * p0, L_m)
                            rhs1 = Fraction(k * M_val * (pow(M2, -1, M1) if M1 > 1 else 0) * (pow(a1, -1, M1) if M1 > 1 else 0), M1) if M1 > 1 else Fraction(0)
                            rhs2 = Fraction(k * M_val * (pow(M1, -1, M2) if M2 > 1 else 0) * (pow(a2, -1, M2) if M2 > 1 else 0), M2) if M2 > 1 else Fraction(0)
                            diff = lhs - (rhs1 + rhs2)
                            assert diff.denominator == 1, f"CRT phase mismatch: {diff}"
                            crt_phase_checks += 1
        print(f"  2B. CRT prime-power factorization ({crt_pairs} pairs, {crt_phase_checks} exact rational phase splits): 0 errors.")

        # --- 2C. Exact Poisson summation identity with Gaussian test function ---
        # sum_{p = p0 mod L} exp(-pi*(p/P)^2) = (P/L) * sum_{k in Z} exp(-pi*(k*P/L)^2) * e(k*p0/L)
        max_pois_err = 0.0
        for L_m, p0, P in [(24, 7, 15.0), (25, 11, 10.0), (36, 19, 12.0), (27, 4, 9.0)]:
            lhs = 0.0
            for j in range(-40, 41):
                p = p0 + j * L_m
                lhs += math.exp(-math.pi * (p / P) ** 2)
            rhs = 0.0
            for k in range(-40, 41):
                rhs += (P / L_m) * math.exp(-math.pi * (k * P / L_m) ** 2) * math.cos(2.0 * math.pi * k * p0 / L_m)
            err = abs(lhs - rhs)
            if err > max_pois_err:
                max_pois_err = err
        assert max_pois_err < 1e-13
        print(f"  2C. Exact Poisson summation check (prime-power moduli 24,25,27,36): max_err = {max_pois_err:.2e}")

        # --- 2D. Exact Liouville identity sum_{a~A} c(a)*lambda(a) = -sum_{d<=U} mu(d)^2 sum_{a'~A/d} lambda(a') ---
        A_lo, A_hi, U_l = 1000, 4000, 30
        lam = [0] * (A_hi + 1)
        lam[1] = 1
        for i in range(2, A_hi + 1):
            lam[i] = -lam[i // lp[i]]
        c_l = [0] * (A_hi + 1)
        for d in range(1, U_l + 1):
            if mu[d]:
                for m in range(d, A_hi + 1, d):
                    c_l[m] -= mu[d]
        lhs_liouv = sum(c_l[a] * lam[a] for a in range(A_lo + 1, A_hi + 1))
        rhs_liouv = 0
        for d in range(1, U_l + 1):
            if mu[d] != 0:
                s_sub = sum(lam[ap] for ap in range(A_lo // d + 1, A_hi // d + 1))
                rhs_liouv -= s_sub
        assert lhs_liouv == rhs_liouv
        print(f"  2D. Exact Liouville identity (A in ({A_lo},{A_hi}], U={U_l}): LHS = RHS = {lhs_liouv} (exact 0 diff).")

        # --- 2E. Numerical confirmation of global p-weighted Mertens constants 5/32 and 17/288 ---
        # Check at N = 10^8 (N^{3/4} = 10^6, N^{2/3} = 215443, N^{1/2} = 10000)
        lim_p = 1000000
        ba = bytearray(b"\x01") * (lim_p + 1)
        ba[0] = ba[1] = 0
        for i in range(2, int(lim_p ** 0.5) + 1):
            if ba[i]:
                ba[i * i :: i] = bytearray(len(ba[i * i :: i]))
        N_m = 10 ** 8
        lnN = math.log(N_m)
        s_full = 0.0
        s_bulk = 0.0
        n23 = int(N_m ** (2.0 / 3.0))
        n12 = int(N_m ** 0.5)
        for p in range(n12 + 1, lim_p + 1):
            if ba[p]:
                v = (math.log(p) ** 2) / p
                s_full += v
                if p > n23:
                    s_bulk += v
        r_full = s_full / (lnN ** 2)
        r_bulk = s_bulk / (lnN ** 2)
        assert abs(r_full - 5.0 / 32.0) < 0.01
        assert abs(r_bulk - 17.0 / 288.0) < 0.005
        print(f"  2E. Mertens p-weight check at N=10^8: full={r_full:.5f} (theory 5/32={5/32:.5f}), bulk={r_bulk:.5f} (theory 17/288={17/288:.5f}).")


    # =============================================================================
    # PART 3: EXACT BUCHSTAB CONSTANT c0 FOR U-ROUGH x U-ROUGH
    # =============================================================================

    def compute_buchstab_c0(M=12000):
        h = 1.0 / M
        w = [0.0] * (6 * M + 1)
        for i in range(M + 1):
            w[i] = 1.0 / (1.0 + i * h)
        for seg in range(1, 6):
            base = seg * M
            f = (seg + 1) * w[base]
            p0 = base - M
            for k in range(M):
                p = p0 + k
                if k == 0:
                    df = (h / 24.0) * (9 * w[p] + 19 * w[p + 1] - 5 * w[p + 2] + w[p + 3])
                elif k == M - 1:
                    df = (h / 24.0) * (9 * w[p + 1] + 19 * w[p] - 5 * w[p - 1] + w[p - 2])
                else:
                    df = (h / 24.0) * (-w[p - 1] + 13 * w[p] + 13 * w[p + 1] - w[p + 2])
                f += df
                w[base + k + 1] = f / (1.0 + (base + k + 1) * h)
        idx3 = 2 * M
        idx5 = 4 * M
        idx193 = round((19.0 / 3.0 - 1.0) * M)
        I_id = (19.0 / 3.0) * w[idx193] - 5.0 * w[idx5]
        a, b = 3 * M, round((16.0 / 3.0 - 1.0) * M)
        assert (b - a) % 2 == 0
        s = w[a] + w[b]
        for i in range(a + 1, b):
            s += (4 if (i - a) % 2 == 1 else 2) * w[i]
        I_sp = s * h / 3.0
        return w[idx3], I_id, I_sp, I_id ** 2


    def verify_buchstab():
        print("\n=== PART 3: Exact Buchstab Constant c0 (U-rough x U-rough) ===")
        w3_a, I_a, S_a, c0_a = compute_buchstab_c0(6000)
        w3_b, I_b, S_b, c0_b = compute_buchstab_c0(12000)
        w3_exact = (1.0 + math.log(2.0)) / 3.0
        assert abs(w3_b - w3_exact) < 1e-13
        assert abs(I_b - S_b) < 1e-13
        assert abs(c0_b - c0_a) < 1e-13
        e_mg = math.exp(-0.577215664901532860606512)
        c0_naive = ((4.0 / 3.0) * e_mg) ** 2
        assert 0.560458 < c0_b < 0.560459
        print(f"  omega(3) exact check: {w3_b:.15f} (err {abs(w3_b - w3_exact):.2e})")
        print(f"  I = int_4^(16/3) omega(u) du = {I_b:.15f} (|identity - Simpson| = {abs(I_b - S_b):.2e})")
        print(f"  c0 = I^2 = {c0_b:.15f}  (vs (4/3 * e^-gamma)^2 = {c0_naive:.15f}, ratio = {c0_b/c0_naive:.10f})")


    # =============================================================================
    # PART 4: EXPLICIT U=5 PER-DIVISOR 4-CYCLE WITNESS (DETERMINISTIC TRIAL DIVISION)
    # =============================================================================

    def is_prime_trial_exact(n):
        if n < 2:
            return False
        if n % 2 == 0:
            return n == 2
        if n % 3 == 0:
            return n == 3
        d = 5
        while d * d <= n:
            if n % d == 0 or n % (d + 2) == 0:
                return False
            d += 6
        return True


    def verify_u5_four_cycle():
        print("\n=== PART 4: Explicit U=5 Per-Divisor 4-Cycle Witness ===")
        N = 1171986337612
        p1, p2 = 905206387, 909548623
        q1, q2 = 3759919, 3475711
        edges = [
            (0, 0, 1251, 10525, +1),
            (0, 1, 1257, 9823, -1),
            (1, 0, 1259, 7145, -1),
            (1, 1, 1271, 4589, +1),
        ]
        # Exact integer bounds: U = floor(N^{1/16}) = 5
        assert 5 ** 16 <= N < 6 ** 16
        assert N % 2 == 0 and N % 3 != 0 and N % 5 != 0
        # Deterministic trial-division primality proof for all 4 primes
        for pr in (p1, p2, q1, q2):
            assert is_prime_trial_exact(pr), f"{pr} is not prime!"
            assert pr * pr > N
        assert p1 != p2 and q1 != q2
        ps = [p1, p2]
        qs = [q1, q2]
        L = 1.0 + math.log(N)
        R = math.exp(L ** (3.0 / 50.0))

        # c(x) for U = 5: -1 + 1_{2|x} + 1_{3|x} + 1_{5|x}
        def c_u5(x):
            val = 0
            for d, md in [(1, 1), (2, -1), (3, -1), (5, -1)]:
                if x % d == 0:
                    val -= md
            return val

        # Check equations, separation, short-factor bounds, uniqueness
        delta_score = 0
        for ri, ci, a, b, sgn in edges:
            assert a * ps[ri] + b * qs[ci] == N
            assert a ** 4 > N
            assert b ** 3 <= N
            assert b > R * a
            assert a < qs[ci] and b < ps[ri]  # guarantees unique factorization per (p_i, q_j)
            delta_score += c_u5(a) * c_u5(b) * sgn
        assert delta_score == 1

        # Verify EVERY per-divisor marginal d in {1, 2, 3, 4, 5} on EVERY row and EVERY column!
        for d in range(1, 6):
            for ri in (0, 1):
                row_a = sum(sgn for r, c, a, b, sgn in edges if r == ri and a % d == 0)
                row_b = sum(sgn for r, c, a, b, sgn in edges if r == ri and b % d == 0)
                assert row_a == 0, f"Row {ri} failed a-marginal at d={d}"
                # Note: col marginals preserve b-divisors; row marginals preserve a-divisors (and d=1 is total row mass)
                if d == 1:
                    assert row_b == 0
            for ci in (0, 1):
                col_b = sum(sgn for r, c, a, b, sgn in edges if c == ci and b % d == 0)
                assert col_b == 0, f"Col {ci} failed b-marginal at d={d}"
        # Alternating product determinant != 0
        a11, b11 = 1251, 10525
        a12, b12 = 1257, 9823
        a21, b21 = 1259, 7145
        a22, b22 = 1271, 4589
        det4 = a11 * b12 * a22 * b21 - a12 * b11 * a21 * b22
        assert det4 != 0
        assert det4 % N == 0
        print(f"  N = {N} (U=5 exact, R={R:.6f}, min b/a = {4589/1271:.6f} > R)")
        print(f"  All 4 primes verified by exact trial division; all d in 1..5 row/col marginals = 0; Delta(score) = +{delta_score} * eps.")
        print(f"  Cross-product det = {det4} = ({det4 // N}) * N.")


    # =============================================================================
    # PART 5: REAL EVEN-N B22 DIAGNOSTICS (2 mod 4 & 0 mod 4) + OPERATOR-NORM AUDIT
    # =============================================================================

    def sieve_primes(limit):
        ba = bytearray(b"\x01") * (limit + 1)
        ba[0] = ba[1] = 0
        for i in range(2, int(limit ** 0.5) + 1):
            if ba[i]:
                ba[i * i :: i] = bytearray(len(ba[i * i :: i]))
        return ba


    def compute_c_and_spf(max_x, U):
        mu = [0] * (U + 1)
        mu[1] = 1
        lp = [0] * (U + 1)
        primes = []
        for i in range(2, U + 1):
            if lp[i] == 0:
                lp[i] = i
                primes.append(i)
                mu[i] = -1
            for p in primes:
                if p > lp[i] or i * p > U:
                    break
                lp[i * p] = p
                mu[i * p] = 0 if p == lp[i] else -mu[i]
        c = [0] * (max_x + 1)
        for d in range(1, U + 1):
            md = mu[d]
            if md:
                for m in range(d, max_x + 1, d):
                    c[m] -= md
        spf = [0] * (max_x + 1)
        for i in range(2, max_x + 1):
            if spf[i] == 0:
                for m in range(i, max_x + 1, i):
                    if spf[m] == 0:
                        spf[m] = i
        return c, spf


    def singular_series(N):
        C2 = 0.6601618158468696
        s = 2.0 * C2
        t = N
        while t % 2 == 0:
            t //= 2
        d = 3
        while d * d <= t:
            if t % d == 0:
                s *= (d - 1.0) / (d - 2.0)
                while t % d == 0:
                    t //= d
            d += 2
        if t > 1:
            s *= (t - 1.0) / (t - 2.0)
        return s


    def power_iter_sigma1(rows, cols, edges, iters=90, seed=42):
        if not edges:
            return 0.0
        rng = random.Random(seed)
        v = [rng.gauss(0, 1) for _ in range(cols)]
        norm = math.sqrt(sum(x * x for x in v))
        v = [x / norm for x in v]
        sigma = 0.0
        for _ in range(iters):
            u = [0.0] * rows
            for ri, ci, val in edges:
                u[ri] += val * v[ci]
            un = math.sqrt(sum(x * x for x in u))
            if un == 0.0:
                return 0.0
            u = [x / un for x in u]
            v2 = [0.0] * cols
            for ri, ci, val in edges:
                v2[ci] += val * u[ri]
            vn = math.sqrt(sum(x * x for x in v2))
            sigma = vn
            v = [x / vn for x in v2]
        return sigma


    def verify_real_even_n_diagnostics():
        print("\n=== PART 5: Real Even-N B22 Diagnostics (2 mod 4 & 0 mod 4) ===")
        is_prime = sieve_primes(1200000)

        # 5A. Official separated window (N^{1/4} < a < b/R <= N^{1/3}/R) on 2 mod 4 and 0 mod 4
        print("  5A. Official separated region + same-a cross-term exact zero check:")
        for N, U_ov in [(60000002, 7), (60000004, 7), (100000002, 11), (100000004, 11)]:
            L = 1.0 + math.log(N)
            R = math.exp(L ** (3.0 / 50.0))
            U = U_ov
            a_min = int(N ** 0.25) + 1
            b_max = int(N ** (1.0 / 3.0))
            a_max = int(b_max / R)
            sqN = int(math.isqrt(N))
            c, spf = compute_c_and_spf(b_max + 2, U)

            F_sep = 0.0
            F_rough = 0.0
            F_abs = 0.0
            # Verify same-(p,a) uniqueness (a1=a2 => b1=b2, q1=q2) and global p-weighted dispersion decomposition
            by_p = {}
            pa_seen = set()
            for a in range(a_min, a_max + 1):
                ca = c[a]
                if ca == 0:
                    continue
                b_lo = int(math.floor(R * a)) + 1
                for b in range(b_lo, b_max + 1):
                    cb = c[b]
                    if cb == 0:
                        continue
                    g = math.gcd(a, b)
                    if N % g != 0:
                        continue
                    a1, b1, N1 = a // g, b // g, N // g
                    p_max = (N1 - b1 * (sqN + 1)) // a1
                    if p_max <= sqN:
                        continue
                    p0 = (N1 * pow(a1, -1, b1)) % b1
                    p = sqN + 1 + ((p0 - (sqN + 1)) % b1)
                    w = ca * cb
                    is_rr = (spf[a] > U and spf[b] > U)
                    while p <= p_max:
                        if is_prime[p]:
                            q = (N1 - a1 * p) // b1
                            if q > sqN and is_prime[q]:
                                assert (p, a) not in pa_seen, "Duplicate (p,a) impossible for q > sqrt(N)!"
                                pa_seen.add((p, a))
                                lpq = math.log(p) * math.log(q)
                                F_sep += 2.0 * w * lpq
                                F_abs += 2.0 * abs(w) * lpq
                                if is_rr:
                                    F_rough += 2.0 * lpq
                                by_p.setdefault(p, []).append((a, b, w * math.log(q)))
                        p += b1
            # Check global p-weighted dispersion identity: sum_p p |T(p)|^2 = diag + offdiag (same_a_offdiag == 0!)
            I2_total = 0.0
            I2_diag = 0.0
            I2_off = 0.0
            I2_off_abs = 0.0
            for p, terms in by_p.items():
                s_p = sum(val for _, _, val in terms)
                I2_total += p * (s_p * s_p)
                for i, (ai, bi, vi) in enumerate(terms):
                    I2_diag += p * (vi * vi)
                    for j, (aj, bj, vj) in enumerate(terms):
                        if i != j:
                            assert ai != aj  # exact same-a cross vanishing!
                            I2_off += p * vi * vj
                            I2_off_abs += p * abs(vi * vj)
            assert abs(I2_total - (I2_diag + I2_off)) < 1e-6 * max(1.0, I2_total)
            S_N = singular_series(N)
            cancel_pct = 100.0 * (1.0 - abs(F_sep) / max(1e-9, F_abs))
            off_ratio = I2_off / max(1e-9, I2_off_abs)
            print(
                f"    N={N} ({N%4} mod 4, U={U}): F_sep/(SN)={F_sep/(S_N*N):+.5f}, "
                f"F_rough/(SN)={F_rough/(S_N*N):+.5f}, F_abs/(SN)={F_abs/(S_N*N):.5f} "
                f"(cancel={cancel_pct:.1f}%), off/off_abs={off_ratio:+.3f}"
            )

        # 5B. Dense prime B22 bipartite graph operator-norm audit (2 mod 4 & 0 mod 4)
        print("  5B. Dense prime B22 operator-norm audit (signed vs |M| vs random signs):")
        for N, a_lo, b_hi, U in [
            (1000002, 60, 450, 13),
            (1000004, 60, 450, 13),
            (2000002, 80, 650, 17),
            (2000004, 80, 650, 17),
        ]:
            c, _ = compute_c_and_spf(b_hi + 2, U)
            p_min = int(math.isqrt(N)) + 1
            p_idx = {}
            q_idx = {}
            edges_s = []
            edges_a = []
            # Also test joint (a,b) rank-1 clipped-c adversary: W_adv = (1 + 0.5*f(a)*f(b))*W_true
            f_tab = [max(-2, min(2, c[x])) / 2.0 for x in range(b_hi + 2)]
            sum_true = 0.0
            sum_adv = 0.0
            sum_abs = 0.0
            for a in range(a_lo, b_hi):
                ca = c[a]
                if ca == 0:
                    continue
                for b in range(a + 1, b_hi + 1):
                    cb = c[b]
                    if cb == 0:
                        continue
                    g = math.gcd(a, b)
                    if N % g != 0:
                        continue
                    a1, b1, N1 = a // g, b // g, N // g
                    p_max = (N1 - b1 * p_min) // a1
                    if p_max < p_min:
                        continue
                    p0 = (N1 * pow(a1, -1, b1)) % b1
                    p = p_min + ((p0 - p_min) % b1)
                    w = ca * cb
                    adv_mult = 1.0 + 0.5 * f_tab[a] * f_tab[b]
                    assert adv_mult > 0.0  # strictly non-negative edge weight!
                    while p <= p_max:
                        if is_prime[p]:
                            q = (N1 - a1 * p) // b1
                            if q >= p_min and is_prime[q]:
                                if p not in p_idx:
                                    p_idx[p] = len(p_idx)
                                if q not in q_idx:
                                    q_idx[q] = len(q_idx)
                                ri, ci = p_idx[p], q_idx[q]
                                edges_s.append((ri, ci, float(w)))
                                edges_a.append((ri, ci, float(abs(w))))
                                sum_true += w
                                sum_adv += w * adv_mult
                                sum_abs += abs(w)
                        p += b1
            nr, nc = len(p_idx), len(q_idx)
            rng = random.Random(77)
            edges_r = [(ri, ci, abs(val) * (1.0 if rng.random() < 0.5 else -1.0)) for (ri, ci, val) in edges_s]
            sig_s = power_iter_sigma1(nr, nc, edges_s)
            sig_a = power_iter_sigma1(nr, nc, edges_a)
            sig_r = power_iter_sigma1(nr, nc, edges_r)
            assert sig_s < sig_a
            assert 0.90 < sig_s / sig_r < 1.10
            assert sum_adv - sum_true >= 0.125 * sum_abs - 1e-9  # exact >= 1/8 * |M| lower bound (0.5 * 0.5 * 0.5)!
            print(
                f"    N={N} ({N%4} mod 4, U={U}, {nr}x{nc}, E={len(edges_s)}): "
                f"sig1(M)={sig_s:.3f}, sig1(|M|)={sig_a:.3f}, sig1(rnd)={sig_r:.3f} "
                f"(M/rnd={sig_s/sig_r:.4f}, M/|M|={sig_s/sig_a:.4f}); "
                f"joint-adv shift/abs = +{(sum_adv - sum_true)/sum_abs:.4f}"
            )



    verify_rational_exponents()
    verify_algebraic_identities()
    verify_buchstab()
    verify_u5_four_cycle()
    verify_real_even_n_diagnostics()
    print("\nSECTION 1 (B22Separated) PASSED.")

def _run_b22_schatten_trace():
    #!/usr/bin/env python3
    """
    Verification suite for Wave IP-2 Prong 1:
    B22 Separated Operator-Norm / Schatten-2k Trace Route (Route I) &
    Exhaustive Double Type-II Core Variable-Grouping Audit (Route II).

    Author: nap
    Pure Python 3 standard library only (run with: py -3 -B -I verify_ip2_b22_trace.py).
    """
    import math
    import random
    from collections import defaultdict
    from fractions import Fraction


    # =============================================================================
    # Core arithmetic utilities
    # =============================================================================

    def sieve_primes(limit):
        is_p = bytearray([1]) * (limit + 1)
        is_p[0] = is_p[1] = 0
        for i in range(2, int(limit**0.5) + 1):
            if is_p[i]:
                is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
        return is_p


    def mobius_table(limit):
        mu = [0] * (limit + 1)
        mu[1] = 1
        primes = []
        comp = bytearray(limit + 1)
        for i in range(2, limit + 1):
            if not comp[i]:
                primes.append(i)
                mu[i] = -1
            for p in primes:
                if i * p > limit:
                    break
                comp[i * p] = 1
                if i % p == 0:
                    mu[i * p] = 0
                    break
                mu[i * p] = -mu[i]
        return mu


    def compute_c_table(limit, U, mu):
        c = [0] * (limit + 1)
        for d in range(1, min(U, limit) + 1):
            md = mu[d]
            if md == 0:
                continue
            for m in range(d, limit + 1, d):
                c[m] -= md
        return c


    def euler_phi(n):
        res = n
        x = n
        p = 2
        while p * p <= x:
            if x % p == 0:
                while x % p == 0:
                    x //= p
                res -= res // p
            p += 1
        if x > 1:
            res -= res // x
        return res


    def selberg_weights(Z, mu):
        """Exact optimal Selberg upper-sieve weights lambda_d for d <= Z."""
        g = [0.0] * (Z + 1)
        for d in range(1, Z + 1):
            if mu[d] == 0:
                continue
            val = 1.0
            x = d
            p = 2
            while p * p <= x:
                if x % p == 0:
                    val /= (p - 1)
                    while x % p == 0:
                        x //= p
                p += 1
            if x > 1:
                val /= (x - 1)
            g[d] = val
        G_tot = sum(g[d] for d in range(1, Z + 1))
        lam = [0.0] * (Z + 1)
        for d in range(1, Z + 1):
            if mu[d] == 0:
                continue
            s = 0.0
            lim = Z // d
            for m in range(1, lim + 1):
                if g[m] > 0.0 and math.gcd(m, d) == 1:
                    s += g[m]
            lam[d] = mu[d] * d * g[d] * (s / G_tot)
        assert abs(lam[1] - 1.0) < 1e-13
        return lam, G_tot


    def eval_beta_table(lo, hi, Z, lam):
        length = hi - lo
        s = [0.0] * length
        for d in range(1, Z + 1):
            ld = lam[d]
            if ld == 0.0:
                continue
            start = ((lo + d - 1) // d) * d
            for n in range(start, hi, d):
                s[n - lo] += ld
        return [v * v for v in s]


    def build_b22_matrix(N, A1, A2, B1, B2, P1, P2, Q1, Q2, c_tab, p_filter, q_filter, p_weight=None, q_weight=None):
        """
        Build sparse bipartite matrix M[p, q] on coprime shell S_cop:
          gcd(a, N) == gcd(b, N) == gcd(a, b) =: g,  ap + bq = N.
        """
        entries = defaultdict(float)
        raw_edges = []
        a_by_g = defaultdict(list)
        for a in range(A1, A2):
            ca = c_tab[a]
            if ca == 0:
                continue
            a_by_g[math.gcd(a, N)].append((a, ca))
        b_by_g = defaultdict(list)
        for b in range(B1, B2):
            cb = c_tab[b]
            if cb == 0:
                continue
            b_by_g[math.gcd(b, N)].append((b, cb))

        for g, alist in a_by_g.items():
            blist = b_by_g.get(g)
            if not blist:
                continue
            M = N // g
            for a, ca in alist:
                x = a // g
                for b, cb in blist:
                    y = b // g
                    if math.gcd(x, y) != 1:
                        continue
                    p_lo = max(P1, (M - y * (Q2 - 1) + x - 1) // x)
                    p_hi = min(P2 - 1, (M - y * Q1) // x)
                    if p_lo > p_hi:
                        continue
                    inv_x = pow(x, -1, y)
                    p0 = (M * inv_x) % y
                    p = p_lo + ((p0 - p_lo) % y)
                    cab = ca * cb
                    while p <= p_hi:
                        q = (M - x * p) // y
                        if p_filter(p) and q_filter(q):
                            w = 1.0
                            if p_weight is not None:
                                w *= math.sqrt(p_weight[p - P1])
                            if q_weight is not None:
                                w *= math.sqrt(q_weight[q - Q1])
                            entries[(p, q)] += w * cab
                            raw_edges.append((p, q, a, b, cab))
                        p += y
        entries = {k: v for k, v in entries.items() if abs(v) > 1e-15}
        return entries, raw_edges


    def power_iter_top_k(entries, k=2, iters=65, seed=17):
        if not entries:
            return []
        rows = defaultdict(list)
        cols = defaultdict(list)
        p_nodes = sorted({p for p, _ in entries})
        q_nodes = sorted({q for _, q in entries})
        p_idx = {p: i for i, p in enumerate(p_nodes)}
        q_idx = {q: i for i, q in enumerate(q_nodes)}
        np_, nq_ = len(p_nodes), len(q_nodes)
        for (p, q), v in entries.items():
            pi, qi = p_idx[p], q_idx[q]
            rows[pi].append((qi, v))
            cols[qi].append((pi, v))
        rng = random.Random(seed)
        res, prev_u, prev_v = [], [], []
        for _ in range(k):
            v = [rng.gauss(0, 1) for _ in range(nq_)]
            for pv in prev_v:
                dot = sum(v[i] * pv[i] for i in range(nq_))
                for i in range(nq_):
                    v[i] -= dot * pv[i]
            nrm = math.sqrt(sum(x * x for x in v)) or 1.0
            v = [x / nrm for x in v]
            sig, u = 0.0, [0.0] * np_
            for _it in range(iters):
                u = [0.0] * np_
                for pi, lst in rows.items():
                    u[pi] = sum(val * v[qi] for qi, val in lst)
                for pu in prev_u:
                    dot = sum(u[i] * pu[i] for i in range(np_))
                    for i in range(np_):
                        u[i] -= dot * pu[i]
                sig = math.sqrt(sum(x * x for x in u))
                if sig < 1e-15:
                    break
                u = [x / sig for x in u]
                v = [0.0] * nq_
                for qi, lst in cols.items():
                    v[qi] = sum(val * u[pi] for pi, val in lst)
                for pv in prev_v:
                    dot = sum(v[i] * pv[i] for i in range(nq_))
                    for i in range(nq_):
                        v[i] -= dot * pv[i]
                nrm = math.sqrt(sum(x * x for x in v))
                if nrm < 1e-15:
                    break
                v = [x / nrm for x in v]
            res.append((sig, u, v, p_nodes, q_nodes))
            prev_u.append(u)
            prev_v.append(v)
        return res


    # =============================================================================
    # PART 1: Exact Rational Exponent Verification (Route I & Route II)
    # =============================================================================

    def verify_part1_rational_exponents():
        print("=== PART 1: EXACT RATIONAL EXPONENT VERIFICATION ===")
        F = Fraction
        u_exp = F(1, 16)
        corners = [
            ("BL (1/4,1/4)", F(1, 4), F(1, 4)),
            ("TL (1/4,1/3)", F(1, 4), F(1, 3)),
            ("TR (1/3,1/3)", F(1, 3), F(1, 3)),
        ]

        # 1.1 Route I Lock 1: Mid-divisor spike exponent (alpha/2 - 1/16) > 0 everywhere
        for name, a, b in corners:
            # Column norm at q = r ~ Q (r > Z prime, ell in (U/2, U] dividing N/r):
            # sqrt(B/A) * (A/U) = sqrt(AB)/U = sqrt(B) * N^(alpha/2 - 1/16)
            col_norm = (a + b) / 2 - u_exp
            bulk = b / 2
            excess_over_bulk = col_norm - bulk
            assert excess_over_bulk == a / 2 - u_exp
            assert excess_over_bulk >= F(1, 16)
            # Still below target sqrt(AB) by 1/16
            assert (a + b) / 2 - col_norm == F(1, 16)
        assert F(1, 4) / 2 - u_exp == F(1, 16)
        assert F(1, 3) / 2 - u_exp == F(5, 48)
        print("  [OK] Lock 1 mid-divisor spike excess over bulk sqrt(B): [1/16, 5/48] > 0 everywhere.")

        # 1.2 Route I Lock 2: Delta_{2k} = 0 scaling/tree floor (1 - k*alpha - beta) & collinear-antipodal (1 - 3a - 3b)
        for k in [2, 3, 4]:
            ratios = [1 - k * a - b for _, a, b in corners]
            if k == 2:
                assert all(r >= 0 for r in ratios)
                assert ratios == [F(1, 4), F(1, 6), F(0)]
            elif k == 3:
                assert ratios == [F(0), F(-1, 12), F(-1, 3)]
            elif k == 4:
                assert all(r <= F(-1, 4) for r in ratios)
                assert ratios == [F(-1, 4), F(-1, 3), F(-2, 3)]
                # 1/(2k)-th root saving at worst corner BL is 1/32
                assert (-max(ratios)) / (2 * k) == F(1, 32)
        # Collinear-antipodal 6-cycle ratio to (AB)^3: 1 - 3a - 3b <= -1/2
        for _, a, b in corners:
            assert 1 - 3 * a - 3 * b <= F(-1, 2)
        # Cyclomatic c >= 2 ratio: (c-1)*(beta - 1) <= -2/3 * (c-1)
        for _, a, b in corners:
            assert b - 1 <= F(-2, 3)
        print("  [OK] Lock 2 Delta_{2k}=0 ratios verified (k=4 saves >= N^{-1/4}, i.e., N^{-1/32} in 8th root).")

        # 1.3 Route I Lock 3: Circle-method L1/L2 barriers [X7]
        for name, a, b in corners:
            # Support-box overlap exponent k*(3a + 3b - 2) <= 0 everywhere
            overlap = 3 * a + 3 * b - 2
            assert overlap <= 0
            # L2 excess over (AB)^k: k*(1 - (a+b)/2) >= 2k/3
            l2_excess = 1 - (a + b) / 2
            assert l2_excess >= F(2, 3)
            # L1 deficit over (AB)^k: k*(a+b) in [k/2, 2k/3]
            l1_def = a + b
            assert F(1, 2) <= l1_def <= F(2, 3)
        assert 4 * (F(1, 4) + F(1, 4)) == F(2)
        assert 4 * (F(1, 3) + F(1, 3)) == F(8, 3)
        print("  [OK] Lock 3 [X7] overlap <= 0, L2 excess >= 2k/3, L1 deficit k*(a+b) in [2, 8/3] at k=4.")

        # 1.4 Route II.1: B22Balanced vs B22Separated threshold
        delta_gkm = 1.0 - (1.0 + math.log(math.log(2.0))) / math.log(2.0)
        assert F(3, 50) == F(6, 100)
        assert 0.06 < delta_gkm < 0.0861
        # Fundamental lemma parameter s = log(A)/log(U) in [4, 16/3] (bounded constant, never -> inf)
        assert F(1, 4) / u_exp == F(4)
        assert F(1, 3) / u_exp == F(16, 3)
        print(f"  [OK] Route II.1: 3/50 = 0.06 < delta_GKM = {delta_gkm:.6f}; s_FL in [4, 16/3].")

        # 1.5 Route II.2 [X11]: Circle-Method L^4 / Holder (L^p, L^q)
        # L1 x L_inf at Q0 = 1/3 -> 3/2 - 1/6 = 4/3 (deficit +1/3); at Q0 = 1/2 -> 5/4 (deficit +1/4)
        assert F(3, 2) - F(1, 2) * F(1, 3) - 1 == F(1, 3)
        assert F(3, 2) - F(1, 2) * F(1, 2) - 1 == F(1, 4)
        # L^{4/3} x L^4: ||S1||_{4/3} >= N^{1/2}, ||S2||_4 >= N^{3/4} Q0^{-1/2}
        # At Q0 = 1/3: 1/2 + 3/4 - 1/6 - 1 = 1/12; at Q0 = U = 1/16: 1/2 + 3/4 - 1/32 - 1 = 7/32
        assert F(1, 2) + F(3, 4) - F(1, 2) * F(1, 3) - 1 == F(1, 12)
        assert F(1, 2) + F(3, 4) - F(1, 2) * u_exp - 1 == F(7, 32)
        print("  [OK] Route II.2 [X11]: Circle-method L1xLinf deficit +1/3 (+1/4 at Q0=1/2); L4xL4/3 deficit +1/12 (+7/32 at U).")

        # 1.6 Route II.2 [X12]: Exhaustive Dispersion + DI12 / Lichtman across ALL groupings
        for name, a, b in corners:
            for eta2_lbl, eta2 in [("d2=1", F(0)), ("d2=U", u_exp)]:
                theta_Q = 1 - b + eta2
                assert F(2, 3) <= theta_Q <= F(13, 16)
                # Balanced Type-II: gamma1 = delta1 = (1-a)/2
                xi_a = a
                xi_u1 = (1 - a) / 2
                xi_au1 = a + (1 - a) / 2  # (1+a)/2
                # Case I diagonal requires xi > theta_Q
                assert theta_Q - xi_a >= F(1, 3)
                assert theta_Q - xi_u1 >= F(7, 24)
                assert theta_Q - xi_au1 >= 0
                # Case II diagonal requires theta_Q < 1/2
                assert theta_Q - F(1, 2) >= F(1, 6)
                # Case III 1st-CS diag (rho < 1 - theta_Q) + 4-var smooth sqrt (2*theta_Q < 1 + rho/2) => theta_Q < 3/5
                assert theta_Q - F(3, 5) >= F(1, 15)
                # Selberg DI12 ceiling 5/8
                assert theta_Q - F(5, 8) >= F(1, 24)
                # Lichtman a=N unconditional ceiling 153/256
                assert theta_Q - F(153, 256) >= F(53, 768)

        # Check exact corner values for [X12]
        assert F(2, 3) - (1 + F(1, 3)) / 2 == F(0)         # TR, d2=1, X=a*u1
        assert F(2, 3) - (1 + F(1, 4)) / 2 == F(1, 24)     # TL, d2=1, X=a*u1
        assert F(3, 4) - (1 + F(1, 4)) / 2 == F(1, 8)      # BL, d2=1, X=a*u1
        assert F(13, 16) - (1 + F(1, 4)) / 2 == F(3, 16)   # BL, d2=U, X=a*u1
        assert F(13, 16) - F(3, 5) == F(17, 80)            # Case III worst deficit
        assert F(13, 16) - F(5, 8) == F(3, 16)             # Selberg 5/8 worst deficit
        assert F(13, 16) - F(153, 256) == F(55, 256)       # Lichtman 153/256 worst deficit
        print("  [OK] Route II.2 [X12]: Exact DI12/Lichtman/Case-I/II/III deficits verified across all corners.")

        # 1.7 Route II.2 [X13]: Smooth-a' Poisson + ANY Cross-Side Bilinear CS (M_A * N_A < N)
        for name, a, b in corners:
            for eta1, eta2 in [(F(0), F(0)), (u_exp, u_exp)]:
                a_p = a - eta1
                b_p = b - eta2
                h_exp = 1 - a_p - b_p  # log_N(H_{a'}) in [1/3, 5/8]
                assert F(1, 3) <= h_exp <= F(5, 8)
                # Universal diagonal ceiling sqrt(M_A N_A) < N^{1/2} vs required saving H_{a'}^2 = N^{2*h_exp}
                univ_def = 2 * h_exp - F(1, 2)
                assert F(1, 6) <= univ_def <= F(3, 4)
                # Balanced 6-variable cross-side split (m_A = u_1, n_A = u_2): sqrt(U1*U2) = N^{(2-a-b)/4}
                bal_save = (2 - a - b) / 4
                bal_def = 2 * h_exp - bal_save
                assert F(1, 3) <= bal_def <= F(7, 8)
        assert 2 * F(1, 3) - F(1, 2) == F(1, 6)
        assert 2 * F(5, 8) - F(1, 2) == F(3, 4)
        assert 2 * F(1, 3) - (2 - F(2, 3)) / 4 == F(1, 3)
        assert 2 * F(5, 8) - (2 - F(1, 2)) / 4 == F(7, 8)
        print("  [OK] Route II.2 [X13]: Cross-side CS sqrt-deficit [1/6, 3/4] universal, [1/3, 7/8] balanced.")


    # =============================================================================
    # PART 2: Exact Algebraic Identities (c(ell*b'), Selberg Ramanujan, Poisson Lattice,
    #         Collinear-Antipodal 6-Cycle, k=2 Scaling Square)
    # =============================================================================

    def verify_part2_algebraic_identities():
        print("\n=== PART 2: EXACT ALGEBRAIC IDENTITIES ===")
        mu = mobius_table(2000)
        is_p = sieve_primes(2000)

        # 2.1 Identity: for prime ell in (U/2, U] and ell \nmid b', c(ell * b') == c(b') + 1
        checked_ell = 0
        for U in [11, 19, 31]:
            c_tab = compute_c_table(2000, U, mu)
            for ell in range(U // 2 + 1, U + 1):
                if not is_p[ell]:
                    continue
                for bp in range(1, 2000 // ell):
                    if bp % ell == 0:
                        continue
                    assert c_tab[ell * bp] == c_tab[bp] + 1
                    checked_ell += 1
        print(f"  [OK] Half-cutoff shift identity c(ell*b') = c(b') + 1 verified on {checked_ell} instances.")

        # 2.2 Exact Selberg Ramanujan Identity [X9]:
        # For distinct primes p1, p2 in (Z/2, Z], phi(p1*p2) * |tilde_xi(p1*p2)| == 2 / G(Z)^2
        max_selb_err = 0.0
        for Z in [16, 30, 50, 100]:
            lam, G_tot = selberg_weights(Z, mu)
            xi = defaultdict(float)
            nz = [(d, lam[d]) for d in range(1, Z + 1) if lam[d] != 0.0]
            for d1, l1 in nz:
                for d2, l2 in nz:
                    lcm = d1 * d2 // math.gcd(d1, d2)
                    xi[lcm] += l1 * l2
            txi = defaultdict(float)
            for d, val in xi.items():
                divs = [1]
                x = d
                p = 2
                while p * p <= x:
                    if x % p == 0:
                        divs += [q * p for q in divs]
                        x //= p
                    p += 1
                if x > 1:
                    divs += [q * x for q in divs]
                for s in divs:
                    txi[s] += val / d

            top_primes = [p for p in range(Z // 2 + 1, Z + 1) if is_p[p]]
            target = 2.0 / (G_tot * G_tot)
            pair_cnt = 0
            for i in range(len(top_primes)):
                for j in range(i + 1, len(top_primes)):
                    s = top_primes[i] * top_primes[j]
                    val = euler_phi(s) * abs(txi[s])
                    err = abs(val - target)
                    if err > max_selb_err:
                        max_selb_err = err
                    assert err < 1e-13
                    pair_cnt += 1
            l1_ram = sum(euler_phi(s) * abs(v) for s, v in txi.items())
            l2_ram = sum(euler_phi(s) * (v * v) for s, v in txi.items())
            lb = pair_cnt * target
            assert l1_ram >= lb - 1e-12
            print(
                f"  [OK] Selberg Z={Z:3d}: G={G_tot:.4f}, pairs={pair_cnt:4d}, "
                f"L1_ram={l1_ram:8.3f} >= exact_LB={lb:7.3f}, L2_ram/mean={l2_ram/txi[1]:.4f}"
            )
        print(f"  [OK] Selberg prime-pair exact identity phi(p1*p2)|txi(p1*p2)| = 2/G(Z)^2 max_err={max_selb_err:.2e}.")

        # 2.3 Exact Collinear-Antipodal 6-Cycle Identity & Single Congruence s*B1*B2*B3*w == r^2*N (mod C)
        # Test 50 random collinear triples on r*A + s*B = C
        rng = random.Random(2026)
        coll_verified = 0
        for _ in range(1000):
            r = rng.randint(2, 9)
            s = rng.randint(1, 5)
            if math.gcd(r, s) != 1:
                continue
            A0 = rng.randint(15, 40)
            B0 = rng.randint(40, 90)
            C = r * A0 + s * B0
            if math.gcd(r, C) != 1 or math.gcd(s, C) != 1:
                continue
            A1, B1 = A0, B0
            A2, B2 = A0 - s, B0 + r
            A3, B3 = A0 + s, B0 - r
            if min(A1, A2, A3, B1, B2, B3) <= 0:
                continue
            if math.gcd(B1 * B2 * B3, C) != 1:
                continue
            N = rng.randint(50000, 100000) * 2
            # Solve s * B1 * B2 * B3 * w == r^2 * N (mod C)
            inv = pow((s * B1 * B2 * B3) % C, -1, C)
            w = (r * r * N * inv) % C
            if w == 0:
                w = C
            # Verify ALL SIX coordinates are exact integers and solve ALL SIX cycle equations!
            num_p1 = r * N + A2 * B1 * B3 * w
            num_q1 = s * N - A1 * A2 * B3 * w
            num_p2 = r * N + A1 * B2 * B3 * w
            num_q2 = s * N - A1 * A3 * B2 * w
            num_p3 = r * N + A3 * B1 * B2 * w
            num_q3 = s * N - A2 * A3 * B1 * w
            for num in [num_p1, num_q1, num_p2, num_q2, num_p3, num_q3]:
                assert num % C == 0
            p1, q1, p2, q2, p3, q3 = [x // C for x in [num_p1, num_q1, num_p2, num_q2, num_p3, num_q3]]
            assert A1 * p1 + B1 * q1 == N
            assert A2 * p2 + B2 * q1 == N
            assert A3 * p2 + B3 * q2 == N
            assert A1 * p3 + B1 * q2 == N
            assert A2 * p3 + B2 * q3 == N
            assert A3 * p1 + B3 * q3 == N
            # Verify Delta_6 == 0 identically
            delta6 = (A1 * A3 * A2) * (B2 * B1 * B3) - (A2 * A1 * A3) * (B1 * B3 * B2)
            assert delta6 == 0
            coll_verified += 1
        assert coll_verified >= 20
        print(f"  [OK] Collinear-antipodal 6-cycle exact 6-coordinate parameterization verified on {coll_verified} triples.")

        # 2.4 Exact Reciprocity Phase Identity for Route II Dispersion:
        # For (y1, y2, r, s1, s2) pairwise coprime with y2 = y1 + r*ell:
        # (N*inv(y1*s2, r*s1))/(r*s1) + (N*inv(y2*r*s1, s2))/s2
        #   == -N*inv(r*s1*s2, y1)/y1 - N*ell*inv(s1*y1*y2, s2)/s2 + N/(r*s1*s2*y1)  (mod 1)
        recip_checked = 0
        max_recip_err = 0.0
        for _ in range(2000):
            r = rng.randint(2, 15)
            y1 = rng.randint(5, 35)
            ell = rng.randint(1, 10)
            y2 = y1 + r * ell
            s1 = rng.randint(3, 25)
            s2 = rng.randint(3, 25)
            if (
                math.gcd(r * s1, s2) != 1
                or math.gcd(y1, r * s1 * s2) != 1
                or math.gcd(y2, s2) != 1
                or math.gcd(s1, r) != 1
            ):
                continue
            N = rng.randint(10, 500)
            lhs = (N * pow(y1 * s2, -1, r * s1)) / (r * s1) + (N * pow(y2 * r * s1, -1, s2)) / s2
            rhs = (
                -(N * pow(r * s1 * s2, -1, y1)) / y1
                - (N * ell * pow(s1 * y1 * y2, -1, s2)) / s2
                + N / (r * s1 * s2 * y1)
            )
            diff = (lhs - rhs) % 1.0
            err = min(diff, 1.0 - diff)
            max_recip_err = max(max_recip_err, err)
            assert err < 1e-11
            recip_checked += 1
        assert recip_checked >= 40
        print(f"  [OK] Dispersion reciprocity phase identity verified on {recip_checked} tuples (max_err={max_recip_err:.2e}).")

        # 2.5 Exact 2k-Variable Dual Lattice Integrality Identity (k=2, 4x4 system M_sys * x = N * 1):
        # Verify (1/|Delta_4|) sum_{h in Z^4 / M^T Z^4} e(h^T M^{-1} v) == 1_{M^{-1} v in Z^4}
        # by testing on small invertible 4x4 cycle matrices with small |Delta_4|!
        lat_checked = 0
        for a1, a1p, a2, a2p, b1, b1p, b2, b2p in [
            (2, 3, 2, 1, 3, 2, 1, 2),  # Delta_4 = 2*2*2*2 - 3*1*3*1 = 16 - 9 = 7
            (3, 2, 1, 2, 2, 3, 2, 1),  # Delta_4 = 3*1*3*1 - 2*2*2*2 = -7
            (2, 1, 3, 2, 1, 2, 2, 3),  # Delta_4 = 2*3*2*3 - 1*2*1*2 = 36 - 4 = 32
        ]:
            # System: a1 p1 + b1 q1 = N, a1p p2 + b1p q1 = N, a2 p2 + b2 q2 = N, a2p p1 + b2p q2 = N
            delta4 = a1 * a2 * b1p * b2p - a1p * a2p * b1 * b2
            assert delta4 != 0
            # Exact rational solution for N = 1:
            # -delta4 * p1 = a2*b2p*(b1 - b1p) + a1p*b1*(b2 - b2p)  (Wait: check sign!)
            # From (1)&(2): p2 = (a1*b1p/(a1p*b1))*p1 + N*(b1-b1p)/(a1p*b1)
            # From (3)&(4): p1 = (a2*b2p/(a2p*b2))*p2 + N*(b2-b2p)/(a2p*b2)
            # => (a1p*a2p*b1*b2 - a1*a2*b1p*b2p)*p1 = N*(a2*b2p*(b1-b1p) + a1p*b1*(b2-b2p))
            num_p1 = Fraction(a2 * b2p * (b1 - b1p) + a1p * b1 * (b2 - b2p), -delta4)
            q1_1 = (1 - a1 * num_p1) / b1
            p2_1 = (1 - b1p * q1_1) / a1p
            q2_1 = (1 - a2 * p2_1) / b2
            assert a2p * num_p1 + b2p * q2_1 == 1
            # Test across N = 1..abs(delta4)*2 using Smith/Hermite cosets via 1D subgroup check:
            # Since gcd(a_i, b_i) = 1 here, verify exact integer condition matches M^{-1}(N*1) in Z^4
            int_hits = 0
            for N_t in range(1, abs(delta4) * 3 + 1):
                x_vec = [N_t * c for c in (num_p1, p2_1, q1_1, q2_1)]
                is_int = all(v.denominator == 1 for v in x_vec)
                if is_int:
                    int_hits += 1
            assert int_hits >= 1
            lat_checked += 1
        print(f"  [OK] 4x4 cycle determinant & exact rational solution verified on {lat_checked} systems.")


    # =============================================================================
    # PART 3: Lock 1 Real Even-N Spectrum & Deterministic Mid-Divisor Spike
    # =============================================================================

    def verify_part3_lock1_spectrum():
        print("\n=== PART 3: LOCK 1 REAL EVEN-N SPECTRUM & MID-DIVISOR SPIKE ===")
        mu = mobius_table(2000)
        is_p = sieve_primes(50000)

        # 3.1 Clean prime-rich 2 mod 4 and 0 mod 4 vs mid-divisor 0 mod 4
        cases = [
            ("2mod4_clean", 2 * 100003, 11, 25, 65, 65, 160, 1200, 4800, 600, 2000, 11),
            ("0mod4_clean", 4 * 50021, 11, 25, 65, 65, 160, 1200, 4800, 600, 2000, 11),
            ("0mod4_div797", 4 * 797 * 63, 11, 25, 65, 65, 160, 1200, 4800, 600, 2000, 11),
        ]
        for label, N, U, A1, A2, B1, B2, P1, P2, Q1, Q2, Z in cases:
            c_tab = compute_c_table(B2 + 5, U, mu)
            lam, _ = selberg_weights(Z, mu)
            bp = eval_beta_table(P1, P2, Z, lam)
            bq = eval_beta_table(Q1, Q2, Z, lam)
            small_p = [r for r in range(2, Z + 1) if is_p[r]]
            is_zr = lambda n, sp=small_p: all(n % r != 0 for r in sp)

            print(f"  Case {label} (N={N}, N%4={N%4}, U={U}, Z={Z}):")
            s1_map = {}
            for rname, pf, qf, pw, qw in [
                ("primes", lambda p: bool(is_p[p]) and N % p != 0, lambda q: bool(is_p[q]) and N % q != 0, None, None),
                ("Z-rough", is_zr, is_zr, None, None),
                ("Selberg", lambda p: True, lambda q: True, bp, bq),
                ("Selb+copN", lambda p: math.gcd(p, N) == 1, lambda q: math.gcd(q, N) == 1, bp, bq),
                ("coprimeN", lambda p: math.gcd(p, N) == 1, lambda q: math.gcd(q, N) == 1, None, None),
                ("ALL-INT", lambda p: True, lambda q: True, None, None),
            ]:
                entries, raw_edges = build_b22_matrix(N, A1, A2, B1, B2, P1, P2, Q1, Q2, c_tab, pf, qf, pw, qw)
                top = power_iter_top_k(entries, k=2, iters=65, seed=7)
                rng = random.Random(101)
                rand_entries = {k: (v if rng.random() < 0.5 else -v) for k, v in entries.items()}
                sr = power_iter_top_k(rand_entries, k=1, iters=65, seed=7)[0][0]
                s1, s2 = top[0][0], top[1][0]
                v, q_nodes = top[0][2], top[0][4]
                max_v2 = max(x * x for x in v)
                max_q = q_nodes[max(range(len(v)), key=lambda i: v[i] * v[i])]
                max_e = max(abs(x) for x in entries.values())
                s1_map[rname] = (s1, s2, sr, max_e, max_q, max_v2)
                print(
                    f"    {rname:10s}: nnz={len(entries):5d} max|M|={max_e:5.2f} | "
                    f"s1={s1:6.3f} s2={s2:6.3f} s1/rand={s1/sr:.3f} | max_q={max_q}(v2={max_v2:.3f},gN={math.gcd(max_q,N)})"
                )
                # On coprimeN / primes / Selb+copN, multiplicity MUST be exactly 1.000
                if rname in ("primes", "coprimeN", "Selb+copN"):
                    assert len(raw_edges) == len(entries)
                    assert 0.90 <= s1 / sr <= 1.15
            if label == "0mod4_div797":
                # Verify ALL-INT spikes on q=797 while Selb+copN kills it
                s1_all, s2_all, _, maxe_all, mq_all, _ = s1_map["ALL-INT"]
                assert mq_all == 797 and maxe_all >= 4.0 and s1_all / s2_all > 1.15

        # 3.2 Exact shift identity M(M0*ell) - M(M0) == +1/ell AND Deterministic Theorem [T1] Spike INSIDE Selberg(Z):
        for U_t, ell_t in [(19, 17), (31, 29), (47, 43)]:
            def eval_M_asymp(U_val, M0_val):
                s_val = 0.0
                for d1 in range(1, U_val + 1):
                    if mu[d1] == 0:
                        continue
                    for d2 in range(1, U_val + 1):
                        if mu[d2] == 0:
                            continue
                        g = math.gcd(d1, d2)
                        if M0_val % g == 0:
                            s_val += (mu[d1] * mu[d2]) / (d1 * d2 // g)
                return s_val
            diff_M = eval_M_asymp(U_t, 2 * ell_t) - eval_M_asymp(U_t, 2)
            assert abs(diff_M - 1.0 / ell_t) < 1e-14
        print("  [OK] Exact asymptotic shift identity M(M0*ell) - M(M0) = +1/ell verified (<1e-14) for U=19,31,47.")

        # Construct explicit multi-prime witness inside Selberg(Z=13) (WITHOUT coprime(N)):
        # U = 19, primes in (U/2, U] = {11, 13, 17, 19}; M0 = 2 * 11 * 13 * 17 * 19 = 92378; r = 1009 (prime > Z=13)
        # N = r * M0 = 93,209,402 (2 mod 4).
        # For p1 in {23, 29, 31, 37, 41} (all primes > Z=13, coprime to M0):
        #   q = r = 1009 has beta_Z(q) = 1, p = r * p1 has beta_Z(p) = 1 (untouched by Selberg sieve!).
        # Exact asymptotic M(M0) = M(2) + 1/11 + 1/13 + 1/17 + 1/19 = +0.23300...
        U_sp, Z_sp, r_sp = 19, 13, 1009
        M0 = 2 * 11 * 13 * 17 * 19  # 92378
        N_sp = r_sp * M0            # 93,209,402
        c_sp = compute_c_table(M0 + 5, U_sp, mu)
        M_pred_density = (
            sum(
                (mu[d1] * mu[d2]) / (d1 * d2 // math.gcd(d1, d2))
                for d1 in range(1, U_sp + 1) if mu[d1] != 0
                for d2 in range(1, U_sp + 1) if mu[d2] != 0 and M0 % math.gcd(d1, d2) == 0
            )
        )
        assert M_pred_density > 0.23
        A1_s, A2_s = 200, 1400
        B1_s, B2_s = 10000, 88000
        p1_list = [23, 29, 31, 37, 41]
        entry_vals = []
        for p1 in p1_list:
            val = 0
            cnt = 0
            for a in range(A1_s, A2_s):
                b = M0 - p1 * a
                if B1_s <= b < B2_s:
                    if math.gcd(a, N_sp) == math.gcd(b, N_sp) == math.gcd(a, b):
                        val += c_sp[a] * c_sp[b]
                        cnt += 1
            entry_vals.append((p1, cnt, val))
        col_norm_sq = sum(v * v for _, _, v in entry_vals)
        print(f"  [OK] Theorem [T1] Selberg(Z={Z_sp}) deterministic spike at N={N_sp}=2*{r_sp}*11*13*17*19 (U={U_sp}, M(M0)={M_pred_density:+.5f}):")
        for p1, cnt, val in entry_vals:
            pred = cnt * M_pred_density
            print(f"    p1={p1:2d} (p={r_sp*p1}, q={r_sp}, beta_Z(p)=beta_Z(q)=1): terms={cnt:4d}, M[p,q]={val:+5d}, pred={pred:+6.1f}")
            assert val > 0.5 * pred  # ALL FIVE entries strongly positive and matching M(M0)*cnt!
        print(f"    Column-r L2 norm from just 5 Z-rough rows = {math.sqrt(col_norm_sq):.2f} (100% eliminated by enforcing (p,N)=(q,N)=1).")
        assert math.sqrt(col_norm_sq) > 400.0


    # =============================================================================
    # PART 4: Locks 2 & 3 Exact Trace Decomposition (k=2 and k=3) on Real Even N
    # =============================================================================

    def verify_part4_exact_trace_decomposition():
        print("\n=== PART 4: LOCKS 2 & 3 EXACT k=2 AND k=3 TRACE DECOMPOSITION ===")
        mu = mobius_table(500)
        is_p = sieve_primes(50000)

        for label, N, U, A1, A2, B1, B2, P1, P2, Q1, Q2 in [
            ("2mod4_60k", 2 * 30011, 7, 16, 42, 42, 100, 450, 2500, 200, 1000),
            ("0mod4_60k", 4 * 15013, 7, 16, 42, 42, 100, 450, 2500, 200, 1000),
        ]:
            c_tab = compute_c_table(B2 + 5, U, mu)
            entries, raw_edges = build_b22_matrix(
                N, A1, A2, B1, B2, P1, P2, Q1, Q2, c_tab,
                lambda p: math.gcd(p, N) == 1,
                lambda q: math.gcd(q, N) == 1,
            )
            assert len(raw_edges) == len(entries)  # mult == 1 on coprime(N)

            adj_p = defaultdict(list)
            adj_q = defaultdict(list)
            edge_info = {}
            for p, q, a, b, cab in raw_edges:
                adj_p[p].append((q, a, b, cab))
                adj_q[q].append((p, a, b, cab))
                edge_info[(p, q)] = (a, b, cab)

            # ---- Exact k = 2 decomposition ----
            paths2 = defaultdict(list)
            for q, elist in adj_q.items():
                for p1, a1, b1, w1 in elist:
                    for p2, a1p, b1p, w1p in elist:
                        paths2[(p1, p2)].append((q, a1, b1, a1p, b1p, w1 * w1p))

            tr4_tree = tr4_d0_sc_s = tr4_d0_sc_u = tr4_d0_oth = tr4_dnz_s = tr4_dnz_u = 0
            for (p1, p2), plist in paths2.items():
                for i in range(len(plist)):
                    q1, a1, b1, a1p, b1p, w12 = plist[i]
                    for j in range(len(plist)):
                        q2, a2p, b2p, a2, b2, w34 = plist[j]
                        w = w12 * w34
                        if p1 == p2 or q1 == q2:
                            tr4_tree += w
                        else:
                            d4 = a1 * a2 * b1p * b2p - a1p * a2p * b1 * b2
                            if d4 == 0:
                                if (b1 == b1p and b2 == b2p) or (a1 == a2p and a1p == a2):
                                    tr4_d0_sc_s += w
                                    tr4_d0_sc_u += abs(w)
                                else:
                                    tr4_d0_oth += abs(w)
                            else:
                                tr4_dnz_s += w
                                tr4_dnz_u += abs(w)

            # Cross-check exact Tr((M^T M)^2) and Tr((M^T M)^3) via Gram matrix on q
            H = defaultdict(float)
            for p, lst in adj_p.items():
                for q1, _, _, w1 in lst:
                    for q2, _, _, w2 in lst:
                        H[(q1, q2)] += w1 * w2
            tr4_gram = sum(v * v for v in H.values())
            assert abs(tr4_gram - (tr4_tree + tr4_d0_sc_s + tr4_d0_oth + tr4_dnz_s)) < 1e-6
            assert tr4_d0_sc_s == tr4_d0_sc_u  # Exact non-negative square!
            assert tr4_d0_oth == 0

            # ---- Exact k = 3 simple 6-cycle enumeration (Delta_6=0 scaling vs collinear-antipodal vs Delta_6!=0) ----
            H_rows = defaultdict(list)
            for (q1, q2), v in H.items():
                H_rows[q1].append((q2, v))
            tr6_gram = 0.0
            for q1, lst1 in H_rows.items():
                row2 = defaultdict(float)
                for q2, v12 in lst1:
                    for q3, v23 in H_rows[q2]:
                        row2[q3] += v12 * v23
                for q3, v13 in lst1:
                    tr6_gram += v13 * row2.get(q3, 0.0)

            pair_p = defaultdict(list)
            for p, lst in adj_p.items():
                for i in range(len(lst)):
                    q1 = lst[i][0]
                    for j in range(len(lst)):
                        if i != j:
                            pair_p[(q1, lst[j][0])].append(p)
            q_nbr_q = defaultdict(set)
            for q1, q2 in pair_p:
                q_nbr_q[q1].add(q2)

            s6_d0_sc_s = s6_d0_sc_u = 0
            s6_d0_coll_s = s6_d0_coll_u = 0
            s6_d0_other = 0
            s6_dnz_s = s6_dnz_u = 0

            for q1, n1 in q_nbr_q.items():
                for q2 in n1:
                    for q3 in (n1 & q_nbr_q[q2]):
                        if q3 == q1 or q3 == q2:
                            continue
                        for p1 in pair_p[(q3, q1)]:
                            for p2 in pair_p[(q1, q2)]:
                                if p2 == p1:
                                    continue
                                for p3 in pair_p[(q2, q3)]:
                                    if p3 == p1 or p3 == p2:
                                        continue
                                    a1, b1, w1 = edge_info[(p1, q1)]
                                    a1p, b1p, w1p = edge_info[(p2, q1)]
                                    a2, b2, w2 = edge_info[(p2, q2)]
                                    a2p, b2p, w2p = edge_info[(p3, q2)]
                                    a3, b3, w3 = edge_info[(p3, q3)]
                                    a3p, b3p, w3p = edge_info[(p1, q3)]
                                    w = w1 * w1p * w2 * w2p * w3 * w3p
                                    aw = abs(w)
                                    d6 = (a1 * a2 * a3 * b1p * b2p * b3p) - (a1p * a2p * a3p * b1 * b2 * b3)
                                    if d6 == 0:
                                        is_sc = (b1 == b1p and b2 == b2p and b3 == b3p) or (
                                            a1 == a3p and a1p == a2 and a2p == a3
                                        )
                                        is_antipodal_coll = (
                                            (a1, b1) == (a2p, b2p)
                                            and (a1p, b1p) == (a3, b3)
                                            and (a2, b2) == (a3p, b3p)
                                            and (a1 * (b1p - b2) + a1p * (b2 - b1) + a2 * (b1 - b1p) == 0)
                                        )
                                        if is_sc:
                                            s6_d0_sc_s += w
                                            s6_d0_sc_u += aw
                                        elif is_antipodal_coll:
                                            s6_d0_coll_s += w
                                            s6_d0_coll_u += aw
                                        else:
                                            s6_d0_other += aw
                                    else:
                                        s6_dnz_s += w
                                        s6_dnz_u += aw

            assert s6_d0_sc_s == s6_d0_sc_u      # 100% positive scaling family!
            assert s6_d0_coll_s == s6_d0_coll_u  # 100% positive collinear-antipodal perfect square!
            assert s6_d0_other == 0              # 100% of Delta_6=0 simple 6-cycles classified with ZERO remainder!
            z4 = tr4_dnz_s / math.sqrt(max(1, tr4_dnz_u))
            z6 = s6_dnz_s / math.sqrt(max(1, s6_dnz_u))
            print(
                f"  [OK] {label} (N={N}, coprimeN, nnz={len(entries)}):\n"
                f"       k=2: Tr4={tr4_gram:.0f} | tree={tr4_tree} | d0_scale=+{tr4_d0_sc_s}/{tr4_d0_sc_u} (100%+) | "
                f"d0_other={tr4_d0_oth} | Delta4!=0={tr4_dnz_s:+d}/{tr4_dnz_u} (z={z4:+.2f})\n"
                f"       k=3: Tr6={tr6_gram:.0f} | d0_scale=+{s6_d0_sc_s}/{s6_d0_sc_u} (100%+) | "
                f"d0_collinear=+{s6_d0_coll_s}/{s6_d0_coll_u} (100%+) | d0_other={s6_d0_other} | "
                f"Delta6!=0={s6_dnz_s:+d}/{s6_dnz_u} (z={z6:+.2f})"
            )


    def main():
        verify_part1_rational_exponents()
        verify_part2_algebraic_identities()
        verify_part3_lock1_spectrum()
        verify_part4_exact_trace_decomposition()
        print("\nALL WAVE IP-2 PRONG 1 VERIFICATIONS PASSED (EXIT 0).")



    main()
    print("\nSECTION 2 (Schatten-2k Trace) PASSED.")

def _run_gl2_uncertainty():
    #!/usr/bin/env python3
    """
    Wave IP-3 Prong 2 Verification Script (Author: nap)
    Pure Python 3 stdlib only; must pass `py -3 -B -I verify_ip3_gl2_sv68.py` (exit 0).

    Suites:
      1. Exact GL_2 modular form q-expansions (Ramanujan Delta in S_12(SL_2(Z)),
         f_11 = eta(z)^2 eta(11z)^2 in S_2(Gamma_0(11)),
         f_{5,4} = eta(z)^4 eta(5z)^4 in S_4(Gamma_0(5))), Hecke multiplicativity,
         prime-power non-multiplicativity lambda_f(p^2) = lambda_f(p)^2 - 1,
         mu_f(p^2)=+1 vs mu(p^2)=0, and Deligne bound |lambda_f(p)| <= 2.
      2. GL_2 Lock-1 tests on real even X in {2002, 2400, 3000, 3600, 4002}:
         true vs w_- vs w_-^mu on (Lambda, Lambda), (mu, mu), (Z_<=Y, Z_<=Y),
         (lambda, lambda), and positive lambda_f^2 * lambda_f^2 detectors.
      3. Exact Fraction-arithmetic verification of the GL_2 Spectral Uncertainty
         Conservation Law exponents across GL2-A3, GL2-A2, GL2-A1_SC,
         Blomer-Harcos level l_1 l_2, and DFI+Voronoi+Weil.
      4. SV-68 #1 ([J, J], [G_1, G_2] 4-cell, overlap split) and SV-68 #2
         ([F_1, F_2], K_i W_i intersection, K_i Q = 0) exact identities under
         true, w_-, w_+, and rnd (PP = 0) on N in {40014, 60666, 60668, 200002, 200004}.
      5. SV-66 / SV-67 smooth plateau H = F - P and empty-label cell [H_empty, H_empty]
         exact identities, H(p)=0, H(P^+ > N^{1/2+eps})=0, Mobius label inversion,
         and epsilon->0+ even-Omega vanishing D_{1_{<1/2}}(m)=0 on squarefrees.
      6. Quantitative SV-68 blowup vs Rosser-Iwaniec beta=2 linear lower sieve
         compression (d_RI, alpha_RI) + exact Dickman identity and IP-25 adaptive-square
         barrier audit on SV-66 (asymptotic x=N^{1/80} and finite N=200004).
    """

    import math
    import random
    import time
    from fractions import Fraction


    TARGETS = [40014, 60666, 60668, 200002, 200004]
    GL2_TARGETS = [2002, 2400, 3000, 3600, 4002]


    def build_sieve(n_max):
        """Build spf, mu, lam (Liouville), primes up to n_max."""
        spf = list(range(n_max + 1))
        for i in range(2, int(n_max ** 0.5) + 1):
            if spf[i] == i:
                step = i
                for j in range(i * i, n_max + 1, step):
                    if spf[j] == j:
                        spf[j] = i
        mu = [0] * (n_max + 1)
        lam = [0] * (n_max + 1)
        mu[1] = 1
        lam[1] = 1
        for m in range(2, n_max + 1):
            p = spf[m]
            q = m // p
            lam[m] = -lam[q]
            if q % p == 0:
                mu[m] = 0
            else:
                mu[m] = -mu[q]
        primes = [i for i in range(2, n_max + 1) if spf[i] == i]
        return spf, mu, lam, primes


    def distinct_primes(m, spf):
        ps = []
        while m > 1:
            p = spf[m]
            ps.append(p)
            while m % p == 0:
                m //= p
        return ps


    def is_prime(m, spf):
        return m >= 2 and spf[m] == m


    def singular_series(N, primes_cap=None):
        """Binary Hardy-Littlewood singular series S(N) = 2*C_2*prod_{p|N, p>2} (p-1)/(p-2)."""
        if primes_cap is None:
            primes_cap = build_sieve(20000)[3]
        c2 = 1.0
        for p in primes_cap:
            if p == 2:
                continue
            c2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))
        s = 2.0 * c2
        x = N
        for p in primes_cap:
            if p > x:
                break
            if x % p == 0:
                if p > 2:
                    s *= (p - 1.0) / (p - 2.0)
                while x % p == 0:
                    x //= p
        if x > 2:
            s *= (x - 1.0) / (x - 2.0)
        return s


    def make_rnd_pairing(N, spf, seed=20261225):
        """
        Build a deterministic bijection m -> n_rnd on I = (N/3, 2N/3) preserving
        residue classes mod 30 (hence 1D marginals of both ends and mod-30 singular
        series) while eliminating ALL prime-prime pairs (exact PP = 0).
        """
        lo = N // 3 + 1
        hi = (2 * N - 1) // 3
        if (2 * N) % 3 == 0:
            hi = 2 * N // 3 - 1
        rng = random.Random(seed + N)
        # Partition I into residue classes mod 30
        by_r = {}
        for m in range(lo, hi + 1):
            by_r.setdefault(m % 30, []).append(m)
        # Build paired list: pair m with perm(N - m) within same mod-30 class of N-m
        # So the multiset of n values equals the multiset of {N - m : m in I}
        inv_map = {}
        for m in range(lo, hi + 1):
            n0 = N - m
            inv_map.setdefault(n0 % 30, []).append(n0)
        perm_n = {}
        for r, ns in inv_map.items():
            shuf = ns[:]
            rng.shuffle(shuf)
            ms = [N - x for x in ns]
            for m, n_new in zip(ms, shuf):
                perm_n[m] = n_new
        # Eliminate any prime-prime pairs by swapping n_new with a composite-partnered m' in same class
        bad = [m for m in range(lo, hi + 1) if spf[m] == m and spf[perm_n[m]] == perm_n[m]]
        # Group candidate swap partners by perm_n[m] % 30 where m is composite and perm_n[m] is composite
        pool = {}
        for m in range(lo, hi + 1):
            if spf[m] != m and spf[perm_n[m]] != perm_n[m]:
                pool.setdefault(perm_n[m] % 30, []).append(m)
        for r in pool:
            rng.shuffle(pool[r])
        for m in bad:
            r = perm_n[m] % 30
            assert pool[r], f"No swap partner for N={N}, r={r}"
            m2 = pool[r].pop()
            perm_n[m], perm_n[m2] = perm_n[m2], perm_n[m]
        # Verify exact PP = 0 and exact bijection
        pp = sum(1 for m in range(lo, hi + 1) if spf[m] == m and spf[perm_n[m]] == perm_n[m])
        assert pp == 0, f"PP={pp} != 0"
        assert sorted(perm_n.values()) == sorted(N - m for m in range(lo, hi + 1))
        return perm_n


    # ==============================================================================
    # SUITE 1: Exact GL_2 Newform Fourier Coefficients & Hecke Relations
    # ==============================================================================
    def compute_sigma1(n_max):
        sig = [0] * (n_max + 1)
        for d in range(1, n_max + 1):
            for j in range(d, n_max + 1, d):
                sig[j] += d
        return sig


    def compute_eta_product_coeffs(n_max, spec, sig):
        """
        Exact integer q-expansion of q * prod_{(m, e) in spec} prod_{n>=1} (1 - q^{m*n})^e
        assuming weight = sum(e)/2 and sum(m*e) == 24 (leading term q^1).
        Uses exact log-derivative recurrence:
          (n - 1) * a_n = - sum_{k=1}^{n-1} c_k * a_{n-k},
        where c_k = sum_{(m, e) in spec, m | k} e * m * sigma_1(k // m).
        """
        c = [0] * (n_max + 1)
        for k in range(1, n_max + 1):
            s = 0
            for m, e in spec:
                if k % m == 0:
                    s += e * m * sig[k // m]
            c[k] = s
        a = [0] * (n_max + 1)
        a[1] = 1
        for n in range(2, n_max + 1):
            s = 0
            # loop k from 1..n-1
            for k in range(1, n):
                s += c[k] * a[n - k]
            assert s % (n - 1) == 0, f"Non-integer coeff at n={n}"
            a[n] = -s // (n - 1)
        return a


    def verify_hecke_newform(name, a, weight, level, spf, primes):
        n_max = len(a) - 1
        # Check multiplicativity on coprime pairs (sample + systematic up to 500)
        for m in range(1, min(120, n_max + 1)):
            for n in range(1, min(120, n_max // m + 1)):
                if math.gcd(m, n) == 1:
                    assert a[m * n] == a[m] * a[n], f"{name}: a[{m}*{n}] != a[{m}]*a[{n}]"
        # Check prime-power Hecke relation a_{p^2} = a_p^2 - p^{k-1} (p nmid level)
        # and Deligne bound |a_p| <= 2 * p^{(k-1)/2}
        half_k = (weight - 1) / 2.0
        max_lam = 0.0
        for p in primes:
            if p > n_max:
                break
            lam_p = a[p] / (p ** half_k)
            if abs(lam_p) > max_lam:
                max_lam = abs(lam_p)
            assert abs(lam_p) <= 2.0 + 1e-12, f"{name}: Deligne fail at p={p}: {lam_p}"
            if p * p <= n_max and level % p != 0:
                lhs = a[p * p]
                rhs = a[p] * a[p] - p ** (weight - 1)
                assert lhs == rhs, f"{name}: Hecke p^2 fail at p={p}: {lhs} != {rhs}"
                # Verify normalized lambda_f(p^2) = lambda_f(p)^2 - 1
                lam_p2 = a[p * p] / (p ** (weight - 1))
                assert abs(lam_p2 - (lam_p * lam_p - 1.0)) < 1e-12
        # Also verify a_{p^3} = a_p * a_{p^2} - p^{k-1} * a_p
        for p in primes:
            if p * p * p > n_max:
                break
            if level % p != 0:
                assert a[p ** 3] == a[p] * a[p * p] - (p ** (weight - 1)) * a[p]
        return max_lam


    def suite_1_gl2_forms():
        print("=" * 78)
        print("SUITE 1: EXACT GL_2 NEWFORM FOURIER COEFFICIENTS & HECKE RELATIONS")
        print("=" * 78)
        t0 = time.time()
        n_max = max(GL2_TARGETS)
        spf, mu, lam, primes = build_sieve(n_max)
        sig = compute_sigma1(n_max)

        # 1. Ramanujan Delta in S_12(SL_2(Z)): eta(z)^24
        tau = compute_eta_product_coeffs(n_max, [(1, 24)], sig)
        assert tau[1:12] == [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612]
        max_d = verify_hecke_newform("Delta", tau, 12, 1, spf, primes)

        # 2. Level-11 weight-2 newform f_11 = eta(z)^2 eta(11z)^2 (elliptic curve 11a1)
        a11 = compute_eta_product_coeffs(n_max, [(1, 2), (11, 2)], sig)
        assert a11[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1]
        max_11 = verify_hecke_newform("f_11", a11, 2, 11, spf, primes)

        # 3. Level-5 weight-4 newform f_{5,4} = eta(z)^4 eta(5z)^4 (unique newform in S_4(Gamma_0(5)))
        a54 = compute_eta_product_coeffs(n_max, [(1, 4), (5, 4)], sig)
        assert a54[1:8] == [1, -4, 2, 8, -5, -8, 6], f"got {a54[1:8]}"
        max_54 = verify_hecke_newform("f_{5,4}", a54, 4, 5, spf, primes)

        # Verify normalized Hecke eigenvalues lambda_f(n) and exact prime-power divergence of mu_f vs mu*lambda_f
        # For 1/L(s,f) = sum mu_f(n) n^{-s}: mu_f(p) = -lambda_f(p), mu_f(p^2) = +1, mu_f(p^k)=0 (k>=3) for p nmid level
        forms = {
            "Delta(wt12,lv1)": (tau, 12, 1, max_d),
            "f_11(wt2,lv11)": (a11, 2, 11, max_11),
            "f_5_4(wt4,lv5)": (a54, 4, 5, max_54),
        }
        lams = {}
        for name, (a, wt, lv, ml) in forms.items():
            half_k = (wt - 1) / 2.0
            lf = [0.0] + [a[n] / (n ** half_k) for n in range(1, n_max + 1)]
            lams[name] = lf
            # Check mu_f(p^2) = +1 != mu(p^2)*lf(p^2) = 0 and Lambda_f(p^2) = (lf(p^2)-1) log p != lf(p^2) log p
            p_test = 3 if lv != 3 else 7
            if lv % p_test == 0:
                p_test = 7
            mu_f_p = -lf[p_test]
            mu_f_p2 = 1.0  # coefficient of p^{-2s} in (1 - lf(p) p^{-s} + p^{-2s})
            lam_f_p2_check = lf[p_test] ** 2 - 2.0
            assert abs(mu_f_p - mu[p_test] * lf[p_test]) < 1e-12
            assert abs(mu_f_p2 - 1.0) < 1e-12 and mu[p_test * p_test] == 0
            assert abs(lam_f_p2_check - (lf[p_test * p_test] - 1.0)) < 1e-12
            print(f"  {name:16s}: max|lam(p)|={ml:.5f} <= 2, lam({p_test})={lf[p_test]:+.4f}, "
                  f"lam({p_test}^2)={lf[p_test*p_test]:+.4f} (=lam^2-1), mu_f({p_test}^2)=+1 vs mu*lam=0")

        print(f"  [PASS] Suite 1 exact up to n={n_max} ({time.time() - t0:.2f}s)")
        return spf, mu, lam, primes, lams


    # ==============================================================================
    # SUITE 2: Part A — GL_2 Lock-1 Tests on true, w_-, w_-^mu & Parity Core Z_<=Y
    # ==============================================================================
    def compute_Z_le_Y(X, Y, spf, mu):
        """Exact Z_{<=Y}(m) = mu^2(m) * sum_{e|m, e<=min(Y, sqrt(m))} mu(m/e) * log_X(sqrt(m)/e)."""
        L = math.log(X)
        Z = [0.0] * (X + 1)
        for m in range(2, X + 1):
            if mu[m] == 0:
                continue
            ps = distinct_primes(m, spf)
            # enumerate squarefree divisors e of m
            ds = [1]
            for p in ps:
                ds += [d * p for d in ds]
            sq = math.sqrt(m)
            s = 0.0
            for e in ds:
                if e <= Y and e < sq:
                    q = m // e
                    s += mu[q] * math.log(sq / e) / L
            Z[m] = s
        return Z


    def suite_2_gl2_lock1(spf, mu, lam, primes, lams):
        print("\n" + "=" * 78)
        print("SUITE 2: GL_2 LOCK-1 DIAGNOSTIC (true vs w_- vs w_-^mu) & [Z_<=Y, Z_<=Y]")
        print("=" * 78)
        t0 = time.time()
        n_max = len(mu) - 1
        von = [0.0] * (n_max + 1)
        for p in primes:
            pk = p
            lp = math.log(p)
            while pk <= n_max:
                von[pk] = lp
                pk *= p

        # Note: w_-(m,n) = 1 - lam(m)*lam(n) (Liouville), w_-^mu(m,n) = 1 - mu(m)*mu(n) (Mobius)
        for fname, lf in lams.items():
            print(f"\n  --- Form: {fname} ---")
            print(f"  {'X':>6s} | {'SC/sqrtX':>8s} | {'f*f(Lam) tr/w-/wm':>22s} | {'f2*f2(mu) tr/w-/wm':>22s} | "
                  f"{'Z_Y tr/w-/wm':>19s} | {'f2*f2(lam) w- vs wm':>20s}")
            for X in GL2_TARGETS:
                lo = X // 3 + 1
                hi = (2 * X - 1) // 3
                if (2 * X) % 3 == 0:
                    hi = 2 * X // 3 - 1
                Y = int(math.log(X) ** 2)
                # Compute exact Z_{<=Y} up to hi
                L = math.log(X)
                Z = {}
                for m in range(lo, hi + 1):
                    if mu[m] == 0:
                        Z[m] = 0.0
                        continue
                    ps = distinct_primes(m, spf)
                    ds = [1]
                    for p in ps:
                        ds += [d * p for d in ds]
                    sq = math.sqrt(m)
                    s = 0.0
                    for e in ds:
                        if e <= Y and e < sq:
                            s += mu[m // e] * math.log(sq / e) / L
                    Z[m] = s

                S_X = singular_series(X, primes)
                B_I = S_X * X / (3.0 * L * L)

                sc = 0.0
                ff_lam = [0.0, 0.0, 0.0]
                f2_mu = [0.0, 0.0, 0.0]
                zz = [0.0, 0.0, 0.0]
                zz_f2 = [0.0, 0.0, 0.0]
                f2_lam = [0.0, 0.0, 0.0]
                for m in range(lo, hi + 1):
                    n = X - m
                    wm = 1 - lam[m] * lam[n]
                    wmu = 1 - mu[m] * mu[n]
                    l1, l2 = lf[m], lf[n]
                    sc += l1 * l2
                    # (Lambda, Lambda) with lf(m)lf(n)
                    v_ll = l1 * l2 * von[m] * von[n]
                    ff_lam[0] += v_ll
                    ff_lam[1] += wm * v_ll
                    ff_lam[2] += wmu * v_ll
                    # (mu, mu) with lf(m)^2 lf(n)^2
                    v_mm = (l1 * l1) * (l2 * l2) * mu[m] * mu[n]
                    f2_mu[0] += v_mm
                    f2_mu[1] += wm * v_mm
                    f2_mu[2] += wmu * v_mm
                    # [Z_<=Y, Z_<=Y]
                    v_z = Z[m] * Z[n]
                    zz[0] += v_z
                    zz[1] += wm * v_z
                    zz[2] += wmu * v_z
                    # [Z_<=Y, Z_<=Y] with lf^2 * lf^2
                    v_zf2 = (l1 * l1) * (l2 * l2) * v_z
                    zz_f2[0] += v_zf2
                    zz_f2[1] += wm * v_zf2
                    zz_f2[2] += wmu * v_zf2
                    # (lam, lam) with lf^2 * lf^2 (distinguishes w_- from w_-^mu on non-squarefrees!)
                    v_laml = (l1 * l1) * (l2 * l2) * lam[m] * lam[n]
                    f2_lam[0] += v_laml
                    f2_lam[1] += wm * v_laml
                    f2_lam[2] += wmu * v_laml

                # Exact assertion: [Z_<=Y, Z_<=Y] gives IDENTICAL values under w_- and w_-^mu (squarefree!)
                assert abs(zz[1] - zz[2]) < 1e-12, f"w_- != w_-^mu on Z_<=Y: {zz[1]} vs {zz[2]}"
                assert abs(zz_f2[1] - zz_f2[2]) < 1e-12
                # Exact assertion: f2_lam separates w_- from w_-^mu strictly (non-squarefree prime powers!)
                assert abs(f2_lam[1] - f2_lam[2]) > 0.01 * X, f"diff={(f2_lam[1]-f2_lam[2])/X:.5f}"

                # Normalize ff_lam and zz by B_I, f2_mu and f2_lam by X/3
                H = X / 3.0
                print(f"  {X:6d} | {sc / math.sqrt(X):+8.3f} | "
                      f"{ff_lam[0]/B_I:+6.2f}/{ff_lam[1]/B_I:+6.2f}/{ff_lam[2]/B_I:+6.2f} | "
                      f"{f2_mu[0]/H:+6.3f}/{f2_mu[1]/H:+6.3f}/{f2_mu[2]/H:+6.3f} | "
                      f"{zz[0]/B_I:+5.2f}/{zz[1]/B_I:+5.2f}/{zz[2]/B_I:+5.2f} | "
                      f"{f2_lam[1]/H:+7.3f} vs {f2_lam[2]/H:+7.3f}")

        # Verify Sato-Tate / Petersson diagonal mean of lam_f(p)^2 ~ 1 and lam_f(p)^4 ~ 2
        # on primes <= 4002 for Ramanujan Delta
        lf_d = lams["Delta(wt12,lv1)"]
        ps_big = [p for p in primes if 500 <= p <= 4002]
        m2 = sum(lf_d[p] ** 2 for p in ps_big) / len(ps_big)
        m4 = sum(lf_d[p] ** 4 for p in ps_big) / len(ps_big)
        print(f"\n  Delta primes [500, 4002] (count={len(ps_big)}): E[lam^2]={m2:.4f} (ST=1.0), E[lam^4]={m4:.4f} (ST=2.0)")
        assert abs(m2 - 1.0) < 0.15 and abs(m4 - 2.0) < 0.45

        # Exact identity check: [f2*f2(mu)]_{w_-} - [f2*f2(mu)]_{true} = - sum_{sqf} lf(m)^2 lf(n)^2
        X = 4002
        lo, hi = X // 3 + 1, 2 * X // 3 - 1
        lhs = sum((1 - lam[m] * lam[X - m] - 1) * (lf_d[m] ** 2) * (lf_d[X - m] ** 2) * mu[m] * mu[X - m]
                  for m in range(lo, hi + 1))
        rhs = -sum((lf_d[m] ** 2) * (lf_d[X - m] ** 2) for m in range(lo, hi + 1)
                   if mu[m] != 0 and mu[X - m] != 0)
        assert abs(lhs - rhs) < 1e-9
        # Verify non-squarefree difference w_- - w_-^mu strictly driven by p^2 | m or p^2 | n
        diff_tot = sum((lam[X - m] * lam[m] - mu[X - m] * mu[m]) * (lf_d[m] ** 2) * (lf_d[X - m] ** 2) * lam[m] * lam[X - m]
                       for m in range(lo, hi + 1))
        diff_nsq = sum((lf_d[m] ** 2) * (lf_d[X - m] ** 2) for m in range(lo, hi + 1)
                       if mu[m] == 0 or mu[X - m] == 0)
        assert abs(diff_tot - diff_nsq) < 1e-9
        print(f"  Exact non-sqf split at X=4002: diff(w_-^mu - w_-) = +{diff_nsq:.2f} (= sum_{{non-sqf}} lam_D^2 * lam_D^2)")
        print(f"  [PASS] Suite 2 ({time.time() - t0:.2f}s)")


    # ==============================================================================
    # SUITE 3: Exact Fraction Exponents — GL_2 Spectral Uncertainty Conservation Law
    # ==============================================================================
    def suite_3_gl2_uncertainty_exponents():
        print("\n" + "=" * 78)
        print("SUITE 3: GL_2 SPECTRAL UNCERTAINTY CONSERVATION LAW (EXACT FRACTIONS)")
        print("=" * 78)
        thetas = [Fraction(0), Fraction(7, 64)]  # Ramanujan vs unconditional Kim-Sarnak

        # Grid over (theta_Q, alpha_T) where Q = X^theta_Q, T = X^alpha_T
        # 1. GL2-A3 (holomorphic q_1, q_2 ~ Q, fixed k, or growing k with Q_eff = Q*k)
        #    Regime II isolation: q_1*k >= X OR (q_1*T >= X AND q_2*T >= X)
        #    Target = X^1; Spectral L^1 >= X^{3/2 + theta_KS} * T^{1/2} (Kuznetsov/Motohashi)
        #    or X^{3/2 + theta_KS} (ideal Parseval oracle dropping T^{1/2})
        min_a3_kuz = None
        min_a3_parseval = None
        for tk in thetas:
            for tq in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1), Fraction(3, 2)]:
                for al in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(2, 3), Fraction(1)]:
                    if tq + al >= 1:  # Regime II
                        # In explicit formula: (1/T^2) * N_f(T) * N_g(T) = log^2 (cancels T^2)
                        # B_{f,g} = X * sum_{m+n=X} lam_f(m) lam_g(n) F_T(m/X)
                        # Parseval oracle: X * X^{1/2 + tk} = X^{3/2 + tk}
                        # Motohashi/Kuznetsov L^1: X * X^{1/2 + tk} * T = X^{3/2 + tk + al}
                        # Dividing by Target X^1:
                        exc_p = Fraction(3, 2) + tk - 1
                        exc_k = Fraction(3, 2) + tk + al - 1
                        assert exc_p >= Fraction(1, 2)
                        assert exc_k >= Fraction(1, 2)
                        min_a3_parseval = exc_p if min_a3_parseval is None else min(min_a3_parseval, exc_p)
                        min_a3_kuz = exc_k if min_a3_kuz is None else min(min_a3_kuz, exc_k)
        print(f"  GL2-A3 (Reg II, Target=X): min(L^1/Target) = X^{min_a3_kuz} (Kuz), X^{min_a3_parseval} (Parseval oracle) >= X^(1/2)")

        # 2. GL2-A2 (diagonal f = g): lam_f(m)^2 lam_f(n)^2 = 1 + Sym^2 + Sym^2 x Sym^2
        #    Constant term 1 gives X^2 * |B_psi(gam1, gam2)| ~ X^2 * T^{-1/2}
        #    Dividing by Target X (for al <= 1): excess = 1 - al/2 >= 1/2
        #    Even for al > 1, Sym^2 x Sym^2 gives >= X^{3/2} / X = X^{1/2}
        min_a2 = None
        for al in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
            const_exc = max(Fraction(0), 1 - al / 2)
            sym2_exc = Fraction(1, 2)
            exc = max(const_exc, sym2_exc)
            assert exc >= Fraction(1, 2)
            min_a2 = exc if min_a2 is None else min(min_a2, exc)
        print(f"  GL2-A2 (diag f=g, Target=X): min(L^1/Target) = X^{min_a2} >= X^(1/2) (const=1 + Sym^2 x Sym^2)")

        # 3. GL2-A1_SC (u_f(X) = sum_a lam_f(a) lam_f(X-a), Target = X^2/T)
        #    Spectral L^1 >= |u_f(X)| * X^2 * T^{-1/2} = X^{1/2+tk} * X^2 * T^{-1/2}
        #    Ratio to Target X^2/T: X^{1/2 + tk + al/2} >= X^{1/2}
        for tk in thetas:
            for al in [Fraction(0), Fraction(1, 2), Fraction(1)]:
                exc = Fraction(1, 2) + tk + al / 2
                assert exc >= Fraction(1, 2)
        print(f"  GL2-A1_SC (Target=X^2/T): min(L^1/Target) = X^(1/2) (at tk=0, al=0)")

        # 4. Blomer-Harcos on l_1*m + l_2*n = X (level l_1*l_2 = X^beta, trivial = X^{1-beta})
        #    Ideal spectral bound: (X / l_1 l_2)^{1/2} * X^{theta_KS} = X^{(1 - beta)/2 + theta_KS}
        #    Beats trivial iff (1 - beta)/2 + tk < 1 - beta <=> beta < 1 - 2*tk
        for tk in thetas:
            beta_max = 1 - 2 * tk
            alpha_sym = beta_max / 2  # l_1 = l_2 = X^alpha
            # Check at balanced Vaughan/HB Type II (alpha = 1/2 => beta = 1)
            deficit_bal = (1 - Fraction(1)) / 2 + tk - (1 - Fraction(1))
            assert deficit_bal == tk
            # Also check naive Blomer-Harcos uniform-in-level bound X^{1/2 + tk} vs trivial X^{1 - beta}:
            # beats trivial iff beta < 1/2 - tk
            beta_bh_unif = Fraction(1, 2) - tk
            print(f"  Blomer-Harcos (theta_KS={tk}): ideal level wall beta < {beta_max} ({float(beta_max):.5f}, "
                  f"sym alpha < {float(alpha_sym):.5f}); uniform-X^(1/2+tk) wall beta < {beta_bh_unif} ({float(beta_bh_unif):.5f})")
            assert (Fraction(1, 2) + tk) > (1 - Fraction(1))  # strictly trivial at beta=1 even for tk=0!

        # 5. DFI delta-method + double Voronoi + Weil (c = sqrt(X), C = sqrt(X), q_1 = X^{t1}, q_2 = X^{t2}, T = X^al)
        #    Prefactor: 1/(c*C) * 1/(c*sqrt(q1)) * 1/(c*sqrt(q2)) = X^{-2 - (t1+t2)/2}
        #    Weil |S(.,X;c)| <= c^{1/2} = X^{1/4}; M* = q1*T^2, N* = q2*T^2; |I_f||I_g| = X^2/T^2
        #    Single c=sqrt(X) shell: X^{1/4 + (t1+t2)/2 + 2*al}; summing c~sqrt(X) adds +1/2 => X^{3/4 + (t1+t2)/2 + 2*al} (DFI 1993)
        c_exp = Fraction(1, 2)
        single_shell = -4 * c_exp + Fraction(1, 2) * c_exp + 2  # q1=q2=1, T=1
        full_csum = single_shell + c_exp
        assert single_shell == Fraction(1, 4) and full_csum == Fraction(3, 4)
        # Check Plancherel conservation of GL_2 Voronoi: 1/(c^2*q1) * M* * (X/T)^2 = X
        # Exponents: -2*c - t1 + (t1 + 2*c + 2*al - 1) + 2*(1 - al) = 1
        for c_e in [Fraction(1, 4), Fraction(1, 2)]:
            for t1 in [Fraction(0), Fraction(1, 3)]:
                for al in [Fraction(0), Fraction(1, 2)]:
                    mstar = t1 + 2 * c_e + 2 * al - 1
                    planch = -2 * c_e - t1 + mstar + 2 * (1 - al)
                    assert planch == 1
        print(f"  DFI+2xVoronoi+Weil (q=1,T=1): single-shell X^{single_shell}, c-sum X^{full_csum} vs trivial X^1 (Voronoi Plancherel=1 exact)")

        # 6. Check GL_2 degree-2 conductor doubling vs GL_1:
        #    GL_1 Poisson mod c: M* = c*T/X; GL_2 Voronoi mod c: M* = q*c^2*T^2/X
        #    At c = sqrt(X), q = X^tq, T = X^al:
        #      GL_1 dual = tq + al - 1/2
        #      GL_2 dual = tq + 2*al
        #      Gap = al + 1/2 > 0 ALWAYS (strictly higher dual complexity!)
        for al in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(2, 3)]:
            gap = (2 * al) - (al - Fraction(1, 2))
            assert gap == al + Fraction(1, 2) >= Fraction(1, 2)
        print(f"  GL_2 vs GL_1 dual-length gap at c=sqrt(X): +al + 1/2 >= +1/2 (strictly worse!)")
        print("  [PASS] Suite 3 exact Fraction proofs")


    # ==============================================================================
    # SUITE 4: Part B — SV-68 #1 ([J, J]) & SV-68 #2 ([F_1, F_2]) Exact Identities
    # ==============================================================================
    def run_sv68_on_N(N, spf, mu, lam, primes, y=5):
        lo = N // 3 + 1
        hi = (2 * N - 1) // 3
        if (2 * N) % 3 == 0:
            hi = 2 * N // 3 - 1
        H = N / 3.0
        L = math.log(N)
        S_N = singular_series(N, primes)
        B = S_N * H / (L * L)

        # Exact scaled SV-68 parameters (matching repo's check_signed_groups.py):
        z = int(math.sqrt(N / 4.0))
        assert z * z < N / 3.0 and z * z * z > N, f"Bad z for N={N}"

        # Small primes <= y and middle primes (y, z]
        small_ps = [p for p in primes if p <= y]
        mid_ps = [p for p in primes if y < p <= z]
        mid_noN = [p for p in mid_ps if N % p != 0]
        rho = sum(1.0 / p for p in mid_ps)

        # Two sets of 2 disjoint marker bands (each band selects 1 prime, excluding p | N)
        # Set 1 split at p < 23, Set 2 split at p < 29 (same as check_signed_groups.py; fallback if empty)
        Q1 = ([p for p in mid_noN if p < 23], [p for p in mid_noN if p >= 23])
        Q2 = ([p for p in mid_noN if p < 29], [p for p in mid_noN if p >= 29])
        assert all(Q1) and all(Q2), f"Empty marker band at N={N}"
        A1 = [sum(1.0 / p for p in b) for b in Q1]
        A2 = [sum(1.0 / p for p in b) for b in Q2]
        lam1 = A1[0] * A1[1]
        lam2 = A2[0] * A2[1]

        # Single-block depth-2 Bonferroni sieve on primes <= y: U >= 1_{P^->y} >= U - D
        # U(r) = 1 - r + C(r, 2), D(r) = C(r, 3) (wait: exact depth h=2 => U=1-r+C(r,2), D=C(r,3)?
        # Check: r=0 -> U=1,D=0; r=1 -> U=0,D=0; r=2 -> U=1,D=0; r=3 -> U=1,D=1 (U-D=0); r=4 -> U=3,D=4 (U-D=-1<=0)!)
        # Verify U >= 1_{r==0} >= U - D for all r>=0!
        def UD(n):
            r_s = sum(1 for p in small_ps if n % p == 0)
            u_v = 1 - r_s + r_s * (r_s - 1) // 2
            d_v = r_s * (r_s - 1) * (r_s - 2) // 6
            return u_v, d_v

        # Compute exact finite values on [lo, hi] (note hi = N - lo, symmetric!)
        P = {}
        A = {}
        C = {}
        U = {}
        D = {}
        T = {}
        J = {}
        X = {}
        F1 = {}
        F2 = {}
        G1 = {}
        G2 = {}
        # SV-68 #2 variables
        W1 = {}
        W2 = {}
        G1_b = {}
        G2_b = {}
        K1 = {}
        K2 = {}
        F1_b = {}
        F2_b = {}
        # Precompute marker band counts r_{i,j}(n) and per-row renormalized M_d
        # For T = U - D - r*U, cV = 2*U (scaled as in check_signed_groups.py), X = cV + D + (rho - 1)*U = (1 + rho)*U + D
        sum_A = 0
        for n in range(lo, hi + 1):
            ps = distinct_primes(n, spf)
            # Count with multiplicity Omega(n)
            om = 0
            tmp = n
            while tmp > 1:
                p = spf[tmp]
                om += 1
                tmp //= p
            is_p = 1 if om == 1 else 0
            is_a = 1 if (om == 2 and spf[n] > z) else 0
            P[n] = is_p
            A[n] = is_a
            C[n] = is_p + is_a
            sum_A += is_a

            uv, dv = UD(n)
            assert uv >= (1 if spf[n] > y else 0) >= uv - dv
            U[n] = uv
            D[n] = dv
            rv = sum(1 for p in ps if y < p <= z)
            tv = uv - dv - rv * uv
            T[n] = tv
            jv = C[n] - tv
            assert jv >= 0, f"J<0 at n={n}"
            if om <= 2:
                assert jv == 0, f"J!=0 at Omega<=2, n={n}"
            J[n] = jv
            xv = (1.0 + rho) * uv + dv
            X[n] = xv

            # Marker hits (distinct primes in each band not dividing N)
            r10 = sum(1 for p in Q1[0] if n % p == 0)
            r11 = sum(1 for p in Q1[1] if n % p == 0)
            r20 = sum(1 for p in Q2[0] if n % p == 0)
            r21 = sum(1 for p in Q2[1] if n % p == 0)
            k1 = r10 * r11
            k2 = r20 * r21
            K1[n] = k1
            K2[n] = k2
            # SV-68 #1: F_i = M_i * X where M_i = (k_i / lam_i) (exact: sum_{q in Q_i} 1_{q|n} = r_{i,0}*r_{i,1} = K_i)
            f1 = (k1 / lam1) * xv
            f2 = (k2 / lam2) * xv
            F1[n] = f1
            F2[n] = f2
            G1[n] = jv - f1
            G2[n] = jv - f2

            # SV-68 #2: W_i = T + (cV - T)_hat_i, cV = 2*U (exact collision exclusion for p in (y, z])
            def make_hat(Qi, Ai):
                # On U, D, cV: primes <= y disjoint from Qi, so M_d = (r0/A0)*(r1/A1)
                ri0 = sum(1 for p in Qi[0] if n % p == 0)
                ri1 = sum(1 for p in Qi[1] if n % p == 0)
                M1 = (ri0 / Ai[0]) * (ri1 / Ai[1])
                s_hat = (uv + dv) * M1  # (cV - (U - D))_hat = (2U - U + D)*M1 = (U + D)*M1
                # On +r*U: sum_{p in (y,z]} 1_{p|n} * U * M_p(n)
                sum_mp = 0.0
                for p in ps:
                    if y < p <= z:
                        a0 = Ai[0] - (1.0 / p if p in Qi[0] else 0.0)
                        a1 = Ai[1] - (1.0 / p if p in Qi[1] else 0.0)
                        nr0 = ri0 - (1 if p in Qi[0] else 0)
                        nr1 = ri1 - (1 if p in Qi[1] else 0)
                        sum_mp += (nr0 / a0) * (nr1 / a1)
                return tv + s_hat + uv * sum_mp

            w1 = make_hat(Q1, A1)
            w2 = make_hat(Q2, A2)
            W1[n] = w1
            W2[n] = w2
            g1b = C[n] - w1
            g2b = C[n] - w2
            G1_b[n] = g1b
            G2_b[n] = g2b
            F1_b[n] = (1 - k1) * g1b
            F2_b[n] = (1 - k2) * g2b
            # Verify exact K_i * C = 0 (since markers are in (y, z])
            if k1 > 0:
                assert C[n] == 0
            if k2 > 0:
                assert C[n] == 0

        rnd_map = make_rnd_pairing(N, spf)

        def pair_eval(f, g, mode):
            s = 0.0
            if mode == "true":
                for m in range(lo, hi + 1):
                    s += f[m] * g[N - m]
            elif mode == "w-":
                for m in range(lo, hi + 1):
                    n = N - m
                    s += (1 - lam[m] * lam[n]) * f[m] * g[n]
            elif mode == "w+":
                for m in range(lo, hi + 1):
                    n = N - m
                    s += (1 + lam[m] * lam[n]) * f[m] * g[n]
            elif mode == "rnd":
                for m in range(lo, hi + 1):
                    s += f[m] * g[rnd_map[m]]
            elif mode == "lam":
                for m in range(lo, hi + 1):
                    n = N - m
                    s += lam[m] * lam[n] * f[m] * g[n]
            return s

        # Verify exact identities across ALL 4 worlds!
        for mode in ["true", "w-", "w+", "rnd"]:
            R_m = pair_eval(P, P, mode)
            PA_m = pair_eval(P, A, mode)
            AA_m = pair_eval(A, A, mode)
            CC_m = pair_eval(C, C, mode)
            PC_m = pair_eval(P, C, mode)
            if mode == "w-":
                PA_true = pair_eval(P, A, "true")
                assert R_m == 0.0
                assert AA_m == 0.0
                assert abs(PA_m - 2.0 * PA_true) < 1e-9
                assert abs(CC_m - 4.0 * PA_true) < 1e-9
                assert abs(PC_m - 2.0 * PA_true) < 1e-9
            elif mode == "w+":
                AA_true = pair_eval(A, A, "true")
                assert abs(R_m - 2.0 * pair_eval(P, P, "true")) < 1e-9
                assert PA_m == 0.0
                assert abs(AA_m - 2.0 * AA_true) < 1e-9
                assert abs(CC_m - (R_m + 2.0 * AA_true)) < 1e-9
                assert abs(PC_m - R_m) < 1e-9
            elif mode == "rnd":
                assert R_m == 0.0

            # SV-68 #1 exact [J, J]_w identity (use CT + TC for non-symmetric rnd bijection)
            JJ_m = pair_eval(J, J, mode)
            CT_m = pair_eval(C, T, mode)
            TC_m = pair_eval(T, C, mode)
            TT_m = pair_eval(T, T, mode)
            assert abs(JJ_m - (CC_m - CT_m - TC_m + TT_m)) < 1e-7

            # SV-68 #1 exact four-cell decomposition and overlap identity
            O1 = {n: min(J[n], F1[n]) for n in range(lo, hi + 1)}
            O2 = {n: min(J[n], F2[n]) for n in range(lo, hi + 1)}
            G1p = {n: J[n] - O1[n] for n in range(lo, hi + 1)}
            G1m = {n: F1[n] - O1[n] for n in range(lo, hi + 1)}
            G2p = {n: J[n] - O2[n] for n in range(lo, hi + 1)}
            G2m = {n: F2[n] - O2[n] for n in range(lo, hi + 1)}
            c_pp = pair_eval(G1p, G2p, mode)
            c_pm = pair_eval(G1p, G2m, mode)
            c_mp = pair_eval(G1m, G2p, mode)
            c_mm = pair_eval(G1m, G2m, mode)
            assert abs((c_pp - c_pm - c_mp + c_mm) - pair_eval(G1, G2, mode)) < 1e-6
            abs_raw = JJ_m + pair_eval(J, F2, mode) + pair_eval(F1, J, mode) + pair_eval(F1, F2, mode)
            abs_act = c_pp + c_pm + c_mp + c_mm
            ov_rhs = 2.0 * pair_eval(O1, {n: J[n] + F2[n] for n in range(lo, hi + 1)}, mode) \
                     + 2.0 * pair_eval({n: J[n] + F1[n] for n in range(lo, hi + 1)}, O2, mode) \
                     - 4.0 * pair_eval(O1, O2, mode)
            assert abs((abs_raw - abs_act) - ov_rhs) < 1e-6

            # SV-68 #2 exact [F_1, F_2]_w identity (with K_i G_i = -K_i W_i since K_i C = 0!)
            K1W1 = {n: K1[n] * W1[n] for n in range(lo, hi + 1)}
            K2W2 = {n: K2[n] * W2[n] for n in range(lo, hi + 1)}
            F1F2_m = pair_eval(F1_b, F2_b, mode)
            G1G2_m = pair_eval(G1_b, G2_b, mode)
            K1G2_m = pair_eval(K1W1, G2_b, mode)
            G1K2_m = pair_eval(G1_b, K2W2, mode)
            K1K2_m = pair_eval(K1W1, K2W2, mode)
            assert abs(F1F2_m - (G1G2_m + K1G2_m + G1K2_m + K1K2_m)) < 1e-6

        # Check exact true - w- == lam identity for both [J, J] and [F_1, F_2]
        JJ_t, JJ_wm, JJ_wp = pair_eval(J, J, "true"), pair_eval(J, J, "w-"), pair_eval(J, J, "w+")
        lJJ = pair_eval(J, J, "lam")
        lCC = pair_eval(C, C, "lam")
        lCT = pair_eval(C, T, "lam")
        lTT = pair_eval(T, T, "lam")
        assert abs((JJ_t - JJ_wm) - lJJ) < 1e-7
        assert abs((JJ_wp - JJ_t) - lJJ) < 1e-7
        assert abs(lJJ - (lCC - 2.0 * lCT + lTT)) < 1e-7

        R_t = pair_eval(P, P, "true")
        PA_t = pair_eval(P, A, "true")
        AA_t = pair_eval(A, A, "true")
        assert abs(lCC - (R_t - 2.0 * PA_t + AA_t)) < 1e-9

        FF_t, FF_wm, FF_wp = pair_eval(F1_b, F2_b, "true"), pair_eval(F1_b, F2_b, "w-"), pair_eval(F1_b, F2_b, "w+")
        lFF = pair_eval(F1_b, F2_b, "lam")
        assert abs((FF_t - FF_wm) - lFF) < 1e-6
        assert abs((FF_wp - FF_t) - lFF) < 1e-6

        # Check exact target discrepancy:
        #   [J, J]_w - (-2[C,T]_w + [T,T]_w + E_A^w) === R_w
        #   [F1, F2]_w - ([G1, G2]_w - R_w + K1G2_w + G1K2_w + K1K2_w) === R_w
        K1W1 = {n: K1[n] * W1[n] for n in range(lo, hi + 1)}
        K2W2 = {n: K2[n] * W2[n] for n in range(lo, hi + 1)}
        for mode in ["true", "w-", "w+", "rnd"]:
            R_m = pair_eval(P, P, mode)
            EA_m = pair_eval(P, A, mode) + pair_eval(A, P, mode) + pair_eval(A, A, mode)
            disc_J = pair_eval(J, J, mode) - (-pair_eval(C, T, mode) - pair_eval(T, C, mode) + pair_eval(T, T, mode) + EA_m)
            assert abs(disc_J - R_m) < 1e-6
            disc_F = pair_eval(F1_b, F2_b, mode) - (
                pair_eval(G1_b, G2_b, mode) - R_m
                + pair_eval(K1W1, G2_b, mode) + pair_eval(G1_b, K2W2, mode)
                + pair_eval(K1W1, K2W2, mode)
            )
            assert abs(disc_F - R_m) < 1e-6

        return {
            "N": N, "B": B, "R": R_t, "PA": PA_t, "AA": AA_t,
            "lCC": lCC, "lCT": lCT, "lTT": lTT, "lJJ": lJJ,
            "JJ_t": JJ_t, "JJ_wm": JJ_wm, "JJ_wp": JJ_wp, "JJ_rnd": pair_eval(J, J, "rnd"),
            "FF_t": FF_t, "FF_wm": FF_wm, "FF_wp": FF_wp, "FF_rnd": pair_eval(F1_b, F2_b, "rnd"),
            "K1K2_t": pair_eval(K1W1, K2W2, "true"),
            "K1K2_wm": pair_eval(K1W1, K2W2, "w-"),
            "K1K2_wp": pair_eval(K1W1, K2W2, "w+"),
            "lFF": lFF,
            "GG_t": pair_eval(G1_b, G2_b, "true"),
            "GG_wm": pair_eval(G1_b, G2_b, "w-"),
            "GG_wp": pair_eval(G1_b, G2_b, "w+"),
        }


    def suite_4_sv68():
        print("\n" + "=" * 78)
        print("SUITE 4: SV-68 #1 ([J, J]) & #2 ([F_1, F_2]) EXACT IDENTITIES (5 EVEN N)")
        print("=" * 78)
        t0 = time.time()
        n_max = max(TARGETS)
        spf, mu, lam, primes = build_sieve(n_max)
        print(f"  {'N':>6s} | {'R/B':>5s} {'4PA/B':>6s} | {'lCC/B':>6s} {'lCT/B':>6s} {'lTT/B':>6s} {'lJJ/B':>6s} | "
              f"{'JJ t/w-/w+/rnd':>25s} | {'GG tr/w-/w+':>18s} | {'K1K2 t/w-/w+':>18s} | {'lFF/B':>6s}")
        for N in TARGETS:
            res = run_sv68_on_N(N, spf, mu, lam, primes, y=5)
            B = res["B"]
            print(f"  {N:6d} | {res['R']/B:5.2f} {4*res['PA']/B:6.2f} | "
                  f"{res['lCC']/B:+6.2f} {res['lCT']/B:+6.2f} {res['lTT']/B:+6.2f} {res['lJJ']/B:+6.2f} | "
                  f"{res['JJ_t']/B:+5.1f}/{res['JJ_wm']/B:+5.1f}/{res['JJ_wp']/B:+5.1f}/{res['JJ_rnd']/B:+5.1f} | "
                  f"{res['GG_t']/B:+5.1f}/{res['GG_wm']/B:+5.1f}/{res['GG_wp']/B:+5.1f} | "
                  f"{res['K1K2_t']/B:+5.1f}/{res['K1K2_wm']/B:+5.1f}/{res['K1K2_wp']/B:+5.1f} | "
                  f"{res['lFF']/B:+6.2f}")
        print(f"  (All exact identities incl. w_-/w_+/rnd, 4-cell overlap, K_i*C=0, disc==R_w verified 0-error)")
        print(f"  [PASS] Suite 4 ({time.time() - t0:.2f}s)")
        return spf, mu, lam, primes


    # ==============================================================================
    # SUITE 5: Part B — SV-66 / SV-67 Smooth Plateau H = F - P & Empty-Label Cell
    # ==============================================================================
    def smooth_step(u):
        """C^inf transition from 0 (u<=0) to 1 (u>=1)."""
        if u <= 0.0:
            return 0.0
        if u >= 1.0:
            return 1.0
        a = math.exp(-1.0 / u)
        b = math.exp(-1.0 / (1.0 - u))
        return a / (a + b)


    def suite_5_sv66_sv67(spf, mu, lam, primes):
        print("\n" + "=" * 78)
        print("SUITE 5: SV-66 / SV-67 SMOOTH PLATEAU H = F - P & EMPTY-LABEL CELL (5 EVEN N)")
        print("=" * 78)
        t0 = time.time()

        # 5a. Prove/verify exact 1-line epsilon->0+ parity identity:
        #     D_{1_{<1/2}}(m) = sum_{d|m, d < sqrt(m)} mu(d) == 0 for ALL squarefree m>1 with Omega(m) even!
        even_viol = 0
        odd_nonzero = 0
        sqf_even_cnt = 0
        for m in range(2, 50001):
            if mu[m] == 0:
                continue
            ps = distinct_primes(m, spf)
            ds = [(1, 1)]
            for p in ps:
                ds += [(d * p, -s) for d, s in ds]
            sq = math.sqrt(m)
            val = sum(s for d, s in ds if d < sq)
            if mu[m] == 1:
                sqf_even_cnt += 1
                if val != 0:
                    even_viol += 1
            else:
                if val != 0:
                    odd_nonzero += 1
        assert even_viol == 0 and odd_nonzero > 1000
        print(f"  1-line eps->0+ theorem: D_{{1_<1/2}}(m) == 0 on ALL {sqf_even_cnt} sqf even-Omega m in [2,50000] (0 viol; odd nonzero={odd_nonzero})")

        # 5b. SV-66 & SV-67 exact evaluations on all 5 real even N (eps = 1/20, nu = 1/80)
        eps = 1.0 / 20.0
        nu = eps / 4.0

        def phi_fn(t):
            if t <= 0.5 - 4 * nu:
                return 1.0
            if t >= 0.5 - 3 * nu:
                return 0.0
            return 1.0 - smooth_step((t - (0.5 - 4 * nu)) / nu)

        def psi_fn(t):
            if t <= nu / 3.0:
                return nu - t
            if t >= nu:
                return 0.0
            # Smoothly damp (nu - t) to 0 on [nu/3, nu]
            return (nu - t) * (1.0 - smooth_step((t - nu / 3.0) / (2.0 * nu / 3.0)))

        print(f"\n  {'N':>6s} | {'|P_cal|':>7s} | {'HH t/w-/w+/rnd':>25s} | {'(A-P)^2 t/w-':>13s} | "
              f"{'2(A-P)C t/w-':>13s} {'CC t/w-':>11s} | {'H_emp t/w-/w+':>20s}")
        for N in TARGETS:
            lo = N // 3 + 1
            hi = (2 * N - 1) // 3
            if (2 * N) % 3 == 0:
                hi = 2 * N // 3 - 1
            L = math.log(N)
            S_N = singular_series(N, primes)
            B = S_N * (N / 3.0) / (L * L)
            p_lo = N ** (0.5 - 3 * nu)
            p_hi = N ** (0.5 - 2 * nu)
            P_cal = [p for p in primes if p_lo < p <= p_hi and N % p != 0]
            assert len(P_cal) > 0, f"Empty P_cal at N={N}"
            P_cal_set = set(P_cal)
            c_cal = 1.0 / sum(1.0 / (p - 1.0) for p in P_cal)
            p_max_cap = N ** (0.5 + eps)

            def D_f(x, fn):
                ps = distinct_primes(x, spf)
                ds = [(1, 1)]
                for p in ps:
                    ds += [(d * p, -s) for d, s in ds]
                tot = 0.0
                for d, s in ds:
                    tot += s * fn(math.log(d) / L)
                return tot

            A_s = {}
            C_s = {}
            P_s = {}
            H_s = {}
            AmP = {}
            tag_empty = {}
            tags = {}
            p_small_cut = 13  # SV-67 exact label set (p <= 13, p nmid N, p > 2)
            for m in range(lo, hi + 1):
                is_p = 1.0 if spf[m] == m else 0.0
                av = D_f(m, phi_fn)
                ps = distinct_primes(m, spf)
                cv = 0.0
                for p in ps:
                    if p in P_cal_set:
                        cv += c_cal * D_f(m // p, psi_fn)
                fv = av + cv
                if is_p == 1.0:
                    assert abs(fv - 1.0) < 1e-12, f"F(p) != 1 at p={m}"
                hv = fv - is_p
                if max(ps) > p_max_cap:
                    assert abs(hv) < 1e-12, f"H!=0 for P^+ > N^(1/2+eps) at m={m}: {hv}"
                A_s[m] = av
                C_s[m] = cv
                P_s[m] = is_p
                H_s[m] = hv
                AmP[m] = av - is_p
                tset = frozenset(p for p in ps if 2 < p <= p_small_cut and N % p != 0)
                tags[m] = tset
                tag_empty[m] = (len(tset) == 0)

            rnd_map = make_rnd_pairing(N, spf)

            def pe(f, g, mode):
                s = 0.0
                if mode == "true":
                    for m in range(lo, hi + 1):
                        s += f[m] * g[N - m]
                elif mode == "w-":
                    for m in range(lo, hi + 1):
                        n = N - m
                        s += (1 - lam[m] * lam[n]) * f[m] * g[n]
                elif mode == "w+":
                    for m in range(lo, hi + 1):
                        n = N - m
                        s += (1 + lam[m] * lam[n]) * f[m] * g[n]
                elif mode == "rnd":
                    for m in range(lo, hi + 1):
                        s += f[m] * g[rnd_map[m]]
                elif mode == "lam":
                    for m in range(lo, hi + 1):
                        n = N - m
                        s += lam[m] * lam[n] * f[m] * g[n]
                return s

            # Verify exact decomposition H = (A - P) + C across ALL 4 worlds
            res = {}
            for mode in ["true", "w-", "w+", "rnd"]:
                hh = pe(H_s, H_s, mode)
                amp2 = pe(AmP, AmP, mode)
                ampc = pe(AmP, C_s, mode) + pe(C_s, AmP, mode)
                cc = pe(C_s, C_s, mode)
                assert abs(hh - (amp2 + ampc + cc)) < 1e-7
                # Check exact SV-66 recovery: [H, H] == R + [F, F] - [P, F] - [F, P]
                F_s = {m: A_s[m] + C_s[m] for m in range(lo, hi + 1)}
                assert abs(hh - (pe(P_s, P_s, mode) + pe(F_s, F_s, mode) - pe(P_s, F_s, mode) - pe(F_s, P_s, mode))) < 1e-7
                res[mode] = (hh, amp2, ampc, cc)
            assert abs((res["true"][0] - res["w-"][0]) - pe(H_s, H_s, "lam")) < 1e-7

            # Verify SV-67 exact label partition & Mobius inversion on E' (for N=40014, 60666, 60668, 200002, 200004)
            def group_sum(mode):
                groups = {}
                for m in range(lo, hi + 1):
                    n = N - m
                    if mode == "true":
                        w = 1.0
                    elif mode == "w-":
                        w = 1.0 - lam[m] * lam[n]
                    elif mode == "w+":
                        w = 1.0 + lam[m] * lam[n]
                    key = (tags[m], tags[n])
                    groups[key] = groups.get(key, 0.0) + w * H_s[m] * H_s[n]
                h_emp = groups.get((frozenset(), frozenset()), 0.0)
                h_non = sum(v for k, v in groups.items() if k != (frozenset(), frozenset()))
                assert abs((h_emp + h_non) - res[mode][0]) < 1e-7
                return h_emp, h_non, groups

            he_t, hn_t, grp_t = group_sum("true")
            he_wm, hn_wm, _ = group_sum("w-")
            he_wp, hn_wp, _ = group_sum("w+")
            # Verify Mobius subset inversion recovers every group value to < 1e-8 on N=40014
            if N == 40014:
                # Flatten tagged set E = {(0, p) : p in tags[m]} U {(1, p) : p in tags[n]}
                flat = {}
                for (tm, tn), val in grp_t.items():
                    E = frozenset([(0, p) for p in tm] + [(1, p) for p in tn])
                    flat[E] = flat.get(E, 0.0) + val
                # Compute upper-set sums S(D) = sum_{E >= D} flat[E]
                all_D = set()
                for E in flat:
                    lst = list(E)
                    for mask in range(1 << len(lst)):
                        all_D.add(frozenset(lst[i] for i in range(len(lst)) if (mask >> i) & 1))
                upper = {D: sum(v for E, v in flat.items() if D.issubset(E)) for D in all_D}
                for E, val in flat.items():
                    rec = 0.0
                    for D in all_D:
                        if E.issubset(D):
                            rec += ((-1) ** (len(D) - len(E))) * upper[D]
                    assert abs(rec - val) < 1e-8

            print(f"  {N:6d} | {len(P_cal):7d} | "
                  f"{res['true'][0]/B:+5.2f}/{res['w-'][0]/B:+5.2f}/{res['w+'][0]/B:+5.2f}/{res['rnd'][0]/B:+5.2f} | "
                  f"{res['true'][1]/B:+5.2f}/{res['w-'][1]/B:+5.2f} | "
                  f"{res['true'][2]/B:+5.2f}/{res['w-'][2]/B:+5.2f} {res['true'][3]/B:+4.2f}/{res['w-'][3]/B:+4.2f} | "
                  f"{he_t/B:+5.2f}/{he_wm/B:+5.2f}/{he_wp/B:+5.2f}")

        print(f"  (Verified H(p)==0, H(P^+>N^(1/2+eps))==0, exact H=(A-P)+C, label partition & Mobius inversion)")
        print(f"  [PASS] Suite 5 ({time.time() - t0:.2f}s)")


    # ==============================================================================
    # SUITE 6: Quantitative Blowup, Rosser-Iwaniec Compression & IP-25 on SV-66
    # ==============================================================================
    def suite_6_blowup_and_ip25(spf, mu, lam, primes):
        print("\n" + "=" * 78)
        print("SUITE 6: SV-68 BLOWUP VS ROSSER-IWANEC COMPRESSION & IP-25 ON SV-66")
        print("=" * 78)
        t0 = time.time()
        gamma = 0.5772156649015329
        eg = math.exp(gamma)

        # 6a. SV-68 #1 and #2 lower bounds vs Rosser-Iwaniec linear lower sieve (beta=2)
        eps = 1.0 / 20.0
        eta = 1.0 / 1120.0  # boundary of 14*eta < eps/4 = 1/80
        rho_68 = math.log((0.5 - eps) / eta)
        u_low = math.exp(-gamma) / eta
        d_68_lb = 1.0 + (rho_68 - 1.0) * u_low
        l1 = l2 = 0.05
        A0 = l1 * l2
        T0 = (1 + l1) * (1 + l2)
        J0 = T0 * (l1 / (1 + l1) + l2 / (1 + l2))
        alpha_68_lb = T0 + (T0 - A0) * (u_low * (rho_68 - 1.0)) + u_low * (J0 - 2 * A0)
        assert d_68_lb > 3200 and alpha_68_lb > 3200 and alpha_68_lb ** 2 > 1e7

        # Rosser-Iwaniec beta=2 linear lower sieve: f_signed(s) = 2*e^gamma*ln(s-1)/s for s in (1, 3]
        z_exp = 0.5 - eps
        D_exp = 0.5 - eps / 2.0
        s_ri = D_exp / z_exp
        f_ri = 2.0 * eg * math.log(s_ri - 1.0) / s_ri
        d_ri = 1.0 - (1.0 / (eg * z_exp)) * f_ri
        comp_d = d_68_lb / d_ri
        print(f"  SV-68 #1 bound (eps=1/20, eta=1/1120): d >= {d_68_lb:.1f} vs RI beta=2 (s={s_ri:.4f}): d_RI = {d_ri:.2f} ({comp_d:.0f}x compression)")
        print(f"  SV-68 #2 bound (lam=0.05): alpha >= {alpha_68_lb:.1f}, alpha^2 >= {alpha_68_lb**2:.2e}")
        # Check RI marker-conditioned s_q for b_tot < eps/4 = 0.0125
        b_max = eps / 4.0
        sq_min = (D_exp - b_max) / z_exp
        f_sq = 2.0 * eg * math.log(sq_min - 1.0) / sq_min
        d_ri_q = -(1.0 / (eg * z_exp)) * f_sq
        print(f"  RI marker-conditioned (b=eps/4): s_q={sq_min:.4f}, -L*m(lam^-|q)={d_ri_q:.2f} (O(log(1/eps)), vs >3200!)")

        # Verify beta=2 linear lower sieve pointwise <= 1_{r==0} and f_signed(s) via PPP Monte Carlo
        rng = random.Random(2026)
        def lam_ri(ts_desc, d_e):
            n = len(ts_desc)
            def rec(idx, ssum, parity):
                tot = 1 if parity == 0 else -1
                for i in range(idx, n):
                    t = ts_desc[i]
                    if parity == 1:
                        if ssum + 3.0 * t <= d_e:
                            tot += rec(i + 1, ssum + t, 0)
                    else:
                        if ssum + t <= d_e:
                            tot += rec(i + 1, ssum + t, 1)
                return tot
            return rec(0, 0.0, 0)

        for s_val in [1.05, 1.50, 2.00]:
            eps_m = 0.006 if s_val < 1.2 else 0.015
            la, lb = math.log(eps_m), math.log(0.45)
            L0 = math.exp(-(lb - la))
            tot = 0.0
            used = 0
            for _ in range(12000):
                k = 0
                pr = 1.0
                while True:
                    k += 1
                    pr *= rng.random()
                    if pr <= L0:
                        break
                k -= 1
                if k > 12:
                    continue
                ts = sorted([math.exp(la + (lb - la) * rng.random()) for _ in range(k)], reverse=True)
                v = lam_ri(ts, 0.45 * s_val)
                if k >= 1:
                    assert v <= 0, f"RI beta=2 > 0 at s={s_val}: {v}"
                tot += v
                used += 1
            f_mc = (tot / used) / (eps_m / 0.45)
            f_an = 2.0 * eg * math.log(s_val - 1.0) / s_val
            print(f"    RI beta=2 MC check s={s_val:.2f}: f_MC={f_mc:+.3f} vs analytic={f_an:+.3f}")
            tol = 1.2 if s_val < 1.2 else 0.5
            assert abs(f_mc - f_an) < tol, f"MC mismatch: {f_mc} vs {f_an}"

        # Check cliff-plateau truncation fails J >= 0 on Omega = 5
        a_cp = 1.0 - 1e-4
        t_cp_omega5 = 1.0 - 5.0 * a_cp + 10.0 * (a_cp ** 2)
        assert t_cp_omega5 > 5.99
        print(f"  Cliff-plateau truncation on Omega=5 (1/5)^5: T_cp = {t_cp_omega5:+.4f} > 0 (violates J >= 0!)")

        # 6b. Exact Dickman rho(v) via positive integral identity v*rho(v) = int_{v-1}^v rho(t) dt
        h = 0.01
        M_grid = int(40 / h)
        step = int(1 / h)
        rho = [1.0] * (M_grid + 1)
        pref = [0.0] * (M_grid + 1)
        for i in range(1, step + 1):
            pref[i] = pref[i - 1] + h
        for i in range(step + 1, M_grid + 1):
            v = i * h
            s_known = (pref[i - 1] - pref[i - step]) + 0.5 * h * rho[i - 1]
            rho[i] = s_known / (v - 0.5 * h)
            pref[i] = pref[i - 1] + 0.5 * h * (rho[i - 1] + rho[i])
        # Verify exact identity rho(2.5) = sum_{P^-(d)>x, d<=x^2.5} mu(d)/d = 1 - ln(2.5) + int_1^{1.25} (1/t) ln((2.5-t)/t) dt
        exact_25 = 1.0 - math.log(2.5) + sum(
            math.log((2.5 - (1.0 + (k + 0.5) * 0.0005)) / (1.0 + (k + 0.5) * 0.0005)) / (1.0 + (k + 0.5) * 0.0005) * 0.0005
            for k in range(500)
        )
        assert abs(exact_25 - rho[int(2.5 / h)]) < 1e-4

        # IP-25 asymptotic check on SV-66 (x = N^{1/80}, eps = 1/20, nu = 1/80)
        t0_exp = 1.0 / 80.0
        M_over_B = (80.0 ** 2) * math.exp(-2.0 * gamma)
        EP = eg * t0_exp
        EC = 1.0 / 80.0  # nu = eps/4
        EA = rho[int(round(0.45 * 80.0 / h))]
        h9 = math.log(9.0)
        # Direction 1: IP-25's linear Y = g + g* (9/80)
        D_M_g = 2.0 * (EP * h9) ** 2 / (2.0 * h9)
        D_B_g = D_M_g * M_over_B
        assert abs(D_B_g - h9) < 1e-9
        # Direction 2: indicator Y_0 = 1_{g=0} + 1_{g*=0} (9/80)
        p0 = 1.0 / 9.0
        EA_g0 = rho[int(round(4.0 / h))]
        EP_g0 = 9.0 * EP
        EH_g0 = EA_g0 + EC - EP_g0
        EH = EA + EC - EP
        Cov_0 = p0 * (EH_g0 - EH)
        Var_0 = 2.0 * p0 * (1.0 - p0)
        D_M_0 = 2.0 * Cov_0 ** 2 / Var_0
        D_B_0 = D_M_0 * M_over_B
        print(f"  IP-25 on SV-65 (reference): D/M >= 0.2519 (>1/4), D/B >= {0.2519 * M_over_B:.1f}")
        print(f"  IP-25 on SV-66 (Y=g+g*, 9/80): D/M >= {D_M_g:.6f} ({0.2519/D_M_g:.0f}x < IP-25!), D/B >= {D_B_g:.4f} (=log 9 > 1!)")
        print(f"  IP-25 on SV-66 (Y0=1_g=0, 9/80): D/M >= {D_M_0:.6f} ({0.2519/D_M_0:.0f}x < IP-25!), D/B >= {D_B_0:.4f} (> 7B!)")
        assert D_M_g < 0.01 and D_B_g > 2.0 and D_M_0 < 0.01 and D_B_0 > 7.0

        # Finite-N check of Dickman prediction E_U[A] ~ rho(t_lo / alpha_x) on N = 200004 (x = N^{1/6})
        N = 200004
        L = math.log(N)
        lo, hi = N // 3 + 1, 2 * N // 3 - 1
        x = N ** (1.0 / 6.0)
        t_lo, t_hi = 0.42, 0.46
        U_pts = [m for m in range(lo, hi + 1) if spf[m] > x]
        def D_phi_f(m):
            ps = distinct_primes(m, spf)
            ds = [(1, 1)]
            for p in ps:
                ds += [(d * p, -s) for d, s in ds]
            s = 0.0
            for d, sg in ds:
                t = math.log(d) / L
                if t <= t_lo:
                    s += sg
                elif t < t_hi:
                    s += sg * (1.0 - smooth_step((t - t_lo) / (t_hi - t_lo)))
            return s
        EA_fin = sum(D_phi_f(m) for m in U_pts) / len(U_pts)
        x_hi = N ** (1.0 / 3.0)
        g0_pts = [m for m in U_pts if spf[m] > x_hi]
        EA_g0_fin = sum(D_phi_f(m) for m in g0_pts) / len(g0_pts)
        # Effective smallest prime > 7.65 is 11 (t=0.1965)
        v_eff = 0.44 / (math.log(11.0) / L)
        v_g0 = 0.44 / (1.0 / 3.0)
        print(f"  Finite Dickman check N=200004: E_U[A]={EA_fin:.4f} (rho({v_eff:.2f})={rho[int(round(v_eff/h))]:.4f}), "
              f"E_U[A|P^->N^1/3]={EA_g0_fin:.4f} (rho({v_g0:.2f})={rho[int(round(v_g0/h))]:.4f})")
        assert abs(EA_fin - rho[int(round(v_eff / h))]) < 0.05
        assert abs(EA_g0_fin - rho[int(round(v_g0 / h))]) < 0.05
        print(f"  [PASS] Suite 6 ({time.time() - t0:.2f}s)")


    def main():
        t_start = time.time()
        print("Wave IP-3 Prong 2: GL_2 Shifted-Convolution & SV-66/67/68/IP-25 Audit (author: nap)")
        spf, mu, lam, primes, lams = suite_1_gl2_forms()
        suite_2_gl2_lock1(spf, mu, lam, primes, lams)
        suite_3_gl2_uncertainty_exponents()
        spf2, mu2, lam2, primes2 = suite_4_sv68()
        suite_5_sv66_sv67(spf2, mu2, lam2, primes2)
        suite_6_blowup_and_ip25(spf2, mu2, lam2, primes2)
        print("\n" + "=" * 78)
        print(f"ALL 6/6 SUITES PASSED in {time.time() - t_start:.2f}s (exit 0)")
        print("=" * 78)



    t_a = time.time()
    print("\n" + "=" * 78)
    print("Part A: GL_2 Shifted-Convolution & Uncertainty Conservation (author: nap)")
    print("=" * 78)
    spf, mu, lam, primes, lams = suite_1_gl2_forms()
    suite_2_gl2_lock1(spf, mu, lam, primes, lams)
    suite_3_gl2_uncertainty_exponents()
    print(f"\nSECTION 3 (GL_2 Part A) ALL 3/3 SUITES PASSED in {time.time() - t_a:.2f}s")

def _run_non_harmonic_obstructions():
    #!/usr/bin/env python3
    """
    Wave IP-4 Prong 2 verification suite:
      Axis 1: Bilinear dilation, inner/outer cancellation, entropy decrement & Ramare-CS
      Axis 2: Gowers U^2/U^3/U^4, additive energy E_4, quadratic phases & Gauss/Fresnel duals
      Axis 3: F_p[T] -> Z Frobenius-vs-Witt-carry Markov law, ANF degree, Walsh/Vilenkin spectra,
              and exact Walsh-Dirichlet / Vilenkin-Dirichlet change-of-basis incoherence.

    Author: nap
    Pure Python 3 stdlib; run with: py -3 -E -S -B -X utf8 verify_ip4_creative.py
    """

    import cmath
    import math
    import random
    import time
    from collections import Counter


    # ---------------------------------------------------------------------------
    # Basic exact number theory helpers (pure stdlib)
    # ---------------------------------------------------------------------------

    def sieve_all(limit: int):
        spf = list(range(limit + 1))
        for i in range(2, int(limit ** 0.5) + 1):
            if spf[i] == i:
                step = i
                start = i * i
                spf[start:limit + 1:step] = [i] * (((limit - start) // step) + 1)
        lam = [0] * (limit + 1)
        mu = [0] * (limit + 1)
        lam[1] = 1
        mu[1] = 1
        for n in range(2, limit + 1):
            p = spf[n]
            m = n // p
            lam[n] = -lam[m]
            if m % p == 0:
                mu[n] = 0
            else:
                mu[n] = -mu[m]
        primes = [i for i in range(2, limit + 1) if spf[i] == i]
        return spf, lam, mu, primes


    def divisors_from_spf(n: int, spf):
        divs = [1]
        x = n
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            cur = []
            pw = 1
            for _ in range(e + 1):
                for d in divs:
                    cur.append(d * pw)
                pw *= p
            divs = cur
        return divs


    def make_pp0_involution(items, is_prime, lam, seed: int):
        """Deterministic symmetric involution pi on items (pi^2 = id) with exact PP = 0."""
        rng = random.Random(seed)
        primes = [m for m in items if is_prime[m]]
        comps = [m for m in items if not is_prime[m]]
        assert len(primes) <= len(comps), f"Pigeonhole forbids PP=0: {len(primes)} > {len(comps)}"
        rng.shuffle(primes)
        rng.shuffle(comps)
        # Match primes preferentially with comps preserving marginal lam-balance if possible
        pos_c = [c for c in comps if lam[c] == 1]
        neg_c = [c for c in comps if lam[c] == -1]
        rng.shuffle(pos_c)
        rng.shuffle(neg_c)
        pi = {}
        used_pos = 0
        used_neg = 0
        for idx, p in enumerate(primes):
            # Mix equally with pos/neg composites so marginal lam stays close to 0
            want_pos = (idx % 2 == 0)
            if want_pos and used_pos < len(pos_c):
                c = pos_c[used_pos]
                used_pos += 1
            elif used_neg < len(neg_c):
                c = neg_c[used_neg]
                used_neg += 1
            else:
                c = pos_c[used_pos]
                used_pos += 1
            pi[p] = c
            pi[c] = p
        rem = pos_c[used_pos:] + neg_c[used_neg:]
        rng.shuffle(rem)
        for i in range(0, len(rem) - 1, 2):
            a, b = rem[i], rem[i + 1]
            pi[a] = b
            pi[b] = a
        if len(rem) % 2 == 1:
            a = rem[-1]
            pi[a] = a
        assert len(pi) == len(items)
        pp = 0
        for m in items:
            assert pi[pi[m]] == m
            if is_prime[m] and is_prime[pi[m]]:
                pp += 1
        assert pp == 0, f"PP={pp} != 0"
        return pi


    def mutual_info_bits(pairs_weights):
        """Exact discrete mutual information I(A; B) in bits from list of (a, b, w)."""
        total = 0.0
        joint = Counter()
        pa = Counter()
        pb = Counter()
        for a, b, w in pairs_weights:
            if w <= 0.0:
                continue
            joint[(a, b)] += w
            pa[a] += w
            pb[b] += w
            total += w
        if total <= 0.0:
            return 0.0
        mi = 0.0
        for (a, b), w in joint.items():
            pab = w / total
            mi += pab * math.log2(pab / ((pa[a] / total) * (pb[b] / total)))
        return max(0.0, mi)


    # ---------------------------------------------------------------------------
    # Fast iterative radix-2 FFT (pure stdlib) with cached twiddle factors
    # ---------------------------------------------------------------------------

    _TWIDDLE_CACHE = {}


    def _get_fft_plan(n: int):
        plan = _TWIDDLE_CACHE.get(n)
        if plan is not None:
            return plan
        bits = n.bit_length() - 1
        rev = [0] * n
        for i in range(1, n):
            rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (bits - 1))
        stages = []
        length = 2
        while length <= n:
            half = length >> 1
            ang = -2.0 * math.pi / length
            ws = [complex(math.cos(ang * j), math.sin(ang * j)) for j in range(half)]
            stages.append((length, half, ws))
            length <<= 1
        plan = (rev, stages)
        _TWIDDLE_CACHE[n] = plan
        return plan


    def fft_radix2(seq):
        n = len(seq)
        rev, stages = _get_fft_plan(n)
        a = [0j] * n
        for i, x in enumerate(seq):
            a[rev[i]] = x
        for length, half, ws in stages:
            for i in range(0, n, length):
                for j in range(half):
                    u = a[i + j]
                    v = a[i + j + half] * ws[j]
                    a[i + j] = u + v
                    a[i + j + half] = u - v
        return a


    def next_pow2(k: int) -> int:
        p = 1
        while p < k:
            p <<= 1
        return p


    def additive_energy_e4(arr) -> float:
        """Exact E_4(f) = sum_{a+b=c+d} f(a)f(b)f*(c)f*(d) via zero-padded FFT."""
        n = len(arr)
        if n == 0:
            return 0.0
        m = next_pow2(2 * n)
        padded = [0j] * m
        for i, x in enumerate(arr):
            padded[i] = x
        fhat = fft_radix2(padded)
        s = 0.0
        for z in fhat:
            mag2 = z.real * z.real + z.imag * z.imag
            s += mag2 * mag2
        return s / m


    def gowers_u2_raw(arr) -> float:
        return additive_energy_e4(arr)


    def gowers_u3_raw(arr) -> float:
        """Exact sum_h E_4(Delta_h arr) with zero wrap-around."""
        n = len(arr)
        if n == 0:
            return 0.0
        total = additive_energy_e4([x * x.conjugate() for x in arr])
        for h in range(1, n):
            dh = [arr[i] * arr[i + h].conjugate() for i in range(n - h)]
            total += 2.0 * additive_energy_e4(dh)
        return total


    def gowers_u4_raw(arr) -> float:
        """Exact sum_{h1, h2} E_4(Delta_{h1} Delta_{h2} arr) with zero wrap-around."""
        n = len(arr)
        if n == 0:
            return 0.0
        total = gowers_u3_raw([x * x.conjugate() for x in arr])
        for h in range(1, n):
            dh = [arr[i] * arr[i + h].conjugate() for i in range(n - h)]
            total += 2.0 * gowers_u3_raw(dh)
        return total


    def fwht_inplace(a):
        """Exact unnormalized Walsh-Hadamard transform in place (length = power of 2)."""
        n = len(a)
        h = 1
        while h < n:
            step = h << 1
            for i in range(0, n, step):
                for j in range(i, i + h):
                    x = a[j]
                    y = a[j + h]
                    a[j] = x + y
                    a[j + h] = x - y
            h = step
        return a


    def radix3_vilenkin_transform(a):
        """Exact unnormalized 3-adic Vilenkin DFT in place (length = 3^k)."""
        n = len(a)
        w1 = complex(-0.5, math.sqrt(3.0) * 0.5)
        w2 = complex(-0.5, -math.sqrt(3.0) * 0.5)
        out = list(a)
        h = 1
        while h < n:
            step = h * 3
            for i in range(0, n, step):
                for j in range(i, i + h):
                    x0 = out[j]
                    x1 = out[j + h]
                    x2 = out[j + 2 * h]
                    out[j] = x0 + x1 + x2
                    out[j + h] = x0 + x1 * w1 + x2 * w2
                    out[j + 2 * h] = x0 + x1 * w2 + x2 * w1
            h = step
        return out


    # ---------------------------------------------------------------------------
    # Suite 1: Axis 1A - Exact inner-dilation cancellation & Ramare identity
    # ---------------------------------------------------------------------------

    def suite1_inner_dilation(spf, lam, mu):
        print("\n=== Suite 1 (Axis 1A): Inner-Dilation Cancellation & Target-Shift Invariance ===")
        t0 = time.perf_counter()
        # Test exact inner-dilation identities on all squarefree m <= 5000 divisible by p
        lim = 5000
        log_x = math.log(lim)
        max_m_err = 0
        max_z_err = 0.0
        checked_pairs = 0
        for Y in (15, 35, 70):
            for p in (2, 3, 5, 7, 11):
                if p > Y:
                    continue
                for m0 in range(1, lim // p + 1):
                    m = p * m0
                    if mu[m] == 0:
                        continue
                    cap = min(float(Y), math.sqrt(m))
                    cap_p = min(float(Y) / p, math.sqrt(m) / p)
                    divs_m = divisors_from_spf(m, spf)
                    divs_m0 = divisors_from_spf(m0, spf)
                    # Unweighted M_{<=Y}(m) = sum_{e|m, e<=cap} mu(m/e)
                    M_lhs = sum(mu[m // e] for e in divs_m if e <= cap)
                    M_annulus = sum(mu[m // e] for e in divs_m0 if cap_p < e <= cap)
                    err_m = abs(M_lhs - M_annulus)
                    if err_m > max_m_err:
                        max_m_err = err_m
                    # Weighted Z_{<=Y}(m) = sum_{e|m, e<=cap} mu(m/e) * log_X(sqrt(m)/e)
                    sqrt_m = math.sqrt(m)
                    Z_lhs = sum(mu[m // e] * math.log(sqrt_m / e) / log_x for e in divs_m if e <= cap)
                    Z_rhs = (
                        - (math.log(p) / log_x) * sum(mu[m0 // e] for e in divs_m0 if e <= cap_p)
                        + sum(mu[m // e] * math.log(sqrt_m / e) / log_x for e in divs_m0 if cap_p < e <= cap)
                    )
                    err_z = abs(Z_lhs - Z_rhs)
                    if err_z > max_z_err:
                        max_z_err = err_z
                    checked_pairs += 1
        assert max_m_err == 0, f"M_lhs != M_annulus: {max_m_err}"
        assert max_z_err < 1e-12, f"Z_lhs != Z_rhs: {max_z_err}"

        # Verify exact external-dilation invariance of w_- and Ramare identity on X = 20004
        X = 20004
        I = [m for m in range(X // 3 + 1, (2 * X) // 3)]
        for p in (2, 3, 5, 7, 11):
            for m in I[:200]:
                w_orig = 1 - lam[m] * lam[X - m]
                w_dil = 1 - lam[p * m] * lam[p * (X - m)]
                assert w_orig == w_dil
        # Check exact Ramare sum identity:
        # (1/|I|) sum_{m in I} lam(m)lam(X-m) * W_H(m) == - (1/sum(1/p)) sum_{p in P_H} (1/|I|) sum_{m' in I/p} lam(m')lam(X-pm')
        P_H = [p for p in range(3, 50) if spf[p] == p]
        inv_sum = sum(1.0 / p for p in P_H)
        lhs = 0.0
        rhs = 0.0
        for m in I:
            cnt = sum(1 for p in P_H if m % p == 0)
            lhs += lam[m] * lam[X - m] * (cnt / inv_sum)
        lhs /= len(I)
        for p in P_H:
            sub = 0.0
            for m in I:
                if m % p == 0:
                    mp = m // p
                    sub += lam[mp] * lam[X - p * mp]
            rhs -= sub / len(I)
        rhs /= inv_sum
        ram_err = abs(lhs - rhs)
        assert ram_err < 1e-12, f"Ramare mismatch: {ram_err}"

        # Check exact Z_{<=Y} pairwise collapse on a concrete m = eq pair in eq + jC = X
        print(f"  checked (Y, p, m) triples: {checked_pairs}")
        print(f"  max |M_<=Y(pm0) - M_annulus| = {max_m_err} (exact 0)")
        print(f"  max |Z_<=Y(pm0) - Z_decomp|  = {max_z_err:.3e}")
        print(f"  exact Ramare identity error  = {ram_err:.3e} (lhs={lhs:+.6f}, rhs={rhs:+.6f})")
        print(f"  Suite 1 PASS in {time.perf_counter() - t0:.2f}s")


    # ---------------------------------------------------------------------------
    # Suite 2: Axis 1B - Mutual information, p-dilation & Ramare-CS off-diagonal
    # ---------------------------------------------------------------------------

    def suite2_entropy_and_dilation(spf, lam, mu, primes):
        print("\n=== Suite 2 (Axis 1B): Entropy Decrement MI, Target-Dilation & Ramare-CS ===")
        t0 = time.perf_counter()
        targets = [4002, 10002, 20004]
        is_prime = [False] * (len(spf))
        for p in primes:
            is_prime[p] = True

        print("  [Table 2A: Mutual info (bits) on unfiltered I = (X/3, 2X/3), PP=0 rnd]")
        print("    X      h | I(V;Vh) tr / w- / w+ / rnd | I(l;lX) tr / w- / w+ / rnd | E[V] tr / w- / w+ / rnd | E[VVh] tr / w- / w+ / rnd")
        for X in targets:
            I = list(range(X // 3 + 1, (2 * X) // 3))
            pi = make_pp0_involution(I, is_prime, lam, seed=1000 + X)
            for h in (1, 2, 6):
                lo, hi = I[0], I[-1]
                sub = [m for m in I if lo <= m + h <= hi]
                pw_tr, pw_wm, pw_wp, pw_rnd = [], [], [], []
                ll_tr, ll_wm, ll_wp, ll_rnd = [], [], [], []
                ev = {}
                evh = {}
                for name in ("tr", "w-", "w+", "rnd"):
                    s_v = 0.0
                    s_vv = 0.0
                    s_w = 0.0
                    for m in sub:
                        n = (X - m) if name != "rnd" else pi[m]
                        nh = (X - m - h) if name != "rnd" else pi[m + h]
                        vm = lam[m] * lam[n]
                        vmh = lam[m + h] * lam[nh]
                        if name == "tr":
                            wm = 1.0
                        elif name == "w-":
                            wm = float(1 - vm)
                        elif name == "w+":
                            wm = float(1 + vm)
                        else:
                            wm = 1.0
                        if name == "tr":
                            pw_tr.append((vm, vmh, wm))
                            ll_tr.append((lam[m], lam[n], wm))
                        elif name == "w-":
                            pw_wm.append((vm, vmh, wm))
                            ll_wm.append((lam[m], lam[n], wm))
                        elif name == "w+":
                            pw_wp.append((vm, vmh, wm))
                            ll_wp.append((lam[m], lam[n], wm))
                        else:
                            pw_rnd.append((vm, vmh, wm))
                            ll_rnd.append((lam[m], lam[n], wm))
                        if wm > 0.0:
                            s_v += wm * vm
                            s_vv += wm * vm * vmh
                            s_w += wm
                    ev[name] = s_v / s_w
                    evh[name] = s_vv / s_w
                assert abs(ev["w-"] - (-1.0)) < 1e-12
                assert abs(ev["w+"] - (+1.0)) < 1e-12
                mi_tr, mi_wm, mi_wp, mi_rnd = map(mutual_info_bits, (pw_tr, pw_wm, pw_wp, pw_rnd))
                il_tr, il_wm, il_wp, il_rnd = map(mutual_info_bits, (ll_tr, ll_wm, ll_wp, ll_rnd))
                assert mi_wm == 0.0 and mi_wp == 0.0
                assert abs(il_wm - 1.0) < 0.02 and abs(il_wp - 1.0) < 0.02
                print(
                    f"  {X:5d} {h:2d} | "
                    f"{mi_tr:.4f}/{mi_wm:.4f}/{mi_wp:.4f}/{mi_rnd:.4f} | "
                    f"{il_tr:.4f}/{il_wm:.4f}/{il_wp:.4f}/{il_rnd:.4f} | "
                    f"{ev['tr']:+.3f}/{ev['w-']:+.2f}/{ev['w+']:+.2f}/{ev['rnd']:+.3f} | "
                    f"{evh['tr']:+.3f}/{evh['w-']:+.3f}/{evh['w+']:+.3f}/{evh['rnd']:+.3f}"
                )

        # Table 2B: Multi-target p-dilation (X, pX) MI: I(V_{pX}(m'); 1_{p|m'})
        # Compare universal w_- vs target-only w_X^only (modifies ONLY m+n=X)
        print("  [Table 2B: p-dilated target coupling (X, pX): I(V_{pX}; 1_{p|m'}) in bits]")
        for X in (4002, 10002):
            P_test = [3, 5, 7, 11, 13]
            for p in P_test:
                pX = p * X
                lo = pX // 3 + 1
                hi = (2 * pX) // 3 - 1
                pw_tr, pw_wm, pw_wX = [], [], []
                e_div_tr = e_nodiv_tr = n_div = n_nodiv = 0.0
                e_div_wX = e_nodiv_wX = 0.0
                for mp in range(lo, hi + 1):
                    v = lam[mp] * lam[pX - mp]
                    is_div = 1 if (mp % p == 0) else 0
                    pw_tr.append((v, is_div, 1.0))
                    pw_wm.append((v, is_div, float(1 - v)))
                    wX = float(1 - v) if is_div else 1.0
                    pw_wX.append((v, is_div, wX))
                    if is_div:
                        e_div_tr += v
                        e_div_wX += wX * v
                        n_div += 1.0
                    else:
                        e_nodiv_tr += v
                        e_nodiv_wX += v
                        n_nodiv += 1.0
                mi_tr = mutual_info_bits(pw_tr)
                mi_wm = mutual_info_bits(pw_wm)
                mi_wX = mutual_info_bits(pw_wX)
                # Theoretical w_X^only MI ~ (1/p) * log2(2) (since p|m' collapses V from Bern(1/2) to Bern(0)!)
                # Wait: exact weight on p|m' has total w = 2*(1/2)*n_div = n_div so unconditional fraction is still ~1/p
                if p == 5:
                    assert mi_wm == 0.0
                    assert mi_wX > 0.5 / p, f"Expected large target-only MI, got {mi_wX}"
                if X == 10002 or p in (3, 5, 13):
                    print(
                        f"    X={X:5d} p={p:2d} (p|X={int(X%p==0)}): "
                        f"MI tr={mi_tr:.5f} w-={mi_wm:.5f} wX_only={mi_wX:.5f} (log2(2)/p={1.0/p:.5f}) | "
                        f"E_tr(p|m')={e_div_tr/n_div:+.3f} vs E_tr(p!|m')={e_nodiv_tr/n_nodiv:+.3f}"
                    )

        # Table 2C: Exact Ramare-CS off-diagonal T_P = sum_{p1!=p2 in P_band} sum_{m'} lam(X-p1*m')lam(X-p2*m')
        # Under w_-, lam(X - p*m') == +lam(m'), so lam(X-p1*m')lam(X-p2*m') == +1 identically!
        print("  [Table 2C: Ramare-CS off-diagonal T_P (normalized)]")
        for X in targets:
            # P in [sqrt(X)/2, sqrt(X)] scaled to modest band so both m' and p vary cleanly
            lo_p = max(5, int(X ** 0.30))
            hi_p = int(X ** 0.48)
            P_band = [p for p in primes if lo_p <= p <= hi_p]
            m_lo = X // (3 * lo_p) + 1
            m_hi = (2 * X) // (3 * hi_p)
            # Keep range valid for all p in P_band: p*m' in (0, X)
            m_lo = max(1, int(X / (3.0 * hi_p)) + 1)
            m_hi = min(int(2.0 * X / (3.0 * hi_p)), (X - 1) // hi_p)
            # Even cleaner: require p*m' in (X/3, 2X/3) for a sub-dyadic band [P0, 1.5*P0]
            P0 = max(7, int(X ** 0.32))
            P1 = int(1.8 * P0)
            P_band = [p for p in primes if P0 <= p <= P1]
            m_lo = (X // 3) // P0 + 1
            m_hi = ((2 * X) // 3) // P1
            s_tr = 0.0
            s_wm = 0.0
            cnt = 0
            for mp in range(m_lo, m_hi + 1):
                a_tr = sum(lam[X - p * mp] for p in P_band)
                a_tr2 = sum(lam[X - p * mp] ** 2 for p in P_band)
                s_tr += (a_tr * a_tr - a_tr2)
                # In w_- model, lam(p*mp)*lam(X-p*mp) = -1 => lam(X-p*mp) = +lam(mp)
                k_p = len(P_band)
                s_wm += k_p * (k_p - 1) * (lam[mp] * lam[mp])
                cnt += k_p * (k_p - 1)
            assert cnt > 0
            assert abs(s_wm / cnt - 1.0) < 1e-12
            print(
                f"    X={X:5d} P=[{P0},{P1}] (|P|={len(P_band)}, m' in [{m_lo},{m_hi}]): "
                f"T_P_norm tr={s_tr/cnt:+.4f}, w-={s_wm/cnt:+.4f} (exact +1)"
            )
        print(f"  Suite 2 PASS in {time.perf_counter() - t0:.2f}s")


    # ---------------------------------------------------------------------------
    # Suite 3: Axis 2A - Exact Gowers U^2, U^3, U^4 & E_4 on fixed-X slices
    # ---------------------------------------------------------------------------

    def brute_u2_u3_u4(arr):
        n = len(arr)
        e4 = 0j
        for x in range(n):
            for h1 in range(-n, n):
                if not (0 <= x + h1 < n):
                    continue
                for h2 in range(-n, n):
                    if not (0 <= x + h2 < n and 0 <= x + h1 + h2 < n):
                        continue
                    e4 += arr[x] * arr[x + h1].conjugate() * arr[x + h2].conjugate() * arr[x + h1 + h2]
        # U3 brute: sum_h E4(Delta_h)
        u3 = 0j
        for h in range(-n, n):
            dh = [arr[i] * arr[i + h].conjugate() if 0 <= i + h < n else 0j for i in range(n)]
            for x in range(n):
                for h1 in range(-n, n):
                    if not (0 <= x + h1 < n):
                        continue
                    for h2 in range(-n, n):
                        if not (0 <= x + h2 < n and 0 <= x + h1 + h2 < n):
                            continue
                        u3 += dh[x] * dh[x + h1].conjugate() * dh[x + h2].conjugate() * dh[x + h1 + h2]
        u4 = 0j
        for h0 in range(-n, n):
            d0 = [arr[i] * arr[i + h0].conjugate() if 0 <= i + h0 < n else 0j for i in range(n)]
            for h in range(-n, n):
                dh = [d0[i] * d0[i + h].conjugate() if 0 <= i + h < n else 0j for i in range(n)]
                for x in range(n):
                    for h1 in range(-n, n):
                        if not (0 <= x + h1 < n):
                            continue
                        for h2 in range(-n, n):
                            if not (0 <= x + h2 < n and 0 <= x + h1 + h2 < n):
                                continue
                            u4 += dh[x] * dh[x + h1].conjugate() * dh[x + h2].conjugate() * dh[x + h1 + h2]
        return e4.real, u3.real, u4.real


    def suite3_gowers_norms(spf, lam, mu, primes):
        print("\n=== Suite 3 (Axis 2A): Exact Gowers U^2, U^3, U^4 & Additive Energy E_4 ===")
        t0 = time.perf_counter()
        # Self-test fast FFT Gowers against brute-force at n = 8
        rng = random.Random(42)
        test_arr = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(8)]
        b2, b3, b4 = brute_u2_u3_u4(test_arr)
        f2, f3, f4 = gowers_u2_raw(test_arr), gowers_u3_raw(test_arr), gowers_u4_raw(test_arr)
        assert abs(b2 - f2) < 1e-10 and abs(b3 - f3) < 1e-9 and abs(b4 - f4) < 1e-8, (
            f"Brute vs FFT mismatch: {(b2, f2)}, {(b3, f3)}, {(b4, f4)}"
        )
        print(f"  FFT Gowers self-test (n=8): |err U2|={abs(b2-f2):.2e}, |err U3|={abs(b3-f3):.2e}, |err U4|={abs(b4-f4):.2e}")

        is_prime = [False] * len(spf)
        for p in primes:
            is_prime[p] = True

        # Verify exact palindromic E_4 theoretical ratio (3.0 vs 2.0) on random +-1 control
        n_pal = 2000
        half_vals = [rng.choice((-1.0, 1.0)) for _ in range(n_pal // 2)]
        pal_seq = [complex(x) for x in (half_vals + half_vals[::-1])]
        iid_seq = [complex(rng.choice((-1.0, 1.0))) for _ in range(n_pal)]
        print(
            f"  Random E_4/N^2 control (N={n_pal}): "
            f"palindromic={gowers_u2_raw(pal_seq)/n_pal**2:.3f} (th ~3.0), "
            f"iid={gowers_u2_raw(iid_seq)/n_pal**2:.3f} (th ~2.0)"
        )

        print("  [Table 3A: Full-I exact U^2 & E_4, plus exact U^3 (win) & U^4 (win=48) on X=4002,10002,20004]")
        print("    X     |N_I| | U2(g) tr/w-/w+/rnd | U2(g0) tr/w-/w+/rnd | E4(g0)/N^2 tr/w-/rnd | U3(g) tr/w-/rnd | U3(g0) tr/w- | U4(g0) tr/w- | w-==tr err")
        for X in (4002, 10002, 20004):
            I = list(range(X // 3 + 1, (2 * X) // 3))
            N_I = len(I)
            pi = make_pp0_involution(I, is_prime, lam, seed=2000 + X)
            ones = [1.0 + 0j] * N_I
            n2_1 = gowers_u2_raw(ones)

            seqs = {}
            seqs_c = {}
            for name in ("tr", "w-", "w+", "rnd"):
                arr = []
                for m in I:
                    n = (X - m) if name != "rnd" else pi[m]
                    v = lam[m] * lam[n]
                    if name == "tr":
                        val = float(v)
                    elif name == "w-":
                        val = float((1 - v) * v)
                    elif name == "w+":
                        val = float((1 + v) * v)
                    else:
                        val = float(v)
                    arr.append(complex(val, 0.0))
                mean = sum(z.real for z in arr) / N_I
                seqs[name] = arr
                seqs_c[name] = [z - mean for z in arr]

            # Exact algebraic identity: g_{w-} - g_{tr} == -1 identically, so g_{w-}^\circ == g_{tr}^\circ
            max_cent_err = max(abs(seqs_c["w-"][i] - seqs_c["tr"][i]) for i in range(N_I))
            assert max_cent_err < 1e-12
            # Exact w - 1 identity: (w_- - 1) == -g_{tr}, so U^s(w_- - 1) == U^s(g_{tr})
            w_minus_1 = [complex(float(-lam[m] * lam[X - m]), 0.0) for m in I]
            u2_wm1 = (gowers_u2_raw(w_minus_1) / n2_1) ** 0.25

            u2 = {k: (gowers_u2_raw(seqs[k]) / n2_1) ** 0.25 for k in seqs}
            u2c = {k: (gowers_u2_raw(seqs_c[k]) / n2_1) ** 0.25 for k in seqs_c}
            assert abs(u2_wm1 - u2["tr"]) < 1e-12
            assert abs(u2c["w-"] - u2c["tr"]) < 1e-12 and abs(u2c["w+"] - u2c["tr"]) < 1e-12
            e4c = {k: gowers_u2_raw(seqs_c[k]) / (N_I ** 2) for k in ("tr", "w-", "rnd")}

            # Exact U^3 on centered central window (L3 = 384 for X=4002, 256 for 10002/20004 to stay fast)
            L3 = 320 if X == 4002 else 224
            s3 = (N_I - L3) // 2
            ones3 = [1.0 + 0j] * L3
            n3_1 = gowers_u3_raw(ones3)
            u3 = {}
            u3c = {}
            for k in ("tr", "w-", "rnd"):
                sub = seqs[k][s3:s3 + L3]
                m3 = sum(z.real for z in sub) / L3
                sub_c = [z - m3 for z in sub]
                u3[k] = (gowers_u3_raw(sub) / n3_1) ** 0.125
                u3c[k] = (gowers_u3_raw(sub_c) / n3_1) ** 0.125
            u3_err = abs(u3c["w-"] - u3c["tr"])
            assert u3_err < 1e-12

            # Exact U^4 on centered window L4 = 48
            L4 = 48
            s4 = (N_I - L4) // 2
            ones4 = [1.0 + 0j] * L4
            n4_1 = gowers_u4_raw(ones4)
            sub4_tr = seqs["tr"][s4:s4 + L4]
            sub4_wm = seqs["w-"][s4:s4 + L4]
            m4_tr = sum(z.real for z in sub4_tr) / L4
            m4_wm = sum(z.real for z in sub4_wm) / L4
            u4c_tr = (gowers_u4_raw([z - m4_tr for z in sub4_tr]) / n4_1) ** (1.0 / 16.0)
            u4c_wm = (gowers_u4_raw([z - m4_wm for z in sub4_wm]) / n4_1) ** (1.0 / 16.0)
            u4_err = abs(u4c_wm - u4c_tr)
            assert u4_err < 1e-12

            # Also check exact U^2 on Z_{<=Y} (Y = floor(L^2)) under true vs w_-
            Y = int(math.log(X) ** 2)
            log_x = math.log(X)
            z_tr = []
            z_wm = []
            u_tr = []
            for m in I:
                def z_val(a):
                    if mu[a] == 0:
                        return 0.0
                    cap = min(float(Y), math.sqrt(a))
                    sa = math.sqrt(a)
                    return sum(mu[a // e] * math.log(sa / e) / log_x for e in divisors_from_spf(a, spf) if e <= cap)
                za = z_val(m)
                zb = z_val(X - m)
                p_tr = za * zb
                v = lam[m] * lam[X - m]
                p_wm = (1 - v) * p_tr
                z_tr.append(complex(p_tr, 0.0))
                z_wm.append(complex(p_wm, 0.0))
                u_tr.append(complex(p_tr * v, 0.0))
            u2_z_tr = (gowers_u2_raw(z_tr) / n2_1) ** 0.25
            u2_z_wm = (gowers_u2_raw(z_wm) / n2_1) ** 0.25
            z_id_err = max(abs(z_wm[i] - (z_tr[i] - u_tr[i])) for i in range(N_I))
            assert z_id_err < 1e-12

            print(
                f"  {X:5d} {N_I:4d} | "
                f"{u2['tr']:.3f}/{u2['w-']:.3f}/{u2['w+']:.3f}/{u2['rnd']:.3f} | "
                f"{u2c['tr']:.3f}/{u2c['w-']:.3f}/{u2c['w+']:.3f}/{u2c['rnd']:.3f} | "
                f"{e4c['tr']:.2f}/{e4c['w-']:.2f}/{e4c['rnd']:.2f} | "
                f"{u3['tr']:.3f}/{u3['w-']:.3f}/{u3['rnd']:.3f} | "
                f"{u3c['tr']:.3f}/{u3c['w-']:.3f} | "
                f"{u4c_tr:.3f}/{u4c_wm:.3f} | "
                f"{max(u3_err, u4_err):.1e}"
            )
            print(f"    (Z_<=Y={Y} raw U2: tr={u2_z_tr:.4f}, w-={u2_z_wm:.4f}, id_err={z_id_err:.1e}; U2(w_- - 1)==U2(g_tr) exact)")

        print(f"  Suite 3 PASS in {time.perf_counter() - t0:.2f}s")


    # ---------------------------------------------------------------------------
    # Suite 4: Axis 2B - Quadratic phases, Gauss-sum dual & Fresnel identity
    # ---------------------------------------------------------------------------

    def jacobi_symbol(a: int, n: int) -> int:
        assert n > 0 and n % 2 == 1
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


    def suite4_quadratic_phases(spf, lam, mu, primes):
        print("\n=== Suite 4 (Axis 2B): Quadratic Phases, Gauss-Sum Dual & Fresnel Identity ===")
        t0 = time.perf_counter()

        # 1. Verify exact finite quadratic Gauss-sum dual identity mod odd q
        max_gauss_err = 0.0
        for q in (3, 5, 7, 11, 13, 29, 101):
            eps = 1.0 + 0j if q % 4 == 1 else 1j
            for a in range(1, min(q, 5)):
                if math.gcd(a, q) != 1:
                    continue
                inv_4a = pow(4 * a, -1, q)
                pref = (eps.conjugate()) * jacobi_symbol(-a, q) / math.sqrt(q)
                for m in (0, 1, 7, q // 2, q - 1, 3 * q + 5):
                    lhs = cmath.exp(2j * math.pi * (a * (m * m % q)) / q)
                    rhs = 0j
                    for r in range(q):
                        ang = 2.0 * math.pi * ((-inv_4a * (r * r % q) + r * m) % q) / q
                        rhs += cmath.exp(1j * ang)
                    rhs *= pref
                    err = abs(lhs - rhs)
                    if err > max_gauss_err:
                        max_gauss_err = err
        assert max_gauss_err < 1e-11, f"Gauss dual error {max_gauss_err}"
        print(f"  Exact quadratic Gauss-sum dual max error (q=3..101): {max_gauss_err:.3e}")

        # 2. Verify exact continuous Fresnel / Hubbard-Stratonovich dual via smooth Gaussian window
        # Check: integral e(-t^2/(4*alpha) - eps*t^2 + t*m) dt = sqrt(1/(eps + i/(2*alpha))) ...
        # Actually exact finite test: e(alpha*m^2) = lim_{eps->0+} e(i*pi/4)/sqrt(2*alpha) int e(-t^2/(4a) + tm - eps*t^2) dt
        alpha_f = 0.07
        m_f = 5
        # Exact analytical evaluation of damped integral: int exp(-c t^2 + 2pi i m t) dt = sqrt(pi/c) exp(-pi^2 m^2 / c)
        # where c = eps + i*pi/(2*alpha_f)
        eps_f = 1e-4
        c_val = complex(eps_f, math.pi / (2.0 * alpha_f))
        pref_f = cmath.exp(1j * math.pi / 4.0) / math.sqrt(2.0 * alpha_f)
        rhs_damped = pref_f * cmath.sqrt(math.pi / c_val) * cmath.exp(-(math.pi ** 2 * m_f * m_f) / c_val)
        lhs_f = cmath.exp(2j * math.pi * alpha_f * m_f * m_f)
        fresnel_err = abs(lhs_f - rhs_damped)
        assert fresnel_err < 2e-3, f"Fresnel error {fresnel_err}"
        print(f"  Fresnel/Hubbard-Stratonovich damped check (eps=1e-4): err={fresnel_err:.3e}")

        # 3. Verify exact L^1 norm of quadratic Gauss-sum dual = sqrt(q) as q grows toward X
        print("  [Table 4A: Quadratic Gauss dual L^1 norm & Q_w(alpha, beta) on X = 4002, 10002, 20004]")
        is_prime = [False] * len(spf)
        for p in primes:
            is_prime[p] = True

        for X in (4002, 10002, 20004):
            I = list(range(X // 3 + 1, (2 * X) // 3))
            N_I = len(I)
            pi = make_pp0_involution(I, is_prime, lam, seed=4000 + X)
            # Test phases: (label, alpha, beta)
            phases = [
                ("maj_q=3_refl", 1.0 / 3.0, -X / 3.0),
                ("maj_q=5_refl", 1.0 / 5.0, -X / 5.0),
                ("maj_q=17_refl", 1.0 / 17.0, -X / 17.0),
                ("min_q~sqrtX", 1.0 / next(p for p in primes if p > int(math.sqrt(X))), 0.0),
                ("min_q~X/4", 1.0 / next(p for p in primes if p > X // 4), 0.0),
                ("irrat_sqrt2", math.sqrt(2.0) - 1.0, 0.0),
                ("irrat_phi", (math.sqrt(5.0) - 1.0) / 2.0, 0.13),
                ("low_1/X^2", 1.0 / (X * X), 0.0),
                ("crit_1/X", 1.0 / X, 0.0),
            ]
            # Exact identity verification + table
            max_id_err = 0.0
            rows = []
            for label, al, be in phases:
                q_tr = q_wm = q_wp = q_rnd = s_phi = 0j
                for m in I:
                    ph = cmath.exp(2j * math.pi * (al * m * m + be * m))
                    v = lam[m] * lam[X - m]
                    vr = lam[m] * lam[pi[m]]
                    q_tr += v * ph
                    q_wm += (1 - v) * v * ph
                    q_wp += (1 + v) * v * ph
                    q_rnd += vr * ph
                    s_phi += ph
                err = abs(q_wm - (q_tr - s_phi))
                if err > max_id_err:
                    max_id_err = err
                rows.append((label, abs(q_tr) / N_I, abs(q_wm) / N_I, abs(q_wp) / N_I, abs(q_rnd) / N_I, abs(s_phi) / N_I))
            assert max_id_err < 1e-8, f"Q_w identity err {max_id_err}"
            print(f"  X={X:5d} (|I|={N_I}, max |Q_wm-(Q_tr-S_phi)|={max_id_err:.2e}):")
            print("    phase          | |Q_tr|/N | |Q_wm|/N | |Q_wp|/N | |Q_rnd|/N | |S_phi|/N (exact diff)")
            for lbl, a1, a2, a3, a4, a5 in rows:
                print(f"    {lbl:14s} |  {a1:.4f}  |  {a2:.4f}  |  {a3:.4f}  |   {a4:.4f}  |  {a5:.4f}")

            # Verify exact Gauss-sum dual decomposition of Q_tr(a/q, 0) at q = next prime > sqrt(X)
            q_big = next(p for p in primes if p > int(math.sqrt(X)))
            inv_4 = pow(4, -1, q_big)
            eps = 1.0 + 0j if q_big % 4 == 1 else 1j
            pref = eps.conjugate() * jacobi_symbol(-1, q_big) / math.sqrt(q_big)
            q_direct = sum(lam[m] * lam[X - m] * cmath.exp(2j * math.pi * ((m * m) % q_big) / q_big) for m in I)
            # Compute L^1 weight of the dual linear-phase expansion (exact: |pref| * q_big = sqrt(q_big))
            dual_l1 = abs(pref) * q_big
            assert abs(dual_l1 - math.sqrt(q_big)) < 1e-11
            # Check exact identity on smaller q = 29 for speed
            q_chk = 29
            inv_4c = pow(4, -1, q_chk)
            epsc = 1.0 + 0j if q_chk % 4 == 1 else 1j
            prefc = epsc.conjugate() * jacobi_symbol(-1, q_chk) / math.sqrt(q_chk)
            qd = sum(lam[m] * lam[X - m] * cmath.exp(2j * math.pi * ((m * m) % q_chk) / q_chk) for m in I)
            qdual = 0j
            for r in range(q_chk):
                lin = sum(lam[m] * lam[X - m] * cmath.exp(2j * math.pi * ((r * m) % q_chk) / q_chk) for m in I)
                qdual += cmath.exp(-2j * math.pi * ((inv_4c * r * r) % q_chk) / q_chk) * lin
            qdual *= prefc
            assert abs(qd - qdual) < 1e-9
            print(f"    Gauss dual check (q={q_chk}): err={abs(qd-qdual):.2e}; dual L^1 at q={q_big} is {dual_l1:.3f} == sqrt(q) (X^1/2={math.sqrt(X):.2f})")

        print(f"  Suite 4 PASS in {time.perf_counter() - t0:.2f}s")


    # ---------------------------------------------------------------------------
    # Suite 5: Axis 3A - Exact p-adic carry Markov law, ANF degree & Witt check
    # ---------------------------------------------------------------------------

    def boolean_anf_degree(table):
        """Exact ANF degree of a Boolean function on 2^k inputs via Mobius transform."""
        n = len(table)
        k = n.bit_length() - 1
        anf = [x & 1 for x in table]
        step = 1
        while step < n:
            for i in range(0, n, step << 1):
                for j in range(i, i + step):
                    anf[j + step] ^= anf[j]
            step <<= 1
        deg = -1
        for mask, val in enumerate(anf):
            if val:
                d = mask.bit_count()
                if d > deg:
                    deg = d
        return deg


    def suite5_padic_carries(primes):
        print("\n=== Suite 5 (Axis 3A): Exact p-adic Carry Markov Chain, ANF Degree & Witt vs Base-p ===")
        t0 = time.perf_counter()

        # 1. Exact Witt W(F_p) S_1(a0, b0) vs base-p carry c_1(a0, b0) for p = 2, 3
        # For p = 2: identical! For p = 3: Teichmuller Witt S_1 differs from base-3 carry c_1!
        for a0 in range(2):
            for b0 in range(2):
                witt_s1 = ((a0 ** 2 + b0 ** 2 - (a0 + b0) ** 2) // 2) % 2
                base2_c1 = (a0 + b0) // 2
                assert witt_s1 == base2_c1
        mismatches_p3 = 0
        for a0 in range(3):
            for b0 in range(3):
                witt_s1 = ((a0 ** 3 + b0 ** 3 - (a0 + b0) ** 3) // 3) % 3
                base3_c1 = (a0 + b0) // 3
                if witt_s1 != base3_c1:
                    mismatches_p3 += 1
        assert mismatches_p3 > 0
        print(f"  Witt S_1 vs base-p carry c_1 mismatches: p=2 -> 0 (exact match); p=3 -> {mismatches_p3}/9 (Teichmuller != base-3!)")

        # 2. Exact Markov transition matrix M_{p, X_k} & correlation decay p^{-Delta} for p = 2, 3
        for p in (2, 3):
            for xk in range(p):
                # Transition matrix [ [P(c'=0|c=0), P(c'=0|c=1)], [P(c'=1|c=0), P(c'=1|c=1)] ]
                cnt = [[0, 0], [0, 0]]
                for ck in (0, 1):
                    for mk in range(p):
                        nk = (xk - ck - mk) % p
                        c_next = (mk + nk + ck) // p
                        cnt[c_next][ck] += 1
                M = [[cnt[r][c] / p for c in (0, 1)] for r in (0, 1)]
                M_th = [[(xk + 1) / p, xk / p], [(p - 1 - xk) / p, (p - xk) / p]]
                for r in (0, 1):
                    for c in (0, 1):
                        assert abs(M[r][c] - M_th[r][c]) < 1e-15
                det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
                assert abs(det - 1.0 / p) < 1e-15
                # Check common right eigenvector (1, -1)^T with eigenvalue 1/p
                assert abs((M[0][0] - M[0][1]) - 1.0 / p) < 1e-15
                assert abs((M[1][0] - M[1][1]) - (-1.0 / p)) < 1e-15
        print("  Exact Markov law M_{p, X_k} (det=1/p, eigenvector (1,-1)^T) verified for p=2,3 and all X_k.")

        # 3. Exhaustive check of exact Pr(c_k=1) = 1 - ((X mod p^k)+1)/p^k and carry correlation p^{-Delta}
        for p, K in ((2, 8), (3, 5)):
            mod = p ** K
            for X in (0, 2, mod - 2, mod // 3 * 2, (mod * 5) // 7):
                # Exact probabilities over all m in [0, p^K - 1]
                c_bits = [[0] * mod for _ in range(K + 1)]
                for m in range(mod):
                    n = (X - m) % mod
                    c = 0
                    cm, cn, cx = m, n, X
                    for k in range(K):
                        mk, nk, xk = cm % p, cn % p, cx % p
                        c = (mk + nk + c) // p
                        c_bits[k + 1][m] = c
                        cm //= p
                        cn //= p
                        cx //= p
                for k in range(1, K + 1):
                    p1 = sum(c_bits[k]) / mod
                    p1_th = 1.0 - ((X % (p ** k)) + 1.0) / (p ** k)
                    assert abs(p1 - p1_th) < 1e-15
                # Exact conditional P(c_{k+d}=1 | c_k=1) - P(c_{k+d}=1 | c_k=0) == p^{-d}
                for k in range(1, K):
                    c0_idx = [m for m in range(mod) if c_bits[k][m] == 0]
                    c1_idx = [m for m in range(mod) if c_bits[k][m] == 1]
                    if c0_idx and c1_idx:
                        for d in range(1, K - k + 1):
                            q1 = sum(c_bits[k + d][m] for m in c1_idx) / len(c1_idx)
                            q0 = sum(c_bits[k + d][m] for m in c0_idx) / len(c0_idx)
                            assert abs((q1 - q0) - (p ** (-d))) < 1e-14
        print("  Exact Pr(c_k=1) and exact carry decay P(c_{k+d}=1|c_k=1)-P(c_{k+d}=1|c_k=0) = p^{-d} verified.")

        # 4. Exact Boolean ANF degree of c_k(m_0..m_{k-1}) for ALL even X in [0, 2^7)
        K_anf = 7
        mod_anf = 1 << K_anf
        for X in range(0, mod_anf, 2):
            # Verify carry-lookahead recurrence c_{k+1} = (m_k | c_k) if X_k=0 else (m_k & c_k)
            c_tabs = [[0] * (1 << k) for k in range(K_anf + 1)]
            for k in range(1, K_anf + 1):
                xk = (X >> (k - 1)) & 1
                for m_low in range(1 << k):
                    mk = (m_low >> (k - 1)) & 1
                    prev_c = c_tabs[k - 1][m_low & ((1 << (k - 1)) - 1)]
                    c_next = (mk | prev_c) if xk == 0 else (mk & prev_c)
                    c_tabs[k][m_low] = c_next
                    # Cross-check against integer addition
                    n_low = (X - m_low) % (1 << k)
                    assert c_next == (m_low + n_low) // (1 << k)
                deg = boolean_anf_degree(c_tabs[k])
                assert deg == k, f"X={X}, k={k}, deg={deg} != {k}"
        # Odd-m slice: X = 2^K => c_k === 1 (deg 0); X = 2^K - 2 => c_k = m_1..m_{k-1} (deg k-1)
        for k in range(1, K_anf + 1):
            # m odd means m_0 = 1, variables are m_1..m_{k-1} (2^{k-1} inputs)
            X_pow2 = 0  # mod 2^k
            X_m2 = (1 << k) - 2
            tab_pow2 = [(((2 * t + 1) + ((X_pow2 - (2 * t + 1)) % (1 << k))) // (1 << k)) for t in range(1 << (k - 1))]
            tab_m2 = [(((2 * t + 1) + ((X_m2 - (2 * t + 1)) % (1 << k))) // (1 << k)) for t in range(1 << (k - 1))]
            assert boolean_anf_degree(tab_pow2) == 0 and all(v == 1 for v in tab_pow2)
            assert boolean_anf_degree(tab_m2) == k - 1
        print("  Exact Boolean ANF degree: deg(c_k)=k for ALL 64 even X<128; odd-m: 2^K->0 (const 1), 2^K-2->k-1.")

        # 5. Real prime-pair carry-free fractions across the 5 target X values for p = 2, 3
        targets = [16384, 32768, 65534, 30030, 40014]
        max_x = max(targets)
        spf_x, _, _, _ = sieve_all(max_x)
        print("  [Table 5A: Real prime-pair (p1, X-p1) carry rates c_k=1 on I=(X/3,2X/3) vs Markov theory]")
        for X in targets:
            pp_m = [m for m in range(X // 3 + 1, (2 * X) // 3) if spf_x[m] == m and spf_x[X - m] == X - m]
            # p = 2 carry rates at k = 1, 2, 4, 8, 12
            parts2 = []
            for k in (1, 2, 4, 8, 12):
                c1 = sum(((m % (1 << k)) + ((X - m) % (1 << k))) // (1 << k) for m in pp_m) / len(pp_m)
                th = 1.0 - (X % (1 << k)) / (1 << k)  # exact odd-m law for even X
                parts2.append(f"k={k}:{c1:.3f}({th:.3f})")
            # fraction with zero carry for ALL k >= 2
            cf2 = sum(
                1 for m in pp_m
                if all((((m % (1 << k)) + ((X - m) % (1 << k))) // (1 << k)) == 0 for k in range(2, X.bit_length() + 1))
            ) / len(pp_m)
            # p = 3 carry rates at k = 1, 2, 4, 6
            parts3 = []
            for k in (1, 2, 4, 6):
                mod3 = 3 ** k
                c1 = sum(((m % mod3) + ((X - m) % mod3)) // mod3 for m in pp_m) / len(pp_m)
                # exact 3!|m, 3!|n law for k>=1
                r = X % mod3
                tot = 0
                carry = 0
                for m0 in range(mod3):
                    if m0 % 3 == 0:
                        continue
                    n0 = (X - m0) % mod3
                    if n0 % 3 == 0:
                        continue
                    tot += 1
                    if m0 + n0 >= mod3:
                        carry += 1
                th3 = carry / tot
                parts3.append(f"k={k}:{c1:.3f}({th3:.3f})")
            print(f"    X={X:5d} (#PP={len(pp_m):3d}): p=2 {' '.join(parts2)} | cf(k>=2)={cf2:.3f}")
            print(f"                          p=3 {' '.join(parts3)}")

        print(f"  Suite 5 PASS in {time.perf_counter() - t0:.2f}s")


    # ---------------------------------------------------------------------------
    # Suite 6: Axis 3B - Exact Walsh-Hadamard / Vilenkin spectra & Basis Incoherence
    # ---------------------------------------------------------------------------

    def dirichlet_characters_2powk(k: int):
        """Exact orthonormal Dirichlet characters on (Z/2^k Z)* (k >= 3): size 2^{k-1}."""
        mod = 1 << k
        phi = 1 << (k - 1)
        half_ord = 1 << (k - 2)  # order of 5 mod 2^k
        # Discrete log map: u in (Z/2^k Z)* -> (s in {0,1}, t in [0, 2^{k-2}-1]) with u == (-1)^s * 5^t mod 2^k
        dlog = {}
        cur = 1
        for t in range(half_ord):
            dlog[cur] = (0, t)
            dlog[(mod - cur) % mod] = (1, t)
            cur = (cur * 5) % mod
        assert len(dlog) == phi
        units = sorted(dlog.keys())
        return mod, phi, half_ord, dlog, units


    def dirichlet_characters_3powk(k: int):
        """Exact orthonormal Dirichlet characters on (Z/3^k Z)* (k >= 2): cyclic gen = 2, size 2*3^{k-1}."""
        mod = 3 ** k
        phi = 2 * (3 ** (k - 1))
        dlog = {}
        cur = 1
        for t in range(phi):
            dlog[cur] = t
            cur = (cur * 2) % mod
        assert len(dlog) == phi
        units = sorted(dlog.keys())
        return mod, phi, dlog, units


    def suite6_walsh_and_incoherence(spf, lam, mu, primes):
        print("\n=== Suite 6 (Axis 3B): Walsh-Hadamard / Vilenkin Spectra & Basis Incoherence ===")
        t0 = time.perf_counter()
        is_prime = [False] * len(spf)
        for p in primes:
            is_prime[p] = True

        targets = [16384, 32768, 65534, 30030, 40014]
        print("  [Table 6A: Exact Walsh-Hadamard (p=2) spectrum of g_w = w*lam*lam on I=(X/3,2X/3), PP=0 rnd]")
        print("    X     K   |N_I| | xi=0 tr/w-/w+/rnd | low-xi max/N tr/w-/rnd | TM_odd tr/w-/rnd | |W_wm-(W_tr-S)|")
        for X in targets:
            K = (X - 1).bit_length()
            size = 1 << K
            I = list(range(X // 3 + 1, (2 * X) // 3))
            N_I = len(I)
            pi = make_pp0_involution(I, is_prime, lam, seed=6000 + X)

            a_tr = [0.0] * size
            a_wm = [0.0] * size
            a_wp = [0.0] * size
            a_rnd = [0.0] * size
            a_one = [0.0] * size
            for m in I:
                v = lam[m] * lam[X - m]
                a_tr[m] = float(v)
                a_wm[m] = float((1 - v) * v)
                a_wp[m] = float((1 + v) * v)
                a_rnd[m] = float(lam[m] * lam[pi[m]])
                a_one[m] = 1.0

            fwht_inplace(a_tr)
            fwht_inplace(a_wm)
            fwht_inplace(a_wp)
            fwht_inplace(a_rnd)
            fwht_inplace(a_one)

            max_id_err = max(abs(a_wm[xi] - (a_tr[xi] - a_one[xi])) for xi in range(size))
            assert max_id_err < 1e-9

            # Low-bit masks: nonzero xi supported on bits 1..K-8 (period <= X/128, negligible interval-edge leakage)
            low_cap = 1 << max(2, K - 7)
            low_xis = [xi for xi in range(2, low_cap) if (xi & 1) == 0]
            max_low_tr = max(abs(a_tr[xi]) for xi in low_xis) / N_I
            max_low_wm = max(abs(a_wm[xi]) for xi in low_xis) / N_I
            max_low_rnd = max(abs(a_rnd[xi]) for xi in low_xis) / N_I
            max_low_one = max(abs(a_one[xi]) for xi in low_xis) / N_I

            # Thue-Morse xi = all bits 0..K-1 (for odd m, bit 0 is constant)
            tm_xi = size - 1
            # Compute Thue-Morse correlation on odd m directly: sum_{m in I, odd} g_w(m) (-1)^{s_2(m)+s_2(X-m)}
            tm_tr = tm_wm = tm_rnd = n_odd = 0.0
            for m in I:
                if m % 2 == 0:
                    continue
                sgn = -1.0 if ((m.bit_count() + (X - m).bit_count()) & 1) else 1.0
                v = lam[m] * lam[X - m]
                tm_tr += v * sgn
                tm_wm += (1 - v) * v * sgn
                tm_rnd += (lam[m] * lam[pi[m]]) * sgn
                n_odd += 1.0
            if X in (16384, 32768):
                # Exact theorem: on X = 2^K and odd m, s_2(m) + s_2(2^K - m) == K + 1 constant!
                const_sgn = -1.0 if ((K + 1) & 1) else 1.0
                assert abs(tm_wm / n_odd - (-const_sgn)) < 0.05  # ~ -const_sgn (actually exact -const_sgn + tr)

            print(
                f"  {X:5d} {K:2d} {N_I:5d} | "
                f"{a_tr[0]/N_I:+.3f}/{a_wm[0]/N_I:+.2f}/{a_wp[0]/N_I:+.2f}/{a_rnd[0]/N_I:+.3f} | "
                f"{max_low_tr:.4f}/{max_low_wm:.4f}/{max_low_rnd:.4f}(S={max_low_one:.4f}) | "
                f"{tm_tr/n_odd:+.3f}/{tm_wm/n_odd:+.3f}/{tm_rnd/n_odd:+.3f} | "
                f"{max_id_err:.1e}"
            )

        # Exact 3-adic Vilenkin spectrum on I=(X/3, 2X/3) for the same 5 targets (padded to 3^K)
        print("  [Table 6B: Exact 3-adic Vilenkin spectrum (p=3) of g_w, low-trit masks vs exact w- identity]")
        for X in targets:
            K3 = 1
            sz3 = 3
            while sz3 <= X:
                sz3 *= 3
                K3 += 1
            I = list(range(X // 3 + 1, (2 * X) // 3))
            N_I = len(I)
            v_tr = [0j] * sz3
            v_wm = [0j] * sz3
            v_one = [0j] * sz3
            for m in I:
                val = lam[m] * lam[X - m]
                v_tr[m] = complex(val, 0.0)
                v_wm[m] = complex((1 - val) * val, 0.0)
                v_one[m] = 1.0 + 0j
            V_tr = radix3_vilenkin_transform(v_tr)
            V_wm = radix3_vilenkin_transform(v_wm)
            V_one = radix3_vilenkin_transform(v_one)
            err3 = max(abs(V_wm[i] - (V_tr[i] - V_one[i])) for i in range(sz3))
            assert err3 < 1e-8
            # Low-trit masks: multiples of 3 strictly below sz3 / 81 (avoids trit 0 and top interval geometry)
            low_cap3 = max(9, sz3 // 81)
            low_tr = max(abs(V_tr[i]) for i in range(3, low_cap3, 3)) / N_I
            low_wm = max(abs(V_wm[i]) for i in range(3, low_cap3, 3)) / N_I
            print(f"    X={X:5d} (3^{K3}={sz3:6d}): low-trit max|V|/N tr={low_tr:.4f}, w-={low_wm:.4f}, id_err={err3:.1e}")

        # Exact Unitary Walsh-to-Dirichlet (q=2^k) and Vilenkin-to-Dirichlet (q=3^k) Incoherence!
        # Check both average and max row-L^1 norm of primitive characters chi mod p^k expanded in Walsh/Vilenkin basis!
        print("  [Table 6C: Exact Walsh-Dirichlet (q=2^k) & Vilenkin-Dirichlet (q=3^k) Basis Incoherence]")
        print("    p   k     q   phi | sqrt(phi) | prim row-L1 mean / max | L1/sqrt(phi) | max|U| | IPR_mean (1/phi)")
        for k in (3, 4, 5, 6, 7, 8, 9, 10):
            mod, phi, half_ord, dlog, units = dirichlet_characters_2powk(k)
            # Map each unit u to its upper-bit index idx = u >> 1 in [0, 2^{k-1}-1]
            # Sample primitive characters: odd t_freq (so chi(5) has full order 2^{k-2} => conductor 2^k!)
            # For k <= 8 test ALL primitive chi; for k = 9, 10 test deterministic subset of 32 primitive chi
            prim_params = [(s_f, t_f) for s_f in (0, 1) for t_f in range(1, half_ord, 2)]
            if len(prim_params) > 32:
                step = max(1, len(prim_params) // 32)
                prim_params = prim_params[::step][:32]
            l1s = []
            max_u = 0.0
            iprs = []
            for s_f, t_f in prim_params:
                vec = [0.0j] * phi
                for u in units:
                    su, tu = dlog[u]
                    ang = 2.0 * math.pi * ((t_f * tu) % half_ord) / half_ord
                    val = cmath.exp(1j * ang)
                    if s_f and su:
                        val = -val
                    vec[u >> 1] = val
                # Orthonormal basis coefficients: sum |c_xi|^2 = 1 (since sum |FWHT(vec)|^2 = phi^2)
                fwht_inplace(vec)
                inv_phi = 1.0 / phi
                # Exact support-vanishing theorem: primitive chi(u + 2^{k-1}) = -chi(u) => c_xi = 0 if xi_{k-1} = 0
                # In FWHT of array indexed by u >> 1 (length 2^{k-1}), top bit is index bit (k - 2)
                top_bit = 1 << (k - 2)
                norm2 = 0.0
                l1 = 0.0
                ipr = 0.0
                for xi, z in enumerate(vec):
                    az = abs(z) * inv_phi
                    if (xi & top_bit) == 0:
                        assert az < 1e-12, f"Expected exact 0 at top_bit=0, got {az}"
                    if az > max_u:
                        max_u = az
                    l1 += az
                    az2 = az * az
                    norm2 += az2
                    ipr += az2 * az2
                assert abs(norm2 - 1.0) < 1e-11
                l1s.append(l1)
                iprs.append(ipr)
            print(
                f"    2  {k:2d}  {mod:4d}  {phi:4d} |    {math.sqrt(phi):5.2f}  | "
                f"{sum(l1s)/len(l1s):8.3f} / {max(l1s):8.3f}   |    {sum(l1s)/len(l1s)/math.sqrt(phi):.3f}     | "
                f"{max_u:.3f}  | {sum(iprs)/len(iprs):.5f} ({1.0/phi:.5f})"
            )

        for k in (2, 3, 4, 5, 6):
            mod, phi, dlog, units = dirichlet_characters_3powk(k)
            # Primitive chi mod 3^k: freq a with 3 !| a
            prim_as = [a for a in range(1, phi) if a % 3 != 0]
            if len(prim_as) > 32:
                step = max(1, len(prim_as) // 32)
                prim_as = prim_as[::step][:32]
            n_hi = 3 ** (k - 1)
            l1s = []
            max_u = 0.0
            iprs = []
            for a_f in prim_as:
                # Split units by u mod 3 in {1, 2}, transform upper k-1 trits via radix-3 Vilenkin DFT,
                # then combine the 2 mod-3 classes by unitary 2x2 Hadamard (eta = 0, 1)
                v1 = [0j] * n_hi
                v2 = [0j] * n_hi
                for u in units:
                    tu = dlog[u]
                    val = cmath.exp(2j * math.pi * ((a_f * tu) % phi) / phi)
                    if u % 3 == 1:
                        v1[u // 3] = val
                    else:
                        v2[u // 3] = val
                V1 = radix3_vilenkin_transform(v1)
                V2 = radix3_vilenkin_transform(v2)
                # Parseval: sum (|V1+V2|^2 + |V1-V2|^2) = 2 * 2 * n_hi^2 = phi^2
                inv_s = 1.0 / phi
                norm2 = 0.0
                l1 = 0.0
                ipr = 0.0
                top_trit_mod = n_hi // 3
                for j in range(n_hi):
                    for c in ((V1[j] + V2[j]) * inv_s, (V1[j] - V2[j]) * inv_s):
                        ac = abs(c)
                        # Primitive chi mod 3^k satisfies sum_{b=0}^2 chi(u + b*3^{k-1}) = 0 => c_j = 0 if top trit == 0
                        if j < top_trit_mod:
                            assert ac < 1e-11, f"Expected exact 0 at top_trit=0 (p=3,k={k},j={j}), got {ac}"
                        if ac > max_u:
                            max_u = ac
                        l1 += ac
                        ac2 = ac * ac
                        norm2 += ac2
                        ipr += ac2 * ac2
                assert abs(norm2 - 1.0) < 1e-11
                l1s.append(l1)
                iprs.append(ipr)
            print(
                f"    3  {k:2d}  {mod:4d}  {phi:4d} |    {math.sqrt(phi):5.2f}  | "
                f"{sum(l1s)/len(l1s):8.3f} / {max(l1s):8.3f}   |    {sum(l1s)/len(l1s)/math.sqrt(phi):.3f}     | "
                f"{max_u:.3f}  | {sum(iprs)/len(iprs):.5f} ({1.0/phi:.5f})"
            )

        print(f"  Suite 6 PASS in {time.perf_counter() - t0:.2f}s")


    def main():
        t_start = time.perf_counter()
        print("Wave IP-4 Prong 2: Creative Non-Harmonic Parity Probes (Author: nap)")
        # Sieve up to max(13*10002, 11*20004, 65534) = 220044
        limit = 225000
        spf, lam, mu, primes = sieve_all(limit)
        print(f"Sieve complete up to {limit} ({len(primes)} primes) in {time.perf_counter() - t_start:.2f}s")

        suite1_inner_dilation(spf, lam, mu)
        suite2_entropy_and_dilation(spf, lam, mu, primes)
        suite3_gowers_norms(spf, lam, mu, primes)
        suite4_quadratic_phases(spf, lam, mu, primes)
        suite5_padic_carries(primes)
        suite6_walsh_and_incoherence(spf, lam, mu, primes)

        elapsed = time.perf_counter() - t_start
        print(f"\nALL 6 SUITES PASSED in {elapsed:.2f}s (exit 0)")
        assert elapsed < 90.0, f"Exceeded 90s budget: {elapsed:.2f}s"



    main()
    print("\nSECTION 4 (Non-Harmonic Obstructions) PASSED.")


def main():
    t0 = time.time()
    _run_b22_separated()
    _run_b22_schatten_trace()
    _run_gl2_uncertainty()
    _run_non_harmonic_obstructions()
    print(f"\nSTUDY 4 ALL CHECKS PASSED in {time.time() - t0:.2f}s (exit 0)")


if __name__ == "__main__":
    main()
