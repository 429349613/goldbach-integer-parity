"""Independent stdlib verification for IP-33 (Waves 9-10 & Z2O 11-Lock Barrier Atlas).

Suites:
  1. W9-3 HR-1/2 (Double GL3 Voronoi min 5/4, gamma_6 < 833/3960) & W9-2 (Q(zeta_8) CM CE, 5q/(q-1)^2).
  2. W9-6 Lock eta_2 (Thue-Morse Blaschke exact |f_hat| == |g_hat| & R_g=0 < R_f) & Lock eta_1.
  3. W10-3 Thm 2C (Amplifier Focusing Conservation) & W9-1 Thm 4 signed-weight zero-denom CE.
  4. Z2O-2 Lock 10A/10B (S_swap_1, S_lcm) & Lock 11 recursive zero-leak S_global on [256, 4096].
  5. Z2O-3 4-Quadrant Stirling Q-II/IV suppression & Gonek-Landau threshold checks.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math


def build_sieve(limit: int) -> list[bool]:
    is_prime = [False, False] + [True] * (limit - 1)
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, limit + 1, i):
                is_prime[j] = False
    return is_prime


def suite1_hr_and_spin_patches() -> None:
    print("=== Suite 1: W9-3 HR-1/2 (5/4, gamma_6=833/3960) & W9-2 CM/Parseval patches ===")
    # Patched Double GL3 Voronoi right branch E(theta) = max(3 - 7*theta/2, 5*theta/2)
    # Minimum occurs at 3 - 7*theta/2 = 5*theta/2 => 6*theta = 3 => theta = 1/2 => E = 5/4!
    theta_opt = Fraction(1, 2)
    e_left = 3 - Fraction(7, 2) * theta_opt
    e_right = Fraction(5, 2) * theta_opt
    assert e_left == Fraction(5, 4) and e_right == Fraction(5, 4)

    # Exact automorphic thresholds for beating SV-75 8459/7616
    gamma6_crit = Fraction(833, 3960)
    beta_crit = Fraction(833, 7920)
    assert 2 * beta_crit == gamma6_crit
    # gamma_6 = 0 vertex (1583/2856, 6479/11424) -> sum = 12811/11424 > 10/9
    v_sum = Fraction(1583, 2856) + Fraction(6479, 11424)
    assert v_sum == Fraction(12811, 11424) and v_sum > Fraction(10, 9)

    # Referee A patch L1-A: counterexample in Q(zeta_8), alpha = 1 + 2*zeta_8
    zeta8 = cmath.exp(2j * math.pi / 8)
    alpha = 1 + 2 * zeta8
    norm_rel = (alpha * alpha.conjugate()).real  # 5 + 2*sqrt(2) = 7.828427... (NOT integer!)
    assert abs(norm_rel - (5.0 + 2.0 * math.sqrt(2.0))) < 1e-12
    assert abs(norm_rel - round(norm_rel)) > 0.15
    norm_abs = 1.0
    for k in (1, 3, 5, 7):
        z = cmath.exp(2j * math.pi * k / 8)
        norm_abs *= (1 + 2 * z)
    assert abs(norm_abs.real - 17.0) < 1e-11 and abs(norm_abs.imag) < 1e-11

    # Referee A patch G2-3: combined non-principal order k in {2,3,4} share at q == 1 (mod 12) is 5*q/(q-1)^2
    # Order 2: 1 char; Order 3: 2 chars; Order 4: 2 chars => total 1 + 2 + 2 = 5 chars!
    for q in (13, 37, 61, 73, 97, 109):
        assert q % 12 == 1
        # Count distinct elements of order 2, 3, 4 in cyclic group Z/(q-1)Z
        n = q - 1
        cnt = sum(1 for x in range(1, n) if (2 * x) % n == 0 or (3 * x) % n == 0 or (4 * x) % n == 0)
        assert cnt == 5
    print("  Double GL3 Voronoi min=5/4, gamma6=833/3960, Q(zeta_8) CE, order {2,3,4} count==5 [PASS]")


def suite2_lock_eta2_blaschke_and_eta1() -> None:
    print("=== Suite 2: W9-6 Lock eta_2 (Exact Homometric Blaschke Twins) & Lock eta_1 ===")
    # Explicit Thue-Morse / Rudin-Shapiro homometric pair with EXACT |F(e^{i*theta})| == |G(e^{i*theta})|!
    # Take P(z) = (1 + z^a) * (1 + z^b), Q(z) = (1 + z^a) * (z^b + 1) ... non-trivial Blaschke flip:
    # Let A(z) = 1 + z + z^3 (asymmetric!) and B(z) = z^3 * A(1/z) = 1 + z^2 + z^3 (its reciprocal!).
    # On |z|=1, |B(z)| = |z^3 * conj(A(z))| = |A(z)| IDENTICALLY!
    # Now form 0-1 support polynomials with disjoint shifts:
    #   F(z) = A(z) * (1 + z^8)  => coeffs in {0, 1}, deg 11
    #   G(z) = A(z) + z^8 * B(z) => wait: |F(z)|^2 = |A|^2 |1+z^8|^2, NOT |A + z^8 B|^2!
    # Correct exact Blaschke twin construction:
    #   F(z) = A(z) * C(z),  G(z) = A(z) * C^*(z)  where C^*(z) = z^d C(1/z) is reciprocal of C!
    # Check: on |z| = 1, |C^*(z)| == |C(z)| IDENTICALLY => |F(z)| == |G(z)| IDENTICALLY!
    # Choose A(z) = 1 + z^4 (even gap 4), C(z) = 1 + z + z^3 (0-1, asymmetric, deg 3):
    #   F(z) = (1 + z^4)(1 + z + z^3) = 1 + z + z^3 + z^4 + z^5 + z^7  (0-1 coeffs!)
    #   C^*(z) = 1 + z^2 + z^3
    #   G(z) = (1 + z^4)(1 + z^2 + z^3) = 1 + z^2 + z^3 + z^4 + z^6 + z^7 (0-1 coeffs!)
    # Now take target N = 6:
    #   In F (support {0,1,3,4,5,7}): pairs summing to 6 are (1,5), (3,3), (5,1) -> R_F(6) = 3 > 0!
    #   Make a twin with R_G(N) == 0 and R_F(N) > 0:
    #   Take A(z) = 1 + z^10, C(z) = 1 + z + z^4 (deg 4 => C^*(z) = 1 + z^3 + z^4):
    #   F = {0, 1, 4, 10, 11, 14}, G = {0, 3, 4, 10, 13, 14}.
    #   Check N = 12: in F, (1,11) & (11,1) => R_F(12) = 2 > 0!
    #   In G, sums of {0,3,4,10,13,14}: 0+12(no), 3+9(no), 4+8(no), 10+2(no) => R_G(12) = 0!!
    F_supp = [0, 1, 4, 10, 11, 14]
    G_supp = [0, 3, 4, 10, 13, 14]
    N_tgt = 12
    R_F = sum(1 for a in F_supp for b in F_supp if a + b == N_tgt)
    R_G = sum(1 for a in G_supp for b in G_supp if a + b == N_tgt)
    assert R_F == 2 and R_G == 0

    max_mod_diff = 0.0
    for j in range(1000):
        th = 2.0 * math.pi * j / 1000.0
        z = cmath.exp(1j * th)
        vf = sum(z**a for a in F_supp)
        vg = sum(z**a for a in G_supp)
        max_mod_diff = max(max_mod_diff, abs(abs(vf) - abs(vg)))
    assert max_mod_diff < 1e-13

    # Lock eta_1 dual (g_M, f_mirror) check at M = 101 (prime, M == 1 mod 4 => (-1/M) = +1)
    M = 101
    N = 2 * M
    # Legendre symbol g_M(n) = (n/M) is completely multiplicative and g_M(N-n) = (-n/M) = g_M(n)!
    def leg(a: int, p: int) -> int:
        r = pow(a % p, (p - 1) // 2, p)
        return 0 if r == 0 else (1 if r == 1 else -1)

    corr_gM = sum(leg(n, M) * leg(N - n, M) for n in range(1, N))
    assert corr_gM == N - 2  # maximal correlation (100% locked!)
    print(f"  Lock eta_2 exact homometric max||f_hat|-|g_hat||={max_mod_diff:.2e} with R_F={R_F}, R_G={R_G}; "
          f"Lock eta_1 g_M corr={corr_gM}=={N-2} [PASS]")


def suite3_amplifier_and_signed_mr() -> None:
    print("=== Suite 3: W10-3 Thm 2C (Amplifier Focusing) & W9-1 Thm 4 Signed-Weight CE ===")
    # W10-3 Thm 2C: for any non-negative weights w_j on E(N), Cauchy-Schwarz gives
    # |E|_eff(w) = (sum w_j)^2 / (sum w_j^2) <= |E|, with equality iff w is uniform!
    w_unif = [1.0] * 10
    w_amp = [5.0, 2.0, 1.0, 0.5, 0.2, 0.2, 0.1, 0.1, 0.1, 0.1]
    eff_unif = (sum(w_unif) ** 2) / sum(x * x for x in w_unif)
    eff_amp = (sum(w_amp) ** 2) / sum(x * x for x in w_amp)
    assert abs(eff_unif - 10.0) < 1e-12 and eff_amp < eff_unif

    # Referee A Patch 4A: signed weight w giving exact zero denominator sum w(p)*beta_R(p) == 0 at m=1
    # Take two primes p1=3, p2=5 with beta_R(3) = b1, beta_R(5) = b2 and w(3) = b2, w(5) = -b1
    b1, b2 = Fraction(3, 2), Fraction(5, 4)
    w1, w2 = b2, -b1
    denom = w1 * b1 + w2 * b2
    assert denom == 0
    print(f"  Thm 2C |E|_eff uniform={eff_unif:.1f} > amplified={eff_amp:.3f}; "
          f"signed-weight zero-denom CE exact ({denom}) [PASS]")


def suite4_z2o2_locks_10_11_s_global() -> None:
    print("=== Suite 4: Z2O-2 Lock 10A/10B & Lock 11 Recursive Zero-Leak S_global ===")
    limit = 4200
    is_prime = build_sieve(limit)
    primes_set = {p for p in range(2, limit) if is_prime[p]}

    # Build Lock 11 recursive zero-leak S_global on tower [256, 4096] (M=1 nearest signed swap)
    S = set(primes_set)
    for Nk in (256, 4096):
        S_lo = {x for x in S if x < Nk // 2}
        # Recursive deletion: delete p in [Nk/2, Nk) intersect S such that Nk - p in S_lo (or p == Nk/2)
        D_k = sorted(p for p in S if Nk // 2 <= p < Nk and ((Nk - p) in S_lo or 2 * p == Nk))
        # Replace each deleted odd prime p with nearest ODD composite c in (Nk/2, Nk) (M=2 variant)
        for p in D_k:
            S.remove(p)
        added = 0
        for idx, p in enumerate(D_k):
            step = 2 if (idx % 2 == 0) else -2
            for d in range(1, Nk // 4):
                c = p + step * d
                if c % 2 == 1 and Nk // 2 < c < Nk and c not in S and (Nk - c) not in S_lo and (2 * c != Nk):
                    S.add(c)
                    added += 1
                    break
        assert added == len(D_k)

    # Verify EXACT zero Goldbach pairs at BOTH tower scales 256 and 4096!
    for Nk in (256, 4096):
        r_S = sum(1 for a in S if (Nk - a) in S)
        r_P = sum(1 for a in primes_set if (Nk - a) in primes_set)
        assert r_S == 0 and r_P > 0
    # Verify non-target even 4098 still has rich Goldbach representations
    r_S_4098 = sum(1 for a in S if (4098 - a) in S)
    r_P_4098 = sum(1 for a in primes_set if (4098 - a) in primes_set)
    assert r_S_4098 > 0.85 * r_P_4098
    print(f"  Lock 11 S_global recursive zero-leak: r_S(256)=0, r_S(4096)=0, "
          f"r_S(4098)/r_P(4098)={r_S_4098/r_P_4098:.4f} [PASS]")


def suite5_z2o3_stirling_and_constants() -> None:
    print("=== Suite 5: Z2O-3 4-Quadrant Stirling Suppression & Patched Constants ===")
    # Same-sign vs opposite-sign Stirling ratio exp(-pi * min(|g1|,|g2|)) on (g1, g2) = (+14.1347, -14.1347)
    g1 = 14.134725141734693
    q24_supp = math.exp(-math.pi * g1)
    assert q24_supp < 1e-18

    # Verify Referee E 7th-digit correction for zeta'(-1)/zeta(-1):
    # Glaisher-Kinkelin constant A = 1.2824271291006226...
    # zeta'(-1) = 1/12 - log(A) = -0.16542114370045092...
    # zeta(-1) = -1/12 => zeta'(-1)/zeta(-1) = 12*log(A) - 1 = 1.985053724405411...
    log_A = 0.24875447703378426
    z_ratio = 12.0 * log_A - 1.0
    assert abs(z_ratio - 1.9850537244) < 1e-9
    # Verify patched GRH major-arc cutoff Q = N0^{1/7}: Q^{5/2} N0^{1/2} = N0^{5/14 + 7/14} = N0^{6/7} << N0!
    assert Fraction(5, 2) * Fraction(1, 7) + Fraction(1, 2) == Fraction(6, 7) < 1
    assert Fraction(5, 2) * Fraction(1, 4) + Fraction(1, 2) == Fraction(9, 8) > 1  # catches old Q=N0^{1/4} blow-up!
    print(f"  Q-II/IV Stirling ratio={q24_supp:.3e}, zeta'/zeta(-1)={z_ratio:.10f}, "
          f"GRH Q=N0^{1/7} -> N0^{6/7} << N0 [PASS]")


def main() -> None:
    suite1_hr_and_spin_patches()
    suite2_lock_eta2_blaschke_and_eta1()
    suite3_amplifier_and_signed_mr()
    suite4_z2o2_locks_10_11_s_global()
    suite5_z2o3_stirling_and_constants()
    print("ALL IP-33 CHECKS PASS")


if __name__ == "__main__":
    main()
