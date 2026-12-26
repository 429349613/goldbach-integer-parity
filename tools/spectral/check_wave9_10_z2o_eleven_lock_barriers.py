"""Five finite model and parameter checks for IP-33.

No distribution theorem for the sets produced by the finite swaps is implied.
The Stirling calculation evaluates one specified pair of ordinates.
"""

from __future__ import annotations

from collections import Counter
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
    print("[1/5] Two affine branches, relative and absolute norms and character orders")
    # Patched Double GL3 Voronoi right branch E(theta) = max(3 - 7*theta/2, 5*theta/2)
    # Minimum occurs at 3 - 7*theta/2 = 5*theta/2 => 6*theta = 3 => theta = 1/2 => E = 5/4!
    theta_opt = Fraction(1, 2)
    e_left = 3 - Fraction(7, 2) * theta_opt
    e_right = Fraction(5, 2) * theta_opt
    assert e_left == Fraction(5, 4) and e_right == Fraction(5, 4)

    # Ratio between two proposed parameters only. No automorphic estimate.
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

    # Count the orders in the cyclic character group.
    # Order 2: 1 char; Order 3: 2 chars; Order 4: 2 chars => total 1 + 2 + 2 = 5 chars!
    for q in (13, 37, 61, 73, 97, 109):
        assert q % 12 == 1
        # Count distinct elements of order 2, 3, 4 in cyclic group Z/(q-1)Z
        n = q - 1
        cnt = sum(1 for x in range(1, n) if (2 * x) % n == 0 or (3 * x) % n == 0 or (4 * x) % n == 0)
        assert cnt == 5
    print("  affine minimum=5/4, vertex sum=12811/11424, absolute norm=17, order count=5")


def suite2_lock_eta2_blaschke_and_eta1() -> None:
    print("[2/5] Legal homometric supports, and a separate Legendre correlation")
    # Shift 51, common factor 1+z^22, and reciprocal factors of degree 8.
    F_supp = [51+a+b for a in (0,22) for b in (0,2,8)]
    G_supp = [51+a+b for a in (0,22) for b in (0,6,8)]
    N_tgt = 128
    assert all(0<x<N_tgt and math.gcd(x,N_tgt)==1 for x in F_supp+G_supp)
    def differences(xs):
        return Counter(a-b for a in xs for b in xs)
    assert differences(F_supp) == differences(G_supp)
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
    assert max_mod_diff < 1e-11

    # A Legendre character at M=101; no separate mirror function is tested.
    M = 101
    N = 2 * M
    # Legendre symbol g_M(n) = (n/M) is completely multiplicative and g_M(N-n) = (-n/M) = g_M(n)!
    def leg(a: int, p: int) -> int:
        r = pow(a % p, (p - 1) // 2, p)
        return 0 if r == 0 else (1 if r == 1 else -1)

    corr_gM = sum(leg(n, M) * leg(N - n, M) for n in range(1, N))
    assert corr_gM == N - 2
    print(f"  equal integer difference tables at {N_tgt}, max sample error={max_mod_diff:.2e}, "
          f"R=({R_F},{R_G}), Legendre correlation at {N} = {corr_gM}")


def suite3_amplifier_and_signed_mr() -> None:
    print("[3/5] Effective support upper bound and a signed zero denominator")
    def eff(weights):
        return Fraction(sum(weights)**2, sum(x*x for x in weights))
    eff_unif = eff([1]*10)
    eff_amp = eff([50,20,10,5,2,2,1,1,1,1])
    atom = eff([1]+[0]*9)
    assert atom == 1 < eff_amp < eff_unif == 10
    assert eff([10**6]+[1]*9) < Fraction(10001,10000)

    # A signed weight w giving exact zero denominator sum w(p)*beta_R(p) == 0 at m=1
    # Take two primes p1=3, p2=5 with beta_R(3) = b1, beta_R(5) = b2 and w(3) = b2, w(5) = -b1
    b1, b2 = Fraction(3, 2), Fraction(5, 4)
    w1, w2 = b2, -b1
    denom = w1 * b1 + w2 * b2
    assert denom == 0
    print(f"  effective sizes {eff_unif}, {eff_amp}, {atom}, signed denominator {denom}")


def suite4_recursive_swaps() -> None:
    print("[4/5] Two finite recursive swaps and two failed starts")
    limit = 65539
    is_prime = build_sieve(limit)
    primes_set = {p for p in range(2,limit) if is_prime[p]}

    def pairs(S, target):
        return sum(target-a in S for a in S)

    def step(S, target):
        # All previous edits lie strictly below target/2.
        half = target//2
        deleted = {p for p in S if half<=p<target and target-p in S}
        pool = {c for c in range(half+1,target,2)
                if not is_prime[c] and c not in S and target-c not in S}
        return deleted, pool

    for target in (4,16):
        deleted, pool = step(primes_set, target)
        assert len(pool)<len(deleted)
        print(f"  N={target} eligible={len(pool)} need={len(deleted)}")
    # Test the actual k=3,4 tower, plus the historical off-tower sample.
    tower = tuple(2**(2**k) for k in (3,4))
    assert tower == (256,65536)
    # For N>=2^32, inclusion-exclusion on primes up to 29 bounds
    # pi(N) + pi(N)-pi(N/2) by 3*N*density/2 + 2*2^10+10 < N/4.
    small = [p for p in range(2,30) if is_prime[p]]
    density = math.prod(Fraction(p-1,p) for p in small)
    excess = Fraction(1,4) - Fraction(3,2)*density
    assert len(small) == 10 and excess * 2**32 > 2*2**len(small)+len(small)
    print(f"  tower continuation: density={density}, exact slack per N={excess}")
    for targets in (tower,(256,4096)):
        S = primes_set.copy()
        for j, target in enumerate(targets):
            assert sum(p < target//2 for p in S) == sum(p < target//2 for p in primes_set)
            D, pool = step(S, target)
            assert len(pool)>=len(D)>0
            S.difference_update(D)
            # Prefer an alternating direction; fall back to the nearest
            # eligible opposite-side point when one side is exhausted.
            for i, p in enumerate(sorted(D)):
                direction = 2 if i%2==0 else -2
                for sign in (1,-1):
                    for c in range(p+sign*direction,
                                   target if sign*direction>0 else target//2,
                                   sign*direction):
                        if c in pool:
                            pool.remove(c)
                            S.add(c)
                            break
                    else:
                        continue
                    break
                else:
                    raise AssertionError("No admissible replacement")
            assert len(S)==len(primes_set)
            assert all(pairs(S,t)==0 for t in targets[:j+1])
            assert pairs(primes_set,target)>0
            print(f"  N={target} edits={len(D)} R=0, previous targets preserved")
        k = targets[-1]+2
        print(f"  control N={k}, counts={pairs(S,k)}/{pairs(primes_set,k)}")


def suite5_z2o3_stirling_and_constants() -> None:
    print("[5/5] One Stirling factor and two parameter substitutions")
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
    print(f"  exp(-pi*g1)={q24_supp:.3e}, zeta'/zeta(-1)={z_ratio:.10f}, powers 6/7 vs 9/8")


def main() -> None:
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    suite1_hr_and_spin_patches()
    suite2_lock_eta2_blaschke_and_eta1()
    suite3_amplifier_and_signed_mr()
    suite4_recursive_swaps()
    suite5_z2o3_stirling_and_constants()
    print("IP-33 finite checks passed.")


if __name__ == "__main__":
    main()
