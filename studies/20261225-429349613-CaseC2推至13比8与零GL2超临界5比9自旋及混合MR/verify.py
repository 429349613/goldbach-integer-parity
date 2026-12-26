"""Independent stdlib verification for SV-78.

Suites:
  1. W9-3 C2-Sharp (13/8, 25/16, conditional margins) & B2-Dual (4m1+3m2>6, D<N^{1/6}, exact tau_3 IE).
  2. W9-2 G2-1 (zero-GL2 supercritical D=N^{5/9-eps}, Gauss sums, Cor G2-1b counterexamples).
  3. W9-1 Thm 2 (F_{W0} exact rational cancellation, Q_max=N^{1/loglog N} patch, sqrt(2)*N).
  4. Three-column unit-class sieve and a separate auxiliary finite-difference test.
These are finite calculations. No distribution or spectral estimate is tested.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math


def build_sieve(limit: int) -> tuple[list[bool], list[int]]:
    is_prime = [False, False] + [True] * (limit - 1)
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, limit + 1, i):
                if is_prime[j]:
                    is_prime[j] = False
                    spf[j] = i
    return is_prime, spf


def jacobi(a: int, n: int) -> int:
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


def suite1_c2_sharp_and_b2_dual() -> None:
    print("=== Suite 1: C2/B2 conditional margins and exact tau_3 inclusion-exclusion ===", flush=True)
    F = Fraction
    corner, cut = F(13,16), F(1,4)
    ceiling = corner + 1 - cut
    assert ceiling == F(25,16) < 2*corner == F(13,8)
    assert 2*corner - F(97,64) == F(7,64)
    assert corner - F(3,4) == 8*(corner - F(103,128))
    m = F(51,64)
    assert ceiling < 2*m < 2*corner and 1-m-F(1,3) < 0
    m = F(83,100)
    assert m > F(11,14) and m > corner and 7*m < 6
    assert 7*F(6,7) == 6 and F(12,7) > 2*corner
    d = F(1,6)
    assert F(5,6)+d == 1 == F(11,12)+d/2
    for p in (3,5,11,29,101):
        for t in (0., .125, 5.):
            den = p**(1+2j*t) - 1
            for sign in (1,-1):
                s = 1 + sign*1j*t
                f = (p**(1+1j*t-s)-1)/den
                g = (p**(.5+1j*t)-p**(.5-s))/den
                assert abs(f) <= 2/(p-1)+1e-12
                assert abs(g) <= (p**.5+p**(-.5))/(p-1)+1e-12
                if sign == 1:
                    assert abs(f) < 1e-12
    N_test = 5000
    Z = 1
    while (Z+1)**3 <= 2*N_test:
        Z += 1
    assert Z**3 <= 2*N_test < (Z+1)**3
    tau2 = [0] * (N_test + 1)
    for a in range(1, N_test + 1):
        for m in range(a, N_test + 1, a):
            tau2[m] += 1
    tau3 = [0] * (N_test + 1)
    for a in range(1, N_test + 1):
        for m in range(a, N_test + 1, a):
            tau3[m] += tau2[m // a]

    term1 = [0] * (N_test + 1)
    for a in range(1, Z + 1):
        for m in range(a, N_test + 1, a):
            term1[m] += tau2[m // a]
    term2 = [0] * (N_test + 1)
    for a in range(1, Z + 1):
        for b in range(1, Z + 1):
            ab = a * b
            if ab > N_test:
                break
            for m in range(ab, N_test + 1, ab):
                term2[m] += 1
    term3 = [0] * (N_test + 1)
    for a in range(1, Z + 1):
        for b in range(1, Z + 1):
            ab = a * b
            if ab > N_test:
                break
            for c in range(1, min(Z, N_test // ab) + 1):
                term3[ab * c] += 1

    mismatches = 0
    false_naive_mismatches = 0
    for n in range(1, N_test + 1):
        ie_val = 3 * term1[n] - 3 * term2[n] + term3[n]
        if ie_val != tau3[n]:
            mismatches += 1
        if term1[n] != tau3[n]:
            false_naive_mismatches += 1
    assert mismatches == 0
    assert false_naive_mismatches == 4979
    print(f"  tau_3 on 1..{N_test}, mismatches={mismatches}, naive failures={false_naive_mismatches}", flush=True)


def suite2_zero_gl2_spin_5_9() -> None:
    print("=== Suite 2: G2-1 squared exponents, Gauss sums and complementary divisors ===", flush=True)
    def exponents(a,d):
        return [2-d, 2-a/2, 1-a+2*d, Fraction(3,2)-a+d, 1+a/2+d, 1+3*(a+d)/2]

    alpha, delta = Fraction(1,9), Fraction(5,9)
    assert delta == (1+alpha)/2 and alpha+delta == Fraction(2,3)
    ex = exponents(alpha,delta)
    assert [i for i,x in enumerate(ex) if x == 2] == [2,5] and max(ex)==2
    assert all(x < 2 for x in exponents(alpha,delta-Fraction(1,1000)))
    assert max(exponents(alpha,delta+Fraction(1,1000))) > 2

    for u in (9,25,45,81,125,225,1125):
        a = b = 1
        s = u
        p = 3
        while p*p <= s:
            t = 1
            while s % (p*p) == 0:
                t *= p
                s //= p*p
            if s%p:
                a *= t
            else:
                b *= t
            p += 2
        assert (a*b)**2*s == u
        def G(q,h):
            return sum(jacobi(x,q)*cmath.exp(2j*math.pi*((h*x)%q)/q) for x in range(q))

        gauss = G(s,1)
        assert abs(abs(gauss)-math.sqrt(s)) < 1e-10
        for h in (0,1,a*b,b*b,(a*b)**2,3*b*b):
            ram = sum(cmath.exp(2j*math.pi*((h*x)%(a*a))/(a*a))
                      for x in range(a*a) if math.gcd(x,a)==1)
            expected = 0 if h%(b*b) else b*b*ram*gauss*jacobi(h//(b*b),s)
            assert abs(G(u,h)-expected)<1e-9, (u,h)
        totient = sum(math.gcd(x,a)==1 for x in range(a*a))
        assert abs(abs(G(u,(a*b)**2))-b*b*totient*math.sqrt(s)) < 1e-9
        if u in (81,125):
            assert abs(G(u,a*b)) < 1e-9

    # The local unit class has probability 1/2. Each extra power costs a factor 1/3.
    F = Fraction
    all_powers = 1 + F(1,2)/(1-F(1,3))
    even_powers = 1 + F(1,2)*F(1,3)/(1-F(1,9))
    assert all_powers/even_powers == F(28,19)
    N, u, v = 1001, 5, 15
    m = N-u*v
    assert m == 926 and math.gcd(u*v,2*N)==1 and jacobi(N,u)==1
    odd = m//2
    assert jacobi(u,odd)==-1 and 1+jacobi(u,odd) != 2*jacobi(u,1)
    print("  Six terms, imprimitive Gauss identities and 28/19 local bias passed", flush=True)


def suite3_w9_1_mixed_mr() -> None:
    print("=== Suite 3: Weighted and unweighted local moments ===", flush=True)
    prime, _ = build_sieve(100)
    F = Fraction
    for p in range(3,100):
        if not prime[p]:
            continue
        weights = (F(p,p-1), F(p*(p-2),(p-1)**2))
        # Recompute the conditional density from the allowed q classes, m=0 and m=1.
        densities = [F(p*sum((1-q*m)%p != 0 for q in range(1,p)),(p-1)**2)
                     for m in (0,1)]
        for k in range(1,6):
            prob = (F(1,p),F(p-1,p))
            weighted = sum(pr*f*(x/f)**k for x,f,pr in zip(densities,weights,prob))
            raw = sum(pr*x**k for x,pr in zip(densities,prob))
            assert weighted == 1
            if k == 1:
                assert raw == 1
            else:
                assert raw > 1
            if k == 2:
                assert raw == 1+F(1,(p-1)**3)
            if p == 3:
                assert raw == [1,F(9,8),F(45,32),F(243,128),F(1377,512)][k-1]
            assert F(p-1,p)*F(p,p-1)**k / F(p,p-1)**(k-1) == 1
    # Verify the modulus budget: Q_j = N^beta degrades BV D = N^{1/2 - beta} => C_2(beta) = 2/(1/2 - beta)
    def bv_c2(beta: Fraction) -> Fraction:
        return Fraction(2, 1) / (Fraction(1, 2) - beta)

    assert bv_c2(Fraction(0, 1)) == Fraction(4, 1)       # Q_max = N^{1/loglog N} -> beta = 0 -> sqrt(4/2) = sqrt(2)
    assert bv_c2(Fraction(1, 5)) == Fraction(20, 3)      # Q_max = N^{1/5} degrades C_2 to 20/3!
    assert math.isclose(math.sqrt(float(bv_c2(Fraction(0, 1))) / 2.0), math.sqrt(2.0), rel_tol=1e-12)
    print("  Local moments 1..5 and BV shell limits passed", flush=True)


def triple_sieve() -> None:
    """Check §3.3 on unit classes, including collisions of the forbidden classes."""
    F = Fraction
    R, z, N = 75, 6, 2**40
    is_prime, spf = build_sieve(200)
    for columns, at_seven in (((101, 103, 107), 2), ((101, 157, 167), 1), ((101, 157, 199), 0)):
        assert all(q > R and is_prime[q] for q in columns)
        g = {}
        for p in range(z + 1, R + 1):
            if not is_prime[p] or N * math.prod(columns) % p == 0:
                continue
            forbidden = {N * (1 - columns[0] * pow(q, -1, p)) % p for q in columns[1:]} - {0}
            # Independently reconstruct the forbidden units by testing every m modulo p.
            direct = {(N - columns[0] * a) % p for a in range(p)
                      if any((N - q * a) % p == 0 for q in columns[1:])} - {0}
            assert direct == forbidden
            g[p] = F(len(forbidden), p - 1)
        assert g[7] == F(at_seven, 6)
        if at_seven == 2:
            assert g[7] / (1 - g[7]) == F(1, 2) != F(2, 5)

        # T contains squarefree products of primes for which g is nonzero.
        mu, h, gd = {1: 1}, {1: F(1)}, {1: F(1)}
        for d in range(2, R + 1):
            p = spf[d]
            k = d // p
            if k not in h or k % p == 0 or not g.get(p):
                continue
            h[d] = h[k] * g[p] / (1 - g[p])
            gd[d] = gd[k] * g[p]
            mu[d] = -mu[k]
        G = sum(h.values())
        weight = {d: mu[d] * h[d] / gd[d] *
                  sum(h[m] for m in h if m*d <= R and math.gcd(d,m) == 1) / G
                  for d in h}
        assert weight[1] == 1 and all(abs(x) <= 1 for x in weight.values())
        for j in h:
            assert sum(weight[d] * gd[d] for d in h if d % j == 0) == mu[j] * h[j] / G
        form = sum(weight[d] * weight[e] * gd[d] * gd[e] / gd[math.gcd(d,e)]
                   for d in h for e in h)
        assert form == 1 / G
        if at_seven == 2:
            assert form == F(7501093600, 21547256539)
            print(f"  Three columns: r_7=2, h(7)=1/2, R={R}, 1/G={form}", flush=True)


def suite4_w9_1_selberg_c3_and_overlap() -> None:
    print("=== Suite 4: three-column sieve, auxiliary difference and overlap ===", flush=True)
    triple_sieve()
    # Separate auxiliary 2D sieve; it uses all residue classes and includes p=2.
    # Its difference ratio is not evidence for the preceding three-column weights.
    R_max = 250000
    is_prime, spf = build_sieve(R_max)
    S2_exact = 2.0
    for p in range(3, R_max + 1):
        if is_prime[p]:
            S2_exact *= (p * (p - 2.0)) / ((p - 1.0) ** 2)

    h2 = [0.0] * (R_max + 1)
    h2[1] = 1.0
    for r in range(2, R_max + 1):
        p = spf[r]
        m = r // p
        if m % p == 0:
            h2[r] = 0.0
        else:
            hp = 1.0 if p == 2 else (2.0 / (p - 2.0))
            h2[r] = h2[m] * hp

    G2_part = 0.0
    cp_vals: dict[int, float] = {}
    for r in range(1, R_max + 1):
        G2_part += h2[r]
        if r in (10000, 50000, 250000):
            cp_vals[r] = G2_part

    # G_2(25*R0) - 2*G_2(5*R0) + G_2(R0) -> (log 5)^2 / S_2
    d2_G = cp_vals[250000] - 2.0 * cp_vals[50000] + cp_vals[10000]
    d2_exact = (math.log(5.0) ** 2) / S2_exact
    ratio = d2_G / d2_exact
    assert abs(ratio - 1.0) < 0.02, f"2D Selberg 2nd-diff ratio={ratio}"
    # The leading 2! * 4^2 in (8) comes from the analytic shell argument, not this difference.
    C3 = Fraction(2, 1) / (Fraction(1, 4) ** 2)
    assert C3 == 32

    # L1 overlap duality coefficient: Young 2/3 => 1 - 3*c_eo^2 / 128
    # (With C_3 = 32: 1 - c_eo^2 * (3 / (4 * C_3)) = 1 - 3*c_eo^2 / 128)
    assert Fraction(3, 4 * C3) == Fraction(3, 128)
    # For the constant function on the 2k-simplex: I=1/(2k)!, J_j=2/(2k+1)!.
    for k in (2,3,5,10):
        I = Fraction(1,math.factorial(2*k))
        J = Fraction(2,math.factorial(2*k+1))
        bound = 2*k*I - (2*k-1)*2*k*I/Fraction(2*k+1)
        assert 2*k*J == bound < 2*k*I
    for a,b in ((1,1),(0,5),(3,7),(8,1)):
        assert 3*min(a,b)*max(a,b)**2 <= 2*(a**3+b**3)
    print(f"  Auxiliary finite-difference ratio={ratio:.5f}, formal C3={C3}, overlap and simplex passed", flush=True)


def main() -> None:
    suite1_c2_sharp_and_b2_dual()
    suite2_zero_gl2_spin_5_9()
    suite3_w9_1_mixed_mr()
    suite4_w9_1_selberg_c3_and_overlap()
    print("PASS: SV-78 main finite tests.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
    from pathlib import Path
    from runpy import run_path
    run_path(str(Path(__file__).with_name("checks.py")), run_name="__main__")
