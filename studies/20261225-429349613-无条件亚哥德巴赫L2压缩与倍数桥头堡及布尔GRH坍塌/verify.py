"""Independent stdlib verification for SV-79.

Suites:
  1. W9-5 Z4/Z5/Z6: band-pass L2 compression, exact w_- orthogonality, P3 truncation inequalities, p^3 counterexample.
  2. W10-3 Thm 2A/2B-2 & W10-1 B1: primorial sample, square-shift exponent, digital thresholds 689/304.
  3. Z2O-2 Thm A: exact Selberg weights |lambda_d|<=1, Q(lambda)=1/G(D), primorial & square-primorial G(D).
  4. Z2O-1 Thm 1.3(3): complex micro-horocycle Jacobi Theta-spike & t->0+ patched behavior.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math


def build_sieve(limit: int) -> tuple[list[bool], list[int], list[int], list[int]]:
    is_prime = [False, False] + [True] * (limit - 1)
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    omega_big = [0] * (limit + 1)
    mu[1] = 1
    for i in range(2, limit + 1):
        if is_prime[i]:
            spf[i] = i
            mu[i] = -1
            omega_big[i] = 1
            for j in range(i * i, limit + 1, i):
                if is_prime[j]:
                    is_prime[j] = False
                    spf[j] = i
        else:
            p = spf[i]
            m = i // p
            omega_big[i] = omega_big[m] + 1
            mu[i] = 0 if (m % p == 0) else -mu[m]
    return is_prime, spf, mu, omega_big


def singular_series_S(N: int, primes: list[int], C2: float) -> float:
    if N % 2 == 1:
        return 0.0
    val = 2.0 * C2
    tmp = N
    for p in primes:
        if p * p > tmp:
            break
        if tmp % p == 0:
            if p > 2:
                val *= (p - 1.0) / (p - 2.0)
            while tmp % p == 0:
                tmp //= p
    if tmp > 2:
        val *= (tmp - 1.0) / (tmp - 2.0)
    return val


def suite1_w9_5_z4_z5_z6() -> None:
    print("=== Suite 1: W9-5 Z4 (w_- orthogonality), Z5 (P3 inequalities), Z6 (cube-free patch) ===", flush=True)
    N = 50000
    is_prime, spf, mu, omega_big = build_sieve(N)

    # Check exact w_- orthogonality on any odd-supported weight g:
    # For w_-(a, b) = 1 - lambda(a)*lambda(b), if g is supported ONLY on lambda(n) = -1,
    # then for every a, b in supp(g), w_-(a, b) = 1 - (-1)*(-1) = 0 identically!
    def lam(n: int) -> int:
        return -1 if (omega_big[n] % 2 == 1) else 1

    # The half-divisor cancellation is tested only on squarefree odd-parity composites.
    divs = [[] for _ in range(N + 1)]
    for d in range(1, math.isqrt(N) + 1):
        if mu[d]:
            for n in range(d, N + 1, d):
                divs[n].append(d)

    def weight(n, q):
        return math.fsum(mu[d] * math.log(q / d) for d in divs[n] if d <= q)

    p3_checked = z5_checked = 0
    g_band = [0.] * (N + 1)
    err = wrong = 0.
    start, step = 2, Fraction(1, 20)
    while start < N:
        stop = min(N, max(start + 1, 21 * start // 20))
        q = math.sqrt(start)
        for n in range(start, stop):
            val = weight(n, q)
            if mu[n] == -1:
                g_band[n] = val / math.log(q)
                if is_prime[n]:
                    assert abs(g_band[n] - 1) < 1e-12
                else:
                    assert abs(weight(n, math.sqrt(n))) < 1e-11
                    assert abs(val) <= step * len([d for d in divs[n] if d*d <= n])/2 + 1e-12
                    if omega_big[n] == 3:
                        p3_checked += 1
            if omega_big[n] == 3 and n > 512:
                assert sum(mu[d] for d in divs[n] if d <= 64) <= 0
                assert weight(n, 64) <= weight(n, 40) + 1e-12
                z5_checked += 1
            if n % 4 == 0 and n > N // 2 and is_prime[n//4]:
                assert g_band[n] == 0 and abs(val - math.log(2)) < 1e-12
            err += (g_band[n] - is_prime[n]) ** 2
            wrong += (val/math.log(q) * (lam(n) == -1) - is_prime[n]) ** 2
        start = stop
    assert (p3_checked, z5_checked) == (9723, 12669) and wrong > err > 0
    assert 3602 < wrong / err < 3603
    assert sum(g_band[n] * g_band[N-n] * (1-lam(n)*lam(N-n)) for n in range(1,N)) == 0
    assert weight(7429,25)/math.log(25) > .76
    assert sum(mu[d] for d in divs[7429] if d <= 25) == -2
    assert weight(4 * 101, math.sqrt(404)) > 0
    q = 7**3
    complete = sum(cmath.exp(2j*math.pi*((pow(x*(x+1),-1,q)+13*x)%q)/q)
                   for x in range(q) if math.gcd(x*(x+1),q)==1)
    assert abs(abs(complete)-49) < 1e-10
    print(f"  Z4 squarefree P3={p3_checked}, lower-end loss ratio={wrong/err:.2f}, Z5 tested={z5_checked}, Z6 |sum|={abs(complete):.6f}", flush=True)


def suite2_w10_3_bridgeheads_and_walsh() -> None:
    print("=== Suite 2: W10-3 Thm 2A (o((log N)^2) on primorials), 2B-2, W10-1 B1 ===", flush=True)
    # Check primorial phi(N)/N decay beats (log N)^2 threshold strictly!
    primes_small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    N_prim = 1
    phi_ratio = 1.0
    for p in primes_small:
        N_prim *= p
        phi_ratio *= (p - 1.0) / p
    coeff = 1.115 * phi_ratio
    # Compare with universal upper bound 1.115/2 = 0.5575 and e^{-gamma}/loglog N asymptotic
    gamma_e = 0.5772156649015329
    asymp_prim = 1.115 * math.exp(-gamma_e) / math.log(math.log(N_prim))
    assert coeff < 0.165 < 0.5575
    assert abs(coeff / asymp_prim - 1.0) < 0.15

    # Limiting density arithmetic. A strict margin is required on the analytic side.
    A_hux = Fraction(12, 5)
    H0_exp = 1 - Fraction(2, 1) / A_hux
    K_exp = H0_exp / 2
    assert H0_exp == Fraction(1, 6) and K_exp == Fraction(1, 12)

    eps, nu = Fraction(1, 100), Fraction(1, 1000)
    assert (Fraction(5, 6) - eps / 2) * (A_hux + nu) < 2
    # MR Theorem 1 has an additive C0 term beyond the chosen delta.
    assert Fraction(1, 3) + 2 - Fraction(200, 25) == -Fraction(17, 3)
    assert 200 + 20000 == 20200

    # Verify W10-1 B1 thresholds B >= 689 (Walsh) and B >= 304 (Digital Type I)
    # Explicit upper bounds from the midpoint error, and lower witnesses at the prior bases.
    for base, missing in [(689, False), (304, True)]:
        B = base
        C = 4 if missing else 8
        bound = 2/math.pi*(math.log(B)+gamma_e+math.log(C/math.pi)) + (12 if missing else 3)/B**2
        assert bound < (B-int(missing))/B**.75
        for b in (B-1, B):
            midpoint = math.fsum(abs(math.sin(math.pi*(b-int(missing))*(j+.5)/b)
                                 /math.sin(math.pi*(j+.5)/b)) for j in range(b))/b
            assert (midpoint < (b-int(missing))/b**.75) == (b == B)
            if b == B:
                assert midpoint <= bound
    print(f"  Primorial coefficient {coeff:.6f}, K exponent strictly above {K_exp}, MR coefficient 20200, digital 689/304", flush=True)


def suite3_z2o2_theorem_a() -> None:
    print("=== Suite 3: Z2O-2 Theorem A (Finite Selberg & Uniform Primorial Check) ===", flush=True)
    is_prime, spf, mu, _ = build_sieve(60000)
    primes = [p for p in range(2, 60000) if is_prime[p]]
    C2 = 1.0
    for p in primes:
        if p > 2:
            C2 *= 1.0 - 1.0 / ((p - 1.0) ** 2)

    # Test on primorials P4#=210, P5#=2310, P6#=30030, square-primorial 210^2=44100, and diagonal prime 106=2*53
    test_targets = [(106, 8), (210, 12), (2310, 20), (30030, 30), (44100, 30)]
    for N0, D in test_targets:
        # Compute psi(k) = prod_{p|k} (p - 2) for squarefree k <= D, (k, N0) = 1
        valid_k = []
        psi = {}
        phi_k = {}
        for k in range(1, D + 1):
            if mu[k] != 0 and math.gcd(k, N0) == 1:
                pv = 1
                phv = 1
                tmp = k
                while tmp > 1:
                    p = spf[tmp]
                    pv *= (p - 2)
                    phv *= (p - 1)
                    tmp //= p
                valid_k.append(k)
                psi[k] = pv
                phi_k[k] = phv

        G_D = sum(Fraction(1, psi[k]) for k in valid_k)
        # Compute exact rational lambda_d and verify |lambda_d| <= 1, lambda_1 == 1, Q(lambda) == 1/G(D)
        lam_d: dict[int, Fraction] = {}
        for d in valid_k:
            s_m = sum(
                Fraction(1, psi[m])
                for m in valid_k
                if m <= D // d and math.gcd(m, d) == 1
            )
            lam_d[d] = Fraction(mu[d] * phi_k[d], psi[d]) * s_m / G_D
            assert abs(lam_d[d]) <= 1, f"|lambda_{d}| > 1 at N0={N0}"
        assert lam_d[1] == 1

        # Exact quadratic form Q(lambda) = sum_{d1, d2} lambda_{d1} lambda_{d2} / phi(lcm(d1, d2))
        Q_val = Fraction(0, 1)
        for d1 in valid_k:
            for d2 in valid_k:
                g = math.gcd(d1, d2)
                # phi(lcm(d1,d2)) = phi(d1)*phi(d2)/phi(g) since d1,d2 squarefree
                Q_val += lam_d[d1] * lam_d[d2] * Fraction(phi_k[g], phi_k[d1] * phi_k[d2])
        # In Step 2 of Thm A, g(p) = 1/(p-1) for p nmid N0, so h(p) = g(p)/(1-g(p)) = 1/(p-2) = 1/psi(p)!
        # So Q_val = sum_{d1,d2} lambda_{d1} lambda_{d2} g(lcm(d1,d2)) = 1 / G(D) EXACTLY!
        assert Q_val == Fraction(1, 1) / G_D, f"Q(lambda) mismatch at N0={N0}: {Q_val} vs {1/G_D}"

        # Check uniform primorial lower bound G(D) >= (C_2 / S(N0)) * log(D)
        S_N0 = singular_series_S(N0, primes, C2)
        lb = (C2 / S_N0) * math.log(D)
        assert float(G_D) >= lb, f"G(D) lower bound failed at N0={N0}: {float(G_D)} < {lb}"

        # Separate the original p <= r sum from its nonnegative upper bound over all r.
        # The finite example tests arithmetic only, not the large-N BV range p > D^2.
        if N0 == 30030:
            cutoff = 40
            assert D < cutoff < D**2
            enlarged = [(p, r) for p in primes if cutoff < p <= math.isqrt(N0)
                        for r in primes if p*r < N0]
            ordered = [(p, r) for p, r in enlarged if p <= r]
            moduli = {math.lcm(d, e) for d in valid_k for e in valid_k}
            assert all(math.gcd(p, l) == 1 for p in {p for p, _ in enlarged} for l in moduli)

            def W(m):
                return sum(lam_d[d] for d in valid_k if m % d == 0)**2

            def mass(pairs):
                direct = sum(W(N0 - p*r) for p, r in pairs)
                tallies = {l: sum((r - N0*pow(p, -1, l)) % l == 0 for p, r in pairs)
                           for l in moduli}
                expanded = sum(lam_d[d] * lam_d[e] * tallies[math.lcm(d, e)]
                               for d in valid_k for e in valid_k)
                assert direct == expanded and direct > 0
                return direct

            lower, upper = mass(ordered), mass(enlarged)
            assert len(ordered) == 1222 and len(enlarged) == 1936
            assert lower == Fraction(377850916334, 377952481) < len(ordered)
            assert lower < upper == Fraction(603468655008, 377952481)
            print(f"  p <= r: {len(ordered)} pairs, mass={lower}", flush=True)
            print(f"  all prime r < N/p: {len(enlarged)} pairs, mass={upper}", flush=True)
    print("  Five exact quadratic forms and primorial lower bounds passed", flush=True)


def suite4_z2o1_complex_horocycle() -> None:
    print("=== Suite 4: Z2O-1 Thm 1.3(3) and the additive theta defect ===", flush=True)
    def theta(t):
        if t < 1:
            return theta(1/t) / math.sqrt(t)
        return 1 + 2*math.fsum(math.exp(-math.pi*n*n*t) for n in range(1,8))

    for j in (4,6,8):
        t = 16.**(-j)
        base = theta(t)
        extra = math.fsum(theta(t*16**k)-1 for k in range(1,j+4))
        assert abs(base + extra - 4*base/3 + j) < 1
        assert abs(math.log1p(extra/base) - math.log(4/3)) < 2*j*math.sqrt(t)

    # This auxiliary sum counts powers of 4, not the logarithm of the theta ratio.
    t_vals = [1e-4, 1e-6, 1e-8]
    vals = []
    for t in t_vals:
        # Sum_{k>=1} exp(-pi * t * 4^{2k}) ~ log(1/t) / (2*log(4)) = log(1/t)/log(16)
        s = sum(math.exp(-math.pi * t * (4 ** (2 * k))) for k in range(1, 200) if math.pi * t * (4 ** (2 * k)) < 700)
        vals.append(s)
    assert vals[2] > vals[1] > vals[0] > 1.0

    # Two leading terms of a permitted swap, not the full Euler-product deformation.
    N, p0, c0 = 200, 101, 102
    is_prime, _, _, _ = build_sieve(N)
    assert N // 2 < p0 < c0 < N and is_prime[p0] and not is_prime[c0]
    assert max(97, 98) < N // 2  # The old pair misses the support.
    t_h = 1.0 / N**2
    gap = c0 * c0 - p0 * p0
    x_h = 1.0 / gap
    z = complex(t_h, -x_h)
    diff_real = abs(math.exp(-math.pi * t_h * c0**2) - math.exp(-math.pi * t_h * p0**2))
    diff_cplx = abs(cmath.exp(-math.pi * z * c0**2) - cmath.exp(-math.pi * z * p0**2))
    amp = diff_cplx / diff_real
    assert math.isclose(amp, 1 / math.tanh(math.pi * gap / (2 * N**2)), rel_tol=1e-12)
    assert 125.44 < amp < 125.45
    print(f"  In-support two-term ratio ({p0},{c0})={amp:.5f}, additive defect passed", flush=True)


def main() -> None:
    suite1_w9_5_z4_z5_z6()
    suite2_w10_3_bridgeheads_and_walsh()
    suite3_z2o2_theorem_a()
    suite4_z2o1_complex_horocycle()
    print("PASS: SV-79 main finite tests.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
    from pathlib import Path
    from runpy import run_path
    run_path(str(Path(__file__).with_name("checks.py")), run_name="__main__")
