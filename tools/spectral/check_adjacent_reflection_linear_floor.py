"""Finite checks for IP-40 using the Python standard library.

1. Rank bound on selected projections (including a non-extremal example).
2. Unprojected Z and a one-end perturbation, with fixed-modulus pair counts.
3. Chebyshev error envelopes and the associated worst-case trace budget.
4. Exact CRT densities, strict central intervals, ten-neighbor regression and
   counterexamples to the pointwise largest-prime-factor proxy.
5. Three-step masked paths. The reflection group law is on the integers.

High-conductor projections and asymptotic limits are not simulated here.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")


def sieve_primes(n: int) -> list[bool]:
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, math.isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i : n + 1 : i] = [False] * len(range(i * i, n + 1, i))
    return is_p


def suite1_rank_bound() -> None:
    """Verify kappa_refl(T) <= rank(T)/(N-1) on explicit low-rank and full-rank matrices."""
    N = 40
    dim = N - 1
    # A projection onto just the +1 eigenspace (or a subspace) saturates.
    # R_N has eigenvalues +1 (dim 19+1=20 for N=40: midpoint 20 plus 19 symmetric pairs) and -1 (19).
    for r in (1, 2, 6, 15, dim):
        # Construct r orthonormal R_N-eigenvectors: symmetric pairs (e_k + e_{N-k})/sqrt(2)
        vecs = []
        for k in range(1, r + 1):
            v = [0.0] * dim
            if k <= N // 2 - 1:
                v[k - 1] = 1.0 / math.sqrt(2.0)
                v[N - 1 - k] = 1.0 / math.sqrt(2.0)
            elif k == N // 2:
                v[N // 2 - 1] = 1.0
            else:
                j = k - (N // 2)
                v[j - 1] = 1.0 / math.sqrt(2.0)
                v[N - 1 - j] = -1.0 / math.sqrt(2.0)
            vecs.append(v)
        # T = sum_{m=1}^r v_m v_m^T has rank r, ||T||_HS^2 = r, <T, R_N> = sum lambda_m
        # Take strictly positive eigenvalues for r <= 20 so saturation is exact!
        tr_TR = 0.0
        for m, v in enumerate(vecs):
            # <v, R_N v>
            rv = sum(v[i] * v[dim - 1 - i] for i in range(dim))
            tr_TR += rv
        hs2 = float(r)
        kappa = (tr_TR * tr_TR) / (hs2 * dim)
        bound = r / dim
        assert kappa <= bound + 1e-12, f"rank bound violated: {kappa} > {bound}"
        if r <= N // 2:
            assert abs(kappa - bound) < 1e-12, f"expected exact saturation at r={r}"
        else:
            assert r == dim and abs(kappa - 1/dim**2) < 1e-12
    print("[Suite 1 PASS] Rank bound: equality at ranks 1,2,6,15. "
          "The identity at rank 39 gives kappa=1/1521.", flush=True)


def compute_Z(N: int, Y: int | None = None) -> tuple[list[float], list[bool]]:
    L = math.log(N)
    if Y is None:
        Y = math.isqrt(N)
    is_p = sieve_primes(N)
    Z = [0.0] * N
    Z[1] = 1.0
    for p in range(2, Y + 1):
        if is_p[p]:
            lp = math.log(p) / L
            pk = p
            while pk <= Y:
                for m in range(2 * pk, N, pk):
                    Z[m] += lp
                pk *= p
    return Z, is_p


def check_fixed_modulus_pairs() -> None:
    """Finite illustration of the pigeonhole step, not an asymptotic bound."""
    X = 300_000
    prime = sieve_primes(X)
    interval = [p for p in range(X//2+1, X+1) if prime[p]]

    def log_lower(a: int, b: int) -> Fraction:
        # log(a/b) = 2 atanh((a-b)/(a+b)), with positive tail.
        assert a >= b > 0
        u = Fraction(a-b, a+b)
        return 2*sum(u**j/j for j in range(1, 28, 2))

    log2 = log_lower(2, 1)
    shift = X.bit_length()-1
    logX = shift*log2 + log_lower(X, 1 << shift)
    for modulus, expected in ((2, 147598201), (6, 73798880), (30, 18450602),
                              (210, 3075142), (2310, 307392), (30030, 25408)):
        classes = Counter(p % modulus for p in interval)
        ordered = sum(v * classes[-a % modulus] for a, v in classes.items())
        targets = 2*X//modulus - X//modulus
        assert ordered == expected and targets > 0
        # For at least one N in (X,2X], r(N) >= ordered/targets.
        # The factors 2 come from unordered pairs and N<=2X respectively.
        bound2 = (log2*logX)**2 * Fraction(ordered, 4*X*targets)
        scaled = math.isqrt(math.floor(bound2*10**12))
        print(f"  X={X}, M={modulus}, pairs={ordered}, targets={targets}, "
              f"some L^2*relative_HS >= {scaled//10**6}.{scaled%10**6:06d}")


def suite2_short_divisor_operator_and_perturbation() -> None:
    """The numerical comparisons below take P=I. No spectral projection is built."""
    kappas = {}
    for N in (1000, 1001, 2310):
        Z, is_p = compute_Z(N)
        L = math.log(N)
        low_comp = math.log(2.0) / L
        for n in range(2, N):
            if is_p[n]:
                assert Z[n] == 0.0, f"prime {n} has Z={Z[n]}"
            else:
                assert low_comp - 1e-12 <= Z[n] <= 1.0 + 1e-12, f"composite {n} out of range: {Z[n]}"
        trZ2 = sum(z * z for z in Z[1:])
        hs2 = sum((0.5 * (Z[n] ** 2 + Z[N - n] ** 2)) ** 2 for n in range(1, N))
        kappa0 = (trZ2 * trZ2) / (hs2 * (N - 1))
        kappas[N] = kappa0
        thresh = (math.log(2.0) ** 2) / (4.0 * L * L)
        min_quad = min(0.5 * (Z[n] ** 2 + Z[N - n] ** 2) for n in range(1, N // 2 + 1))
        if N == 1001:
            assert min_quad >= thresh, f"odd N=1001 should obey zero-GP lower bound: {min_quad} < {thresh}"
        else:
            assert min_quad == 0.0, f"even N={N} should have zero unprojected min"
        # Unprojected prime symmetrization only. Check finite Rayleigh ratios.
        vp = [(1.0 if is_p[n] else 0.0) + (1.0 if is_p[N - n] else 0.0) for n in range(1, N)]
        vn2 = sum(x * x for x in vp)
        ray_quad = sum((Z[n] ** 2) * (vp[n - 1] ** 2) for n in range(1, N)) / vn2
        assert ray_quad > 10.0 * thresh, f"prime vector Rayleigh {ray_quad} unexpectedly low vs {thresh}"
        for n in range(1, N):
            if not (is_p[n] and is_p[N-n]):
                assert Z[n]+Z[N-n] >= low_comp-1e-12
        # Test the mass inequality on symmetric probability measures |x_n|^2.
        for w in ([1]*(N-1), [n*(N-n) for n in range(1,N)], [v*v for v in vp]):
            mass = sum(w)
            good = sum(w[n-1] for n in range(1, N) if is_p[n] and is_p[N-n])
            mean = sum(w[n-1]*Z[n] for n in range(1,N))/mass
            energy = sum(w[n-1]*Z[n]**2 for n in range(1,N))/mass
            assert energy+1e-12 >= mean**2
            assert mean**2+1e-12 >= thresh*(1-good/mass)**2

    # Composite-bulk mirage: zero-Goldbach odd N=1001 has kappa0 >= even N=1000!
    assert kappas[1001] > kappas[1000] > 0.5, f"unexpected kappa order: {kappas}"
    assert round(kappas[1000], 6) == 0.583195
    assert round(kappas[1001], 6) == 0.592284

    # A_del perturbation on N=2310: alter one prime in each Goldbach pair to log(2)/L
    N = 2310
    Z, is_p = compute_Z(N)
    L = math.log(N)
    Zt = list(Z)
    changed = 0
    for n in range(2, N // 2 + 1):
        if is_p[n] and is_p[N - n]:
            Zt[n] = math.log(2.0) / L
            changed += 1
    assert changed == 114
    rel_hs = math.sqrt(sum((Zt[n] - Z[n]) ** 2 for n in range(1, N)) / sum(z * z for z in Z[1:]))
    trZt2 = sum(z * z for z in Zt[1:])
    hs2_t = sum((0.5 * (Zt[n] ** 2 + Zt[N - n] ** 2)) ** 2 for n in range(1, N))
    kappa_t = (trZt2 * trZt2) / (hs2_t * (N - 1))
    rel_dk = abs(kappa_t - kappas[N]) / kappas[N]
    min_quad_t = min(0.5 * (Zt[n] ** 2 + Zt[N - n] ** 2) for n in range(1, N // 2 + 1))
    thresh = (math.log(2.0) ** 2) / (4.0 * L * L)
    assert math.isclose(rel_hs, math.log(2)*math.sqrt(changed/trZ2)/L, rel_tol=1e-13)
    assert round(100*rel_hs, 2) == 3.68
    assert round(100*rel_dk, 2) == 0.27
    assert min_quad_t >= thresh, "perturbation should remove the zero-energy pair"
    assert math.isclose(max(abs(a-b) for a,b in zip(Z,Zt)), math.log(2)/L)
    check_fixed_modulus_pairs()

    # Thresholds after applying the mass inequality. Its proof is analytic.
    mG_log2 = 1.0 - 2.0 * math.sqrt(0.12) / math.log(2.0)
    mG_log3 = 1.0 - 2.0 * math.sqrt(0.12) / math.log(3.0)
    assert abs(mG_log2 - 0.00047156) < 1e-6
    assert abs(mG_log3 - 0.36936771) < 1e-6
    print(
        f"[Suite 2 PASS] P=I, kappa0(1000)={kappas[1000]:.6f} < kappa0(1001)={kappas[1001]:.6f}. "
        f"N=2310 changed={changed}, relative_HS={rel_hs:.8f}, relative_kappa={rel_dk:.8f}, "
        f"mass(log2)={mG_log2:.6f}, mass(log3)={mG_log3:.4f}.",
        flush=True,
    )


def cheb_T(k: int, x: float) -> float:
    if k == 0:
        return 1.0
    if k == 1:
        return x
    t0, t1 = 1.0, x
    for _ in range(2, k + 1):
        t0, t1 = t1, 2.0 * x * t1 - t0
    return t1


def suite3_chebyshev_filter() -> None:
    """Verify Chebyshev filter p_k(0)=1, sup_{[g,1]} p_k(t) <= 4*exp(-4*k*sqrt(g)), and r=1 wall."""
    for g, k in ((0.01, 25), (0.04, 15), (0.0025, 40)):
        denom = cheb_T(k, (1.0 + g) / (1.0 - g))
        p0 = (cheb_T(k, (1.0 + g) / (1.0 - g)) / denom) ** 2
        assert abs(p0 - 1.0) < 1e-12
        # For t in [g, 1], argument is in [-1, 1], so |T_k| <= 1, hence sup p_k(t) = 1/denom^2
        sup_val = 1.0 / (denom * denom)
        upper = 4.0 * math.exp(-4.0 * k * math.sqrt(g))
        assert sup_val <= upper * (1.0 + 1e-12), f"Chebyshev bound failed at g={g}, k={k}: {sup_val} > {upper}"
        # Sample 201 grid points, including both endpoints.
        for j in range(201):
            t = g + (1.0 - g) * j / 200.0
            val = (cheb_T(k, (1.0 + g - 2.0 * t) / (1.0 - g)) / denom) ** 2
            assert val <= sup_val + 1e-15
        assert math.isclose(sup_val, math.cosh(2*k*math.atanh(math.sqrt(g)))**-2, rel_tol=1e-12)
    for L in (10, 50, 100, 500):
        for power in (1, 2):
            g = L**(-power)
            k = math.floor((L + math.log(4))/(4*math.sqrt(g))) + 1
            assert 4*(k-1)*math.sqrt(g) <= L+math.log(4) < 4*k*math.sqrt(g)
    print("[Suite 3 PASS] Chebyshev envelope and worst-case trace cutoffs.", flush=True)


def check_crt() -> None:
    """Exact complete-period identities for the difference and covariance."""
    for h in (-3, -1, 1, 2, 5):
        for d in range(2, 17):
            for e in range(2, 17):
                period = math.lcm(d, e)
                total = sum(
                    (int((x+2*h) % d == 0)-int(x % d == 0)) *
                    (int((x+2*h) % e == 0)-int(x % e == 0))
                    for x in range(period)
                )
                assert total == 2*int((2*h) % math.gcd(d, e) != 0)
                if (d, e, h) == (3, 3, 1):
                    assert Fraction(total, period) == Fraction(2, 3)
    # Compute centered covariances over complete prime-power periods using
    # the real and imaginary parts of Gaussian integer coefficients.
    a = ((2,3), (0,-4), (1,0), (3,-2), (-2,1))
    energy = sum(x*x+y*y for x,y in a)
    A = tuple(map(sum, zip(*a)))
    sq_total = sum(x*x for x in A)

    def centered(x, d):
        # d times the centered complex row.  p>2H makes the hits disjoint.
        real, imag = -A[0], -A[1]
        for h, (u, v) in enumerate(a, -2):
            if (x+2*h) % d == 0:
                real += d*u
                imag += d*v
        return real, imag

    for p in (5, 7, 11):
        for j in (1, 2, 3):
            q = p**j
            real = imag = 0
            for x in range(q):
                u, v = centered(x, p)
                s, t = centered(x, q)
                real += u*s+v*t
                imag += v*s-u*t
            assert (real, imag) == (q*(p*energy-sq_total), 0)


def central_window(n: int) -> range:
    first = n//3+1
    last = (2*n-1)//3
    assert 3*(first-1) <= n < 3*first
    assert 3*last < 2*n <= 3*(last+1)
    return range(first, last+1)


def check_pointwise_failures() -> None:
    for j in (2, 5, 10, 25, 50, 500):
        n = 2**(2*j)
        b = n//2
        y = math.isqrt(n+2)
        assert b in central_window(n)
        # All nonzero Mangoldt terms are powers of 2.
        count = sum(2**a <= y for a in range(1, 2*j-1))
        assert Fraction(count, 2*j) == Fraction(1, 2)
        assert 2 <= math.isqrt(n)
    for p in (101, 1009, 10007):
        assert all(p % t for t in range(2, math.isqrt(p)+1))
        n = p*p-1
        b = p*((p-1)//2)
        assert n-b in central_window(n)
        assert math.isqrt(n) < p <= math.isqrt(n+2) < b
        # Every prime power in b is at most p, so the actual sum is log b.
        assert math.log(b)/math.log(n) - (1-math.log(p)/math.log(n)) > .4


def suite4_adjacent_discontinuity_and_linear_floor() -> None:
    """Finite CRT checks and ten-neighbor fits in the strict central window."""
    check_crt()
    check_pointwise_failures()
    expected = {20_000: 0.12045616515034759, 100_000: 0.12197755030412323,
                300_000: 0.1224600927123532}
    r2_history = []
    for N in (20000, 100000, 300000):
        L = math.log(N)
        Hmax = 30
        # Here the cutoffs for the 10-neighbor fit and |h|<=30 coincide.
        Y = math.isqrt(N+2*Hmax)
        assert Y == math.isqrt(N+2*5)
        window = central_window(N)
        assert Y < N-2*Hmax-window[-1] and N+2*Hmax-window[0] < N
        Z, _ = compute_Z(N, Y)
        Ilen = len(window)
        if N == 300000:
            assert Ilen == 99_999 and window[-1] == 199_999
        W0 = [Z[N-n] for n in window]
        mean0 = sum(W0) / Ilen
        var0 = sum((x - mean0) ** 2 for x in W0) / Ilen
        assert 0.118 < var0 < 0.128, f"var(W0)={var0} out of range at N={N}"

        # Use positive and negative shifts on the same window.
        diffs = []
        for h in (-30, -15, -3, -2, -1, 1, 2, 3, 15, 30):
            Wh = [Z[N+2*h-n] for n in window]
            diff2 = sum((Wh[i] - W0[i]) ** 2 for i in range(Ilen)) / Ilen
            assert 0.21 < diff2 < 0.265, f"diff2={diff2} out of range at N={N}, h={h}"
            diffs.append(diff2)

        # Optimal linear regression from 10 neighbors 0 < |h| <= 5
        hs = [h for h in range(-5, 6) if h != 0]
        k = len(hs)
        Wsc = []
        for h in hs:
            wh = [Z[N+2*h-n] for n in window]
            mh = sum(wh) / Ilen
            Wsc.append([x - mh for x in wh])
        W0c = [x - mean0 for x in W0]
        C = [[sum(Wsc[p][i] * Wsc[q][i] for i in range(Ilen)) / Ilen for q in range(k)] for p in range(k)]
        r = [sum(Wsc[p][i] * W0c[i] for i in range(Ilen)) / Ilen for p in range(k)]
        A = [C[i][:] + [r[i]] for i in range(k)]
        for i in range(k):
            piv = max(range(i, k), key=lambda row: abs(A[row][i]))
            A[i], A[piv] = A[piv], A[i]
            for j in range(i + 1, k):
                fac = A[j][i] / A[i][i]
                for col in range(i, k + 1):
                    A[j][col] -= fac * A[i][col]
        coef = [0.0] * k
        for i in range(k - 1, -1, -1):
            coef[i] = (A[i][k] - sum(A[i][j] * coef[j] for j in range(i + 1, k))) / A[i][i]
        mse = var0 - sum(coef[i] * r[i] for i in range(k))
        r2 = (var0 - mse) / var0
        r2_history.append((N, var0, mse, r2))
        assert abs(mse-expected[N]) < 1e-12, f"unexpected MSE {mse} for N={N}"
        print(f"  N={N}, points={Ilen}, var={var0:.12f}, MSE10={mse:.12f}, "
              f"R^2={r2:.8f}, sampled differences=[{min(diffs):.6f},{max(diffs):.6f}]")

    # This monotonicity is only a comparison of the three chosen samples.
    assert r2_history[0][3] > r2_history[1][3] > r2_history[2][3] and r2_history[2][3] < 0.004

    # Independent cross-check via large prime factor P^+(m) > sqrt(N) at N=100000
    N = 100000
    L = math.log(N)
    Y = math.isqrt(N)
    is_p_full = sieve_primes(N)
    window = central_window(N)
    Ilen = len(window)
    big_p = [0.0] * (N + 1)
    for p in range(Y + 1, N + 1):
        if is_p_full[p]:
            val = math.log(p) / L
            for m in range(p, N + 1, p):
                big_p[m] = val
    xs = [big_p[N-n] for n in window]
    ex = sum(xs) / Ilen
    ex2 = sum(x * x for x in xs) / Ilen
    varx = ex2 - ex * ex
    assert abs(ex - 0.5) < 0.05 and abs(ex2 - 0.375) < 0.05 and abs(varx - 0.125) < 0.01
    Z, _ = compute_Z(N, Y)
    errors = [abs(Z[N-n]-(1-x)) for n,x in zip(window,xs)]
    assert max(errors) > 0.5
    assert abs(varx-0.12654723418247601) < 1e-12
    print(
        f"[Suite 4 PASS] Exact CRT checks, strict intervals, 10-neighbor fits. "
        f"At N=100000, P^+ proxy var={varx:.8f}, largest pointwise error={max(errors):.8f}.",
        flush=True,
    )


def suite5_three_step_zero_path_trap() -> None:
    """Check masked zero paths, distinguishing truncated from full reflections."""
    # N=10, a=c=1, start at 1. The unmasked first step exits [1,9].
    y = 10+2-1
    z = 10+4-y
    assert y == 11 and 10+2-z == 9
    # Test 1: True odd N=101 (r_P(101)=0) and Test 2: A_del(210) (even N=210, 1 prime deleted per GP)
    is_p = sieve_primes(400)
    cases = [
        ("odd N=101", 101, {p for p in range(2, 300) if is_p[p]}),
    ]
    # Build A_del(210): delete smaller prime from each Goldbach pair of 210
    p210 = {p for p in range(2, 300) if is_p[p]}
    adel210 = set(p210)
    for p in range(2, 106):
        if p in adel210 and (210 - p) in adel210:
            adel210.remove(p)
    cases.append(("A_del(210)", 210, adel210))

    for label, N, Fset in cases:
        # Confirm r_F(N) == 0
        assert sum(1 for n in Fset if (N - n) in Fset) == 0
        # Confirm non-central A_a are non-empty for small shifts a in {-3,-2,-1,1,2,3}
        nonempty = 0
        for a in (-3, -2, -1, 1, 2, 3):
            cnt = sum(1 for n in Fset if (N + 2 * a - n) in Fset)
            if cnt > 0:
                nonempty += 1
        expected_min = 3 if N % 2 == 1 else 5
        assert nonempty >= expected_min, f"{label}: expected >= {expected_min} non-central shifts, got {nonempty}"
        # a,c in [-4,4]. Only a+c != 0 is required for their sum.
        total_paths = 0
        tested = 0
        for a in range(-4, 5):
            for c in range(-4, 5):
                if a == 0 or c == 0 or a + c == 0:
                    continue
                tested += 1
                for n in Fset:
                    n1 = N + 2 * c - n
                    if n1 not in Fset:
                        continue
                    n2 = N + 2 * (a + c) - n1  # = n + 2a
                    if n2 not in Fset:
                        continue
                    n3 = N + 2 * a - n2  # = N - n
                    if n3 in Fset:
                        total_paths += 1
        assert tested == 56
        assert total_paths == 0, f"{label}: expected 0 three-step paths, got {total_paths}"
        print(f"  {label}: {tested} shift pairs, {nonempty}/6 nonempty sample shifts, zero paths.")
    print("[Suite 5 PASS] Truncation example and masked zero paths.", flush=True)


def main() -> None:
    suite1_rank_bound()
    suite2_short_divisor_operator_and_perturbation()
    suite3_chebyshev_filter()
    suite4_adjacent_discontinuity_and_linear_floor()
    suite5_three_step_zero_path_trap()
    print("All IP-40 checks passed (5/5 suites, 0 errors).", flush=True)


if __name__ == "__main__":
    main()
