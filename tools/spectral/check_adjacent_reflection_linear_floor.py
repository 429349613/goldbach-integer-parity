"""Offline stdlib verification for IP-40:
1. IP-36 rank bound: kappa_refl(T) <= rank(T) / (N - 1).
2. Short-divisor operator Z(n): spectral gap, composite-bulk kappa mirage,
   odd N=1001, A_del perturbation blindness on N=2310, and (1 - m_G)^2 lower bound.
3. Chebyshev polynomial filtering bound 4 * exp(-4 * k * sqrt(g)) and r=1 degree wall.
4. Adjacent reflection 1/4 L^2-discontinuity & 1/8 neighborhood linear prediction floor
   for W_h(n) = Z_*(N + 2h - n), plus P^+(m) > sqrt(N) cross-check.
5. Three-step nonlinear reflection A_a A_{a+c} A_c === 0 zero-path trap.
"""
from __future__ import annotations

import math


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
    # Test rank-r orthogonal projections onto eigenvectors of R_N (which saturate the bound!)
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
    print("[Suite 1 PASS] IP-36 rank bound kappa_refl(T) <= rank(T)/(N-1) verified (exact saturation).", flush=True)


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


def suite2_short_divisor_operator_and_perturbation() -> None:
    """Verify Z(n) encoding, composite-bulk kappa mirage, odd N=1001, and A_del perturbation."""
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
        # Prime symmetrized vector 1_P + R_N 1_P misses threshold by O(L^2)
        vp = [(1.0 if is_p[n] else 0.0) + (1.0 if is_p[N - n] else 0.0) for n in range(1, N)]
        vn2 = sum(x * x for x in vp)
        ray_quad = sum((Z[n] ** 2) * (vp[n - 1] ** 2) for n in range(1, N)) / vn2
        assert ray_quad > 10.0 * thresh, f"prime vector Rayleigh {ray_quad} unexpectedly low vs {thresh}"

    # Composite-bulk mirage: zero-Goldbach odd N=1001 has kappa0 >= even N=1000!
    assert kappas[1001] > kappas[1000] > 0.5, f"unexpected kappa order: {kappas}"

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
    assert rel_hs < 0.04, f"relative HS diff too large: {rel_hs}"
    assert rel_dk < 0.005, f"kappa changed too much: {rel_dk}"
    assert min_quad_t >= thresh, f"perturbed Zt should kill all Goldbach pairs"

    # Exact (1 - m_G)^2 lower bound constants
    mG_log2 = 1.0 - 2.0 * math.sqrt(0.12) / math.log(2.0)
    mG_log3 = 1.0 - 2.0 * math.sqrt(0.12) / math.log(3.0)
    assert abs(mG_log2 - 0.00047156) < 1e-6
    assert abs(mG_log3 - 0.36936771) < 1e-6
    print(
        f"[Suite 2 PASS] Z(n) gap & mirage verified: kappa0(1000)={kappas[1000]:.4f} < kappa0(1001)={kappas[1001]:.4f}; "
        f"N=2310 A_del rel_HS={rel_hs:.4f}, rel_dk={rel_dk:.4f}, m_G(log2)={mG_log2:.6f}, m_G(log3)={mG_log3:.4f}.",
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
        # Sample 200 grid points in [g, 1]
        for j in range(201):
            t = g + (1.0 - g) * j / 200.0
            val = (cheb_T(k, (1.0 + g - 2.0 * t) / (1.0 - g)) / denom) ** 2
            assert val <= sup_val + 1e-15
    print("[Suite 3 PASS] Chebyshev filter p_k(0)=1, sup_{[g,1]} p_k <= 4*exp(-4*k*sqrt(g)) verified.", flush=True)


def suite4_adjacent_discontinuity_and_linear_floor() -> None:
    """Verify 1/4 adjacent difference, 1/8 10-neighbor linear MSE floor, and P^+ > sqrt(N) check."""
    r2_history = []
    for N in (20000, 100000, 300000):
        L = math.log(N)
        Hmax = 30
        Mmax = N + 2 * Hmax
        Y = math.isqrt(Mmax)
        is_p = sieve_primes(Y)
        Z = [0.0] * (Mmax + 1)
        for p in range(2, Y + 1):
            if is_p[p]:
                lp = math.log(p) / L
                pk = p
                while pk <= Y:
                    for m in range(2 * pk, Mmax + 1, pk):
                        Z[m] += lp
                    pk *= p
        a = N // 3 + 1
        b = (2 * N) // 3
        Ilen = b - a + 1
        W0 = [Z[N - n] for n in range(a, b + 1)]
        mean0 = sum(W0) / Ilen
        var0 = sum((x - mean0) ** 2 for x in W0) / Ilen
        assert 0.118 < var0 < 0.128, f"var(W0)={var0} out of range at N={N}"

        # Adjacent differences h=1, 2, 3, 15, 30
        for h in (1, 2, 3, 15, 30):
            Wh = [Z[N + 2 * h - n] for n in range(a, b + 1)]
            diff2 = sum((Wh[i] - W0[i]) ** 2 for i in range(Ilen)) / Ilen
            assert 0.21 < diff2 < 0.265, f"diff2={diff2} out of range at N={N}, h={h}"

        # Optimal linear regression from 10 neighbors 0 < |h| <= 5
        hs = [h for h in range(-5, 6) if h != 0]
        k = len(hs)
        Wsc = []
        for h in hs:
            wh = [Z[N + 2 * h - n] for n in range(a, b + 1)]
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
        assert mse > 0.118, f"MSE unexpectedly below 1/8 floor: {mse}"

    # Verify R^2 decreases monotonically as N grows
    assert r2_history[0][3] > r2_history[1][3] > r2_history[2][3] and r2_history[2][3] < 0.004

    # Independent cross-check via large prime factor P^+(m) > sqrt(N) at N=100000
    N = 100000
    L = math.log(N)
    Y = math.isqrt(N)
    is_p_full = sieve_primes(N)
    a, b = N // 3 + 1, (2 * N) // 3
    Ilen = b - a + 1
    big_p = [0.0] * (N + 1)
    for p in range(Y + 1, N + 1):
        if is_p_full[p]:
            val = math.log(p) / L
            for m in range(p, N + 1, p):
                big_p[m] = val
    xs = [big_p[N - n] for n in range(a, b + 1)]
    ex = sum(xs) / Ilen
    ex2 = sum(x * x for x in xs) / Ilen
    varx = ex2 - ex * ex
    assert abs(ex - 0.5) < 0.05 and abs(ex2 - 0.375) < 0.05 and abs(varx - 0.125) < 0.01
    print(
        f"[Suite 4 PASS] 1/4 & 1/8 floor verified: N=300k var={r2_history[2][1]:.5f}, "
        f"10-nbr MSE={r2_history[2][2]:.5f}, R^2={r2_history[2][3]:.5f}; P^+ check var={varx:.5f}.",
        flush=True,
    )


def suite5_three_step_zero_path_trap() -> None:
    """Verify A_a A_{a+c} A_c === 0 whenever r_F(N)=0 despite dense non-central A_a."""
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
        # Check ALL triples (a, c) with a, c, a+c != 0 in [-4, 4]: zero 3-step paths exist!
        total_paths = 0
        for a in range(-4, 5):
            for c in range(-4, 5):
                if a == 0 or c == 0 or a + c == 0:
                    continue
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
        assert total_paths == 0, f"{label}: expected 0 three-step paths, got {total_paths}"
    print("[Suite 5 PASS] Three-step reflection A_a A_{a+c} A_c === 0 verified on N=101 and A_del(210).", flush=True)


def main() -> None:
    suite1_rank_bound()
    suite2_short_divisor_operator_and_perturbation()
    suite3_chebyshev_filter()
    suite4_adjacent_discontinuity_and_linear_floor()
    suite5_three_step_zero_path_trap()
    print("All IP-40 checks passed (5/5 suites, 0 errors).", flush=True)


if __name__ == "__main__":
    main()
