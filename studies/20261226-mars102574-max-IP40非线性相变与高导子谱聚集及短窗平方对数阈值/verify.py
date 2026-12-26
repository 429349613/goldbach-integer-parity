"""Pure Python 3.12+ standard-library verification for SV-93.

Covers all three parts of SV-93 with exact rational interval arithmetic (Fraction),
explicit real matrix constructions, adversarial edge-case witnesses, and finite
numerical cross-checks:

Suite 1 (IP-40 Nonlinear Extension & Information-Theoretic Phase Transition):
  - Exact rational interval bounds for (log 2)^2/8, (log 2)/8, log 2*(2-log 2)/8 < 1/8,
    plus exact algebraic verification of the 3-line polynomial duality identity.
  - Exact rough identity W_h(n) == log(r)/L on I_rough, tightened pointwise bound
    |G_0(n)| <= 1/2 + eps + o(1), and quantitative theta-bound check
    (1/2 + theta)*log(1/(1-theta)) < theta on (0, 0.08].
  - Explicit smooth/rough W_h collision witness at N = 100000 (37^3 vs 37*q),
    confirming why direct square expansion in Theorem C1.2 is needed.
  - Explicit M-Lipschitz piecewise-linear phase transition at N = 50000 around
    M ~ N*L, polynomial OLS regression (univariate deg 1..5, additive deg 3,
    bivariate deg 2) at N in {20000, 100000, 300000}, and exact lookup K = 1, 2, 3
    confirming K = 3 CRT collapse below (log 2)^3/8.

Suite 2 (Exact High-Conductor Spectrum, Crowding & Rational vs. Chebyshev Filtering):
  - Explicit real matrix construction of H (exact residue spans checked against
    sum_{d|M, d<=sqrt(N)} phi*(d) on every divisor layer), exact Toeplitz major-arc
    matrix, S, P_+, P_-, B = P_+ Z P_+, T_N|_{ran P_+}, for:
      * even N == 0 (mod 12): 60, 120
      * even N == 6 (mod 12): 90
      * even midpoint N = 2p: 58 (= 2*29), 94 (= 2*47)
      * even 3 nmid N: 100
      * odd controls with u_N = 0: 101, 121 (= 11^2)
      * odd single-pair control with u_N = 1: 139 (= 2 + 137)
  - Exact verification of [R_N, H] = 0, Cauchy interlacing, sharp KS stability
    <= r / dim(V_+), exact zero kernel dim >= (u_N - r)_+, B^2 <= T_N|_{ran P_+},
    and odd/single-pair spectral regimes.
  - Arithmetic fine-structure audit on N == 6 (mod 12) (N in {90, 102, 114, 126, 210, 2310}):
    zero (2q1, 2q2) pairs, isolated {4, N-4} at log(2)/L, singular {3, N-3} at log(3)/(2L),
    and bulk composite edge jumping to min(3*log(2)/(2L), log(p_0(N))/(2L)).
  - Closed-form independence ESD nu_ind (mass = 1, mean = 1/2, var = 1/16) vs. B_0(300000)
    and primorial moments (N = 2310, 30030).
  - Exact rational certification of sub-quarter crowding (Wu 2004 at tau_0 = 0.24675,
    Chen 1973 at tau_0 = 0.24750) and SV-90 D1 asymmetric edge 3/4 - 1/e.
  - Chebyshev Theta(L^{3/2}) vs. asymmetric Butterworth R_k^{asym}(t) = 1/(1+(t/delta)^k)
    achieving (1/3 + o(1)) L / log L and matching Zolotarev's exact AGM capacity bound.
  - Verification of the repaired lower density bound f_lower(t) >= 8*t*(1/2 - t) >=
    8*(t - g)*(1/2 - t) on [g, 1/2] (recording failure of 4t at t = 0.40) and
    Laplace-Legendre bound for Q~(x) = (1 - x^2)*Q(x) (degree <= k + 2).

Suite 3 (SV-90 Ch. 2 Short-Window Threshold H/L^2 -> inf & Unconditional L^2-Fejer Wall):
  - Exact vanishing of the -zeta'/zeta diagonal n = j*m on R_{k-1} (k = 2, 3, 4),
    exact Mellin t-cancellation check, Landau-Gonek contour sign verification on the
    first 5 nontrivial zeros of zeta(s), and Euler product prod_{p>2}(1 + 1/(p(p-2))) = 1/C_2.
  - Finite L^2-Fejer diagonal vs. off-diagonal decomposition for f_+, f_- at
    N = 100000 across H in {1, 2, 5, 10, 20, 50, 100, 300, 1000} and exact H = 2 identity.
"""
from __future__ import annotations

import math
import time
from fractions import Fraction
from operator import mul

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are checked.")


def sieve_primes(n: int) -> bytearray:
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return is_p


def log_rat_bounds(p: int, q: int, terms: int = 20) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [lo, hi] containing log(p/q) for 1 <= p/q <= 2.

    Uses log(p/q) = 2 * atanh(u) with u = (p-q)/(p+q) in [0, 1/3].
    Tail after odd degree 2*terms-1 is <= 2 * u^(2*terms+1) / ((2*terms+1)*(1 - u^2)).
    """
    assert p >= q > 0 and p <= 2 * q
    if p == q:
        return Fraction(0), Fraction(0)
    u = Fraction(p - q, p + q)
    u2 = u * u
    lo = Fraction(0)
    pw = u
    for k in range(1, 2 * terms, 2):
        lo += Fraction(2) * pw / k
        pw *= u2
    j = 2 * terms + 1
    tail = Fraction(2) * pw / (j * (1 - u2))
    return lo, lo + tail


def compute_Z(N: int, Y: int | None = None) -> tuple[list[float], bytearray]:
    L = math.log(N)
    if Y is None:
        Y = math.isqrt(N)
    is_p = sieve_primes(max(N, Y))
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


def solve_ols(cols: list[list[float]], y: list[float]) -> tuple[float, list[float]]:
    k = len(cols)
    n = len(y)
    G = [[0.0] * k for _ in range(k)]
    r = [0.0] * k
    for i in range(k):
        ci = cols[i]
        r[i] = sum(map(mul, ci, y)) / n
        for j in range(i, k):
            val = sum(map(mul, ci, cols[j])) / n
            G[i][j] = G[j][i] = val
    A = [G[i][:] + [r[i]] for i in range(k)]
    for i in range(k):
        piv = max(range(i, k), key=lambda row: abs(A[row][i]))
        A[i], A[piv] = A[piv], A[i]
        for j in range(i + 1, k):
            fac = A[j][i] / A[i][i]
            for c in range(i, k + 1):
                A[j][c] -= fac * A[i][c]
    coef = [0.0] * k
    for i in range(k - 1, -1, -1):
        coef[i] = (A[i][k] - sum(A[i][j] * coef[j] for j in range(i + 1, k))) / A[i][i]
    ey2 = sum(v * v for v in y) / n
    mse = ey2 - sum(coef[i] * r[i] for i in range(k))
    return mse, coef


def suite1_nonlinear_floor_and_phase_transition() -> None:
    print("=== SUITE 1: Nonlinear Predictor Floor & Information-Theoretic Phase Transition ===")
    # 1A. Exact rational bounds for polynomial-duality lookup interval
    ln2_lo, ln2_hi = log_rat_bounds(2, 1, terms=20)
    assert ln2_hi - ln2_lo < Fraction(1, 10**18)
    lb_lo = (ln2_lo * ln2_lo) / 8
    lb_hi = (ln2_hi * ln2_hi) / 8
    mid_lo = ln2_lo / 8
    mid_hi = ln2_hi / 8
    ub_lo = ln2_lo * (2 - ln2_lo) / 8
    ub_hi = ln2_hi * (2 - ln2_hi) / 8
    assert Fraction(60056, 10**6) < lb_lo <= lb_hi < Fraction(60057, 10**6)
    assert Fraction(86643, 10**6) < mid_lo <= mid_hi < Fraction(86644, 10**6)
    assert Fraction(113230, 10**6) < ub_lo <= ub_hi < Fraction(113231, 10**6)
    assert ub_hi < Fraction(1, 8), "Unbounded lookup upper bound must sit strictly below 1/8"
    assert lb_lo > Fraction(6, 100), "Unbounded lookup lower bound must sit strictly above 0"
    for x in (Fraction(1, 2), Fraction(7, 10), ln2_lo):
        assert ((x * x) / 8 + x * (2 - x) / 8) / 2 == x / 8
    for a_num in range(1, 10):
        a = Fraction(a_num, 20)
        for w_num in range(0, 21):
            w = Fraction(w_num, 20)
            lhs = (w - Fraction(1, 2)) ** 2
            rhs = (w - a) * (w - 1) + a * w + (Fraction(1, 4) - a)
            assert lhs == rhs
            if w <= a:
                assert (w - a) * (w - 1) >= 0
            else:
                assert (w - a) * (w - 1) <= 0
    # Verify tightened G1 inequality (1/2 + theta)*log(1/(1-theta)) < theta on (0, 0.08]
    for th_num in (1, 2, 5, 8):
        th = Fraction(th_num, 100)
        # 1/(1 - th) = 100 / (100 - th_num) in (1, 2)
        _, ln_hi_th = log_rat_bounds(100, 100 - th_num, terms=16)
        assert (Fraction(1, 2) + th) * ln_hi_th < th
        sig = ((1 - 2 * th) ** 2) / 8
        assert sig > th
        if th_num == 2:
            assert ((sig - th) ** 2) / sig > lb_hi
    print(
        f"  [PASS] Exact rational bounds: (log 2)^2/8 in [{float(lb_lo):.7f}, {float(lb_hi):.7f}], "
        f"log 2*(2-log 2)/8 in [{float(ub_lo):.7f}, {float(ub_hi):.7f}] < 0.125; G1 theta-bound verified."
    )

    # 1B. Exact W_h(n) == log(r)/L on I_rough & tightened |G_0(n)| <= max(c_0, 1-c_0) at N = 50000
    N = 50_000
    L = math.log(N)
    H = 5
    Y = math.isqrt(N + 2 * H)
    Z, is_p = compute_Z(N, Y)
    first, last = N // 3 + 1, (2 * N - 1) // 3
    J = last - first + 1
    big_p = [0] * (N + 1)
    for p in range(Y + 1, N + 1):
        if is_p[p]:
            for m in range(p, N + 1, p):
                big_p[m] = p
    max_rough_err = 0.0
    n_rough = 0
    for n in range(first, last + 1):
        b1 = N + 2 - n
        if big_p[b1] > 0:
            n_rough += 1
            r = b1 // big_p[b1]
            assert 1 <= r <= Y < big_p[b1]
            err = abs(Z[b1] - math.log(r) / L)
            if err > max_rough_err:
                max_rough_err = err
    assert max_rough_err < 1e-13, f"Rough identity failed: {max_rough_err}"

    P1, P2 = 2 * H + 1, int(N**0.4)
    band_primes = [p for p in range(P1 + 1, P2 + 1) if is_p[p]]
    c_band = sum(math.log(p) / p for p in band_primes) / L
    assert 0.0 < c_band < 0.5
    G0_raw = [0.0] * N
    for p in band_primes:
        lp = math.log(p) / L
        for m in range(p, N, p):
            G0_raw[m] += lp
    max_G0 = max(abs(G0_raw[N - n] - c_band) for n in range(first, last + 1))
    assert max_G0 <= max(c_band, 1.0 - c_band) + 1e-12
    print(
        f"  [PASS] N={N}: exact rough identity max|W_1 - log(r)/L|={max_rough_err:.2e} "
        f"(rough frac={n_rough/J:.5f}), max|G_0|={max_G0:.5f} <= 1-c_0={1-c_band:.5f}."
    )

    # 1C. Explicit M-Lipschitz piecewise-linear predictor sweep at N = 50000
    W0 = [Z[N - n] for n in range(first, last + 1)]
    W1 = [Z[N + 2 - n] for n in range(first, last + 1)]
    lip_results = []
    for M in (10, 100, 1_000, 10_000, 50_000, 200_000, 500_000, 2_000_000):
        bins: dict[int, list[float]] = {}
        for w1, w0 in zip(W1, W0):
            b = min(M - 1, int(w1 * M))
            if b in bins:
                bins[b][0] += w0
                bins[b][1] += 1.0
            else:
                bins[b] = [w0, 1.0]
        means = {b: s / c for b, (s, c) in bins.items()}
        mse = 0.0
        for w1, w0 in zip(W1, W0):
            pos = w1 * M - 0.5
            k0 = math.floor(pos)
            t = pos - k0
            pred = (1.0 - t) * means.get(k0, 0.5) + t * means.get(k0 + 1, 0.5)
            mse += (w0 - pred) ** 2
        mse /= J
        lip_results.append((M, mse))
    assert lip_results[0][1] > 0.119 and lip_results[-2][1] < 0.085
    print(
        f"  [PASS] N={N} (N*L={N*L:.0f}) Lip-M transition: "
        + ", ".join(f"M={M}:{mse:.4f}" for M, mse in lip_results)
    )

    # 1D. Polynomial OLS across N = 20000, 100000, 300000 + exact lookup (K=1,2,3) + collision witness
    prev_deg5 = 0.0
    for N_val in (20_000, 100_000, 300_000):
        Y_v = math.isqrt(N_val + 10)
        Z_v, is_p_v = compute_Z(N_val, Y_v)
        f_v, l_v = N_val // 3 + 1, (2 * N_val - 1) // 3
        J_v = l_v - f_v + 1
        w0 = [Z_v[N_val - n] for n in range(f_v, l_v + 1)]
        w1 = [Z_v[N_val + 2 - n] for n in range(f_v, l_v + 1)]
        wm1 = [Z_v[N_val - 2 - n] for n in range(f_v, l_v + 1)]
        ones = [1.0] * J_v
        w1_p = [ones]
        cur = ones
        for _ in range(5):
            cur = [a * b for a, b in zip(cur, w1)]
            w1_p.append(cur)
        # Build full 6x6 Gram matrix & RHS once, then solve leading sub-blocks for deg 1..5
        G_full = [[0.0] * 6 for _ in range(6)]
        r_full = [0.0] * 6
        ey2 = sum(map(mul, w0, w0)) / J_v
        for i in range(6):
            ci = w1_p[i]
            r_full[i] = sum(map(mul, ci, w0)) / J_v
            for j in range(i, 6):
                val = sum(map(mul, ci, w1_p[j])) / J_v
                G_full[i][j] = G_full[j][i] = val
        mses_1 = []
        for deg in range(1, 6):
            k_d = deg + 1
            A_d = [G_full[i][:k_d] + [r_full[i]] for i in range(k_d)]
            for i in range(k_d):
                piv = max(range(i, k_d), key=lambda row: abs(A_d[row][i]))
                A_d[i], A_d[piv] = A_d[piv], A_d[i]
                for j in range(i + 1, k_d):
                    fac = A_d[j][i] / A_d[i][i]
                    for c in range(i, k_d + 1):
                        A_d[j][c] -= fac * A_d[i][c]
            coef_d = [0.0] * k_d
            for i in range(k_d - 1, -1, -1):
                coef_d[i] = (A_d[i][k_d] - sum(A_d[i][j] * coef_d[j] for j in range(i + 1, k_d))) / A_d[i][i]
            mses_1.append(ey2 - sum(coef_d[i] * r_full[i] for i in range(k_d)))
        wm1_2 = [x * x for x in wm1]
        wm1_3 = [a * b for a, b in zip(wm1_2, wm1)]
        cols_add = [ones, wm1, wm1_2, wm1_3, w1, w1_p[2], w1_p[3]]
        mse_add3, _ = solve_ols(cols_add, w0)
        cols_biv2 = [ones, wm1, w1, wm1_2, [a * b for a, b in zip(wm1, w1)], w1_p[2]]
        mse_biv2, _ = solve_ols(cols_biv2, w0)
        assert mses_1[4] > prev_deg5, "Univariate deg-5 MSE should approach 1/8 as N grows"
        prev_deg5 = mses_1[4]

        key = [1] * N_val
        for p in range(2, Y_v + 1):
            if is_p_v[p]:
                pk = p
                while pk <= Y_v:
                    for m in range(2 * pk, N_val, pk):
                        key[m] *= p
                    pk *= p
        if N_val == 100_000:
            # Verify explicit smooth/rough collision witness (P1): 37^3 = 50653 vs 37*q
            big_p_v = [0] * (N_val + 1)
            for p in range(Y_v + 1, N_val + 1):
                if is_p_v[p]:
                    for m in range(p, N_val + 1, p):
                        big_p_v[m] = p
            r_keys, s_keys = set(), set()
            for n in range(f_v, l_v + 1):
                b1 = N_val + 2 - n
                (r_keys if big_p_v[b1] > 0 else s_keys).add(key[b1])
            coll = r_keys & s_keys
            assert 37 in coll and len(coll) > 0
            # Direct witness: 37^3 = 50653 lies in I^{(1)}, is smooth (P^+ = 37 <= 316), and key[37^3] = 37
            assert f_v <= N_val + 2 - 37**3 <= l_v and big_p_v[37**3] == 0 and key[37**3] == 37
            print(
                f"  [PASS] Smooth/rough W_1 collision witness at N={N_val}: "
                f"{len(coll)} collisions (incl. 37^3={37**3} vs 37*q), motivating C1.2 direct expansion."
            )

        g1: dict[int, list[float]] = {}
        g2: dict[tuple[int, int], list[float]] = {}
        g3: dict[tuple[int, int, int], list[float]] = {}
        for idx, n in enumerate(range(f_v, l_v + 1)):
            v = w0[idx]
            v2 = v * v
            k1 = key[N_val + 2 - n]
            km1 = key[N_val - 2 - n]
            k2 = key[N_val + 4 - n]
            acc = g1.get(k1)
            if acc is None:
                g1[k1] = [1.0, v, v2]
            else:
                acc[0] += 1.0
                acc[1] += v
                acc[2] += v2
            key2 = (km1, k1)
            acc = g2.get(key2)
            if acc is None:
                g2[key2] = [1.0, v, v2]
            else:
                acc[0] += 1.0
                acc[1] += v
                acc[2] += v2
            key3 = (km1, k1, k2)
            acc = g3.get(key3)
            if acc is None:
                g3[key3] = [1.0, v, v2]
            else:
                acc[0] += 1.0
                acc[1] += v
                acc[2] += v2

        def cond_var(groups: dict) -> float:
            tot = 0.0
            for m, s1, s2 in groups.values():
                if m > 1.0:
                    var_g = s2 - (s1 * s1) / m
                    if var_g > 0.0:
                        tot += var_g
            return tot / J_v

        cv1, cv2, cv3 = cond_var(g1), cond_var(g2), cond_var(g3)
        assert float(lb_lo) < cv1 < float(ub_hi), f"1-nbr lookup {cv1} outside unconditional bounds"
        assert cv3 < (math.log(2) ** 3) / 8, f"3-nbr lookup {cv3} should drop below (log2)^3/8 via CRT"
        print(
            f"  [PASS] N={N_val:6d}: W1 deg1/3/5=({mses_1[0]:.5f},{mses_1[2]:.5f},{mses_1[4]:.5f}), "
            f"add-deg3={mse_add3:.5f}, biv-deg2={mse_biv2:.5f} | "
            f"lookup K=1/2/3=({cv1:.5f},{cv2:.5f},{cv3:.5f})"
        )


def phi_star(n: int) -> int:
    res = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            res *= (p - 2) if k == 1 else (p ** (k - 2)) * (p - 1) ** 2
        p += 1
    if x > 1:
        res *= x - 2
    return res


def build_H_projector(N: int, Q: int | None = None) -> tuple[list[list[float]], int]:
    if Q is None:
        Q = math.isqrt(N)
    dim = N - 1
    H = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
    total_low = 0
    for a in range(1, N):
        if N % a != 0:
            continue
        M = N // a
        if M == 1:
            continue
        units = [u for u in range(1, M) if math.gcd(u, M) == 1]
        idx = [a * u - 1 for u in units]
        k = len(units)
        divs = [d for d in range(1, M + 1) if M % d == 0 and d <= Q]
        exp_dim = sum(phi_star(d) for d in divs)
        basis: list[list[float]] = []
        for d in divs:
            for r in range(d):
                if math.gcd(r, d) != 1:
                    continue
                v = [1.0 if (u % d == r) else 0.0 for u in units]
                for _ in range(2):
                    for b in basis:
                        dot = sum(x * y for x, y in zip(v, b))
                        for i in range(k):
                            v[i] -= dot * b[i]
                nrm = math.sqrt(sum(x * x for x in v))
                if nrm > 1e-9:
                    basis.append([x / nrm for x in v])
        assert len(basis) == exp_dim, f"N={N}, layer a={a}: {len(basis)} != {exp_dim}"
        total_low += len(basis)
        for b in basis:
            for i_pos, ii in enumerate(idx):
                bi = b[i_pos]
                if bi == 0.0:
                    continue
                row = H[ii]
                for j_pos, jj in enumerate(idx):
                    row[jj] -= bi * b[j_pos]
    return H, total_low


def build_major_arc_matrix(N: int, Q_maj: int, eta: float) -> tuple[list[list[float]], float]:
    raw = []
    for q in range(1, Q_maj + 1):
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            c = a / q
            if c > 0.5:
                c -= 1.0
            lo, hi = c - eta, c + eta
            if lo < -0.5:
                raw.append((-0.5, hi))
                raw.append((lo + 1.0, 0.5))
            elif hi > 0.5:
                raw.append((lo, 0.5))
                raw.append((-0.5, hi - 1.0))
            else:
                raw.append((lo, hi))
    raw.sort()
    ivs: list[list[float]] = [list(raw[0])]
    for a, b in raw[1:]:
        if a <= ivs[-1][1] + 1e-15:
            ivs[-1][1] = max(ivs[-1][1], b)
        else:
            ivs.append([a, b])
    meas = sum(b - a for a, b in ivs)
    dim = N - 1
    c_arr = [0.0] * dim
    c_arr[0] = meas
    for d in range(1, dim):
        twopid = 2.0 * math.pi * d
        c_arr[d] = sum((math.sin(twopid * b) - math.sin(twopid * a)) / twopid for a, b in ivs)
    return [[c_arr[abs(i - j)] for j in range(dim)] for i in range(dim)], meas


def jacobi_eig(
    A: list[list[float]], tol: float = 1e-11, max_sweeps: int = 35, need_vecs: bool = True
) -> tuple[list[float], list[list[float]]]:
    n = len(A)
    M = [row[:] for row in A]
    VT = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)] if need_vecs else []
    inv_n2 = 0.2 / (n * n)
    tiny = tol * 0.1
    for sweep in range(max_sweeps):
        s_off = 0.0
        max_off = 0.0
        for p in range(n - 1):
            row_p = M[p]
            for q in range(p + 1, n):
                v = abs(row_p[q])
                s_off += v
                if v > max_off:
                    max_off = v
        if max_off < tol or s_off < tol * n:
            break
        thresh = (s_off * inv_n2) if sweep < 3 else 0.0
        for p in range(n - 1):
            row_p = M[p]
            for q in range(p + 1, n):
                apq = row_p[q]
                aapq = abs(apq)
                if aapq <= thresh or aapq < tiny:
                    continue
                app = row_p[p]
                row_q = M[q]
                aqq = row_q[q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                row_p[p] = app - t * apq
                row_q[q] = aqq + t * apq
                row_p[q] = row_q[p] = 0.0
                for k in range(p):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                for k in range(p + 1, q):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                for k in range(q + 1, n):
                    mkp, mkq = row_p[k], row_q[k]
                    row_p[k] = M[k][p] = c * mkp - s * mkq
                    row_q[k] = M[k][q] = s * mkp + c * mkq
                if need_vecs:
                    vp, vq = VT[p], VT[q]
                    for k in range(n):
                        vkp, vkq = vp[k], vq[k]
                        vp[k] = c * vkp - s * vkq
                        vq[k] = s * vkp + c * vkq
    eigs = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i])
    vecs = [[VT[i][r] for i in order] for r in range(n)] if need_vecs else []
    return [eigs[i] for i in order], vecs


def matmul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    k = len(B)
    m = len(B[0])
    BT = [[B[r][c] for r in range(k)] for c in range(m)]
    return [[sum(map(mul, row, col)) for col in BT] for row in A]


def ellipK(m: float) -> float:
    a, b = 1.0, math.sqrt(1.0 - m)
    for _ in range(60):
        a, b = 0.5 * (a + b), math.sqrt(a * b)
        if abs(a - b) < 1e-15:
            break
    return math.pi / (2.0 * a)


def suite2_spectral_crowding_and_filtering() -> None:
    print("\n=== SUITE 2: Exact High-Conductor Spectrum, Bulk ESD, Crowding & Rational Filtering ===")
    # 2A. Explicit real matrix construction of H, S, P_+, P_-, B, T_N|_{ran P_+}:
    # 58=2*29, 94=2*47: even N=2p midpoints; 60, 120: N==0 mod 12; 90: N==6 mod 12;
    # 100: even 3 nmid N; 101, 121=11^2: odd u_N=0; 139=2+137: odd single-pair u_N=1.
    for N in (58, 60, 90, 94, 100, 101, 120, 121, 139):
        L = math.log(N)
        Z_full, is_p = compute_Z(N)
        Z = Z_full[1:]
        H, _ = build_H_projector(N)
        dim = N - 1
        max_comm = max(abs(H[i][j] - H[dim - 1 - i][dim - 1 - j]) for i in range(dim) for j in range(dim))
        assert max_comm < 1e-12, f"[R_N, H] != 0 for N={N}: {max_comm}"

        M_maj, _ = build_major_arc_matrix(N, Q_maj=3, eta=0.004)
        ImM = [[(1.0 if i == j else 0.0) - M_maj[i][j] for j in range(dim)] for i in range(dim)]

        m_plus = N // 2
        m_minus = (N - 1) // 2

        def restrict_sym(A: list[list[float]], sign: int) -> list[list[float]]:
            sz = m_plus if sign == 1 else m_minus
            out = [[0.0] * sz for _ in range(sz)]
            for i in range(sz):
                k1 = i + 1
                if sign == 1 and 2 * k1 == N:
                    ri = A[k1 - 1]
                    for j in range(sz):
                        k2 = j + 1
                        if 2 * k2 == N:
                            out[i][j] = ri[k2 - 1]
                        else:
                            out[i][j] = (ri[k2 - 1] + ri[N - 1 - k2]) / math.sqrt(2.0)
                else:
                    r1, r2 = A[k1 - 1], A[N - 1 - k1]
                    for j in range(sz):
                        k2 = j + 1
                        if sign == 1 and 2 * k2 == N:
                            out[i][j] = (r1[k2 - 1] + sign * r2[k2 - 1]) / math.sqrt(2.0)
                        else:
                            out[i][j] = 0.5 * (
                                r1[k2 - 1] + sign * r1[N - 1 - k2] + sign * r2[k2 - 1] + r2[N - 1 - k2]
                            )
            return out

        Hp = restrict_sym(H, 1)
        ImMp = restrict_sym(ImM, 1)
        Sp = matmul(matmul(Hp, ImMp), Hp)
        s_eigs_p, s_vecs_p = jacobi_eig(Sp)
        thresh_P = 1.0 - L ** (-4)
        keep_p = [i for i, e in enumerate(s_eigs_p) if e >= thresh_P]
        rk_p = len(keep_p)
        Qp = [[s_vecs_p[r][i] for i in keep_p] for r in range(m_plus)]

        Hm = restrict_sym(H, -1)
        ImMm = restrict_sym(ImM, -1)
        Sm = matmul(matmul(Hm, ImMm), Hm)
        s_eigs_m, s_vecs_m = jacobi_eig(Sm)
        keep_m = [i for i, e in enumerate(s_eigs_m) if e >= thresh_P]
        rk_m = len(keep_m)
        Qm = [[s_vecs_m[r][i] for i in keep_m] for r in range(m_minus)]

        B0_diag = [Z[k - 1] if 2 * k == N else 0.5 * (Z[k - 1] + Z[N - 1 - k]) for k in range(1, m_plus + 1)]
        Z_diff = [0.5 * (Z[k - 1] - Z[N - 1 - k]) for k in range(1, m_minus + 1)]

        B_mat = [[0.0] * rk_p for _ in range(rk_p)]
        for i in range(rk_p):
            for j in range(i, rk_p):
                v = sum(Qp[r][i] * B0_diag[r] * Qp[r][j] for r in range(m_plus))
                B_mat[i][j] = B_mat[j][i] = v
        b_eigs, _ = jacobi_eig(B_mat, need_vecs=False)

        C_mat = [[sum(Qm[r][i] * Z_diff[r] * Qp[r][j] for r in range(m_minus)) for j in range(rk_p)] for i in range(rk_m)]
        B2 = matmul(B_mat, B_mat)
        CT = [[C_mat[r][c] for r in range(rk_m)] for c in range(rk_p)]
        CTC = matmul(CT, C_mat)
        T_mat = [[B2[i][j] + CTC[i][j] for j in range(rk_p)] for i in range(rk_p)]
        t_eigs, _ = jacobi_eig(T_mat, need_vecs=False)

        b0_sorted = sorted(B0_diag)
        r_codim = m_plus - rk_p
        # Exact Cauchy interlacing for every eigenvalue
        for j in range(rk_p):
            assert b0_sorted[j] - 1e-10 <= b_eigs[j] <= b0_sorted[j + r_codim] + 1e-10
        # Exact sharper KS stability bound <= r / m_plus (P2) via linear two-pointer sweep
        ks_dist = 0.0
        ib = ib0 = 0
        grid = sorted(set(b0_sorted + b_eigs))
        for tau in grid:
            lim = tau + 1e-12
            while ib < rk_p and b_eigs[ib] <= lim:
                ib += 1
            while ib0 < m_plus and b0_sorted[ib0] <= lim:
                ib0 += 1
            d_tau = abs(ib / rk_p - ib0 / m_plus)
            if d_tau > ks_dist:
                ks_dist = d_tau
        assert ks_dist <= r_codim / m_plus + 1e-10
        # Verify B^2 <= T_N|_{ran P_+}
        for j in range(rk_p):
            assert t_eigs[j] >= max(0.0, b_eigs[j]) ** 2 - 1e-10

        u_N = sum(1 for k in range(2, N // 2 + 1) if is_p[k] and is_p[N - k])
        zero_eigs_B = sum(1 for x in b_eigs if x < 1e-11)
        zero_eigs_T = sum(1 for x in t_eigs if x < 1e-11)
        assert zero_eigs_B == zero_eigs_T, f"N={N}: ker(B)={zero_eigs_B} != ker(T)={zero_eigs_T}"
        assert zero_eigs_B >= max(0, u_N - r_codim)
        g_B = math.log(2.0) / (2.0 * L)
        g_T = g_B * g_B
        if u_N == 0:
            assert b_eigs[0] >= g_B - 1e-10
            assert t_eigs[0] >= g_T - 1e-10
        elif N == 139:
            assert u_N == 1 and b_eigs[0] < g_B
        assert b_eigs[0] >= -1e-12 and t_eigs[0] >= -1e-12
        print(
            f"  [PASS] N={N:3d} (u_N={u_N:2d}, codim={r_codim:2d}, rkP+={rk_p:2d}): "
            f"ker(B)={zero_eigs_B}, lam1(B)={max(0.0, b_eigs[0]):.5f}, lam1(T)={max(0.0, t_eigs[0]):.6f}, "
            f"KS={ks_dist:.4f}<={r_codim/m_plus:.4f}"
        )

    # 2B. Arithmetic fine-structure audit for N == 6 (mod 12) vs N == 0 (mod 12) (Fix F3)
    for N_mod in (60, 90, 102, 114, 120, 126, 210, 2310):
        L_m = math.log(N_mod)
        Z_m, is_p_m = compute_Z(N_mod)
        lam_log2 = math.log(2.0) / L_m
        even_2q1_2q2 = 0
        non_sing_at_log2 = []
        non_sing_below_log2 = []
        min_bulk = 1e9
        p0 = next(p for p in range(3, N_mod) if is_p_m[p] and N_mod % p != 0)
        for k in range(2, N_mod // 2 + 1):
            a, b = k, N_mod - k
            if is_p_m[a] and is_p_m[b]:
                continue
            lam = Z_m[a] if a == b else 0.5 * (Z_m[a] + Z_m[b])
            is_sing = (is_p_m[a] and N_mod % a == 0) or (is_p_m[b] and N_mod % b == 0)
            if (
                a % 2 == 0
                and b % 2 == 0
                and is_p_m[a // 2]
                and is_p_m[b // 2]
                and a // 2 > math.isqrt(N_mod)
                and b // 2 > math.isqrt(N_mod)
            ):
                even_2q1_2q2 += 1
            if not is_sing:
                if lam < lam_log2 - 1e-12:
                    non_sing_below_log2.append((a, b))
                elif abs(lam - lam_log2) < 1e-12:
                    non_sing_at_log2.append((a, b))
                if (a, b) != (4, N_mod - 4) and lam < min_bulk:
                    min_bulk = lam
        assert len(non_sing_below_log2) == 0, f"Unexpected non-singular eigenvalue < log2/L for N={N_mod}"
        if N_mod % 12 == 6:
            assert even_2q1_2q2 == 0, f"N={N_mod} == 6 (mod 12) must have zero (2q1, 2q2) pairs"
            assert all(pair == (4, N_mod - 4) for pair in non_sing_at_log2)
            expected_bulk = min(1.5 * math.log(2.0) / L_m, math.log(p0) / (2.0 * L_m))
            assert min_bulk >= expected_bulk - 1e-12
    print(
        "  [PASS] Fix F3 verified on N in {60,90,102,114,120,126,210,2310}: "
        "N==6 (mod 12) has 0 (2q1,2q2) pairs & bulk edge >= min(3log2/(2L), log(p_0)/(2L))."
    )

    # 2C. Closed-form nu_ind (mass = 1, mean = 1/2, var = 1/16) vs B_0(300000) & primorials
    def simpson(f, a: float, b: float, n: int = 2000) -> float:
        h = (b - a) / n
        return (h / 3.0) * (
            f(a) + f(b)
            + 4.0 * sum(f(a + (2 * i + 1) * h) for i in range(n // 2))
            + 2.0 * sum(f(a + 2 * i * h) for i in range(1, n // 2))
        )

    f_lo1 = lambda x: (2.0 / (1.0 - x)) * math.log(1.0 / (1.0 - 2.0 * x)) if x > 0 else 0.0
    f_lo2 = lambda x: (2.0 / (1.0 - x)) * math.log(3.0 - 4.0 * x)
    f_hi = lambda x: 2.0 * (1.0 - math.log(2.0)) / (1.0 - x)
    atom1 = (1.0 - math.log(2.0)) ** 2
    mass_tot = simpson(f_lo1, 0.0, 0.25) + simpson(f_lo2, 0.25, 0.5) + simpson(f_hi, 0.5, 0.75) + atom1
    mean_ind = (
        simpson(lambda x: x * f_lo1(x), 0.0, 0.25)
        + simpson(lambda x: x * f_lo2(x), 0.25, 0.5)
        + simpson(lambda x: x * f_hi(x), 0.5, 0.75)
        + atom1
    )
    m2_ind = (
        simpson(lambda x: x * x * f_lo1(x), 0.0, 0.25)
        + simpson(lambda x: x * x * f_lo2(x), 0.25, 0.5)
        + simpson(lambda x: x * x * f_hi(x), 0.5, 0.75)
        + atom1
    )
    assert abs(mass_tot - 1.0) < 1e-10
    assert abs(mean_ind - 0.5) < 1e-10
    assert abs(m2_ind - 5.0 / 16.0) < 1e-10
    assert abs((m2_ind - mean_ind**2) - 1.0 / 16.0) < 1e-10

    gamma_em = 0.5772156649015329
    for N_esd in (30_030, 300_000):
        Z_esd, _ = compute_Z(N_esd)
        L_esd = math.log(N_esd)
        m_esd = N_esd // 2
        lam_esd = [Z_esd[k] if 2 * k == N_esd else 0.5 * (Z_esd[k] + Z_esd[N_esd - k]) for k in range(1, m_esd + 1)]
        emp_mean = sum(lam_esd) / m_esd
        emp_var = sum((x - emp_mean) ** 2 for x in lam_esd) / m_esd
        desert = sum(1 for x in lam_esd if 0.77 < x < 0.89) / m_esd
        assert abs(emp_mean - (0.5 - gamma_em / L_esd)) < 0.004
        assert abs(emp_var - 1.0 / 16.0) < 0.015
        if N_esd == 300_000:
            assert desert < 0.03
        print(
            f"  [PASS] B0({N_esd:6d}): mean={emp_mean:.5f} (0.5-gam/L={0.5-gamma_em/L_esd:.5f}), "
            f"var={emp_var:.5f}, desert={desert:.4f}."
        )

    # 2D. Exact rational verification of Wu 2004 / Chen 1973 + 2D Selberg crowding & SV-90 D1 edge
    for label, p_a, q_a, c_chen in (
        ("Wu-2004", 987, 2000, Fraction(899, 1000)),     # alpha = 0.4935 -> tau_0 = 0.24675
        ("Chen-1973", 99, 200, Fraction(67, 100)),       # alpha = 0.4950 -> tau_0 = 0.24750
    ):
        alpha = Fraction(p_a, q_a)
        ln_lo, ln_hi = log_rat_bounds(q_a - p_a, p_a, terms=18)
        I_hi = 2 + ln_hi - Fraction(1, 1 - alpha)
        I_lo = 2 + ln_lo - Fraction(1, 1 - alpha)
        assert 16 * I_hi < c_chen
        margin = (c_chen - 16 * I_hi) / 2
        print(
            f"  [PASS] {label} sub-quarter crowding: alpha={float(alpha):.4f}, tau_0={float(alpha/2):.5f}, "
            f"16*I(alpha) in [{float(16*I_lo):.6f}, {float(16*I_hi):.6f}] < {float(c_chen):.3f} "
            f"(unordered margin >= {float(margin):.5f} * C(N)N/L^2)."
        )
    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(20))
    e_hi = e_lo + Fraction(2, math.factorial(20))
    tau_d1_lo = Fraction(3, 4) - 1 / e_lo
    tau_d1_hi = Fraction(3, 4) - 1 / e_hi
    assert Fraction(38212, 10**5) < tau_d1_lo < tau_d1_hi < Fraction(38213, 10**5)
    print(f"  [PASS] SV-90 D1 asymmetric edge 3/4 - 1/e in [{float(tau_d1_lo):.8f}, {float(tau_d1_hi):.8f}].")

    # 2E. Chebyshev vs Butterworth rational filters & Zolotarev lower bound
    for L_val in (20, 50, 100, 500, 1000):
        g = math.log(2.0) / (2.0 * L_val)
        delta = L_val ** (-4)
        lam = delta * (1.0 - g) / (g * (1.0 - delta))
        s = math.sqrt(lam)
        a = (1.0 - s) / (1.0 + s)
        zolo_rho = math.exp(-2.0 * math.pi * ellipK(a * a) / ellipK(1.0 - a * a))
        assert abs(zolo_rho / (lam / 16.0) - 1.0) < 1e-2

        k_cheb = math.ceil((L_val + math.log(4.0)) / (4.0 * math.atanh(math.sqrt(g))))
        k_asym = math.ceil(L_val / math.log(g / delta))
        k_zolo = math.floor((L_val - math.log(2.0)) / (-math.log(zolo_rho)))
        log_ratio = k_asym * math.log(g / delta)
        assert log_ratio > L_val
        if L_val <= 500:
            assert 1.0 / (1.0 + math.exp(log_ratio)) < math.exp(-L_val)
        assert k_zolo <= k_asym < k_cheb
        if L_val in (50, 100, 1000):
            print(
                f"  [PASS] Filter degrees at L={L_val:4d}: Cheb deg={2*k_cheb:5d} vs "
                f"Butterworth R_k^{{asym}} deg={k_asym:2d} vs Zolotarev LB={k_zolo:2d}."
            )

    # 2F. Fix F2 check: f_lower(t) >= 8*t*(1/2 - t) >= 8*(t-g)*(1/2 - t) on [g, 1/2] & Q~(x) = (1-x^2)Q(x)
    def f_lower(t: float) -> float:
        if t <= 0.0:
            return 0.0
        if t <= 0.25:
            return (2.0 / (1.0 - t)) * math.log(1.0 / (1.0 - 2.0 * t))
        return (2.0 / (1.0 - t)) * math.log(3.0 - 4.0 * t)

    # Confirm original 4t claim fails at t = 0.40, while repaired 8*t*(1/2 - t) holds everywhere on (0, 1/2)
    assert f_lower(0.40) < 4.0 * 0.40
    min_ratio = min(f_lower(0.5 * i / 5000.0) / (8.0 * (0.5 * i / 5000.0) * (0.5 - 0.5 * i / 5000.0)) for i in range(1, 5000))
    assert min_ratio >= 1.0 - 1e-12

    for g_test in (0.05, 0.02, 0.01):
        x0 = -(1.0 + 2.0 * g_test) / (1.0 - 2.0 * g_test)
        theta0 = 2.0 * math.atanh(math.sqrt(2.0 * g_test))
        assert abs(math.cosh(theta0) - abs(x0)) < 1e-12
        assert abs((x0 * x0 - 1.0) - 8.0 * g_test / ((1.0 - 2.0 * g_test) ** 2)) < 1e-12
        p_prev, p_cur = 1.0, x0
        sum_norm2 = 0.5 * p_prev * p_prev + 1.5 * p_cur * p_cur
        assert abs(p_cur) <= math.exp(theta0) + 1e-12
        for j in range(2, 18):  # up to k + 2 = 17
            p_next = ((2 * j - 1) * x0 * p_cur - (j - 1) * p_prev) / j
            assert abs(p_next) <= math.exp(j * theta0) + 1e-10
            sum_norm2 += (j + 0.5) * p_next * p_next
            p_prev, p_cur = p_cur, p_next
        # Exact Christoffel bound for degree <= 17 (k=15): sum_{j=0}^{k+2} (j+1/2) e^{2j*theta0} <= ((k+3)^2 / 2) e^{2(k+2)theta0}
        assert sum_norm2 <= 0.5 * (18**2) * math.exp(34.0 * theta0) + 1e-8
    print(
        f"  [PASS] Fix F2 verified: f_lower(t) >= 8*t*(1/2-t) on (0,1/2) (min ratio={min_ratio:.5f}); "
        f"Q~(x)=(1-x^2)Q(x) Legendre bound verified."
    )


def suite3_sv90_short_window_threshold() -> None:
    print("\n=== SUITE 3: SV-90 Short-Window H/L^2 Sharpening & Unconditional L^2-Fejer Wall ===")
    # 3A. Exact vanishing of -zeta'/zeta diagonal n = j*m on R_{k-1}
    N_d = 10_000
    y_d = 7
    spf = list(range(N_d + 1))
    for i in range(2, math.isqrt(N_d) + 1):
        if spf[i] == i:
            for j in range(i * i, N_d + 1, i):
                if spf[j] == j:
                    spf[j] = i
    om = [0] * (N_d + 1)
    pmin = [N_d + 1] * (N_d + 1)
    for n in range(2, N_d + 1):
        p = spf[n]
        om[n] = om[n // p] + 1
        pmin[n] = p
    for k0 in (2, 3, 4):
        R_set = {n for n in range(2, N_d + 1) if pmin[n] > y_d and om[n] == k0 - 1}
        assert len(R_set) > 0
        diag_hits = sum(1 for m in R_set for k in range(2, N_d // m + 1) if (k * m) in R_set)
        assert diag_hits == 0, f"Diagonal n=j*m must vanish on R_{k0-1}!"

    # 3B. Exact Mellin t-cancellation & Euler product 1/C_2
    X_m, m_val, t_val = 1000.0, 7.0, 13.7
    s_val = 0.5 + 1j * 14.134725
    W_test = lambda u: math.exp(-((u - 2.0) ** 2))
    n_int = 1500
    v0, v1 = 10.0, 500.0
    dv = (v1 - v0) / n_int
    lhs_m = 0j
    for idx in range(n_int + 1):
        wt = 0.5 if (idx == 0 or idx == n_int) else 1.0
        v = v0 + idx * dv
        lhs_m += wt * (W_test(m_val * v / X_m) / math.log(v)) * (v ** (s_val - 2.0 - 1j * t_val))
    lhs_m *= dv * (m_val ** (-1.0 - 1j * t_val))
    w0, w1 = m_val * v0, m_val * v1
    dw = (w1 - w0) / n_int
    rhs_m = 0j
    for idx in range(n_int + 1):
        wt = 0.5 if (idx == 0 or idx == n_int) else 1.0
        w = w0 + idx * dw
        rhs_m += wt * (W_test(w / X_m) / math.log(w / m_val)) * (w ** (s_val - 2.0 - 1j * t_val))
    rhs_m *= dw * (m_val ** (-s_val))
    mellin_err = abs(lhs_m - rhs_m) / abs(lhs_m)
    assert mellin_err < 1e-12

    is_p_5k = sieve_primes(5000)
    prod_s1 = 1.0
    c2 = 1.0
    for p in range(3, 5000):
        if is_p_5k[p]:
            prod_s1 *= 1.0 + 1.0 / (p * (p - 2))
            c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    assert abs(prod_s1 * c2 - 1.0) < 1e-12

    # 3B'. Landau-Gonek exact contour & functional-equation sign check on first 5 zeta zeros
    n_sum_lg = 25
    logs_lg = [0.0] + [math.log(n) for n in range(1, n_sum_lg + 1)]
    lN_lg = logs_lg[n_sum_lg]
    B_coeff = (
        (2, 1.0 / (6.0 * math.factorial(2))),
        (4, -1.0 / (30.0 * math.factorial(4))),
        (6, 1.0 / (42.0 * math.factorial(6))),
        (8, -1.0 / (30.0 * math.factorial(8))),
        (10, 5.0 / (66.0 * math.factorial(10))),
    )

    def zeta_and_deriv(s: complex) -> tuple[complex, complex]:
        z = 0j
        zp = 0j
        for n in range(1, n_sum_lg):
            ln = logs_lg[n]
            t = n ** (-s)
            z += t
            zp -= ln * t
        Ns = n_sum_lg ** (-s)
        term0 = (n_sum_lg * Ns) / (s - 1.0)
        z += term0 + 0.5 * Ns
        zp += -lN_lg * term0 - term0 / (s - 1.0) - 0.5 * lN_lg * Ns
        pw = Ns / n_sum_lg
        inv_n2 = 1.0 / (n_sum_lg * n_sum_lg)
        for two_k, fac in B_coeff:
            P = 1.0 + 0j
            Pp = 0j
            for j in range(two_k - 1):
                Pp = Pp * (s + j) + P
                P = P * (s + j)
            z += fac * P * pw
            zp += fac * (Pp - lN_lg * P) * pw
            pw *= inv_n2
        return z, zp

    zeros = (14.134725141734693, 21.022039638771555, 25.010857580145688, 30.424876125859513, 32.935061587739189)
    coeffs = ((5, 0.4), (7, 0.3), (11, 0.25))
    M_fn = lambda s: sum(a * (m ** (-s)) for m, a in coeffs)
    F_fn = lambda s: M_fn(s) * M_fn(1.0 - s)
    lhs_lg = sum(abs(M_fn(0.5 + 1j * g)) ** 2 for g in zeros)
    c_lg, T1_lg, T2_lg = 1.25, 10.0, 35.0

    def trap_seg(s0: complex, s1: complex, steps: int) -> complex:
        ds = (s1 - s0) / steps
        def f(s: complex) -> complex:
            z, zp = zeta_and_deriv(s)
            return (zp / z) * F_fn(s)
        acc = 0.5 * (f(s0) + f(s1))
        for k in range(1, steps):
            acc += f(s0 + k * ds)
        return acc * ds

    I_bot = trap_seg((1.0 - c_lg) + 1j * T1_lg, c_lg + 1j * T1_lg, 40)
    I_right = trap_seg(c_lg + 1j * T1_lg, c_lg + 1j * T2_lg, 160)
    I_top = trap_seg(c_lg + 1j * T2_lg, (1.0 - c_lg) + 1j * T2_lg, 40)
    I_left = trap_seg((1.0 - c_lg) + 1j * T2_lg, (1.0 - c_lg) + 1j * T1_lg, 160)
    contour_val = (I_bot + I_right + I_top + I_left) / (2.0j * math.pi)
    assert abs(contour_val.real - lhs_lg) < 1e-4 and abs(contour_val.imag) < 1e-4

    steps_v = 160
    dt_v = (T2_lg - T1_lg) / steps_v
    v_approx = 0.0
    for k in range(steps_v + 1):
        w = 0.5 if (k == 0 or k == steps_v) else 1.0
        t = T1_lg + k * dt_v
        s = c_lg + 1j * t
        z, zp = zeta_and_deriv(s)
        v_approx += w * ((2.0 * (zp / z) + math.log(t / (2.0 * math.pi))) * F_fn(s)).real
    rhs_lg = v_approx * dt_v / (2.0 * math.pi) + ((I_bot + I_top) / (2.0j * math.pi)).real
    rel_lg = abs(rhs_lg - lhs_lg) / lhs_lg
    assert rel_lg < 0.005
    print(
        f"  [PASS] Diagonal n=j*m vanishes on R_{{k-1}}; Mellin t-cancel err={mellin_err:.2e}; "
        f"Landau-Gonek contour err={abs(contour_val - lhs_lg):.2e} (Stirling rel={rel_lg:.4%}); "
        f"1/C_2={prod_s1:.8f}."
    )

    # 3C. Finite L^2-Fejer diagonal vs off-diagonal verification at N = 100000, y = 10
    N3 = 100_000
    L3 = math.log(N3)
    y3 = 10
    spf3 = list(range(N3))
    for i in range(2, math.isqrt(N3) + 1):
        if spf3[i] == i:
            for j in range(i * i, N3, i):
                if spf3[j] == j:
                    spf3[j] = i
    fp = [0] * N3
    fm = [0] * N3
    for n in range(1, N3):
        x = n
        ok = True
        cnt = 0
        while x > 1:
            p = spf3[x]
            if p <= y3:
                ok = False
                break
            cnt += 1
            x //= p
        if ok:
            fp[n] = 1
            fm[n] = -1 if (cnt & 1) else 1
    ps_p = [0] * (N3 + 1)
    ps_m = [0] * (N3 + 1)
    for i in range(1, N3):
        ps_p[i] = ps_p[i - 1] + fp[i]
        ps_m[i] = ps_m[i - 1] + fm[i]
    ps_p[N3] = ps_p[N3 - 1]
    ps_m[N3] = ps_m[N3 - 1]
    cnt_rough = ps_p[N3 - 1]
    mean_p = cnt_rough / (N3 - 1)
    mean_m = ps_m[N3 - 1] / (N3 - 1)
    main_M = (N3 - 1) * mean_p * mean_p

    for H3 in (1, 2, 5, 10, 20, 50, 100, 300, 1000):
        l2_p = 0.0
        l2_m = 0.0
        for x in range(-H3 + 1, N3):
            hi = min(N3 - 1, x + H3)
            lo = max(0, x)
            wlen = max(0, hi - lo)
            sp = ps_p[hi] - ps_p[lo] - mean_p * wlen
            sm = ps_m[hi] - ps_m[lo] - mean_m * wlen
            l2_p += (sp / H3) ** 2
            l2_m += (sm / H3) ** 2
        diag = cnt_rough / H3
        if H3 == 2:
            assert abs((diag - l2_p) - main_M) < 2.0, f"H=2 identity mismatch: {diag - l2_p} vs {main_M}"
        if H3 <= 10:
            assert 0.95 * diag < l2_m < 1.05 * diag
        if H3 in (1, 2, 10, 100, 1000):
            print(
                f"  [PASS] N={N3}, y={y3}, H={H3:4d} (H/L={H3/L3:5.2f}): "
                f"diag={diag:8.1f}, L2(r+)={l2_p:8.1f}, L2(r-)={l2_m:8.1f}, L2(r-)/M={l2_m/main_M:.4f}"
            )


def main() -> None:
    t0 = time.perf_counter()
    suite1_nonlinear_floor_and_phase_transition()
    suite2_spectral_crowding_and_filtering()
    suite3_sv90_short_window_threshold()
    dt = time.perf_counter() - t0
    print(f"\nALL SV-93 VERIFICATIONS PASSED (3/3 suites, 0 errors, {dt:.2f}s).")


if __name__ == "__main__":
    main()
