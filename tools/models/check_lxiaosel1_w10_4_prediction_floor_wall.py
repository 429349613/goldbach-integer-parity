"""Wave10-W4 v6 (PR Candidate) pure-stdlib finite regression & numerical spot-check script.

NOTE ON SCOPE: This script performs finite-sample regression checks, exact rational
sanity checks, and counterexample witnesses ONLY. It does NOT perform symbolic proofs,
verify asymptotic distribution hypotheses, or certify asymptotic theorems (all proofs
are self-contained analytically in REPORT.md).

Suites:
  Suite 1: Theorem 1A finite regression checks (character identity < 1e-12, compactly
           supported ramp with zero plateau, telescoping shift <= 2|s|, EM <= 2/(p-1),
           large sieve, Kloosterman |S(-46,1;77)| > 24, B9-T1-3 odd-prime surrogate
           |G_surr|_inf = 0.604 vs empty Step 2 band P_1 > P_2 at N=100000, natural-param
           even/odd parity control, unbounded Phi_N clipping, alternating Phi_N, B3-E
           min(1, Lx) converse witness, N=p^2-3 jump, B12-T3-1/B15-T1-1 repeated-shift (+2,+2)
           rank<=1 covariance with null (1,-1)/sqrt(2) (rank 1 at N=100000 Q=1,6; rank 0
           singleton-class zero matrix at N=100 Q=33) & (0,+2,+2) null (0,1,-1)/sqrt(2), rank 2).
  Suite 2: Theorem 1B & 1C numerical spot-checks (exact Fraction rational chain
           13/1944 = 1/150 + 1/48600 > 1/150 > 1/216, B6-3 exact mobius_totient(n) for all
           n >= 1 including nonsquarefree n=4, 12, 36, B3-D real-level Selberg Lemma 1.1
           checks at D = 5/2, 7/2, 11/2 with floor(D)^2 = 4 pairs at D = 5/2, u*(t) margin,
           B6-5/B9-T1-1 psi_{u*} support domain, strict negativity on (0, 1/2), exact zero
           at x=1/2 & ln(2)/8 prefix check, sampled Taylor slack, numerical root approx t0,
           N1 empty-interval witness, analytical B0 & UHL-2-Moment constants, B3-A aligned
           all-key PL-smooth Lip & B6-2/B9-T1-2 strictly positive MSE reductions with exact
           10-decimal formatted string equality + < 1e-10 tolerance for all components &
           totals across both fallbacks at N=30000 (|I|=9999) & N=100000 (|I|=33333),
           B3-B/B6-1 odd & even negative-shift boundary collision witnesses at N=434, 24962
           (s=-1) & N=441, 24969 (s=-4) with v2(u)=floor(log2 Y) and exact ceil(|s|/2)
           bound plus B6-1 noncollision witness N=134, s=-1, Y=11).
  Suite 3: Theorem 2 finite regression checks (fixed-parity shell equality & mixed-parity
           moments for 2k=2,4,6; B6-4 uniform full-Q(N) w_- conservation, Q_sub=13 failure
           counterexample at N=210, and N=202 proper-subproduct Q'=1155 non-failure witness).
  Suite 4: Appendix A finite regression checks (Gate 2 exact identity & comb energy,
           complete-period vs short-interval DC ratios, scoped r5_1 T_bilin benchmarks
           with N5 gcd(c,N)=1 filter, B3-C N=202=2*101 identical-sum witness 114.944129,
           sum omega(c)log(c) check, 1_{N} & odd N=1001).

Pure Python 3.12 stdlib only; run via:
  python.exe -E -S -B -X utf8 tools/models/check_lxiaosel1_w10_4_prediction_floor_wall.py
"""
from __future__ import annotations

import cmath
from collections import defaultdict
from fractions import Fraction
import math
import time


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def mobius_and_liouville(limit: int) -> tuple[list[int], list[int]]:
    mu = [1] * (limit + 1)
    lam = [1] * (limit + 1)
    mu[0] = lam[0] = 0
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam


def count_distinct_prime_factors(n: int) -> int:
    cnt = 0
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            cnt += 1
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        cnt += 1
    return cnt


def mobius_totient(n: int) -> tuple[int, int]:
    """Return exact (mu(n), phi(n)) for all integers n >= 1 (both squarefree and nonsquarefree)."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    m = n
    d = 2
    mu_val = 1
    phi_val = n
    while d * d <= m:
        if m % d == 0:
            exp = 0
            while m % d == 0:
                m //= d
                exp += 1
            phi_val = (phi_val // d) * (d - 1)
            if exp >= 2:
                mu_val = 0
            else:
                mu_val = -mu_val
        d += 1
    if m > 1:
        phi_val = (phi_val // m) * (m - 1)
        mu_val = -mu_val
    return mu_val, phi_val


def primitive_root(p: int) -> int:
    if p == 2:
        return 1
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"no primitive root mod {p}")


def build_z_star(limit: int, y_cut: int, log_n: float, primes_le_y: list[int]) -> list[float]:
    """Exact Z_*(m) = (1/L) * sum_{d|m, 1<d<m, d<=Y} Lambda(d)."""
    z = [0.0] * (limit + 1)
    for p in primes_le_y:
        lp = math.log(p) / log_n
        pk = p
        while pk <= y_cut:
            for m in range(2 * pk, limit + 1, pk):
                z[m] += lp
            pk *= p
    return z


def build_x_large(limit: int, y_cut: int, log_n: float) -> list[float]:
    """Exact X(u) = (log P^+(u) / L) * 1_{P^+(u) > Y} for 1 <= u <= limit."""
    lpf = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if lpf[p] == 0:
            for m in range(p, limit + 1, p):
                lpf[m] = p
    x_arr = [0.0] * (limit + 1)
    for u in range(2, limit + 1):
        if lpf[u] > y_cut:
            x_arr[u] = math.log(lpf[u]) / log_n
    return x_arr


def central_window(n: int) -> tuple[int, int]:
    """Exact integer endpoints [lo, hi) of strict open interval I = (N/3, 2N/3) cap Z."""
    return n // 3 + 1, (2 * n - 1) // 3 + 1


def suite1_thm1a_finite_regression() -> None:
    """Suite 1: Finite regression checks for Theorem 1A & counterexample witnesses."""
    # 1A. Character orthogonality identity for positive & negative shifts s (p|k and p nmid k)
    max_orth_err = 0.0
    for p in (5, 7, 11, 13):
        g = primitive_root(p)
        dlog = {pow(g, r, p): r for r in range(p - 1)}
        for s in (-6, -4, -2, 2, 4, 6):
            if s % p == 0:
                continue
            dl_s = dlog[s % p]
            for k in range(1, 2 * p + 3):
                for q in (17, 19, 23):
                    lhs = (1.0 if ((k * q - s) % p == 0) else 0.0) - 1.0 / p
                    term_a = (1.0 / (p - 1) if (k % p != 0) else 0.0) - 1.0 / p
                    term_b = 0.0 + 0.0j
                    if k % p != 0:
                        dl_kq = (dlog[k % p] + dlog[q % p]) % (p - 1)
                        for j in range(1, p - 1):
                            ang = 2.0 * math.pi * j * (dl_kq - dl_s) / (p - 1)
                            term_b += complex(math.cos(ang), math.sin(ang))
                        term_b /= (p - 1)
                    max_orth_err = max(max_orth_err, abs(lhs - (term_a + term_b)))
    assert max_orth_err < 1e-12, f"character identity err {max_orth_err}"

    # 1B. Rescaled ramp W with initial zero plateau on [0, 1/4] (N3: strict compact support inside (1/3, 2/3))
    #     Uses a C^1 cosine ramp on [1/4, 1] to spot-check exact TV=2, telescoping <= 2|s|, and EM <= 2/(p-1).
    def rho_ramp(v: float) -> float:
        if v <= 0.25:
            return 0.0
        if v >= 1.0:
            return 1.0
        return 0.5 - 0.5 * math.cos(math.pi * (v - 0.25) / 0.75)

    def w_bump(u: float, eta: float = 0.05) -> float:
        if u <= 0.5:
            return rho_ramp((u - 1.0 / 3.0) / eta)
        return rho_ramp((2.0 / 3.0 - u) / eta)

    assert w_bump(1.0 / 3.0 + 0.01) == 0.0 and w_bump(2.0 / 3.0 - 0.01) == 0.0
    assert w_bump(0.5) == 1.0

    n_tele = 6000
    max_tele_ratio = 0.0
    for s_test in (-137, -17, -1, 1, 17, 137):
        lo_u = int(n_tele / 3) - abs(s_test) - 5
        hi_u = int(2 * n_tele / 3) + abs(s_test) + 5
        tele_sum = math.fsum(abs(w_bump((u - s_test) / n_tele) - w_bump(u / n_tele)) for u in range(lo_u, hi_u + 1))
        assert tele_sum <= 2.0 * abs(s_test) + 1e-11, f"telescoping failed: {tele_sum} > {2*abs(s_test)}"
        max_tele_ratio = max(max_tele_ratio, tele_sum / (2.0 * abs(s_test)))

    max_ratio_a = 0.0
    n_em = 50000
    for p in (7, 13, 29, 53):
        for q in (251, 509, 1009):
            s_all = 0.0
            s_mul = 0.0
            k_lo = max(1, int(n_em / (3 * q)) - 1)
            k_hi = int(2 * n_em / (3 * q)) + 2
            for k in range(k_lo, k_hi + 1):
                wk = w_bump(k * q / n_em)
                s_all += wk
                if k % p == 0:
                    s_mul += wk
            term_a_val = s_all / (p * (p - 1)) - s_mul / (p - 1)
            bound = 2.0 / (p - 1)
            assert abs(term_a_val) <= bound + 1e-12
            max_ratio_a = max(max_ratio_a, abs(term_a_val) / bound)

    # 1C. Multiplicative Large Sieve finite spot-check (complex & sign sequences)
    r_ls = 19
    k_ls = 35
    ls_primes = sieve_primes(r_ls)
    seqs = [
        [complex(math.cos(0.37 * n), math.sin(0.53 * n)) for n in range(1, k_ls + 1)],
        [complex(1.0 if ((n * 7 + n * n) % 3) else -1.0, 0.0) for n in range(1, k_ls + 1)],
    ]
    ls_pair = []
    for a_seq in seqs:
        l2_sq = sum(abs(x) ** 2 for x in a_seq)
        ls_lhs = 0.0
        for p in ls_primes:
            g = primitive_root(p)
            dlog = {pow(g, r, p): r for r in range(p - 1)}
            for j in range(1, p - 1):
                s_val = 0.0 + 0.0j
                for idx, val in enumerate(a_seq, start=1):
                    if idx % p != 0:
                        ang = 2.0 * math.pi * j * dlog[idx % p] / (p - 1)
                        s_val += val * complex(math.cos(ang), math.sin(ang))
                ls_lhs += (p / (p - 1)) * (s_val.real ** 2 + s_val.imag ** 2)
        ls_rhs = (r_ls * r_ls + k_ls - 1) * l2_sq
        assert ls_lhs <= ls_rhs + 1e-9
        ls_pair.append((ls_lhs, ls_rhs))

    # 1D. Kloosterman witness against 2/25 detour: |S(-46, 1; 77)| > 24 = 4*P at P=6 (B3-F)
    c_kl = 7 * 11
    kloost = math.fsum(
        math.cos(2.0 * math.pi * ((pow(u, -1, c_kl) - 46 * u) % c_kl) / c_kl)
        for u in range(1, c_kl)
        if math.gcd(u, c_kl) == 1
    )
    assert abs(kloost) > 24.0 and abs(kloost - (-25.69175229402938)) < 1e-9

    # 1E. Natural-parameter regression at even N=100000 (s=+2, -2, 2310, K=3) & odd N=100001 (s=+2)
    n_even = 100000
    l_even = math.log(n_even)
    y_s2 = math.isqrt(n_even + 2)
    assert y_s2 == 316
    primes_316 = sieve_primes(y_s2)
    z_even = build_z_star(n_even + 4, y_s2, l_even, primes_316)
    x_even = build_x_large(n_even + 4, y_s2, l_even)
    lo_e, hi_e = central_window(n_even)
    len_e = hi_e - lo_e
    assert len_e == 33333

    w0 = [z_even[n_even - n] for n in range(lo_e, hi_e)]
    w2 = [z_even[n_even + 2 - n] for n in range(lo_e, hi_e)]
    wm2 = [z_even[n_even - 2 - n] for n in range(lo_e, hi_e)]
    w4 = [z_even[n_even + 4 - n] for n in range(lo_e, hi_e)]
    x2 = [x_even[n_even + 2 - n] for n in range(lo_e, hi_e)]
    mean_w0 = math.fsum(w0) / len_e
    var_w0 = math.fsum((v - mean_w0) ** 2 for v in w0) / len_e

    # B9-T1-3: Odd-prime surrogate |G_surr(m)| < 2 across I (odd primes <= Y=316);
    # actual Step 2 band (P_1, P_2] = (L^4, N^{1/2} L^{-4}] is empty at N = 100000 (P_1 > P_2 => G_exact == 0).
    p1_band = l_even ** 4
    p2_band = math.sqrt(n_even) / (l_even ** 4)
    assert p1_band > 17568.0 and p2_band < 0.02 and p1_band > p2_band
    primes_odd_y = [p for p in primes_316 if p != 2]
    mu_g_surr = math.fsum(math.log(p) / p for p in primes_odd_y) / l_even
    g_raw_surr = [0.0] * (n_even + 1)
    for p in primes_odd_y:
        lp = math.log(p) / l_even
        for m in range(p, n_even + 1, p):
            g_raw_surr[m] += lp
    max_abs_g_surr = max(abs(g_raw_surr[m] - mu_g_surr) for m in range(lo_e, hi_e))
    assert max_abs_g_surr < 2.0 and abs(max_abs_g_surr - 0.604034426465) < 1e-9, (
        f"expected |G_surr(m)| ~= 0.604034426465 < 2, got {max_abs_g_surr}"
    )

    # Unbounded Phi_N counterexample & [0,1]-clipping dominance
    l_q = l_even ** 0.25

    def phi_unb(val: float) -> float:
        return l_q + (1.0 / l_q) * min(1.0, l_even * (1.0 - val))

    mse_unb_w = math.fsum((y - phi_unb(x)) ** 2 for y, x in zip(w0, w2)) / len_e
    mse_unb_1mx = math.fsum((y - phi_unb(1.0 - xv)) ** 2 for y, xv in zip(w0, x2)) / len_e
    mse_clipped = math.fsum((y - min(1.0, max(0.0, phi_unb(x)))) ** 2 for y, x in zip(w0, w2)) / len_e
    diff_unb = mse_unb_w - mse_unb_1mx
    assert diff_unb > 0.20 and mse_clipped < mse_unb_w and mse_clipped > 0.125

    # N2 witness: Phi=0 (asymptotic 3/8) vs Phi=1/2 (asymptotic 1/8)
    mse_zero = math.fsum(y * y for y in w0) / len_e
    assert abs(mse_zero - (var_w0 + mean_w0 * mean_w0)) < 1e-12
    assert mse_zero > 0.30 and mse_zero > 2.5 * var_w0

    # B3-E converse counterexample: Phi_N(x) = min(1, Lx) has Lip = L yet MSE -> 3/8 (const-1 limit)
    mse_min_lx = math.fsum((y - min(1.0, l_even * x)) ** 2 for y, x in zip(w0, w2)) / len_e
    assert mse_min_lx > 0.35 and mse_min_lx > 0.125

    # Primorial shift s=2310 with natural cutoff Y = isqrt(100000 + 2310) = 319
    y_2310 = math.isqrt(n_even + 2310)
    assert y_2310 == 319
    z_2310 = build_z_star(n_even + 2310, y_2310, l_even, sieve_primes(y_2310))
    w0_2310 = [z_2310[n_even - n] for n in range(lo_e, hi_e)]
    w2310 = [z_2310[n_even + 2310 - n] for n in range(lo_e, hi_e)]

    funcs = [
        ("const_0.5", lambda x: 0.5),
        ("sqrt", lambda x: math.sqrt(max(0.0, x))),
        ("cbrt_abs", lambda x: abs(x - 0.5) ** (1.0 / 3.0)),
        ("sin_4pi", lambda x: 0.5 + 0.3 * math.sin(4.0 * math.pi * x)),
        ("weierstrass", lambda x: 0.5 + 0.2 * sum((2.0 ** (-k)) * math.cos((3 ** k) * math.pi * x) for k in range(5))),
    ]
    ln2 = math.log(2.0)
    print(
        f"[Suite 1] N={n_even} (|I|={len_e}, Y_2={y_s2}, Var={var_w0:.6f}), orth={max_orth_err:.2e}<1e-12, "
        f"tele<=1:{max_tele_ratio:.3f}, EM<=1:{max_ratio_a:.3f}, LS_sgn={ls_pair[1][0]:.1f}<={ls_pair[1][1]:.1f}:",
        flush=True,
    )
    mse_sqrt_even = 0.0
    for name, fn in funcs:
        n_q = 2000
        dt = 0.5 / n_q
        integ = math.fsum(((fn(1.0 - (0.5 + (j + 0.5) * dt)) - 0.5) ** 2) * dt / (0.5 + (j + 0.5) * dt) for j in range(n_q))
        asymp = 0.125 + (1.0 - ln2) * ((fn(1.0) - 0.5) ** 2) + integ
        mse_p2 = math.fsum((y - fn(x)) ** 2 for y, x in zip(w0, w2)) / len_e
        mse_m2 = math.fsum((y - fn(x)) ** 2 for y, x in zip(w0, wm2)) / len_e
        mse_prim = math.fsum((y - fn(x)) ** 2 for y, x in zip(w0_2310, w2310)) / len_e
        cov_p2 = math.fsum((y - mean_w0) * fn(x) for y, x in zip(w0, w2)) / len_e
        if name == "sqrt":
            mse_sqrt_even = mse_p2
        assert asymp >= 0.125 - 1e-12
        assert mse_p2 > 0.120 and mse_m2 > 0.120 and mse_prim > 0.120
        assert abs(cov_p2) < 0.01
        print(
            f"  Phi={name:11s} | Thm1A={asymp:.5f} | s=+2:{mse_p2:.6f} | s=-2:{mse_m2:.6f} | "
            f"s=2310:{mse_prim:.5f} | cov={cov_p2:+.5f}",
            flush=True,
        )

    # K=3 additive predictor with common Y = isqrt(100000 + 4) = 316
    phi_add = [
        0.5 + 0.25 * (math.sqrt(max(0.0, a)) - 0.65) + 0.20 * math.sin(4.0 * math.pi * b) + 0.25 * (abs(c - 0.5) ** (1.0 / 3.0) - 0.60)
        for a, b, c in zip(w2, wm2, w4)
    ]
    mse_add = math.fsum((y - p) ** 2 for y, p in zip(w0, phi_add)) / len_e
    cov_add = math.fsum((y - mean_w0) * p for y, p in zip(w0, phi_add)) / len_e
    assert mse_add > 0.125 and abs(cov_add) < 0.01

    # Odd control N=100001 with its own natural L, I (|I|=33334), and Y=316
    n_odd = 100001
    l_odd = math.log(n_odd)
    y_odd = math.isqrt(n_odd + 2)
    assert y_odd == 316
    z_odd = build_z_star(n_odd + 2, y_odd, l_odd, sieve_primes(y_odd))
    lo_o, hi_o = central_window(n_odd)
    len_o = hi_o - lo_o
    assert len_o == 33334
    mse_sqrt_odd = math.fsum((z_odd[n_odd - n] - math.sqrt(max(0.0, z_odd[n_odd + 2 - n]))) ** 2 for n in range(lo_o, hi_o)) / len_o
    assert abs(mse_sqrt_even - 0.24316310) < 1e-6 and abs(mse_sqrt_odd - 0.24316428) < 1e-6

    # Threshold-jump witness N = p^2 - 3 -> N+1 = p^2 - 2 (s=2, Phi=0) => Omega(1/p) jump
    jump_logs = []
    for p_jump in (101, 317):
        n_a = p_jump * p_jump - 3
        n_b = p_jump * p_jump - 2
        y_a, y_b = math.isqrt(n_a + 2), math.isqrt(n_b + 2)
        assert y_a == p_jump - 1 and y_b == p_jump
        z_a = build_z_star(n_a, y_a, math.log(n_a), sieve_primes(y_a))
        z_b = build_z_star(n_b, y_b, math.log(n_b), sieve_primes(y_b))
        la, ha = central_window(n_a)
        lb, hb = central_window(n_b)
        m2_a = math.fsum(z_a[n_a - n] ** 2 for n in range(la, ha)) / (ha - la)
        m2_b = math.fsum(z_b[n_b - n] ** 2 for n in range(lb, hb)) / (hb - lb)
        delta = m2_b - m2_a
        assert delta > 0.2 / p_jump and delta * n_a > 50.0, f"expected Omega(1/p) jump, got {delta}"
        jump_logs.append(f"p={p_jump}:dMSE=+{delta:.5f}({delta*p_jump:.2f}/p)")

    # B12-T3-1 / B15-T1-1: For (+2, +2), the residue-centered covariance always has rank at most 1,
    # with null direction (1, -1)/sqrt(2). Its rank is 1 when the centered variance v > 0 (including
    # both N = 100000 samples Q = 1, 6), whereas singleton residue classes give v = 0 and rank 0
    # (e.g. N = 100, Q = 33). For (0, +2, +2), the null direction is (0, 1, -1)/sqrt(2), with rank 2
    # whenever the first two coordinates are noncollinear (e.g. N = 100000, Q = 1).
    rep_cov_logs = []
    inv_rt2 = 1.0 / math.sqrt(2.0)
    expected_rep_max_eig = {1: 0.244901515135, 6: 0.228686832100}
    for q_mod in (1, 6):
        r_sums = [0.0] * q_mod
        r_cnts = [0] * q_mod
        for n_idx, val in zip(range(lo_e, hi_e), w2):
            rem = n_idx % q_mod
            r_sums[rem] += val
            r_cnts[rem] += 1
        r_means = [r_sums[r] / r_cnts[r] for r in range(q_mod)]
        centered_r = [val - r_means[n_idx % q_mod] for n_idx, val in zip(range(lo_e, hi_e), w2)]
        c00 = math.fsum(v * v for v in centered_r) / len_e
        c01 = math.fsum(v * v for v in centered_r) / len_e
        c10 = c01
        c11 = c00
        det_rep = c00 * c11 - c01 * c10
        u_null = (inv_rt2, -inv_rt2)
        q_form_null = (
            u_null[0] * (c00 * u_null[0] + c01 * u_null[1])
            + u_null[1] * (c10 * u_null[0] + c11 * u_null[1])
        )
        lam_min_rep = 0.5 * ((c00 + c11) - math.hypot(c00 - c11, 2.0 * c01))
        lam_max_rep = 0.5 * ((c00 + c11) + math.hypot(c00 - c11, 2.0 * c01))
        assert det_rep == 0.0 and abs(q_form_null) < 1e-15 and abs(lam_min_rep) < 1e-15
        assert abs(lam_max_rep - 2.0 * c00) < 1e-15
        assert abs(lam_max_rep - expected_rep_max_eig[q_mod]) < 1e-9
        rep_cov_logs.append(f"Q={q_mod}:(0,{lam_max_rep:.10f})")
    # Also verify K=3 with shifts (0, +2, +2) at Q=1 has null direction (0, 1, -1)/sqrt(2) and rank 2
    c_w0 = [v - mean_w0 for v in w0]
    mean_w2 = math.fsum(w2) / len_e
    c_w2 = [v - mean_w2 for v in w2]
    cov02 = math.fsum(a * b for a, b in zip(c_w0, c_w2)) / len_e
    var2 = math.fsum(b * b for b in c_w2) / len_e
    s3 = [[var_w0, cov02, cov02], [cov02, var2, var2], [cov02, var2, var2]]
    v_null3 = (0.0, inv_rt2, -inv_rt2)
    q_form_null3 = sum(v_null3[i] * s3[i][j] * v_null3[j] for i in range(3) for j in range(3))
    assert abs(q_form_null3) < 1e-15
    det2_02 = var_w0 * var2 - cov02 * cov02
    assert det2_02 > 0.0 and abs(det2_02 - 0.01497487159294) < 1e-10
    # B15-T1-1 singleton-class rank-0 fixture: N = 100, Q = 33 (|I| = 33, each residue class a singleton -> v = 0)
    n_sing, q_sing = 100, 33
    y_sing = math.isqrt(n_sing + 2)
    z_sing = build_z_star(n_sing + 2, y_sing, math.log(n_sing), sieve_primes(y_sing))
    lo_s, hi_s = central_window(n_sing)
    len_s = hi_s - lo_s
    assert len_s == 33 and lo_s == 34 and hi_s == 67
    w2_sing = [z_sing[n_sing + 2 - n] for n in range(lo_s, hi_s)]
    r_sums_s = [0.0] * q_sing
    r_cnts_s = [0] * q_sing
    for n_idx, val in zip(range(lo_s, hi_s), w2_sing):
        rem = n_idx % q_sing
        r_sums_s[rem] += val
        r_cnts_s[rem] += 1
    assert all(c == 1 for c in r_cnts_s)
    r_means_s = [r_sums_s[r] / r_cnts_s[r] for r in range(q_sing)]
    centered_s = [val - r_means_s[n_idx % q_sing] for n_idx, val in zip(range(lo_s, hi_s), w2_sing)]
    assert all(val == 0.0 for val in centered_s)
    v_sing = math.fsum(val * val for val in centered_s) / len_s
    cov_sing = [[v_sing, v_sing], [v_sing, v_sing]]
    assert v_sing == 0.0 and cov_sing == [[0.0, 0.0], [0.0, 0.0]]

    print(
        f"  K=3 add={mse_add:.5f} (cov={cov_add:+.5f}) | Phi=0:{mse_zero:.5f} | min(1,Lx):{mse_min_lx:.5f} (Lip={l_even:.2f}) | "
        f"odd N=100001(|I|={len_o}): sqrt={mse_sqrt_odd:.8f} vs even={mse_sqrt_even:.8f}",
        flush=True,
    )
    print(
        f"  Witnesses: |G_surr|_inf={max_abs_g_surr:.3f}<2 (odd primes<=316; Step2 band empty: P1={p1_band:.1f}>P2={p2_band:.4f}), "
        f"unb_Phi gap=+{diff_unb:.4f} (clip={mse_clipped:.4f}), "
        f"|S(-46,1;77)|={abs(kloost):.4f}>24, Y-jump {', '.join(jump_logs)}",
        flush=True,
    )
    print(
        f"  B12-T3-1/B15-T1-1 (+2,+2) rank<=1 (null (1,-1)/sqrt2, q=0): rank-1 {', '.join(rep_cov_logs)}, "
        f"rank-0 N=100,Q=33(v={v_sing:.1f}); (0,+2,+2) null q=0, det2={det2_02:.10f}(rank-2)",
        flush=True,
    )
    print("[Suite 1 PASS] Finite regression checks for Thm 1A & counterexample witnesses passed.", flush=True)


def suite2_thm1b_1c_finite_regression() -> None:
    """Suite 2: Numerical spot-checks for Thm 1B constants & exact-key finite decomposition."""
    # 2A. Numerical grid spot-checks, exact Fraction rational chain, B6-3 mobius_totient, & B3-D Selberg Lemma 1.1
    def f_t_half(t: float) -> float:
        return (t - 0.5) * (0.5 - 2.0 * t * (1.0 - math.exp(-1.0 / (4.0 * t))))

    def u_star(t: float) -> float:
        return t - (t - 0.5) * math.exp(-1.0 / (4.0 * t))

    def psi_u(x: float, u_val: float) -> float:
        ind = 1.0 if (0.5 <= x <= u_val) else 0.0
        return x * x - u_val * x + x * (u_val - x) * ind

    min_margin = 10.0
    max_ustar = 0.0
    min_taylor_slack = 10.0
    prev_u = 0.0
    for idx in range(1001):
        t = 0.75 + 0.25 * idx / 1000.0
        u = u_star(t)
        assert u > prev_u, "u*(t) must be strictly increasing on [3/4, 1]"
        prev_u = u
        margin = t - u
        min_margin = min(min_margin, margin)
        max_ustar = max(max_ustar, u)
        assert margin >= 0.25 * math.exp(-1.0 / 3.0) - 1e-15
        assert u <= 0.611

        x = 1.0 / (4.0 * t)
        assert (1.0 - math.exp(-x)) <= (x - 0.5 * x * x + (x ** 3) / 6.0) + 1e-15
        lb = (t - 0.5) / (18.0 * t)
        ft = f_t_half(t)
        assert ft >= lb - 1e-15, f"f_t(1/2) bound failed at t={t}: {ft} < {lb}"
        min_taylor_slack = min(min_taylor_slack, ft - lb)

    # B6-5 & B9-T1-1: psi_{u*}(x) >= 0 on support {0} U (1/2, 1], strictly < 0 on 0 < x < 1/2 (incl. x=1/4),
    # and identically 0 at endpoint x = 1/2: 1/4 - u*/2 + (u* - 1/2)/2 = 0 for every permitted t.
    for t_chk in (0.75, 0.875, 1.0):
        uc = u_star(t_chk)
        assert psi_u(0.0, uc) == 0.0
        assert abs(psi_u(0.5, uc)) < 1e-15
        assert all(psi_u(0.5 * j / 20.0, uc) < 0.0 for j in range(1, 20))
        assert psi_u(0.25, uc) < 0.0
        assert all(psi_u(0.5 + 0.5 * j / 100.0, uc) >= -1e-15 for j in range(1, 101))
    for u_frac in (Fraction(57, 100), Fraction(3, 5), Fraction(61, 100)):
        x_half = Fraction(1, 2)
        assert x_half * x_half - u_frac * x_half + x_half * (u_frac - x_half) == 0

    # Exact rational arithmetic verification of 13/1944 = 1/150 + 1/48600 > 1/150 > 1/216 (B3-F)
    ln43_alt4 = Fraction(1, 3) - Fraction(1, 18) + Fraction(1, 81) - Fraction(1, 324)
    assert ln43_alt4 == Fraction(31, 108)
    c_arb_frac = (ln43_alt4 - Fraction(1, 6)) / 18
    assert c_arb_frac == Fraction(13, 1944)
    assert c_arb_frac == Fraction(1, 150) + Fraction(1, 48600)
    assert Fraction(1, 150) - Fraction(1, 216) == Fraction(11, 5400)
    c_arb_exact = (math.log(4.0 / 3.0) - 1.0 / 6.0) / 18.0
    assert c_arb_exact > float(c_arb_frac) > 1.0 / 150.0 > 1.0 / 216.0 > 0.004143

    # B6-3: Regression checks for exact (mu(n), phi(n)) on both squarefree and nonsquarefree n >= 1
    expected_mu_phi = {
        1: (1, 1),
        2: (-1, 1),
        3: (-1, 2),
        4: (0, 2),
        6: (1, 2),
        8: (0, 4),
        9: (0, 6),
        12: (0, 4),
        18: (0, 6),
        25: (0, 20),
        30: (-1, 8),
        36: (0, 12),
    }
    for n_chk, exp_mp in expected_mu_phi.items():
        got_mp = mobius_totient(n_chk)
        assert got_mp == exp_mp, f"mobius_totient({n_chk}) = {got_mp} != {exp_mp}"
        direct_phi = sum(1 for a in range(1, n_chk + 1) if math.gcd(a, n_chk) == 1)
        assert got_mp[1] == direct_phi
    assert mobius_totient(4) == (0, 2)
    assert mobius_totient(12) == (0, 4)
    assert mobius_totient(36) == (0, 12)

    # B3-D: Exact real-level Selberg Lemma 1.1 check at D = 5/2, 7/2, 11/2 (floor(D)^2 <= D^2)
    selberg_logs = []
    for num, den in ((5, 2), (7, 2), (11, 2)):
        d_real = Fraction(num, den)
        fl_d = int(d_real)
        pairs_cnt = fl_d * fl_d
        assert pairs_cnt < d_real * d_real
        if (num, den) == (5, 2):
            assert pairs_cnt == 4 and d_real * d_real == Fraction(25, 4)
            # Admissible Lemma 1.1 fixture: r=3, eps=+1, c=1, I_3={1,2} => q(j) in {4,7} > 5/2
            assert 2 <= d_real < 3 and all((3 * j + 1) > d_real for j in (1, 2))
        g_val = sum(Fraction(1, mobius_totient(m)[1]) for m in range(1, fl_d + 1) if mobius_totient(m)[0] != 0)
        assert float(g_val) > math.log(float(d_real))
        lam_d: dict[int, Fraction] = {}
        for d in range(1, fl_d + 1):
            md, _ = mobius_totient(d)
            if md == 0:
                lam_d[d] = Fraction(0)
                continue
            acc = Fraction(0)
            for m in range(d, fl_d + 1, d):
                mm, pm = mobius_totient(m)
                if mm != 0:
                    mq, _ = mobius_totient(m // d)
                    acc += Fraction(mq * mm, pm)
            lam_d[d] = d * acc / g_val
        assert lam_d[1] == 1 and max(abs(v) for v in lam_d.values()) <= 1
        diag_q = sum(lam_d[d1] * lam_d[d2] / math.lcm(d1, d2) for d1 in range(1, fl_d + 1) for d2 in range(1, fl_d + 1))
        assert diag_q == Fraction(1) / g_val
        selberg_logs.append(f"D={num}/{den}(pairs={pairs_cnt}<{num*num}/{den*den},G={g_val})")

    # Match with r4_4 constant e^{-1/4} - 3/4 at t=1, mu=1/2 (rounded outward-down: >= 0.028800)
    r4_const = math.exp(-0.25) - 0.75
    assert abs(f_t_half(1.0) - r4_const) < 1e-15
    assert 0.028800 < r4_const < 0.028801

    # Numerical root approximation to mu_min(t) = 1 - t/2 - 2t*ln(t/(2t-1)) = 0 (B3-F; unused in lower bounds)
    lo_r, hi_r = 0.70, 0.80
    for _ in range(60):
        mid = 0.5 * (lo_r + hi_r)
        if 1.0 - 0.5 * mid - 2.0 * mid * math.log(mid / (2.0 * mid - 1.0)) > 0.0:
            hi_r = mid
        else:
            lo_r = mid
    t0_approx = 0.5 * (lo_r + hi_r)
    assert abs(t0_approx - 0.7438286338403929) < 1e-12

    # N1 witness: for square N=10000, [1/2, 1/2 + N^-2] maps to a nonempty interval of length < 1 with ZERO integers
    n_sq = 10000
    lo_n1 = math.sqrt(n_sq)
    hi_n1 = lo_n1 * math.exp(math.log(n_sq) / (n_sq * n_sq))
    assert hi_n1 > lo_n1 and hi_n1 - lo_n1 < 1.0 and math.floor(hi_n1) == int(lo_n1)

    # 2B. Analytical constant evaluations (B0 ZFC upper bounds & conditional UHL-2-Moment limit ln(2)/8)
    e_val = math.e
    ln2 = math.log(2.0)
    b0_k1_zfc = 0.125 - (e_val * e_val - 8.0 * e_val + 20.0 - 8.0 * ln2) / 32.0

    def delta_inv(alpha: float) -> float:
        a_star = 0.5 * math.exp(alpha)
        return (0.5 * a_star * a_star - a_star + 0.25 * math.log(a_star)) - (0.125 - 0.5 + 0.25 * math.log(0.5))

    b0_k2_zfc = 0.125 - delta_inv(1.5 - math.log(3.0))
    b0_kinf_zfc = 0.125 - delta_inv(((1.0 - ln2) ** 2) / (0.5 + math.log(0.75)))
    hl_single_arb = ln2 / 8.0
    assert 0.086643397 < hl_single_arb < 0.086643398 < 0.0866434
    assert abs(b0_k1_zfc - 0.121949249163) < 1e-9
    assert abs(b0_k2_zfc - 0.117635460) < 1e-7
    assert abs(b0_kinf_zfc - 0.114722804) < 1e-7

    # 2C. B3-A aligned all-key PL-smooth (sample-mean fallback vs fixed 0.5) & B6-2/B9-T1-2 exact 10-decimal checks
    # Format: (|I|, avg_w0, sm_mean, all_mse, ns_cnt, gty_cnt, nq_cnt,
    #          g1_mean, gm_mean, tot_mean, sm_half, g1_half, gm_half, tot_half)
    expected_decomp = {
        30000: (
            9999, "0.4457025214", "0.0857349423", "0.0756107947", 274, 260, 1,
            "0.0033278097", "0.0067963379", "0.0101241476",
            "0.0871180608", "0.0034908774", "0.0080163887", "0.0115072661",
        ),
        100000: (
            33333, "0.4504943182", "0.0853086637", "0.0778721605", 685, 659, 9,
            "0.0024621495", "0.0049743537", "0.0074365032",
            "0.0865056017", "0.0025373623", "0.0060960789", "0.0086334412",
        ),
    }

    def assert_exact_10dp(val: float, ref_str: str, label: str) -> None:
        got_str = f"{val:.10f}"
        assert got_str == ref_str, f"{label}: formatted {got_str} != {ref_str} (raw={val:.15f})"
        assert abs(val - float(ref_str)) < 1e-10, f"{label}: |{val} - {ref_str}| >= 1e-10"
    print(
        f"[Suite 2] Thm 1B floor=(ln(4/3)-1/6)/18={c_arb_exact:.9f} > 13/1944 = 1/150 + 1/48600 > 1/150 > 1/216 "
        f"(u*<={max_ustar:.4f}, t-u*>={min_margin:.4f}, min_slack~{min_taylor_slack:.2e} [{min_taylor_slack:.8f}], t0~{t0_approx:.11f}):",
        flush=True,
    )
    print(
        f"  Lemma1.1 real D: {'; '.join(selberg_logs)} | mobius_totient(4,12,36)=[(0,2),(0,4),(0,12)] | "
        f"r4_4=e^(-1/4)-3/4={r4_const:.9f}>=0.028800 | B0 ZFC ub: K=1 {b0_k1_zfc:.6f}, K=2 {b0_k2_zfc:.6f}, "
        f"K->inf {b0_kinf_zfc:.6f} | ln(2)/8={hl_single_arb:.9f}",
        flush=True,
    )
    for n_val in (30000, 100000):
        (
            ex_len, ex_avg, ex_sm, ex_all, ex_ns, ex_gty, ex_nq,
            ex_g1, ex_gm, ex_tot_m, ex_sm_h, ex_g1_h, ex_gm_h, ex_tot_h,
        ) = expected_decomp[n_val]
        log_n = math.log(n_val)
        y_cut = math.isqrt(n_val + 2)
        lcm_y = math.lcm(*range(1, y_cut + 1))
        lo, hi = central_window(n_val)
        m_len = hi - lo
        assert m_len == ex_len, f"strict window length mismatch at N={n_val}: {m_len} != {ex_len}"
        primes_all = set(sieve_primes(int(y_cut * log_n) + 5))
        pts = [(m + 2, math.gcd(m + 2, lcm_y), math.log(math.gcd(m, lcm_y)) / log_n) for m in range(lo, hi)]
        z_check = build_z_star(n_val + 2, y_cut, log_n, sieve_primes(y_cut))
        for idx in range(0, m_len, 97):
            u_pt, k_pt, y_pt = pts[idx]
            assert abs(y_pt - z_check[u_pt - 2]) < 1e-13
            assert abs(math.log(k_pt) / log_n - z_check[u_pt]) < 1e-13

        avg_w0 = math.fsum(y for _, _, y in pts) / m_len
        assert_exact_10dp(avg_w0, ex_avg, f"N={n_val} avg_w0")

        # B3-A: Build PL-smooth on ALL attained distinct keys (smooth priority, fallback avg_w0 vs 0.5)
        smooth_map = {k: y for u, k, y in pts if k == u}
        all_keys_mean = {k: (smooth_map[k] if k in smooth_map else avg_w0) for _, k, _ in pts}
        all_keys_half = {k: (smooth_map[k] if k in smooth_map else 0.5) for _, k, _ in pts}

        sorted_all_mean = sorted((math.log(k) / log_n, v) for k, v in all_keys_mean.items())
        sorted_all_half = sorted((math.log(k) / log_n, v) for k, v in all_keys_half.items())
        sorted_sm = sorted((math.log(k) / log_n, v) for k, v in smooth_map.items())

        lip_all_mean = max(abs(y2 - y1) / (x2 - x1) for (x1, y1), (x2, y2) in zip(sorted_all_mean, sorted_all_mean[1:]))
        lip_all_half = max(abs(y2 - y1) / (x2 - x1) for (x1, y1), (x2, y2) in zip(sorted_all_half, sorted_all_half[1:]))
        lip_sm = max(abs(y2 - y1) / (x2 - x1) for (x1, y1), (x2, y2) in zip(sorted_sm, sorted_sm[1:]))
        assert abs(lip_all_mean - lip_sm) < 1e-9 and abs(lip_all_half - lip_sm) < 1e-9
        assert lip_all_mean > 0.05 * n_val * log_n

        # Verify zero smooth-nonsmooth collisions for s = +2 and compute exact losses & positive ANOVA reductions
        ns_fibers: dict[int, list[tuple[int, float]]] = defaultdict(list)
        for u, k, y in pts:
            if k != u:
                assert k not in smooth_map, "unexpected collision for positive shift s=+2"
                ns_fibers[k].append((u, y))

        mse_sm_mean = math.fsum((y - all_keys_mean[k]) ** 2 for _, k, y in pts) / m_len
        mse_sm_half = math.fsum((y - all_keys_half[k]) ** 2 for _, k, y in pts) / m_len
        fiber_means: dict[int, float] = {}
        gain_single = gain_many = 0.0
        gain_single_h = gain_many_h = 0.0
        n_sing = n_sing_gt_y = n_sing_near_q = 0
        for k, vals in ns_fibers.items():
            cnt = len(vals)
            mu_k = math.fsum(y for _, y in vals) / cnt
            fiber_means[k] = mu_k
            red_m = cnt * ((mu_k - avg_w0) ** 2) / m_len
            red_h = cnt * ((mu_k - 0.5) ** 2) / m_len
            if cnt == 1:
                n_sing += 1
                gain_single += red_m
                gain_single_h += red_h
                u0 = vals[0][0]
                if k > y_cut:
                    n_sing_gt_y += 1
                if u0 % k == 0 and y_cut < (u0 // k) < y_cut * log_n and (u0 // k) in primes_all:
                    n_sing_near_q += 1
            else:
                gain_many += red_m
                gain_many_h += red_h
        mse_all = math.fsum(
            math.fsum((y - fiber_means[k]) ** 2 for _, y in vals)
            for k, vals in ns_fibers.items()
        ) / m_len

        tot_red_m = mse_sm_mean - mse_all
        tot_red_h = mse_sm_half - mse_all
        assert gain_single > 0.0 and gain_many > 0.0 and tot_red_m > 0.0
        assert gain_single_h > 0.0 and gain_many_h > 0.0 and tot_red_h > 0.0
        assert abs(tot_red_m - (gain_single + gain_many)) < 1e-14
        assert abs(tot_red_h - (gain_single_h + gain_many_h)) < 1e-14
        assert gain_many > gain_single and gain_many_h > gain_single_h
        assert_exact_10dp(mse_sm_mean, ex_sm, f"N={n_val} mse_sm_mean")
        assert_exact_10dp(mse_all, ex_all, f"N={n_val} mse_all")
        assert_exact_10dp(mse_sm_half, ex_sm_h, f"N={n_val} mse_sm_half")
        assert n_sing == ex_ns and n_sing_gt_y == ex_gty and n_sing_near_q == ex_nq
        assert_exact_10dp(gain_single, ex_g1, f"N={n_val} gain_single")
        assert_exact_10dp(gain_many, ex_gm, f"N={n_val} gain_many")
        assert_exact_10dp(tot_red_m, ex_tot_m, f"N={n_val} tot_red_m")
        assert_exact_10dp(gain_single_h, ex_g1_h, f"N={n_val} gain_single_h")
        assert_exact_10dp(gain_many_h, ex_gm_h, f"N={n_val} gain_many_h")
        assert_exact_10dp(tot_red_h, ex_tot_h, f"N={n_val} tot_red_h")
        print(
            f"  N={n_val:6d}(|I|={m_len:5d}, keys={len(sorted_all_mean)}): PL-sm(mean={avg_w0:.6f})={mse_sm_mean:.6f} "
            f"[0.5:{mse_sm_half:.6f}] (all-key Lip={lip_all_mean:.3e}==sm) -> PL-all={mse_all:.6f} | "
            f"red(sm-all): sing=+{gain_single:.6f}[+{gain_single_h:.6f}] ({n_sing}:{n_sing_gt_y} k>Y,{n_sing_near_q} q) + "
            f"rep=+{gain_many:.6f}[+{gain_many_h:.6f}] = +{tot_red_m:.6f}[+{tot_red_h:.6f}]",
            flush=True,
        )

    # 2D. B3-B & B6-1 negative-shift boundary collision witnesses (exact bound ceil(|s|/2) & v2(u)=floor(log2 Y) iff)
    #     Odd collision family:  u = 2^j(2^{j-1}+1), N = 3u + 2,   s = -1  (N=434, 24962; ceil(1/2)=1 > floor(1/2)=0)
    #     Even collision family: u = 2^j(2^{j-1}+1), N = 3(u + 3), s = -4  (N=441, 24969; ceil(4/2)=2)
    coll_specs = [
        (4, -1, 434, 20, 144),
        (7, -1, 24962, 157, 8320),
        (4, -4, 441, 21, 144),
        (7, -4, 24969, 158, 8320),
    ]
    coll_logs = []
    for j_exp, s_col, ex_n, ex_y, ex_u in coll_specs:
        u_col = (1 << j_exp) * ((1 << (j_exp - 1)) + 1)
        n_col = (3 * u_col + 2) if (s_col == -1) else (3 * (u_col + 3))
        y_col = math.isqrt(n_col + abs(s_col))
        assert u_col == ex_u and n_col == ex_n and y_col == ex_y
        assert (1 << j_exp) <= y_col < (1 << (j_exp + 1))
        # B6-1 exact 2-adic valuation saturation: v2(u) == floor(log2 Y)
        assert ((u_col & -u_col).bit_length() - 1) == (y_col.bit_length() - 1) == j_exp
        lo_c, hi_c = central_window(n_col)
        assert lo_c + s_col <= u_col < 2 * u_col < hi_c + s_col
        lcm_c = math.lcm(*range(1, y_col + 1))
        assert math.gcd(u_col, lcm_c) == u_col and math.gcd(2 * u_col, lcm_c) == u_col
        log_c = math.log(n_col)
        z_col = build_z_star(n_col + abs(s_col), y_col, log_c, sieve_primes(y_col))
        assert abs(z_col[u_col] - z_col[2 * u_col]) < 1e-14
        sm_keys = {u for u in range(lo_c + s_col, hi_c + s_col) if math.gcd(u, lcm_c) == u}
        n_boundary_coll = sum(
            1 for u in range(lo_c + s_col, hi_c + s_col)
            if math.gcd(u, lcm_c) != u and math.gcd(u, lcm_c) in sm_keys
        )
        ceil_bound = (abs(s_col) + 1) // 2
        assert 1 <= n_boundary_coll <= ceil_bound
        if s_col == -1:
            assert n_boundary_coll == 1 and n_boundary_coll > abs(s_col) // 2
        # Verify B3-A aligned all-key PL-smooth has FINITE global Lipschitz slope on negative shifts too
        if j_exp == 4:
            avg_c = math.fsum(z_col[m] for m in range(lo_c, hi_c)) / (hi_c - lo_c)
            all_k_c: dict[int, float] = {}
            for m in range(lo_c, hi_c):
                u_pt = m + s_col
                k_pt = math.gcd(u_pt, lcm_c)
                if k_pt in sm_keys:
                    all_k_c[k_pt] = z_col[k_pt - s_col]
                elif k_pt not in all_k_c:
                    all_k_c[k_pt] = avg_c
            knots_c = sorted((math.log(k) / log_c, v) for k, v in all_k_c.items())
            lip_c = max(abs(y2 - y1) / (x2 - x1) for (x1, y1), (x2, y2) in zip(knots_c, knots_c[1:]))
            assert math.isfinite(lip_c) and lip_c < 2.0 * n_col * log_c
            if n_col == 441:
                assert abs(z_col[u_col - s_col] - math.log(4.0) / math.log(441.0)) < 1e-14
        coll_logs.append(f"N={n_col}(s={s_col},Y={y_col},u={u_col},v2={j_exp},coll={n_boundary_coll}<={ceil_bound})")

    # B6-1 noncollision witness: N=134, s=-1, Y=11, I-1=[44,88], u=44 in (134/3-1, 134/3-1/2), v2(44)=2 < floor(log2 11)=3
    n_nc, s_nc = 134, -1
    y_nc = math.isqrt(n_nc + abs(s_nc))
    assert y_nc == 11
    lo_nc, hi_nc = central_window(n_nc)
    assert lo_nc + s_nc == 44 and hi_nc + s_nc - 1 == 88
    u_nc = 44
    assert (n_nc / 3.0 + s_nc) < u_nc < (n_nc / 3.0 + s_nc / 2.0)
    assert ((u_nc & -u_nc).bit_length() - 1) == 2 < 3 == (y_nc.bit_length() - 1)
    lcm_nc = math.lcm(*range(1, y_nc + 1))
    assert math.gcd(u_nc, lcm_nc) == 44 and math.gcd(2 * u_nc, lcm_nc) == 88
    z_nc = build_z_star(n_nc + abs(s_nc), y_nc, math.log(n_nc), sieve_primes(y_nc))
    assert abs((z_nc[88] - z_nc[44]) - math.log(2.0) / math.log(n_nc)) < 1e-14
    sm_nc = {u for u in range(lo_nc + s_nc, hi_nc + s_nc) if math.gcd(u, lcm_nc) == u}
    n_nc_coll = sum(
        1 for u in range(lo_nc + s_nc, hi_nc + s_nc)
        if math.gcd(u, lcm_nc) != u and math.gcd(u, lcm_nc) in sm_nc
    )
    assert n_nc_coll == 0

    print(f"  B3-B/B6-1 neg-shift collisions (ceil(|s|/2)): {'; '.join(coll_logs)}", flush=True)
    print(
        f"  B6-1 noncollision witness: N={n_nc}(s={s_nc},Y={y_nc},I-1=[{lo_nc+s_nc},{hi_nc+s_nc-1}], "
        f"u=44,2u=88, keys=44,88, v2(44)=2<3, coll={n_nc_coll})",
        flush=True,
    )
    print("[Suite 2 PASS] Numerical spot-checks for Thm 1B constants & exact-key finite decomposition passed.", flush=True)


def suite3_thm2_finite_regression() -> None:
    """Suite 3: Finite regression checks for Theorem 2 shells & subproduct behavior."""
    primes = sieve_primes(31000)
    pset = set(primes)
    _, lam = mobius_and_liouville(31000)

    # 3A. Fixed-parity shell equality & mixed-parity 2k-th moments (k=1,2,3)
    test_cases = [
        (210, [11, 13]),
        (2310, [13, 17, 19, 23]),
        (30030, [17, 19, 23, 29]),
    ]
    print("[Suite 3] All-2k Transition-Shell lambda-Blindness (k=1,2,3):", flush=True)
    for n_val, facs in test_cases:
        divs = [(1, 1, 0)]
        for p in facs:
            divs += [(d * p, -m, w + 1) for d, m, w in divs]
        pairs = [
            (d1, m1, w1, d2, m2, w2, pow(d1, -1, d2))
            for d1, m1, w1 in divs
            for d2, m2, w2 in divs
            if d1 > 1 and d2 > 1 and math.gcd(d1, d2) == 1
        ]
        m_cnt = len(pairs)
        assert sum((m1 * m2) ** 2 for _, m1, _, _, m2, _, _ in pairs) == m_cnt

        by_shell: dict[tuple[int, int], list[tuple[int, int, int, int, int]]] = defaultdict(list)
        for d1, m1, w1, d2, m2, w2, inv in pairs:
            by_shell[(w1, w2)].append((d1, m1, d2, m2, inv))
        max_shell_diff = 0.0
        for sh_pairs in by_shell.values():
            for k in (1, 2, 3):
                m_mu = m_mu2 = 0.0
                for s in range(1, 21):
                    s1 = s2 = 0.0j
                    for _, m1, d2, m2, inv in sh_pairs:
                        ph = cmath.exp(2j * math.pi * ((s * n_val * inv) % d2) / d2)
                        s1 += (m1 * m2) * ph
                        s2 += ph
                    m_mu += abs(s1) ** (2 * k)
                    m_mu2 += abs(s2) ** (2 * k)
                max_shell_diff = max(max_shell_diff, abs(m_mu - m_mu2))
        assert max_shell_diff < 1e-10

        s_max = 40
        moms_mu = [0.0, 0.0, 0.0]
        moms_mu2 = [0.0, 0.0, 0.0]
        for s in range(1, s_max + 1):
            s1 = s2 = 0.0j
            for _, m1, _, d2, m2, _, inv in pairs:
                ph = cmath.exp(2j * math.pi * ((s * n_val * inv) % d2) / d2)
                s1 += (m1 * m2) * ph
                s2 += ph
            a1, a2 = abs(s1), abs(s2)
            for idx, k in enumerate((1, 2, 3)):
                moms_mu[idx] += a1 ** (2 * k)
                moms_mu2[idx] += a2 ** (2 * k)
        ratios = [((moms_mu[i] / s_max) / (m_cnt ** (i + 1)), (moms_mu2[i] / s_max) / (m_cnt ** (i + 1))) for i in range(3)]
        if n_val == 210:
            for r1, r2 in ratios:
                assert abs(r1 - r2) < 1e-12
        else:
            assert ratios[2][1] > ratios[2][0] * 2.0
        print(
            f"  N={n_val:5d} | M={m_cnt:2d} | shell_diff={max_shell_diff:.1e} | "
            f"2k=2:({ratios[0][0]:.3f},{ratios[0][1]:.3f}) "
            f"2k=4:({ratios[1][0]:.3f},{ratios[1][1]:.3f}) "
            f"2k=6:({ratios[2][0]:.3f},{ratios[2][1]:.3f})",
            flush=True,
        )

    # 3B. Full coprime primorial Q(N) uniform sufficiency + N=210 failure + B6-4 N=202 non-failure witness
    print("[Suite 3] Full-Q(N) Uniform Sufficiency & Proper-Subproduct Witnesses (B6-4):", flush=True)
    for n_val in (210, 2310, 30030):
        sq = math.isqrt(n_val)
        q_primes = [p for p in primes if p <= sq and n_val % p != 0]
        safe_cnt = wm_safe = m0 = m1 = mge2 = pos_wm = pos_comp = 0
        for x in range(sq + 1, n_val - sq):
            if math.gcd(x, n_val) != 1 or math.gcd(n_val - x, n_val) != 1:
                continue
            r = sum(1 for p in q_primes if (x % p == 0) or ((n_val - x) % p == 0))
            wm = 1 - lam[x] * lam[n_val - x]
            if r == 0:
                safe_cnt += 1
                wm_safe += wm
                assert x in pset and (n_val - x) in pset and wm == 0
            if wm > 0:
                pos_wm += 1
                if (x not in pset) or ((n_val - x) not in pset):
                    pos_comp += 1
            m0 += wm
            m1 += -r * wm
            mge2 += ((1 if r == 0 else 0) - 1 + r) * wm
        assert safe_cnt > 0 and wm_safe == 0 and m0 + m1 + mge2 == 0 and pos_comp == pos_wm > 0
        print(
            f"  N={n_val:5d} (full Q) | |G_Q*|={safe_cnt:4d} | wm(G_Q*)=0 | "
            f"shells=({m0}, {m1}, +{mge2}) sum=0 | composites={pos_comp}/{pos_wm}",
            flush=True,
        )

    # Failure witness: N=210, Q_sub=13 -> (121, 89) safe mod 13 yet w_- = 2 > 0
    x_ce, y_ce, n_ce, q_sub = 121, 89, 210, 13
    assert x_ce + y_ce == n_ce and math.isqrt(n_ce) < x_ce < n_ce - math.isqrt(n_ce)
    assert math.gcd(x_ce * y_ce, n_ce * q_sub) == 1
    wm_ce = 1 - lam[x_ce] * lam[y_ce]
    assert wm_ce == 2, f"expected w_-(121,89)=2, got {wm_ce}"

    # B6-4 complementary non-failure witness: N=202, full primes {3,5,7,11,13} vs proper subproduct Q'=1155={3,5,7,11}
    n_202 = 202
    sq_202 = math.isqrt(n_202)
    q_full_202 = [p for p in primes if p <= sq_202 and n_202 % p != 0]
    q_sub_202 = [p for p in q_full_202 if p != 13]
    assert q_full_202 == [3, 5, 7, 11, 13] and math.prod(q_full_202) == 15015
    assert q_sub_202 == [3, 5, 7, 11] and math.prod(q_sub_202) == 1155
    assert 13 * 13 == 169 < n_202 < 13 * 17 and (n_202 - 169) == 33 and math.gcd(33, 1155) == 33

    def comb_shells(n_target: int, sq_lim: int, qp: list[int]) -> tuple[list[int], int, tuple[int, int, int]]:
        safe_pts: list[int] = []
        wm_s = m0_v = m1_v = mge2_v = 0
        for x in range(sq_lim + 1, n_target - sq_lim):
            if math.gcd(x, n_target) != 1 or math.gcd(n_target - x, n_target) != 1:
                continue
            r = sum(1 for p in qp if (x % p == 0) or ((n_target - x) % p == 0))
            wm = 1 - lam[x] * lam[n_target - x]
            if r == 0:
                safe_pts.append(x)
                wm_s += wm
            m0_v += wm
            m1_v += -r * wm
            mge2_v += ((1 if r == 0 else 0) - 1 + r) * wm
        return safe_pts, wm_s, (m0_v, m1_v, mge2_v)

    safe_full_202, wm_full_202, sh_full_202 = comb_shells(n_202, sq_202, q_full_202)
    safe_sub_202, wm_sub_202, sh_sub_202 = comb_shells(n_202, sq_202, q_sub_202)
    assert safe_sub_202 == safe_full_202 and len(safe_sub_202) == 10
    assert all((x in pset and (n_202 - x) in pset) for x in safe_sub_202)
    assert wm_full_202 == 0 and wm_sub_202 == 0
    assert sh_full_202 == (88, -144, 56) and sum(sh_full_202) == 0
    assert sh_sub_202 == (88, -128, 40) and sum(sh_sub_202) == 0

    print(f"  Subproduct failure witness: N=210, Q_sub=13, (x,y)=(121,89) safe mod 13 yet w_-={wm_ce} > 0.", flush=True)
    print(
        f"  B6-4 non-failure witness:   N=202, Q'=1155 (drop 13; 169+33 excl. by 3*11) -> same {len(safe_sub_202)} "
        f"prime pairs (w_-=0), shells={sh_sub_202} sum=0 (full Q=15015 shells={sh_full_202} sum=0).",
        flush=True,
    )
    print("[Suite 3 PASS] Finite regression checks for Thm 2 shells & subproduct witnesses passed.", flush=True)


def compute_t_bilin(f: list[int], n_val: int) -> tuple[float, float]:
    """r5_1 intrinsic Model-P1 lift bilinear functional T_bilin(f)."""
    g = [0.0] * (n_val + 1)
    for s in range(2, n_val + 1):
        if f[s]:
            ls = math.log(s)
            sk = s
            while sk <= n_val:
                g[sk] += ls
                sk *= s
    e = [0.0] * (n_val + 1)
    for d in range(2, n_val + 1):
        gd = g[d]
        if gd:
            for m in range(d, n_val + 1, d):
                e[m] += gd
    for n in range(2, n_val + 1):
        e[n] -= math.log(n)
    div_f = [0] * (n_val + 1)
    for d in range(2, n_val + 1):
        if f[d]:
            for m in range(2 * d, n_val + 1, d):
                div_f[m] += 1
    return sum(e[n] * div_f[n] for n in range(2, n_val + 1)), sum(abs(e[n]) for n in range(2, n_val + 1))


def suite4_appendix_a_finite_regression() -> None:
    """Suite 4: Finite regression checks for Appendix A identities & scoped benchmarks."""
    primes = sieve_primes(31000)
    pset = set(primes)

    # 4A. Exact Gate 2 identity for all 31 nonunit squarefree divisors of 13*17*19*23*29
    facs5 = [13, 17, 19, 23, 29]
    divs5 = [(1, 1, 0)]
    for p in facs5:
        divs5 += [(d * p, -mu_d, w + 1) for d, mu_d, w in divs5]
    max_err_mu = max_err_mu2 = 0.0
    for m, _, r in divs5:
        if m == 1:
            continue
        m_divs = [(d, mu_d) for d, mu_d, _ in divs5 if m % d == 0]
        val_mu = val_mu2 = 0.0
        for e, _ in m_divs:
            val_mu += -sum(mu_d * math.log(d) for d, mu_d in m_divs if e % d == 0)
            val_mu2 += -sum(math.log(d) for d, _ in m_divs if e % d == 0)
        max_err_mu = max(max_err_mu, abs(val_mu - math.log(m)))
        max_err_mu2 = max(max_err_mu2, abs((val_mu2 - math.log(m)) + (3 ** (r - 1) + 1) * math.log(m)))
    assert max_err_mu < 1e-12 and max_err_mu2 < 1e-11

    # 4B. Complete-period DC ratio vs short-interval sum & primorial (L/log L)^4 scaling
    assert abs(((3 + 2) / (3 - 2)) - 5.0) < 1e-15
    dc_pow2_15 = math.prod((p + 2) / (p - 2) for p in primes if 3 <= p <= math.isqrt(32768))
    dc_prim_6 = math.prod((p + 2) / (p - 2) for p in primes if 17 <= p <= math.isqrt(30030))
    assert dc_pow2_15 / dc_prim_6 > 40.0
    excl_factor_2500 = math.prod((p + 2) / (p - 2) for p in primes if 3 <= p <= 2500)
    assert excl_factor_2500 > 1000.0

    # Expected N5 & B3-C leak filter counts & values: (filtered_cnt, total_rough_cnt, tb_filtered, tb_unfiltered)
    expected_leak = {
        202: (13, 13, 114.94412903810824, 114.94412903810824),
        210: (5, 16, 40.998264258678425, 146.90122945838644),
        2310: (88, 156, 1272.4279170361124, 2336.78967380264),
        30030: (1387, 1387, 28246.493926919797, 28246.493926919797),
    }

    print(
        f"[Suite 4] Gate 2 err: mu={max_err_mu:.2e}, mu^2={max_err_mu2:.2e} | "
        f"DC(Q=3)=5.0, DC(2^15)={dc_pow2_15:.1f}x vs DC(30030)={dc_prim_6:.2f}x ({dc_pow2_15/dc_prim_6:.1f}x gap), "
        f"excl(<=2500)={excl_factor_2500:.1f}x:",
        flush=True,
    )
    for n_val in (202, 210, 2310, 30030, 1001):
        sq = math.isqrt(n_val)
        q_primes = [p for p in primes if p <= sq and n_val % p != 0]
        dc_mu_per = math.prod(1.0 - 2.0 / p for p in q_primes)
        dc_mu2_per = math.prod(1.0 + 2.0 / p for p in q_primes)
        sum_f_mu = sum_f_mu2 = 0
        j_g2_mu2 = 0.0
        for x in range(sq + 1, n_val - sq):
            if math.gcd(x, n_val) != 1 or math.gcd(n_val - x, n_val) != 1:
                continue
            fx = [p for p in q_primes if x % p == 0]
            fy = [p for p in q_primes if (n_val - x) % p == 0]
            rx, ry = len(fx), len(fy)
            if rx == 0 and ry == 0:
                sum_f_mu += 1
            sum_f_mu2 += 1 << (rx + ry)
            if rx >= 1:
                j_g2_mu2 += ((3 ** (rx - 1) + 1) * sum(math.log(p) for p in fx)) ** 2
            if ry >= 1:
                j_g2_mu2 += ((3 ** (ry - 1) + 1) * sum(math.log(p) for p in fy)) ** 2

        f_true = [1 if n in pset else 0 for n in range(n_val + 1)]
        tb_true, l1_true = compute_t_bilin(f_true, n_val)
        assert abs(tb_true) < 1e-10 and l1_true < 1e-10

        f_single_n = [0] * (n_val + 1)
        f_single_n[n_val] = 1
        tb_single_n, _ = compute_t_bilin(f_single_n, n_val)
        assert abs(tb_single_n) < 1e-12

        if n_val % 2 == 0:
            dc_ratio_per = dc_mu2_per / dc_mu_per
            f_shad = f_true[:]
            del_hi = [p for p in primes if n_val // 2 <= p < n_val and (n_val - p) in pset]
            for p in del_hi:
                f_shad[p] = 0
            added = 0
            for c in range(n_val - 1, n_val // 2, -1):
                if added >= len(del_hi):
                    break
                if c not in pset and (n_val - c) not in pset and math.gcd(c, 30) == 1:
                    f_shad[c] = 1
                    added += 1

            # N5 & B3-C: f_leak with gcd(c, N) = 1 filter vs unfiltered rough composites & exact omega(c)log(c) sum
            cut4 = int(n_val ** 0.25)
            p_le_cut4 = [p for p in primes if p <= cut4]
            rough_all = [
                c for c in range(n_val // 2 + 1, n_val)
                if c not in pset and all(c % p != 0 for p in p_le_cut4)
            ]
            rough_cop = [c for c in rough_all if math.gcd(c, n_val) == 1]
            if n_val == 202:
                assert cut4 == 3 and (202 % 101 == 0) and 101 > cut4
                assert len(rough_all) == len(rough_cop) == 13

            f_leak = f_true[:]
            for c in rough_cop:
                f_leak[c] = 1
            tb_shad, _ = compute_t_bilin(f_shad, n_val)
            tb_leak, _ = compute_t_bilin(f_leak, n_val)
            exact_leak_sum = math.fsum(count_distinct_prime_factors(c) * math.log(c) for c in rough_cop)
            assert abs(tb_leak - exact_leak_sum) < 1e-10

            exact_unfilt_sum = math.fsum(count_distinct_prime_factors(c) * math.log(c) for c in rough_all)
            if n_val <= 2310:
                f_unfilt = f_true[:]
                for c in rough_all:
                    f_unfilt[c] = 1
                tb_unfilt, _ = compute_t_bilin(f_unfilt, n_val)
                assert abs(tb_unfilt - exact_unfilt_sum) < 1e-10
            else:
                tb_unfilt = exact_unfilt_sum

            ex_cop, ex_all_c, ex_tb_f, ex_tb_u = expected_leak[n_val]
            assert len(rough_cop) == ex_cop and len(rough_all) == ex_all_c
            assert abs(tb_leak - ex_tb_f) < 1e-8 and abs(tb_unfilt - ex_tb_u) < 1e-8
            assert tb_shad > 10.0 and tb_leak > 30.0
            print(
                f"  N={n_val:5d}(even) | DC={dc_ratio_per:5.2f}x vs short={sum_f_mu2/sum_f_mu:4.1f}x | "
                f"J_G2={j_g2_mu2:9.1f} | shad({len(del_hi)}/{added})={tb_shad:+8.1f} | "
                f"leak({ex_cop}/{ex_all_c} cop)={tb_leak:.6f} (unfilt={tb_unfilt:.6f})",
                flush=True,
            )
        else:
            assert dc_mu_per == 0.0 and sum_f_mu == 0
            print(
                f"  N={n_val:5d}(odd)  | full-per F_mu=0.0 (2|Q) | short F_mu=0 | "
                f"J_G2={j_g2_mu2:9.1f} | T_bilin: 1_P=0, 1_{{N}}=0 (one-sided only)",
                flush=True,
            )
    print("[Suite 4 PASS] Finite regression checks for Appendix A identities & scoped benchmarks passed.", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    suite1_thm1a_finite_regression()
    suite2_thm1b_1c_finite_regression()
    suite3_thm2_finite_regression()
    suite4_appendix_a_finite_regression()
    dt = time.perf_counter() - t0
    print(f"ALL 4 FINITE REGRESSION SUITES PASSED (0 errors) in {dt:.2f} s.", flush=True)


if __name__ == "__main__":
    main()
