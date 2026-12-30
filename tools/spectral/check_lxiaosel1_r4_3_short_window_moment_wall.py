#!/usr/bin/env python3
"""
Wave9 Round-5 Candidate Verification & Regression Script (`r4_3_v7_pr_ready`):
  Candidate package v7 prepared for independent Codex sign-off, closing the
  sole MINOR catch (B27-T1-1) from signoff_b27_r4_3_v6.md while preserving
  all 52 prior closures from Batch-25, Batch-22, Batch-18, Batch-14, Batch-6,
  sealed bundle 3 and Batch-2.

SCOPE DISCLAIMER (Strict Honesty & Tier Hygiene; aligns with studies/README.md):
  Finite checks cover specified identities, finite constructions and samples.
  Exact / rational labels are reserved strictly for pure int / Fraction checks
  with zero floating-point tolerance; all float checks are labeled NUMERICAL
  or FLOATING-POINT; heuristic curves are labeled HEURISTIC.
    - EXACT INTEGER / EXACT RATIONAL: PEEL-2/3/4 & EXACT-Y2 (scaled integers),
      deterministic k-factorial wall (Suite 4B), M3 adjacent-ones (m=4,8,10,100)
      + A4 exact-mean-matched cluster (H=4,8,16,32) + A4 H=2 periodic-1000 +
      B14-T2-2/B22-T2-1 odd H=1..9 zero-extended vs cyclic family (H^2-1)/(6H^3)
      (vanishing at H=1, strictly positive for odd H>=3) + B18-T4-2
      m=8,K=2560,M=40960 cancellation witness & exact 1/2 > 2/5 > 1/e + B25-T1-3
      Z/4Z nonzero-lag M_2^neq witness (1100 -> 1/8 vs 1010 -> 0) (Suite 4D),
      B14-T2-4 (N=2^40+6) & B18-T4-1 (j=36, N=2^84+2^36) integer dyadic base
      witnesses (Suite 1D), ZFC S_N diff & overlap sandwich on [3,N-3] + A5
      zero-extended vs cyclic autocorrelation checks (Suite 5A/5B), mod-3 rule /
      d=+-1 quartet + N=12 witness / Gate 2 set witness (Suite 5C, n7), n1 /
      B25-T1-1 exact support (either parity suffices; dropping both fails) &
      drift checks (Suite 1B/1E), B25-T1-2 & B27-T1-1 z^2 vs log-zeta linear-term
      real-axis sign & complex-strip sign-change rational checks (Suite 2C), M=7 & Rudin-Shapiro P_m/Q_m (Suite
      6A/6B, m1), F_2(1/2)=3, discriminant H=2..200 & Q_H coefficient/magnitude
      monotonicity H=4..200 (Suite 6C, B14-T2-9, B18-T4-3), independent
      full-minus-truncated R_2^Fej (Suite 6D-2).
    - NUMERICAL / FLOATING-POINT / EMPIRICAL: J_psi & Fejer CS (Suite 1A/1B,
      n8 & B14-T2-5 unrounded common-denominator 0.02889), Saffari-Vaughan
      finite tail samples (Suite 1C, illustrative only), X_min range check
      (Suite 1D), A2 & B14-T2-3 t=N^(1/4)<=sqrt(X) power-range check & Lemma 1.1
      floating-point grid check (Suite 1E), SV-90 splitting, odd-z/odd-v branch
      factors 1/(2e^x) vs 1/(2e^(2x)) & paired geometric mean (Suite 2,
      B14-T2-1), 2^12 float Bernoulli enumeration (Suite 4A, m2), L^{2k} floor
      (Suite 4C), fixed-k=2 vs Stirling & B18-T4-2 float parameter check
      (Suite 4E, B18-T4-4), Minkowski m=14 bounds (Suite 6B), finite-H roots
      rho_*(H) & H*rho_*(H) (Suite 6C, B14-T2-9), Fourier quadrature (Suite 6D-1).
  Asymptotic conclusions, conditional derivations (RH / GM-87 Corollary /
  GM-Var-Short / UHL-2-Short / HL-2 / HL-3), local li centering vs global
  centering, cross-term bounds, MS-04 attribution, and SV-90/SV-91/IP-40/IP-41
  scoping are established in REPORT.md, NOT inferred from finite script pass.
  Fixed-even binary Goldbach (1+1) is NOT proved; Selberg's parity barrier
  w_- = 1 - lam x lam is NOT broken.

Upstream baseline: a1f9df0 (SV-90 / SV-91 / IP-40 / IP-41).

Execution contract:
  python -E -S -B -X utf8 verify_r4_3_v7_pr_ready.py
  Pure Python 3.12 stdlib only (cmath, fractions, math, random, time),
  portable runtime sanity guard (< 10.0 s), stdout < 9.5 KB, stderr 0 B,
  EXIT 0, zero __pycache__ / temp files.
"""

import cmath
from fractions import Fraction
import math
import random
import time

EULER_GAMMA = 0.5772156649015328606
# Heuristic dyadic [X, 2X] secondary constant for growing h under a sharper
# o(hX) off-diagonal remainder: diagonal (2*log(2) - 2) + Gallagher / MS-04
# eq. (16), p. 4 (via R_2(h)) singular-series constant (2 - gamma - log(2*pi)).
# (UHL-2-Short) itself controls the leading term h*X*log(X/h) ONLY. (n5)
DYADIC_HEURISTIC_CONST = 2.0 * math.log(2.0) - EULER_GAMMA - math.log(2.0 * math.pi)


def sieve_spf(limit):
    """Smallest prime factor table up to limit (inclusive)."""
    spf = list(range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    r = int(math.isqrt(limit))
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def compute_omega_and_lambda(limit, spf):
    """Compute Omega(n), von Mangoldt Lambda(n), and is_prime indicator."""
    omega = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    is_prime = [0] * (limit + 1)
    for n in range(2, limit + 1):
        p = spf[n]
        omega[n] = omega[n // p] + 1
        if p == n:
            is_prime[n] = 1
            lp = math.log(n)
            pk = n
            while pk <= limit:
                lam[pk] = lp
                pk *= n
    return omega, lam, is_prime


def cyclic_prefix_int(arr):
    """Doubled-period exact integer prefix sums for cyclic window queries."""
    n = len(arr)
    pref = [0] * (2 * n + 1)
    s = 0
    for i in range(2 * n):
        s += arr[i if i < n else i - n]
        pref[i + 1] = s
    return pref


def cyclic_prefix_float(arr):
    """Doubled-period floating-point prefix sums (kept separate from int sums)."""
    n = len(arr)
    pref = [0.0] * (2 * n + 1)
    s = 0.0
    for i in range(2 * n):
        s += arr[i if i < n else i - n]
        pref[i + 1] = s
    return pref


def build_cyclic_odd_primes(N, is_prime):
    """Full odd primes in [3, N-1] on G = Z/MZ (M = N//2), matching Thm 2A(1)."""
    assert N % 2 == 0 and N >= 6
    M = N // 2
    f_P = [0] * M
    for k in range(1, M):
        if is_prime[2 * k + 1]:
            f_P[k] = 1
    return f_P, sum(f_P)


def build_truncated_prime_and_SN(N, is_prime):
    """Clipped odd primes in [3, N-3] and S_N = (P cap [3,N-3]) \\ D_N on G = Z/MZ.

    Strictly matches Thm 5: k runs over 1..M-2 (2k+1 in [3, N-3]), excluding
    both n=1 (k=0) and n=N-1 (k=M-1, e.g., prime 49999 at N=50000).
    """
    assert N % 2 == 0 and N >= 6
    M = N // 2
    f_P = [0] * M
    for k in range(1, M - 1):
        if is_prime[2 * k + 1]:
            f_P[k] = 1
    f_SN = list(f_P)
    D_N_indices = []
    for k in range(1, M - 1):
        p = 2 * k + 1
        if f_P[k]:
            q = N - p
            if 3 <= q <= N - 3 and is_prime[q]:
                f_SN[k] = 0
                D_N_indices.append(k)
    return f_P, f_SN, D_N_indices, len(D_N_indices), sum(f_P)


def sparse_window_histogram(pos, M, H):
    """Exact window-count histogram on Z/MZ for sorted 1-positions pos (1<=H<M)."""
    assert 1 <= H < M
    init_cnt = 0
    delta = {}
    for p in pos:
        if p < H - 1:
            init_cnt += 1
            delta[p + 1] = delta.get(p + 1, 0) - 1
            s = M + p - H + 1
            delta[s] = delta.get(s, 0) + 1
        elif p == H - 1:
            init_cnt += 1
            delta[H] = delta.get(H, 0) - 1
        else:
            s = p - H + 1
            delta[s] = delta.get(s, 0) + 1
            if p + 1 < M:
                delta[p + 1] = delta.get(p + 1, 0) - 1
    hist = {}
    prev = 0
    cur = init_cnt
    for x in sorted(delta):
        if x > prev:
            hist[cur] = hist.get(cur, 0) + (x - prev)
        cur += delta[x]
        prev = x
    if prev < M:
        hist[cur] = hist.get(cur, 0) + (M - prev)
    assert sum(hist.values()) == M
    assert sum(c * cnt for c, cnt in hist.items()) == H * len(pos)
    return hist


# ---------------------------------------------------------------------------
# Suite 1: Prime Short-Interval Variance, Fejer L^2, B14-T2-3/4/5, A2 & n1/n8
# ---------------------------------------------------------------------------

def run_suite_1(lam, is_prime):
    print("=" * 72)
    print("SUITE 1: J_psi, Fejer L^2 (T2-5), Dyadic Base (T2-4), A2/T2-3 & n1")
    print("=" * 72)

    max_n = len(lam) - 1
    psi = [0.0] * (max_n + 1)
    acc = 0.0
    for n in range(1, max_n + 1):
        acc += lam[n]
        psi[n] = acc

    # [1A] EMPIRICAL J_psi(X, h) on [X, 2X] vs HEURISTIC dyadic curve (MS-04 eq. (16))
    print("\n[1A] EMPIRICAL J_psi(X,h) vs HEURISTIC curve (MS-04 eq. (16), p.4):")
    print(f"{'X':>6} {'h':>4} {'J/(hX ln(X/h))':>15} {'Heur(dyad)':>11} {'J/(hX L^2)':>11} {'Saving':>8}")
    checks = 0
    for X in (10000, 50000):
        L = math.log(X)
        hs = (4, 16, 64, 256) if X == 10000 else (2, 4, 8, 16, 32, 64, 128, 256)
        for h in hs:
            j_val = 0.0
            for n in range(X, 2 * X):
                diff = (psi[n + h] - psi[n]) - h
                j_val += diff * diff
            log_xh = math.log(X / h)
            gm_ratio = j_val / (h * X * log_xh)
            heur_dyad = 1.0 + DYADIC_HEURISTIC_CONST / log_xh
            selb_ratio = j_val / (h * X * L * L)
            saving = (L * L) / (j_val / (h * X))
            print(f"{X:6d} {h:4d} {gm_ratio:15.5f} {heur_dyad:11.5f} {selb_ratio:11.6f} {saving:7.2f}x")
            if X == 50000 and h >= 8:
                assert abs(gm_ratio - heur_dyad) < 0.06, (X, h, gm_ratio, heur_dyad)
                checks += 1
            assert selb_ratio < 0.25, (X, h, selb_ratio)
    assert checks >= 5

    X_diag = 50000
    s_diag = sum((lam[n] - 1.0) ** 2 for n in range(X_diag + 1, 2 * X_diag + 1))
    c_diag_emp = (s_diag - X_diag * math.log(X_diag)) / X_diag
    c_diag_th = 2.0 * math.log(2.0) - 2.0
    assert abs(c_diag_emp - c_diag_th) < 0.02
    print(f"  [Diag X={X_diag}] const={c_diag_emp:.5f} (theory={c_diag_th:.5f}; dyad={DYADIC_HEURISTIC_CONST:.5f})")

    # [1B] EMPIRICAL Fejer L^2 CS: global cyclic [3,N-1] vs scaled-int & full local li (n8, T2-5)
    N = 50000
    L = math.log(N)
    M = N // 2
    f_P_cyc, pi_odd_cyc = build_cyclic_odd_primes(N, is_prime)
    f_P_tr, _, _, _, pi_odd_tr = build_truncated_prime_and_SN(N, is_prime)
    assert pi_odd_cyc == 5132 and pi_odd_tr == 5131
    rho = pi_odd_cyc / M
    pref = cyclic_prefix_int(f_P_cyc)

    # Exact rational n1 check for upper-half drift (-49/3125 vs -39/2500, diff -1/12500)
    rho_cyc_f = Fraction(pi_odd_cyc, M)
    lower_cnt = sum(f_P_cyc[k] for k in range(1, M // 2))
    upper_cyc_cnt = sum(f_P_cyc[k] for k in range(M // 2, M))
    upper_tr_cnt = sum(f_P_tr[k] for k in range(M // 2, M))
    lhs_tr = Fraction(upper_tr_cnt, M // 2) - rho_cyc_f
    rhs_cyc = rho_cyc_f - Fraction(lower_cnt, M // 2)
    assert upper_cyc_cnt - upper_tr_cnt == 1 and is_prime[49999] == 1
    assert lhs_tr == Fraction(-49, 3125) and rhs_cyc == Fraction(-39, 2500)
    assert lhs_tr - rhs_cyc == Fraction(-1, 12500)
    upper_resid = float(rhs_cyc)
    pnt_drift = -2.0 * math.log(2.0) / (L * L)
    assert upper_resid < 0.0 and abs(upper_resid - pnt_drift) < 0.004

    # Local li odd-cell Simpson integrals on [3, N-3] (zero-extended; m_li[1]=2/ln 3)
    m_li = [0.0] * M
    for k in range(2, M - 1):
        a = 2.0 * k
        m_li[k] = (1.0 / math.log(a) + 4.0 / math.log(a + 1.0) + 1.0 / math.log(a + 2.0)) / 3.0
    m_li[1] = 2.0 / math.log(3.0)
    r_tr = [f_P_tr[k] - m_li[k] for k in range(M)]
    pref_r = [0.0] * (M + 1)
    acc_r = 0.0
    for k in range(M):
        acc_r += r_tr[k]
        pref_r[k + 1] = acc_r

    main_asympt = 2.0 * N / (L * L)
    main_exact = M * rho * rho
    # B14-T2-5: floor(sqrt(N)/2) + 2 = 113; exclusive upper k_end = M - 1 - H
    k_start = math.isqrt(N) // 2 + 2
    assert k_start == 113 and k_start == int(math.floor(math.sqrt(N) / 2.0)) + 2
    print(f"\n[1B] EMPIRICAL Fejer L^2 (N={N}, k_start={k_start}; cyc={main_exact:.2f}, li={main_asympt:.2f}):")
    print(f"{'H':>4} {'Cyc/(M rho^2)':>14} {'Bool LB':>10} {'li-ScaledInt':>13} {'li-FullZE':>10} {'ln(N/2H)/(2H)':>14}")
    for H in (1, 2, 3, 5, 8, 20, 40, 160):
        inv_H = 1.0 / H
        sq_sum = sum(((pref[k + H] - pref[k]) * inv_H - rho) ** 2 for k in range(M))
        ratio_exact = sq_sum / main_exact
        bool_lb = 1.0 / (H * rho) - 1.0
        k_end = M - 1 - H  # exclusive upper endpoint; sum runs k_start <= k < k_end
        li_sq_int = sum(((pref_r[k + H] - pref_r[k]) * inv_H) ** 2 for k in range(k_start, k_end))
        li_int_raw = li_sq_int / main_asympt
        li_scaled = (li_sq_int * (M / (k_end - k_start))) / main_asympt
        full_sq = 0.0
        for k in range(2 - H, M - 1):
            lo = max(1, k)
            hi = min(M - 1, k + H)
            v = (pref_r[hi] - pref_r[lo]) * inv_H
            full_sq += v * v
        li_full = full_sq / main_asympt
        uhl2_lead = math.log(N / (2.0 * H)) / (2.0 * H)
        print(f"{H:4d} {ratio_exact:14.5f} {bool_lb:10.5f} {li_scaled:13.5f} {li_full:10.5f} {uhl2_lead:14.5f}")
        assert ratio_exact + 1e-12 >= bool_lb
        if H == 1:
            assert abs(ratio_exact - bool_lb) < 1e-12
            assert abs(li_int_raw - 4.72031802) < 1e-6 and abs(li_full - 4.75195185) < 1e-6
        if H == 160:
            cyc_common = sq_sum / main_asympt  # unrounded common-denominator cyclic value (B14-T2-5)
            assert abs(cyc_common - 0.028889807) < 1e-6
            assert abs(li_int_raw - 0.00961063) < 1e-6 and abs(li_scaled - 0.00971713) < 1e-6
            assert abs(li_full - 0.00984562) < 1e-6
            print(f"  [1B-T2-5 H=160] common-denom cyc={cyc_common:.5f} (raw={cyc_common:.9f}), int_raw={li_int_raw:.5f}")

    # [1C] EMPIRICAL illustrative finite tail samples (not an asymptotic proof; n9)
    X_tail = 50000
    t6 = sum((psi[n + 6] - psi[n]) ** 2 for n in range(X_tail, 2 * X_tail)) / (X_tail * math.log(X_tail))
    t12 = sum((psi[n + 12] - psi[n]) ** 2 for n in range(X_tail, 2 * X_tail)) / (X_tail * math.log(X_tail))
    assert t6 < 10.0 and t12 < 25.0
    print(f"\n[1C] EMPIRICAL tail/(XL) at X={X_tail} (illustrative): 6-tail={t6:.4f}, 12-tail={t12:.4f}")

    # [1D] NUMERICAL B3-NEW-6 + EXACT INTEGER B14-T2-4 (N=2^40+6, eta=1/5 witness)
    for eta in (0.20, 0.25):
        eta0 = min(eta / 2.0, 1.0 / 7.0)
        N_big = 10 ** 24
        H_max = N_big ** eta0
        h_max = 2.0 * H_max
        X_old = math.sqrt(N_big)
        X_new = (2.0 ** (1.0 / eta)) * X_old
        assert h_max > X_old ** eta and abs(h_max - X_new ** eta) / h_max < 1e-12
        assert X_new / (N_big / (H_max * math.log(N_big))) < 1e-4
    # B14-T2-4 exact integer check: N = 2^40 + 6, eta = 1/5 => X_min = 32*sqrt(N), X_min^2 = 1024*N
    N_w = (1 << 40) + 6
    X15 = N_w >> 15
    assert X15 == 33554432 and X15 * X15 - 1024 * N_w == -6144  # J=15 falls below X_min!
    J_stop = max(j for j in range(1, 30) if (N_w >> j) ** 2 >= 1024 * N_w)
    assert J_stop == 14
    for j in range(1, J_stop + 1):
        Xj = N_w >> j
        Xprev = N_w >> (j - 1)
        assert 2 * Xj <= Xprev <= min(N_w, 2 * Xj + 1)
        assert Xj * Xj >= 1024 * N_w
    X1_w, X2_w = N_w >> 1, N_w >> 2
    assert 2 * X1_w + 1 == N_w + 1 > N_w  # refutes old 2*X_j+1 <= N
    assert X1_w == 549755813891 and X2_w == 274877906945 and X1_w == 2 * X2_w + 1
    assert (X1_w & 1) == 1 and (X2_w & 1) == 1  # 2 changed odd starts at j=2
    # B18-T4-1 exact integer witness: eta=1/5, j=36, N = 2^84 + 2^36 => 2*X_J > 4*X_min,
    # whereas 2*X_J <= 4*ceil(X_min) - 2 and odd-start bound 4*floor((X_J-1)/2) = 2*X_J - 2 < 4*X_min!
    N_b18 = (1 << 84) + (1 << 36)
    assert N_b18 == 19342813113834135514775552
    X_j = N_b18 >> 36
    X_j1 = N_b18 >> 37
    assert X_j == 281474976710657 and X_j1 == 140737488355328
    assert X_j1 * X_j1 - 1024 * N_b18 == -1024 * (1 << 36)
    assert X_j * X_j - 4096 * N_b18 == (1 << 48) + 1  # refutes naive 2*X_J < 4*X_min
    ceil_Xmin = math.isqrt(1024 * N_b18 - 1) + 1
    assert (ceil_Xmin - 1) ** 2 < 1024 * N_b18 <= ceil_Xmin ** 2 and ceil_Xmin == 140737488355329
    assert X_j >= ceil_Xmin and X_j1 < ceil_Xmin and 2 * X_j == 4 * ceil_Xmin - 2
    odd_tail = (X_j - 1) // 2
    assert odd_tail == X_j1 and 4 * odd_tail == 2 * X_j - 2
    assert (2 * X_j - 2) ** 2 < 16 * 1024 * N_b18  # exact odd-start bound < 4*X_min
    H_b18 = 58
    assert H_b18 ** 10 <= N_b18 and (2 * H_b18) ** 5 <= X_j and 4 * ceil_Xmin <= N_b18
    print("[1D] NUM B3-NEW-6 + EXACT B14-T2-4 (2^40+6: J=14) & B18-T4-1 (2^84+2^36: 2X_J-2<4X_min)")

    # [1E] NUMERICAL A2/B14-T2-3 range check + EXACT n1 support + Lemma 1.1 t_k grid
    # B14-T2-3: for X >= sqrt(N), t = N^(1/4) <= sqrt(X) => delta_k <= (30/29)a_k <= (30/29)t/X <= (30/29)X^(-1/2)
    N_t23 = 810000
    t_t23 = 30
    assert t_t23 ** 4 == N_t23
    for X_t23 in (900, 10000, N_t23):
        assert t_t23 <= math.isqrt(X_t23)
        a1_t23 = t_t23 / X_t23
        d1_t23 = math.expm1(a1_t23)
        assert d1_t23 <= (30.0 / 29.0) * a1_t23 + 1e-15
        assert (30.0 / 29.0) * a1_t23 <= (30.0 / 29.0) * (X_t23 ** -0.5) + 1e-15
    a2_parts = []
    for t_val in (30, 100, 10 ** 4, 10 ** 6):
        log4N = math.log(4.0) + 4.0 * math.log(float(t_val))
        log6N = math.log(6.0) + 4.0 * math.log(float(t_val))
        g_t = (t_val - 1.0) - log4N
        gp_t = 1.0 - 4.0 / t_val
        a1 = 1.0 / t_val
        ea1_m1 = math.expm1(a1)
        frac_ub = a1 / (1.0 - a1)
        inv_tm1 = 1.0 / (t_val - 1.0)
        inv_log4N = 1.0 / log4N
        inv_log6N = 1.0 / log6N
        assert g_t > 0.0 and gp_t > 0.0
        assert ea1_m1 <= frac_ub + 1e-15 and abs(frac_ub - inv_tm1) < 1e-15
        assert inv_tm1 < inv_log6N < inv_log4N
        if t_val == 10 ** 4:
            assert log4N > 38.22 and 1.0 / 29.0 > inv_log4N
        a2_parts.append(f"t={t_val}:{inv_tm1:.2e}<{inv_log4N:.2e}")
    # Exact n1 / B25-T1-1 checks: dropping BOTH parity restrictions fails (H=1, N=8, u=v=1_{4}),
    # whereas retaining EITHER supp(u) subset 2Z+eps1 OR supp(v) subset 2Z+eps2 suffices identically.
    u_n1 = {4: 1}
    lhs_odd_sum = sum(u_n1.get(x, 0) * u_n1.get(8 - x, 0) for x in range(-10, 20) if x % 2 == 1)
    rhs_full_sum = sum(u_n1.get(a, 0) * u_n1.get(8 - a, 0) for a in range(-10, 20))
    assert lhs_odd_sum == 0 and rhs_full_sum == 1
    for N_p in (8, 9, 12):
        for H_p in (1, 2, 3):
            for eps1 in (0, 1):
                eps2 = (N_p - eps1) % 2
                # Case A: restrict v to 2Z+eps2 only; u arbitrary on [0, N_p]
                u_arb = {a: (a + 1) for a in range(0, N_p + 1)}
                v_res = {b: (2 * b + 3) for b in range(0, N_p + 1) if b % 2 == eps2}
                # Case B: restrict u to 2Z+eps1 only; v arbitrary on [0, N_p]
                u_res = {a: (a + 1) for a in range(0, N_p + 1) if a % 2 == eps1}
                v_arb = {b: (2 * b + 3) for b in range(0, N_p + 1)}
                for u_map, v_map in ((u_arb, v_res), (u_res, v_arb)):
                    lhs_p = Fraction(0)
                    for x in range(-2 * H_p, N_p + 2 * H_p + 1):
                        if x % 2 == eps1:
                            au = sum(u_map.get(x + 2 * j, 0) for j in range(H_p))
                            av = sum(v_map.get(N_p - 2 * H_p + 2 - x + 2 * j, 0) for j in range(H_p))
                            lhs_p += Fraction(au * av, H_p * H_p)
                    rhs_p = Fraction(0)
                    for h_p in range(-(H_p - 1), H_p):
                        kh = Fraction(H_p - abs(h_p), H_p * H_p)
                        tgt = N_p + 2 * h_p
                        rhs_p += kh * sum(ua * v_map.get(tgt - a, 0) for a, ua in u_map.items())
                    assert lhs_p == rhs_p
    for N_c in (30, 31):
        for eps2 in (0, 1):
            I2 = [b for b in range(3, N_c - 2) if b % 2 == eps2]
            for h_c in range(-4, 5):
                excl = [b for b in I2 if not (3 <= N_c + 2 * h_c - b <= N_c - 3)]
                if h_c > 0:
                    pred = [b for b in I2 if b <= 2 * h_c + 2]
                elif h_c < 0:
                    pred = [b for b in I2 if b >= N_c + 2 * h_c - 2]
                else:
                    pred = []
                assert excl == pred and len(excl) <= abs(h_c)
    for h_c, b_c in ((1, 4), (-1, 26)):
        rule_old = (b_c <= 2 * h_c + 1) if h_c > 0 else (b_c >= 30 + 2 * h_c - 1)
        assert not rule_old

    max_mult = 0
    max_end_gap = 0.0
    for X_g, Y_g in ((1000.0, 8.0), (1000.0, 60.0), (10000.0, 16.0), (10000.0, 128.0)):
        c_g = Y_g / X_g
        M_g = int(math.floor(math.log2(Y_g)))
        for idx in range(0, 101):
            x = X_g + (X_g * idx) / 100.0
            u_log = math.log(1.0 + Y_g / x)
            assert int(math.floor(u_log / c_g)) == 0
            t_prev = x
            for k in range(1, M_g + 1):
                ak = c_g / (1 << k)
                qk = int(math.floor(u_log / ak))
                tk = x * math.exp(ak * qk)
                ratio_step = tk / t_prev
                assert abs(ratio_step - 1.0) < 1e-12 or abs(ratio_step - math.exp(ak)) < 1e-12
                t_prev = tk
            gap = (x + Y_g) - t_prev
            assert -1e-11 <= gap < 6.0
            if gap > max_end_gap:
                max_end_gap = gap
        for j_step in range(0, M_g + 1):
            a = c_g / (1 << j_step)
            ea = math.exp(a)
            assert 2.0 * ea - 1.0 < ea * ea
            for j in range(0, 201):
                t = X_g + ((X_g + Y_g) * j) / 200.0
                assert t >= 2.0 * Y_g
                lo, hi = t - Y_g, t * ea - Y_g
                assert hi / lo < ea * ea
                q_min = max(0, int(math.floor(math.log(t / hi) / a)) - 1)
                q_max = int(math.ceil(math.log(t / lo) / a)) + 1
                pre = 0
                for q in range(q_min, q_max + 1):
                    xq = t * math.exp(-a * q)
                    if lo - 1e-12 <= xq < hi and X_g <= xq <= 2.0 * X_g:
                        if int(math.floor(math.log(1.0 + Y_g / xq) / a)) == q:
                            pre += 1
                assert pre <= 2, (X_g, Y_g, j_step, t, pre)
                if pre > max_mult:
                    max_mult = pre
    print("[1E] NUM A2/T2-3 + EXACT n1: " + "; ".join(a2_parts) + f" | mult={max_mult}<=2, gap={max_end_gap:.3f}<6")
    print("-> Suite 1: PASS (empirical/numerical + exact n1 & B14-T2-4 checks)")


# ---------------------------------------------------------------------------
# Suite 2: Prime-Composite Splitting & SV-90 Positive-Real Wall (B14-T2-1)
# ---------------------------------------------------------------------------

def run_suite_2(omega, is_prime):
    print("\n" + "=" * 72)
    print("SUITE 2: EMPIRICAL/NUMERICAL Splitting & SV-90 Branch Wall (B14-T2-1)")
    print("=" * 72)

    N = 50000
    L = math.log(N)
    ell = math.log(L)
    M = N // 2

    def cyclic_var_box(arr, mean_val, H):
        pref = cyclic_prefix_float(arr)
        inv_H = 1.0 / H
        return sum(((pref[k + H] - pref[k]) * inv_H - mean_val) ** 2 for k in range(M)) / M

    for x_param in (0.5, 1.0, 2.0):
        z = x_param / (2.0 * ell)
        g_o = [0.0] * M
        p_part = [0.0] * M
        h_part = [0.0] * M
        for k in range(1, M):
            n = 2 * k + 1
            val = z ** omega[n]
            g_o[k] = val
            if is_prime[n]:
                p_part[k] = z
            else:
                h_part[k] = val
            assert abs(g_o[k] - (p_part[k] + h_part[k])) < 1e-15
        mu_z, nu_z = sum(g_o) / M, sum(v * v for v in g_o) / M
        mu_p, mu_h = sum(p_part) / M, sum(h_part) / M
        if x_param == 1.0:
            print(f"\n[2A] Odd-z (N={N}, x=1, z={z:.5f}): nu/mu^2={nu_z/(mu_z*mu_z):.4f}, L/(2e^x)={L/(2*math.e):.4f}")
            print(f"{'H':>4} {'Var(g_o)/mu^2':>14} {'Diag LB':>11} {'Var(z1_P)/Var':>15} {'Var(h_z)/Var':>14}")
        for H in (1, 2, 5, 10, 25, 50):
            vg = cyclic_var_box(g_o, mu_z, H)
            vp = cyclic_var_box(p_part, mu_p, H)
            vh = cyclic_var_box(h_part, mu_h, H)
            ratio = vg / (mu_z * mu_z)
            diag_lb = (nu_z / (mu_z * mu_z)) / H - 1.0
            assert ratio + 1e-12 >= diag_lb
            if H == 1:
                assert abs(ratio - diag_lb) < 1e-12
            if x_param == 1.0:
                print(f"{H:4d} {ratio:14.5f} {diag_lb:11.5f} {vp/vg:15.4f} {vh/vg:14.4f}")

    # [2B] Non-uniform kernels + z=1 zero variance
    z = 1.0 / (2.0 * ell)
    g_o = [0.0 if k == 0 else z ** omega[2 * k + 1] for k in range(M)]
    mu_z, nu_z = sum(g_o) / M, sum(v * v for v in g_o) / M
    kernels = [("Peak3", [0.15, 0.70, 0.15]), ("Tri_m2", [0.25, 0.50, 0.25]), ("Asym4", [0.10, 0.45, 0.35, 0.10])]
    g_1 = [1.0] * M
    for _, w in kernels:
        h_eff = 1.0 / sum(wi * wi for wi in w)
        Lw = len(w)
        var_w = sum((sum(w[j] * g_o[(k + j) % M] for j in range(Lw)) - mu_z) ** 2 for k in range(M)) / M
        lb = (nu_z / (mu_z * mu_z)) / h_eff - 1.0
        assert var_w / (mu_z * mu_z) + 1e-12 >= lb
        var_1 = sum((sum(w[j] * g_1[(k + j) % M] for j in range(Lw)) - 1.0) ** 2 for k in range(M)) / M
        assert abs(var_1) < 1e-15

    print("  [2B] Non-uniform kernels >= Diag LB; z=1 Var == 0 (CATCH-R2-1-5)")

    # [2C] B14-T2-1: Odd-v branch (v = x/ell) factor 1/(2e^{2x}) vs paired C geometric mean 1/(2e^x)
    # and exceptional-term cost f_z(1)=1 (1/M), f_z(2)=z (z/M) vs O(c_i/N)
    for x_param in (0.5, 1.0, 2.0):
        v_p = x_param / ell
        g_vo = [0.0 if k == 0 else v_p ** omega[2 * k + 1] for k in range(M)]
        mu_v, nu_v = sum(g_vo) / M, sum(u * u for u in g_vo) / M
        q_v = nu_v / (mu_v * mu_v)
        for H in (1, 2, 5, 10, 25):
            vv = cyclic_var_box(g_vo, mu_v, H)
            rat_v = vv / (mu_v * mu_v)
            lb_v = q_v / H - 1.0
            assert rat_v + 1e-12 >= lb_v
            if H == 1:
                assert abs(rat_v - lb_v) < 1e-12
        c_odd_v = 1.0 / (2.0 * math.exp(2.0 * x_param))
        c_odd_z = 1.0 / (2.0 * math.exp(x_param))
        c_paired_C = math.sqrt(0.5 * c_odd_v)
        assert abs(c_odd_v / c_odd_z - math.exp(-x_param)) < 1e-15
        assert abs(c_paired_C - c_odd_z) < 1e-15
        if x_param == 1.0:
            ratio_e_inv = c_odd_v / c_odd_z
            assert abs(ratio_e_inv - 0.36787944117144233) < 1e-12
            # Exceptional terms f_z(1)=1, f_z(2)=z exceed c_i/N by ~1/z (portable tol + exact Q)
            z1 = 1.0 / (2.0 * ell)
            assert abs((1.0 / M) / (z1 / N) - 2.0 / z1) < 1e-12 * (2.0 / z1)
            assert abs((z1 / M) / ((z1 * z1) / N) - 2.0 / z1) < 1e-12 * (2.0 / z1)
            z1_q = Fraction(1, 5)
            assert (Fraction(1, M) / (z1_q / N)) == Fraction(2) / z1_q
            assert ((z1_q / M) / ((z1_q * z1_q) / N)) == Fraction(2) / z1_q
            # B25-T1-2 exact rational witness: P(s)=Z-D => (P^2+P2)/2 = Z^2/2 - D*Z + (D^2+P2)/2;
            # at s=2, z=1/4 the k=2, p=2 term alone gives D >= 1/32 and log(G_z) <= -3/512 < 0.
            z_b25 = Fraction(1, 4)
            d_22 = Fraction(1, 2 * (2 ** 4))
            log_g_22 = (z_b25 * z_b25 - z_b25) * d_22
            assert d_22 == Fraction(1, 32) and log_g_22 == Fraction(-3, 512)
            for Z_t, D_t, P2_t in ((Fraction(7, 5), Fraction(1, 32), Fraction(1, 16)), (Fraction(2), Fraction(1, 10), Fraction(1, 5))):
                P_t = Z_t - D_t
                assert (P_t * P_t + P2_t) / 2 == (Z_t * Z_t) / 2 - D_t * Z_t + (D_t * D_t + P2_t) / 2
            # B27-T1-1 exact rational regression: real-axis strict signs for real s=2, 0<z<1,
            # plus complex-strip (1 < Re s < 2) phased-sum sign-change bounds confirming pointwise
            # nonvanishing on Re s > 1 is NOT claimed (only analytic nonidentity D != 0, G_z != 1).
            for z_r in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
                assert d_22 > 0 and (z_r * z_r - z_r) * d_22 < 0
            odd_sig1 = sum(Fraction(1, 2 * p * p) - Fraction(3, 8 * (p ** 4)) for p in range(3, 200) if is_prime[p])
            p2_sig1_ub = Fraction(1, 2) - 2 * (Fraction(1, 5) + Fraction(1, 3 * (5 ** 3)))
            assert p2_sig1_ub == Fraction(71, 750) and p2_sig1_ub < Fraction(19, 200) < odd_sig1
            p2_sig2_lb = Fraction(1, 32) / ((1 + Fraction(1, 4)) * (1 + Fraction(1, 16)))
            odd_sig2_ub = Fraction(3, 4) * (Fraction(1, 81) + Fraction(1, 81))
            assert p2_sig2_lb == Fraction(2, 85) and odd_sig2_ub == Fraction(1, 54) and p2_sig2_lb > odd_sig2_ub
            print(f"  [2C] B14-T2-1 Odd-v (x=1, v={v_p:.5f}): nu/mu^2={q_v:.4f} vs L/(2e^2)={L/(2*math.e**2):.4f}; "
                  f"branch ratio e^-1={ratio_e_inv:.6f}; paired C={c_paired_C:.6f}==1/(2e); B27-T1-1 Q-ok")
    print("-> Suite 2: PASS (EMPIRICAL/NUMERICAL splitting & B14-T2-1 branch wall)")


# ---------------------------------------------------------------------------
# Suite 3: EXACT INTEGER Algebraic Off-Diagonal Peeling (k=2,3,4) & E[Y_n^2]
# ---------------------------------------------------------------------------

def conv_cyclic_int(w, f):
    M, Lw = len(f), len(w)
    return [sum(w[h] * f[(n - h) % M] for h in range(Lw)) for n in range(M)]


def direct_offdiag_sum_int(w, f, k):
    """Exact integer M * M_k^{neq}(w; f) for integer weights w and f."""
    M, Lw = len(f), len(w)
    total = 0
    if k == 2:
        for n in range(M):
            for h1 in range(Lw):
                v1 = w[h1] * f[(n - h1) % M]
                if v1:
                    for h2 in range(Lw):
                        if h2 != h1:
                            total += v1 * w[h2] * f[(n - h2) % M]
    elif k == 3:
        for n in range(M):
            for h1 in range(Lw):
                v1 = w[h1] * f[(n - h1) % M]
                if v1:
                    for h2 in range(Lw):
                        if h2 != h1:
                            v12 = v1 * w[h2] * f[(n - h2) % M]
                            if v12:
                                for h3 in range(Lw):
                                    if h3 != h1 and h3 != h2:
                                        total += v12 * w[h3] * f[(n - h3) % M]
    elif k == 4:
        for n in range(M):
            for h1 in range(Lw):
                v1 = w[h1] * f[(n - h1) % M]
                if v1:
                    for h2 in range(Lw):
                        if h2 != h1:
                            v12 = v1 * w[h2] * f[(n - h2) % M]
                            if v12:
                                for h3 in range(Lw):
                                    if h3 != h1 and h3 != h2:
                                        v123 = v12 * w[h3] * f[(n - h3) % M]
                                        if v123:
                                            for h4 in range(Lw):
                                                if h4 != h1 and h4 != h2 and h4 != h3:
                                                    total += v123 * w[h4] * f[(n - h4) % M]
    return total


def peeled_sums_int(w, f):
    """Exact integer M * peeled moments & M * E[Y_n^2] (zero float error)."""
    M = len(f)
    sum_f = sum(f)
    w2 = [x * x for x in w]
    w3 = [x * x * x for x in w]
    S2, S3, S4 = sum(w2), sum(w3), sum(x ** 4 for x in w)
    c1, c2, c3 = conv_cyclic_int(w, f), conv_cyclic_int(w2, f), conv_cyclic_int(w3, f)
    M2 = sum(x * x for x in c1)
    M3 = sum(x ** 3 for x in c1)
    M4 = sum(x ** 4 for x in c1)
    M21 = sum(c2[n] * c1[n] for n in range(M))
    M211 = sum(c2[n] * c1[n] * c1[n] for n in range(M))
    M22 = sum(c2[n] * c2[n] for n in range(M))
    M31 = sum(c3[n] * c1[n] for n in range(M))
    peel2 = M2 - S2 * sum_f
    peel3 = M3 - 3 * M21 + 2 * S3 * sum_f
    peel4 = M4 - 6 * M211 + 3 * M22 + 8 * M31 - 6 * S4 * sum_f
    EY2 = sum((c1[n] * c1[n] - c2[n]) ** 2 for n in range(M))
    M2_w2_neq = M22 - S4 * sum_f
    M211_neq = M211 - M22 - 2 * M31 + 2 * S4 * sum_f
    EY2_decomp = 2 * M2_w2_neq + 4 * M211_neq + peel4
    return peel2, peel3, peel4, EY2, EY2_decomp, M2_w2_neq, M211_neq


def run_suite_3(is_prime):
    print("\n" + "=" * 72)
    print("SUITE 3: EXACT INTEGER Algebraic Peeling (k=2,3,4) & E[Y_n^2] Identity")
    print("=" * 72)

    f_P, f_SN, _, _, _ = build_truncated_prime_and_SN(300, is_prime)
    rng = random.Random(20261226)
    f_rand = [1 if rng.random() < 0.35 else 0 for _ in range(80)]
    weights_int = [
        ("Box_H4/4", [1, 1, 1, 1]),
        ("Smooth4/20", [3, 10, 5, 2]),
        ("Smooth5/20", [2, 4, 6, 5, 3]),
        ("Signed4/10", [14, -5, 3, -2]),
    ]
    checked = 0
    for _, seq in (("Primes_300", f_P), ("S_N_300", f_SN), ("RandBool_80", f_rand)):
        for _, w in weights_int:
            p2, p3, p4, ey2, ey2_d, m2w2, m211n = peeled_sums_int(w, seq)
            d2, d3, d4 = (direct_offdiag_sum_int(w, seq, k) for k in (2, 3, 4))
            assert p2 == d2 and p3 == d3 and p4 == d4 and ey2 == ey2_d
            if all(x >= 0 for x in w):
                assert m2w2 >= 0 and m211n >= 0 and p4 >= 0
            checked += 1

    f_nb = [Fraction(x, 2) for x in (0, 1, 4, 0, 3, 0, 1, 0, 4, 0)]
    w_nb = [Fraction(x, 4) for x in (1, 2, 1)]
    M_nb = len(f_nb)
    c1_nb = [sum(w_nb[h] * f_nb[(n - h) % M_nb] for h in range(3)) for n in range(M_nb)]
    s2_nb = sum(x * x for x in w_nb)
    m2_peel_nb = sum(x * x for x in c1_nb) / M_nb - s2_nb * (sum(f_nb) / M_nb)
    m2_dir_nb = sum(w_nb[h1] * w_nb[h2] * f_nb[(n - h1) % M_nb] * f_nb[(n - h2) % M_nb]
                    for n in range(M_nb) for h1 in range(3) for h2 in range(3) if h1 != h2) / M_nb
    nb_gap = abs(m2_peel_nb - m2_dir_nb)
    assert nb_gap == Fraction(51, 320)
    print(f"  EXACT INTEGER ({checked} pairs): zero error (peel==direct, EY2==decomp); "
          f"non-Bool gap={nb_gap}={float(nb_gap):.6f}")
    print("-> Suite 3: PASS (EXACT INTEGER PEEL-2/3/4 & EXACT-Y2)")


# ---------------------------------------------------------------------------
# Suite 4: Float 2^M Bernoulli, Exact k-Factorial Wall, M3/A4 & B14-T2-2/7
# ---------------------------------------------------------------------------

def run_suite_4(is_prime):
    print("\n" + "=" * 72)
    print("SUITE 4: Float Bernoulli + Exact k-Factorial + M3/A4 & B14-T2-2/7")
    print("=" * 72)

    # [4A] FLOATING-POINT 2^12 Bernoulli state-space enumeration (m2)
    M = 12
    test_weights = [
        ("Box_H2", [0.5, 0.5]),
        ("Box_H3", [1.0 / 3.0] * 3),
        ("Box_H4", [0.25] * 4),
        ("NonUnif4", [0.15, 0.50, 0.25, 0.10]),
    ]
    max_varY_err = 0.0
    max_varG_err = 0.0
    for _, w in test_weights:
        Lw = len(w)
        S2, S3, S4 = sum(x * x for x in w), sum(x ** 3 for x in w), sum(x ** 4 for x in w)
        Rw = [0.0] * M
        for h1 in range(Lw):
            for h2 in range(Lw):
                Rw[(h2 - h1) % M] += w[h1] * w[h2]
        sum_Rw_sq_off = sum(Rw[d] * Rw[d] for d in range(1, M))

        Y0_vals = [0.0] * (1 << M)
        M2neq_vals = [0.0] * (1 << M)
        popcnt = [0] * (1 << M)
        for mask in range(1 << M):
            bits = [(mask >> i) & 1 for i in range(M)]
            popcnt[mask] = sum(bits)
            c1_0 = sum(w[h] * bits[(-h) % M] for h in range(Lw))
            c2_0 = sum(w[h] * w[h] * bits[(-h) % M] for h in range(Lw))
            Y0_vals[mask] = c1_0 * c1_0 - c2_0
            tot = 0.0
            for n in range(M):
                c1_n = c2_n = 0.0
                for h in range(Lw):
                    if bits[(n - h) % M]:
                        c1_n += w[h]
                        c2_n += w[h] * w[h]
                tot += c1_n * c1_n - c2_n
            M2neq_vals[mask] = tot / M

        for rho in (0.15, 0.30, 0.50, 1.0):
            EY0 = EY0_2 = EM2 = EM2_2 = 0.0
            for mask in range(1 << M):
                k1 = popcnt[mask]
                prob = (1.0 if k1 == M else 0.0) if rho == 1.0 else (rho ** k1) * ((1.0 - rho) ** (M - k1))
                if prob == 0.0:
                    continue
                y0, m2 = Y0_vals[mask], M2neq_vals[mask]
                EY0 += prob * y0
                EY0_2 += prob * y0 * y0
                EM2 += prob * m2
                EM2_2 += prob * m2 * m2
            mean_pred = rho * rho * (1.0 - S2)
            var_Y0_pred = (2.0 * rho ** 2 * (S2 * S2 - S4)
                           + 4.0 * rho ** 3 * (S2 - S2 * S2 - 2.0 * S3 + 2.0 * S4)
                           + 2.0 * rho ** 4 * (-2.0 * S2 + S2 * S2 + 4.0 * S3 - 3.0 * S4))
            var_M2_pred = ((2.0 / M) * rho ** 2 * (1.0 - rho) ** 2 * sum_Rw_sq_off
                           + (4.0 / M) * rho ** 3 * (1.0 - rho) * (1.0 - S2) ** 2)
            eY = abs((EY0_2 - EY0 * EY0) - var_Y0_pred)
            eG = abs((EM2_2 - EM2 * EM2) - var_M2_pred)
            max_varY_err = max(max_varY_err, eY)
            max_varG_err = max(max_varG_err, eG)
            assert abs(EY0 - mean_pred) < 1e-13 and abs(EM2 - mean_pred) < 1e-13
            assert eY < 1e-13 and eG < 1e-13
    print(f"  [4A] NUMERICAL (float) 2^{M}=4096 Bernoulli (16 cases): "
          f"max err Var(Y_0)={max_varY_err:.2e}, Var(M2^neq)={max_varG_err:.2e}")

    # [4B] EXACT RATIONAL deterministic k-factorial wall on cyclic [3, N-1]
    N = 50000
    M_p = N // 2
    f_P, pi_odd = build_cyclic_odd_primes(N, is_prime)
    rho_p = pi_odd / M_p
    pref = cyclic_prefix_int(f_P)

    print(f"  [4B] EXACT RATIONAL k-factorial wall (N={N}, [3,N-1] pi={pi_odd}):")
    for H in (4, 6, 10, 16, 25):
        N_counts = [pref[i + H] - pref[i] for i in range(M_p)]
        row = []
        for k in (1, 2, 3, 4):
            kfact = math.factorial(k)
            sum_ff = sum_ff2 = 0
            for c in N_counts:
                ff = 1
                for j in range(k):
                    ff *= (c - j)
                sum_ff += ff
                sum_ff2 += ff * ff
            if sum_ff > 0:
                rv_f = Fraction(M_p * sum_ff2, sum_ff * sum_ff) - 1
                lb_f = Fraction(kfact * M_p, sum_ff) - 1
                assert rv_f >= lb_f
                row.append(f"k={k}:{float(rv_f):6.2f}>={float(lb_f):6.2f}")
            else:
                assert H == 4 and k == 4
                row.append("k=4:   N/A(mean=0)")
        print(f"    H={H:2d}: " + " | ".join(row))

    # [4C] NUMERICAL centered L^{2k} floor + EXACT RATIONAL A4 H=2 periodic-1000 equality
    for H in (2, 3, 4):
        mu = H * rho_p
        assert mu < 1.0
        N_counts = [pref[i + H] - pref[i] for i in range(M_p)]
        for k in (1, 2, 3):
            mom2k = sum(((c / H) - rho_p) ** (2 * k) for c in N_counts) / M_p
            val = (mom2k ** (1.0 / k)) / (rho_p * rho_p)
            floor_2k = (mu * (1.0 - mu) * ((1.0 - mu) ** (2 * k - 1) + mu ** (2 * k - 1))) ** (1.0 / k) / (mu * mu)
            assert val + 1e-12 >= floor_2k
    seq_1000 = [1, 0, 0, 0]
    rho_1000 = Fraction(1, 4)
    w_1000 = [Fraction(seq_1000[i] + seq_1000[(i + 1) % 4], 2) for i in range(4)]
    assert all(abs(w - rho_1000) == Fraction(1, 4) for w in w_1000)
    for k in (1, 2, 3, 4):
        mom2k_f = sum((w - rho_1000) ** (2 * k) for w in w_1000) / 4
        assert mom2k_f == (rho_1000 * rho_1000) ** k
    print("  [4C] NUM L^(2k) floor (H=2..4) + EXACT A4 (H=2, 1000): all centered norms == 1")

    # [4D] EXACT RATIONAL (zero float tolerance; B18-T4-4): M3 (m=4,8,10,100; B14-T2-7),
    # A4 cluster, B14-T2-2 cyclic vs linear, B18-T4-2 cancellation witness & exact 1/2 > 2/5 > 1/e
    # Exact rational bound: e = sum_{j>=0} 1/j! > 1 + 1 + 1/2 = 5/2 => 1/e < 2/5 < 1/2 (fixed k=2 coeff)
    e_lb = Fraction(1) + Fraction(1) + Fraction(1, 2)
    assert e_lb == Fraction(5, 2) and Fraction(1, 2) > Fraction(1) / e_lb
    print("  [4D] EXACT RATIONAL M3/T2-7, A4, T2-2/B22-T2-1 & B18-T4-2 (exact assertions):")
    for m_per in (4, 8, 10, 100):
        M_ce = 5 * m_per
        seq = [1 if (i % m_per) in (0, 1) else 0 for i in range(M_ce)]
        rho_ce = Fraction(sum(seq), M_ce)
        counts = [seq[i] + seq[(i - 1) % M_ce] for i in range(M_ce)]
        ff_vals = [c * (c - 1) for c in counts]
        sum_ff, sum_ff2 = sum(ff_vals), sum(v * v for v in ff_vals)
        mean_Y2 = Fraction(sum_ff, 4 * M_ce)
        rv_true = Fraction(M_ce * sum_ff2, sum_ff * sum_ff) - 1
        lb_true = Fraction(2 * M_ce, sum_ff) - 1
        naive_sub_26 = Fraction(2, 4 * rho_ce * rho_ce) - 1
        assert rho_ce == Fraction(2, m_per) and mean_Y2 == Fraction(1, 2 * m_per)
        assert rv_true == lb_true == Fraction(m_per - 1) and naive_sub_26 == Fraction(m_per * m_per, 8) - 1
        if m_per == 4:
            assert rv_true > naive_sub_26  # 3 > 1 (reversal at m=4, B14-T2-7)
        elif m_per == 8:
            assert rv_true == naive_sub_26  # 7 == 7 (equality at m=8, B14-T2-7)
        else:
            assert rv_true < naive_sub_26
        if m_per in (10, 100):
            print(f"    M3 m={m_per:3d}: RV={rv_true} << naive={naive_sub_26} (m=4: 3>1; m=8: 7==7)")

    for H_cl in (4, 8, 16, 32):
        D_cl = H_cl * (H_cl - 1) * (2 * H_cl - 1) // 3
        M_cl = H_cl * H_cl * D_cl
        pos = list(range(H_cl)) + [j * H_cl for j in range(2, D_cl - H_cl + 2)]
        assert len(pos) == D_cl and pos[-1] < M_cl - H_cl
        hist = sparse_window_histogram(pos, M_cl, H_cl)
        if H_cl in (4, 8):
            bits = [0] * M_cl
            for p in pos:
                bits[p] = 1
            ext_b = bits + bits[:H_cl - 1]
            cur_c = sum(ext_b[:H_cl])
            hist_brute = {cur_c: 1}
            for i in range(1, M_cl):
                cur_c += ext_b[i + H_cl - 1] - ext_b[i - 1]
                hist_brute[cur_c] = hist_brute.get(cur_c, 0) + 1
            assert hist == hist_brute
        sum_ff = sum(c * (c - 1) * cnt for c, cnt in hist.items())
        sum_ff2 = sum((c * (c - 1)) ** 2 * cnt for c, cnt in hist.items())
        rho_cl = Fraction(D_cl, M_cl)
        ey_cl = Fraction(sum_ff, M_cl * H_cl * H_cl)
        rv_cl = Fraction(M_cl * sum_ff2, sum_ff * sum_ff) - 1
        lb_cl = Fraction(2 * M_cl, sum_ff) - 1
        ratio_cl = (rv_cl + 1) / (lb_cl + 1)
        formula_num = (H_cl * (H_cl - 1)) ** 2 + 2 * sum((j * (j - 1)) ** 2 for j in range(1, H_cl))
        assert rho_cl == Fraction(1, H_cl * H_cl) and ey_cl == rho_cl * rho_cl
        assert lb_cl == Fraction(2 * H_cl * H_cl - 1)
        assert ratio_cl == Fraction(formula_num, 2 * D_cl)
        if H_cl == 4:
            assert rv_cl == Fraction(127) and lb_cl == Fraction(31) and ratio_cl == Fraction(4)
        if H_cl == 32:
            assert rv_cl == Fraction(610303) and lb_cl == Fraction(2047) and ratio_cl == Fraction(298)
        if H_cl in (4, 32):
            print(f"    A4 H={H_cl:2d} (M={M_cl}): E[Y]==rho^2={ey_cl}, RV={rv_cl} >> LB={lb_cl} (sh_ratio={float(ratio_cl):.1f}x)")

    # B14-T2-2 EXACT RATIONAL counterexample: N=12, M=6, H=3, odd support {1,3,5,7,9,11},
    # indicator of {3,9} centered by 1/3 => cyclic norm == 0, yet zero-extended B_H(r,r) == 4/81 > 0!
    N_ce, M_ce, H_ce = 12, 6, 3
    odd_sup = [2 * k + 1 for k in range(M_ce)]
    r_ce = {n: (Fraction(1) if n in (3, 9) else Fraction(0)) - Fraction(1, 3) for n in odd_sup}
    cyc_vals = [sum(r_ce[odd_sup[(k + j) % M_ce]] for j in range(H_ce)) / H_ce for k in range(M_ce)]
    cyc_norm_sq = sum(v * v for v in cyc_vals)
    assert all(v == Fraction(0) for v in cyc_vals) and cyc_norm_sq == Fraction(0)
    odd_x_range = list(range(-7, 17, 2))
    A_lin = {x: sum(r_ce.get(x + 2 * j, Fraction(0)) for j in range(H_ce)) / H_ce for x in odd_x_range}
    nz_lin = {x: v for x, v in A_lin.items() if v != 0}
    assert len(nz_lin) == 4 and all(abs(v) == Fraction(1, 9) for v in nz_lin.values())
    lin_norm_sq = sum(v * v for v in A_lin.values())
    B_via_lin = sum(A_lin[x] * A_lin.get(N_ce - 2 * H_ce + 2 - x, Fraction(0)) for x in odd_x_range)
    B_via_fejer = Fraction(0)
    for h_ce in range(-(H_ce - 1), H_ce):
        kh = Fraction(H_ce - abs(h_ce), H_ce * H_ce)
        tgt = N_ce + 2 * h_ce
        B_via_fejer += kh * sum(ra * r_ce.get(tgt - a, Fraction(0)) for a, ra in r_ce.items())
    assert lin_norm_sq == Fraction(4, 81) and B_via_lin == Fraction(4, 81) and B_via_fejer == Fraction(4, 81)
    # B22-T2-1 EXACT RATIONAL family: N=2M, odd H=2t+1 dividing M, r(2k+1)=1_{k=t mod H}-1/H
    # gives cyclic norm == 0 and B_H(r,r) == ||A_H^(2) r||_{l^2(Z)}^2 == (H^2-1)/(6H^3)
    # (identically 0 at H=1; strictly positive precisely for odd H >= 3).
    for H_f, q_list in ((1, (1, 2, 6)), (3, (1, 2, 3)), (5, (1, 2)), (7, (1, 2)), (9, (1, 2))):
        t_f = (H_f - 1) // 2
        exp_energy = Fraction(H_f * H_f - 1, 6 * H_f ** 3)
        for q_f in q_list:
            M_f = q_f * H_f
            N_f = 2 * M_f
            odd_f = [2 * k + 1 for k in range(M_f)]
            r_f = {2 * k + 1: (Fraction(1) if k % H_f == t_f else Fraction(0)) - Fraction(1, H_f) for k in range(M_f)}
            if H_f == 1:
                assert all(v == 0 for v in r_f.values())
            assert all(r_f[2 * k + 1] == r_f[2 * (M_f - 1 - k) + 1] for k in range(M_f))
            cyc_f = [sum(r_f[odd_f[(k + j) % M_f]] for j in range(H_f)) / H_f for k in range(M_f)]
            assert all(v == 0 for v in cyc_f)
            x_lo = 1 - 2 * (H_f - 1)
            x_hi = 2 * M_f - 1
            A_f = {x: sum(r_f.get(x + 2 * j, Fraction(0)) for j in range(H_f)) / H_f for x in range(x_lo, x_hi + 1, 2)}
            lin_e = sum(v * v for v in A_f.values())
            B_lin = sum(A_f[x] * A_f.get(N_f - 2 * H_f + 2 - x, Fraction(0)) for x in A_f)
            B_fej = Fraction(0)
            for h_d in range(-(H_f - 1), H_f):
                kh = Fraction(H_f - abs(h_d), H_f * H_f)
                tgt = N_f + 2 * h_d
                B_fej += kh * sum(ra * r_f.get(tgt - a, Fraction(0)) for a, ra in r_f.items())
            assert lin_e == exp_energy and B_lin == exp_energy and B_fej == exp_energy
            assert (exp_energy == 0) if H_f == 1 else (exp_energy > 0)
    # B18-T4-2 EXACT RATIONAL cancellation witness: H=m=8, K=2560, M=2*m*K=40960
    m_c2, K_c2 = 8, 2560
    M_c2 = 2 * m_c2 * K_c2
    pos_c2 = [b * m_c2 + s for b in range(K_c2) for s in (0, 1)]
    hist_c2 = sparse_window_histogram(pos_c2, M_c2, m_c2)
    assert M_c2 == 40960 and hist_c2 == {0: 20479, 1: 2, 2: 20479}
    rho_c2 = Fraction(len(pos_c2), M_c2)
    sum_ff_c2 = sum(c * (c - 1) * cnt for c, cnt in hist_c2.items())
    ey_c2 = Fraction(sum_ff_c2, M_c2 * m_c2 * m_c2)
    assert rho_c2 == Fraction(1, m_c2) and ey_c2 == Fraction(M_c2 - 2, M_c2) * rho_c2 * rho_c2
    assert (Fraction(2, m_c2 * m_c2) / ey_c2 - 1) == Fraction(M_c2 + 2, M_c2 - 2)
    # B25-T1-3 EXACT RATIONAL witness on G=Z/4Z, w=(1/2,1/2,0,0):
    # inputs 1100 and 1010 share raw zero-lag sum 2, yet M_2^neq = ||w*f||^2/M - S_2*rho
    # equals the R_w^cyc-weighted nonzero-lag sum: 1/8 vs 0.
    w_b25 = [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)]
    S2_b25 = sum(x * x for x in w_b25)
    Rw_b25 = [sum(w_b25[h] * w_b25[(h + d) % 4] for h in range(4)) for d in range(4)]
    for f_b25, exp_m2 in (([1, 1, 0, 0], Fraction(1, 8)), ([1, 0, 1, 0], Fraction(0))):
        assert sum(x * x for x in f_b25) == 2
        wf_b25 = [sum(w_b25[h] * f_b25[(n - h) % 4] for h in range(4)) for n in range(4)]
        m2_via_wf = sum(v * v for v in wf_b25) / 4 - S2_b25 * Fraction(sum(f_b25), 4)
        m2_via_lags = sum(
            Rw_b25[d] * sum(f_b25[x] * f_b25[(x + d) % 4] for x in range(4))
            for d in range(1, 4)
        ) / 4
        assert m2_via_wf == exp_m2 and m2_via_lags == exp_m2
    print(f"    B14-T2-2/B22-T2-1: H=1->0, H=3->{B_via_fejer}, odd 1..9=(H^2-1)/(6H^3) | B18-T4-2: (20479,2,20479)")

    # [4E] NUMERICAL fixed-k=2 vs Stirling & B18-T4-2 float parameter check (separated per B18-T4-4)
    assert abs(((math.factorial(2) / 2.0) ** 0.5) / 2.0 - 0.5) < 1e-15
    assert abs(2.0 / (2.0 * math.e) - 1.0 / math.e) < 1e-15 and 0.5 > 1.0 / math.e
    assert int(math.floor(math.exp(math.sqrt(2.0) * m_c2) / (4.0 * m_c2))) == K_c2
    L_c2 = math.log(2.0 * M_c2)
    assert abs((L_c2 * L_c2) / (2.0 * m_c2 * m_c2) - 1.0) < 0.01
    print("  [4E] NUM fixed k=2 (0.5 > 1/e) & B18-T4-2 m=8 float K=2560, L^2/(2H^2)~1 PASS")
    print("-> Suite 4: PASS (4A/4C/4E numerical; 4B/4C-1000/4D exact rational)")


# ---------------------------------------------------------------------------
# Suite 5: EXACT RATIONAL Primes vs S_N on [3, N-3] (M1, m2, A5, n7, B3-NEW)
# ---------------------------------------------------------------------------

def run_suite_5(is_prime):
    print("\n" + "=" * 72)
    print("SUITE 5: EXACT RATIONAL Primes vs S_N on [3,N-3] (M1, A5, n7, B3-NEW)")
    print("=" * 72)

    # [5A] EXACT RATIONAL ZFC identity (2.13), overlap sandwich & A5 zero-extended lifting
    print("\n[5A] EXACT RATIONAL ZFC (2.13), Overlap Sandwich & A5 Lifting on [3,N-3]:")
    for N in (8, 14, 2310, 10000, 30030, 50000):
        M = N // 2
        f_P, f_SN, D_N_idx, _, pi_trunc = build_truncated_prime_and_SN(N, is_prime)
        if N == 50000:
            assert is_prime[49999] == 1 and pi_trunc == 5131
        is_DN = [0] * M
        for idx in D_N_idx:
            is_DN[idx] = 1
        H_list = (2,) if N <= 14 else (2, 5, 10)
        for H in H_list:
            def box_M2_num(seq):
                pref = cyclic_prefix_int(seq)
                return sum((pref[k + H] - pref[k]) * (pref[k + H] - pref[k] - 1) for k in range(M))

            denom = M * H * H
            num_P = box_M2_num(f_P)
            num_SN = box_M2_num(f_SN)
            lhs_num = num_P - num_SN
            T1_num = T2_num = 0
            for d in range(1, H):
                w_d = H - d
                c_P = sum(f_P[(p_i - d) % M] + f_P[(p_i + d) % M] for p_i in D_N_idx)
                c_DN = sum(is_DN[(p_i - d) % M] + is_DN[(p_i + d) % M] for p_i in D_N_idx)
                T1_num += w_d * c_P
                T2_num += w_d * c_DN

            assert lhs_num == 2 * T1_num - T2_num
            assert 0 <= T2_num <= T1_num and T1_num <= lhs_num <= 2 * T1_num
            m2p = Fraction(num_P, denom)
            lhs = Fraction(lhs_num, denom)
            T1 = Fraction(T1_num, denom)
            T2 = Fraction(T2_num, denom)
            assert lhs == 2 * T1 - T2 and Fraction(0) <= T2 <= T1 and T1 <= lhs <= 2 * T1

            if N == 8 and H == 2:
                assert pi_trunc == 2 and m2p == Fraction(1, 8) and num_SN == 0
                assert T1 == Fraction(1, 8) and T2 == Fraction(1, 8)
            if N == 14 and H == 2:
                assert pi_trunc == 4 and m2p == Fraction(1, 7) and num_SN == 0
                assert T1 == Fraction(1, 14) and T2 == Fraction(0)
            if N == 50000 and H == 2:
                assert T1 == Fraction(251, 100000) and T2 == Fraction(0)
            if N == 50000 and H == 5:
                assert T1 == Fraction(61, 12500) and T2 == Fraction(52, 78125)

            if H == 2 or (N == 50000 and H == 5):
                print(f"  N={N:5d} (mod6={N%6}, H={H}): pi={pi_trunc:4d}, drop={str(lhs):>11s} "
                      f"({100*float(lhs/m2p):5.2f}%), T1={str(T1):>10s}, T2={str(T2):>9s}")

    w_a5 = [Fraction(1, 2), Fraction(1, 2)]
    M_a5 = 10
    R_cyc_1 = sum(w_a5[h] * w_a5[(h + 1) % M_a5] for h in range(2) if (h + 1) % M_a5 < 2)
    assert R_cyc_1 == Fraction(1, 4)
    for H_a5, M_test in ((2, 4), (5, 10), (10, 20)):
        assert 2 * (H_a5 - 1) < M_test
        shifts = [d % M_test for d in range(-(H_a5 - 1), H_a5) if d != 0]
        assert len(shifts) == len(set(shifts)) == 2 * (H_a5 - 1) and 0 not in shifts
    for q in (3, 5, 7, 11, 13):
        N_deg = 20
        d_deg = N_deg // 2
        nu3 = len({0 % q, N_deg % q, (2 * d_deg) % q})
        nu2 = len({0 % q, N_deg % q})
        assert nu3 == nu2 <= 2
    for q in (5, 7, 11, 13):
        for N_loc in (10, 14, 20):
            for d_loc in (1, -1, 2, -2, 3, -3):
                nu2 = len({0, (2 * d_loc) % q})
                nu3 = len({0, N_loc % q, (2 * d_loc) % q})
                quot = Fraction(q * (q - nu3), (q - 1) * (q - nu2))
                collides = (N_loc % q == 0) or ((N_loc - 2 * d_loc) % q == 0)
                if collides:
                    assert quot == Fraction(q, q - 1)
                else:
                    assert abs(quot - 1) <= Fraction(2, (q - 1) * (q - 2))
    print("  [A5 EXACT] 2(H-1)<M collision-free lifting, d=N/2 degeneracy & q>=5 local ratio PASS")

    # [5B] EXACT RATIONAL moments & RelVar on [3, 49997] (M1) + NUMERICAL SD/Drop
    N = 50000
    M = N // 2
    f_P, f_SN, D_N_idx, _, pi_trunc = build_truncated_prime_and_SN(N, is_prime)
    assert pi_trunc == 5131
    rho_trunc = Fraction(pi_trunc, M)
    pref_P = cyclic_prefix_int(f_P)
    pref_SN = cyclic_prefix_int(f_SN)

    print(f"\n[5B] EXACT RATIONAL Moments/RelVar on [3,{N-3}] (pi={pi_trunc}, rho={float(rho_trunc):.5f}):")
    for H in (2, 3, 5, 10, 20, 40):
        def stats_Y_exact(pref_arr):
            sum_ff = sum_ff2 = max_c = 0
            for k in range(M):
                c = pref_arr[k + H] - pref_arr[k]
                if c > max_c:
                    max_c = c
                ff = c * (c - 1)
                sum_ff += ff
                sum_ff2 += ff * ff
            h2 = H * H
            ey = Fraction(sum_ff, M * h2)
            vy = Fraction(sum_ff2, M * h2 * h2) - ey * ey
            rv = Fraction(M * sum_ff2, sum_ff * sum_ff) - 1
            lb = Fraction(2 * M, sum_ff) - 1
            assert rv >= lb
            return ey, vy, rv, lb, max_c

        ey_P, vy_P, rv_P, lb_P, _ = stats_Y_exact(pref_P)
        ey_SN, _, rv_SN, lb_SN, maxc_SN = stats_Y_exact(pref_SN)
        drop = ey_P - ey_SN
        sd_to_drop = math.sqrt(float(vy_P)) / float(drop)
        if H == 2:
            assert ey_P == Fraction(141, 10000) and ey_SN == Fraction(227, 25000)
        if H == 3:
            assert maxc_SN == 2 and rv_SN == lb_SN == Fraction(11821, 679)
            assert ey_P == Fraction(701, 37500) and ey_SN == Fraction(679, 56250)
        if H == 5:
            assert ey_P == Fraction(2114, 78125) and ey_SN == Fraction(2807, 156250)
        if H == 10:
            assert ey_P == Fraction(20933, 625000) and ey_SN == Fraction(28467, 1250000)
        if H == 20:
            assert ey_P == Fraction(23347, 625000) and ey_SN == Fraction(31523, 1250000)
        if H == 40:
            assert ey_P == Fraction(793947, 20000000) and ey_SN == Fraction(268903, 10000000)
        assert sd_to_drop > 1.0
        extra = " [==11821/679]" if H == 3 else ""
        print(f"  H={H:2d}: M2(P)={float(ey_P):.6f}, M2(SN)={float(ey_SN):.6f}, "
              f"RV(P)={float(rv_P):6.3f}, RV(SN)={float(rv_SN):6.3f}, SD/Drop={sd_to_drop:4.1f}x{extra}")

    # [5C] EXACT INTEGER Regressions for B3-NEW-1/2/3 & n7 (N=12 non-2-mod-6 witness)
    print("\n[5C] EXACT INTEGER B3-NEW-1/2/3 & n7 (N==2 mod 6 vs N=12 witness):")
    for N_t, expected_bad in ((14, [11]), (20, [17]), (104, [101]), (50000, [])):
        assert N_t % 6 == 2
        _, _, d_idx, _, _ = build_truncated_prime_and_SN(N_t, is_prime)
        D_list = [2 * k + 1 for k in d_idx]
        bad_old = [p for p in D_list if p > 3 and is_prime[p + 2]]
        bad_fixed = [p for p in D_list if p > 3 and (N_t - p) > 3 and is_prime[p + 2]]
        assert bad_old == expected_bad and all(N_t - p == 3 for p in bad_old) and bad_fixed == []
    _, _, d12_idx, _, _ = build_truncated_prime_and_SN(12, is_prime)
    D12 = {2 * k + 1 for k in d12_idx}
    assert sorted(p for p in D12 if (p - 2) in D12) == [7]
    assert [p for p in sorted(D12) if p > 3 and (12 - p) > 3 and is_prime[p + 2]] == [5]

    quartet_N8 = []
    for N_s in range(8, 2001, 6):
        _, _, d_idx, _, _ = build_truncated_prime_and_SN(N_s, is_prime)
        D_set = {2 * k + 1 for k in d_idx}
        assert not any(p > 3 and (N_s - p) > 3 and is_prime[p + 2] for p in D_set)
        q_hits = [p for p in sorted(D_set) if (p - 2) in D_set]
        if N_s == 8:
            quartet_N8 = q_hits
            assert q_hits == [5]
        else:
            assert q_hits == []
            M_s = N_s // 2
            idx_set = set(d_idx)
            assert not any(((k - 1) % M_s) in idx_set for k in d_idx)
    print(f"  N==2(mod 6), 8<=N<=2000: mod-3=0 fails, quartet N=8:{quartet_N8}, N>8:0 (N=12:[7],p=5)")

    D_50000 = {2 * k + 1 for k in D_N_idx}
    S_50000_set = {2 * k + 1 for k in range(1, M - 1) if f_SN[k] == 1}
    assert 7 in D_50000 and 49993 in D_50000 and 7 + 49993 == 50000
    assert all(v * v == v for v in f_SN)
    assert {1, 7}.isdisjoint(S_50000_set)
    print("  EXACT SET Gate 2 (N=50000): {1,7} cap S_N = empty => Gate 1 PASS, Gate 2 FAILS")
    print("-> Suite 5: PASS (EXACT INTEGER/RATIONAL on [3,N-3]; SD/Drop numerical)")


# ---------------------------------------------------------------------------
# Suite 6: Red-Team Regressions (3-1/3/4, B3-NEW-7/8/9, m1, n6, B14-T2-9)
# ---------------------------------------------------------------------------

def aperiodic_energy_exact_int(seq):
    n = len(seq)
    C = [sum(seq[i] * seq[i + d] for i in range(n - d)) for d in range(n)]
    return C[0] * C[0] + 2 * sum(c * c for c in C[1:]), C[0], C


def rudin_shapiro_pair(m):
    P, Q = [1], [1]
    for _ in range(m):
        P, Q = P + Q, P + [-x for x in Q]
    return P, Q


def run_suite_6(is_prime):
    print("\n" + "=" * 72)
    print("SUITE 6: Red-Team Regressions (3-1/3/4, B3-NEW-7/8/9, m1, B14-T2-9)")
    print("=" * 72)

    # [6A] EXACT RATIONAL aperiodic Boolean M=7, A={1,2,4}
    M = 7
    A = {1, 2, 4}
    r_frac = [Fraction(1) - Fraction(3, 7) if i in A else -Fraction(3, 7) for i in range(M)]
    C_frac = [sum(r_frac[n] * r_frac[n + d] for n in range(M - d)) for d in range(M)]
    E_frac = C_frac[0] ** 2 + 2 * sum(c * c for c in C_frac[1:])
    ratio_M7 = E_frac / (C_frac[0] ** 2)
    assert C_frac == [Fraction(12, 7), Fraction(-23, 49), Fraction(-11, 49),
                      Fraction(22, 49), Fraction(-36, 49), Fraction(-3, 49), Fraction(9, 49)]
    assert E_frac == Fraction(1728, 343) and ratio_M7 == Fraction(12, 7)
    print(f"\n[6A] EXACT RATIONAL M=7, A={{1,2,4}}: E_+(r)/C(0)^2 = {ratio_M7} ~ {float(ratio_M7):.6f} in [1,2)")

    # [6B] EXACT RATIONAL Rudin-Shapiro + m1 Q_1 (n=2) & m=14 general vs even-index
    P1, Q1 = rudin_shapiro_pair(1)
    assert P1 == [1, 1] and Q1 == [1, -1]
    assert sum(Q1) == 0 and (1 - Fraction(2, len(Q1))) == 0
    print("\n[6B] EXACT RATIONAL Rudin-Shapiro (m=1..8; P_1 excl.; Q_1=3/2; general n>=4):")
    for m in range(1, 9):
        n = 1 << m
        P, Q = rudin_shapiro_pair(m)
        EP, C0P, _ = aperiodic_energy_exact_int(P)
        EQ, C0Q, _ = aperiodic_energy_exact_int(Q)
        assert C0P == n and C0Q == n and EP == EQ and 3 * EP == 4 * n * n - ((-2) ** m)
        assert sum(P) ** 2 + sum(Q) ** 2 == 2 * n
        ratios_m = []
        for label, seq in (("P", P), ("Q", Q)):
            f_b = [(1 + a) // 2 for a in seq]
            K1 = sum(f_b)
            if K1 == 0 or K1 == n:
                assert m == 1 and label == "P"
                continue
            u_int = [n * b - K1 for b in f_b]
            Eu, C0u, _ = aperiodic_energy_exact_int(u_int)
            rat = Fraction(Eu, C0u * C0u)
            assert Fraction(1) <= rat < Fraction(2)
            if m % 2 == 1 and label == "Q":
                assert sum(seq) == 0 and rat == Fraction(4 * n + 1, 3 * n)
            S_v = abs(sum(seq))
            l4_ub = 0.5 * (EP ** 0.25) + (S_v / (2.0 * n)) * (((2 * n ** 3 + n) / 3.0) ** 0.25)
            c0_v = 0.25 * n * (1.0 - (S_v * S_v) / (n * n))
            mink_ub = (l4_ub ** 4) / (c0_v * c0_v)
            assert float(rat) <= mink_ub + 1e-12
            ratios_m.append((label, rat, mink_ub))
        if m in (1, 2, 5, 8):
            desc = ", ".join(f"{lb}:{rt}~{float(rt):.5f}(Mink={mk:.3f})" for lb, rt, mk in ratios_m)
            print(f"  m={m} (n={n:3d}): {desc}")

    def mink_general_envelope(n_v):
        assert n_v >= 4
        num = ((4.0 / 3.0 + 1.0 / (3.0 * n_v)) ** 0.25
               + math.sqrt(2.0) * ((2.0 / 3.0 + 1.0 / (3.0 * n_v * n_v)) ** 0.25) * (n_v ** -0.25)) ** 4
        return num / ((1.0 - 2.0 / n_v) ** 2)

    def mink_signed_worst(m_val):
        assert m_val >= 2
        n_v = 1 << m_val
        ep_v = (4 * n_v * n_v - ((-2) ** m_val)) / 3.0
        s_v = math.sqrt(2.0 * n_v)
        l4 = 0.5 * (ep_v ** 0.25) + (s_v / (2.0 * n_v)) * (((2 * n_v ** 3 + n_v) / 3.0) ** 0.25)
        c0 = 0.25 * n_v * (1.0 - 2.0 / n_v)
        return (l4 ** 4) / (c0 * c0)

    gen13, gen14 = mink_general_envelope(1 << 13), mink_general_envelope(1 << 14)
    sgn13, sgn14 = mink_signed_worst(13), mink_signed_worst(14)
    assert abs(gen13 - sgn13) < 1e-12 and gen13 > 2.0
    assert gen14 < 2.0 and sgn14 < gen14 < 2.0
    assert abs(gen14 - 1.9891889097) < 1e-7 and abs(sgn14 - 1.9891339792) < 1e-7
    assert all(mink_general_envelope(1 << mv) < 2.0 for mv in range(14, 21))
    print(f"  NUM m1 (n>=4): m=13 gen=sgn={gen13:.5f}>2; m=14 gen={gen14:.5f}<2 vs even={sgn14:.5f}<2")

    # [6C] EXACT RATIONAL F_2(1/2)=3, disc (H=2..200), a(H)=1,4/3,11/8 & monotonicity (H=4..200) (B14-T2-9, B18-T4-3)
    assert (Fraction(2, 2) / Fraction(1, 4) - Fraction(2, 2)) == Fraction(3)
    a_small = [Fraction(h * h + 3 * h - 6, h * h) for h in (2, 3, 4)]
    assert a_small == [Fraction(1), Fraction(4, 3), Fraction(11, 8)]  # increasing on H=2,3,4
    # B18-T4-3: signed linear coeff -4+8/H decreases (-2 -> -12/5 at H=4->5) while magnitude b_H=4(1-2/H) increases
    assert Fraction(-4 * (4 - 2), 4) == Fraction(-2) > Fraction(-12, 5) == Fraction(-4 * (5 - 2), 5)
    for H_d in range(2, 201):
        assert 16 * (H_d - 2) ** 2 + 8 * (H_d * H_d + 3 * H_d - 6) == 8 * (3 * H_d - 2) * (H_d - 1)
        if H_d >= 4:
            a_H = Fraction(H_d * H_d + 3 * H_d - 6, H_d * H_d)
            a_H1 = Fraction((H_d + 1) ** 2 + 3 * (H_d + 1) - 6, (H_d + 1) ** 2)
            b_H = Fraction(4 * (H_d - 2), H_d)
            b_H1 = Fraction(4 * (H_d - 1), H_d + 1)
            assert a_H1 < a_H and b_H1 > b_H and (-b_H1) < (-b_H)
    asymp_lim = 2.0 + math.sqrt(6.0)
    prev_hr = 0.0
    max_res = 0.0
    res_by_h = {}
    print("\n[6C] NUM Roots rho_*(H) & H*rho_*(H) (B14-T2-9: disc H=2..200; decr a_H H=4..200):")
    for H in (2, 3, 4, 10, 50, 500, 5000):
        rho_s = (2.0 * (H - 2) + math.sqrt(2.0 * (3 * H - 2) * (H - 1))) / (H * H + 3 * H - 6)
        F_v = 2.0 / (H * (H - 1) * rho_s * rho_s) + 4.0 * (H - 2) / (H * (H - 1) * rho_s) - 2.0 * (2 * H - 3) / (H * (H - 1))
        res = abs(F_v - 1.0)
        res_by_h[H] = res
        max_res = max(max_res, res)
        assert 0.0 < rho_s < 1.0 and res < 4.5e-16
        hr = H * rho_s
        assert prev_hr < hr < asymp_lim
        prev_hr = hr
        if H in (2, 3, 4, 5000):
            print(f"  H={H:4d}: rho_*={rho_s:.8f}, H*rho_*={hr:.8f} (|F-1|={res:.2e})")
    assert max_res == res_by_h[2] and res_by_h[5000] <= 2.3e-16

    # [6D-1] NUMERICAL Fourier check for Khat_H(2a) vs Khat_H(a)
    N_f, H_f = 100, 5
    odd_idx = list(range(3, N_f - 2, 2))
    rho_f = sum(is_prime[n] for n in odd_idx) / len(odd_idx)
    r_map = {n: is_prime[n] - rho_f for n in odd_idx}
    B_direct = 0.0
    for h in range(-(H_f - 1), H_f):
        kh = (H_f - abs(h)) / (H_f * H_f)
        target = N_f + 2 * h
        B_direct += kh * sum(ra * r_map[target - a] for a, ra in r_map.items() if (target - a) in r_map)
    Q_nodes = 256
    int_2a = int_1a = 0.0j
    l2_2a = l2_1a = l4_r = 0.0
    for j in range(Q_nodes):
        alpha = j / Q_nodes
        rh = sum(rn * cmath.exp(2j * math.pi * n * alpha) for n, rn in r_map.items())
        s2 = sum(cmath.exp(2j * math.pi * m * 2.0 * alpha) for m in range(H_f))
        s1 = sum(cmath.exp(2j * math.pi * m * alpha) for m in range(H_f))
        k2 = (s2.real ** 2 + s2.imag ** 2) / (H_f * H_f)
        k1 = (s1.real ** 2 + s1.imag ** 2) / (H_f * H_f)
        ph = cmath.exp(-2j * math.pi * N_f * alpha)
        int_2a += k2 * rh * rh * ph
        int_1a += k1 * rh * rh * ph
        l2_2a += k2 * k2
        l2_1a += k1 * k1
        l4_r += (rh.real ** 2 + rh.imag ** 2) ** 2
    int_2a /= Q_nodes
    int_1a /= Q_nodes
    l2_2a /= Q_nodes
    l2_1a /= Q_nodes
    l4_r /= Q_nodes
    exact_l2_frac = Fraction(2 * H_f * H_f + 1, 3 * H_f ** 3)
    err_f = abs(int_2a.real - B_direct) + abs(int_2a.imag)
    gap_f = abs(int_1a.real - B_direct)
    assert err_f < 1e-12 and gap_f > 0.5
    assert abs(l2_2a - float(exact_l2_frac)) < 1e-14 and abs(l2_1a - float(exact_l2_frac)) < 1e-14
    ratio_29 = math.sqrt(l2_2a * l4_r) / (len(odd_idx) * rho_f * rho_f)
    lb_29 = math.sqrt(float(exact_l2_frac)) * (1.0 - rho_f) / rho_f
    assert ratio_29 + 1e-12 >= lb_29 > math.sqrt(2.0 / (3.0 * H_f)) * (1.0 - rho_f) / rho_f
    print(f"\n[6D-1] NUM Fourier [N={N_f},H={H_f}]: err(Khat(2a))={err_f:.1e}, "
          f"gap(Khat(a))={gap_f:.4f}, (2.9) {ratio_29:.5f}>={lb_29:.5f}")

    # [6D-2] EXACT RATIONAL B3-NEW-7: 2*(pi(2h+1)-1)<=2h & Independent Full-Trunc R_2^Fej
    for h in range(1, 51):
        pi_val = sum(is_prime[q] for q in range(2, 2 * h + 2))
        assert 2 * (pi_val - 1) <= 2 * h
        if h in (1, 2, 3):
            assert 2 * pi_val > 2 * h

    print("[6D-2] EXACT RATIONAL 2*(pi(2h+1)-1)<=2h (h=1..50) & Full-Trunc R_2^Fej:")
    for N_ep in (14, 20, 104, 50000):
        primes_full = [p for p in range(2, N_ep + 25) if is_prime[p]]
        primes_trunc = [p for p in range(3, N_ep - 2) if is_prime[p]]
        H_list = (2, 5, 10) if N_ep == 50000 else (2, 5)
        for H_ep in H_list:
            full_fejer = Fraction(0)
            trunc_fejer = Fraction(0)
            small_end = Fraction(0)
            for h in range(-(H_ep - 1), H_ep):
                kh = Fraction(H_ep - abs(h), H_ep * H_ep)
                Mt = N_ep + 2 * h
                r2_full = sum(1 for p in primes_full if p < Mt and is_prime[Mt - p])
                r2_trunc = sum(1 for p in primes_trunc if 3 <= Mt - p <= N_ep - 3 and is_prime[Mt - p])
                full_fejer += kh * r2_full
                trunc_fejer += kh * r2_trunc
                if h >= 1:
                    delta_h = 2 * sum(1 for q in range(3, 2 * h + 2, 2) if is_prime[q] and is_prime[Mt - q])
                    assert delta_h <= 2 * h
                    small_end += kh * delta_h
            diff_indep = full_fejer - trunc_fejer
            ub_frac = Fraction(H_ep * H_ep - 1, 3 * H_ep)
            assert diff_indep == small_end and Fraction(0) <= diff_indep <= ub_frac
            if N_ep == 50000 and H_ep == 2:
                assert full_fejer == Fraction(1013) and trunc_fejer == Fraction(2025, 2) and diff_indep == Fraction(1, 2)
            if N_ep == 50000 and H_ep == 5:
                assert full_fejer == Fraction(25308, 25) and trunc_fejer == Fraction(5058, 5) and diff_indep == Fraction(18, 25)
            if N_ep in (14, 50000):
                print(f"  N={N_ep:5d}, H={H_ep:2d}: full={str(full_fejer):>9s}, trunc={str(trunc_fejer):>8s}, "
                      f"diff={str(diff_indep):>7s} <= {str(ub_frac):>6s}")

    print("-> Suite 6: PASS (EXACT RATIONAL 6A/6B-seq/6C-alg/6D-2; NUM 6B-Mink/6C-root/6D-1)")


def main():
    t0 = time.perf_counter()
    limit = 100600
    spf = sieve_spf(limit)
    omega, lam, is_prime = compute_omega_and_lambda(limit, spf)

    run_suite_1(lam, is_prime)
    run_suite_2(omega, is_prime)
    run_suite_3(is_prime)
    run_suite_4(is_prime)
    run_suite_5(is_prime)
    run_suite_6(is_prime)

    dt = time.perf_counter() - t0
    assert 0.0 <= dt < 10.0, f"Portable runtime sanity check failed: {dt:.3f} s"
    print("\n" + "=" * 72)
    print(f"ALL 6 SUITES PASS (finite checks) | runtime = {dt:.3f} s")
    print("REMINDER: Finite checks cover specified identities/constructions/samples only;")
    print("          they do NOT prove fixed-even 1+1, do NOT break w_- = 1 - lam x lam,")
    print("          and do NOT replace analytic proofs in REPORT.md.")
    print("=" * 72)


if __name__ == "__main__":
    main()
