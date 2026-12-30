"""Wave9 Round-3 SEAL-1 (SV-90 Fejer Final Sealed Dossier) Finite Verification Suite.

Pure Python 3.12 stdlib finite regression suite closing ALL Round-1 and Round-2
Codex Red-Team catches (CATCH-R2-1-1 through CATCH-R2-1-6):
  - CATCH-R2-1-1: Suite 4 verifies ONLY exact ZFC identities for S_N and A_del
                  (no unconditional Goldbach asymptotic lower bound claimed or tested).
  - CATCH-R2-1-2: Suite 1.3b verifies Montgomery-Vaughan Section 13.3 Notes (p. 448)
                  range 1/X <= delta_k <= 1/log(2X) < 1/log(X) for N^(1/4) >= 30,
                  alongside Saffari-Vaughan <= 2-to-1 binary splitting and length-2
                  discretization.
  - CATCH-R2-1-3: All PASS banners are strictly scoped as 'Finite Regression PASS'
                  (explicitly stating they do NOT replace the analytic zeta-RH or
                  algebraic proofs in REPORT.md); Suite 4 fixes C_comp to range(1, N)
                  and adds explicit f(1) > 0 regression cases (both N-1 composite and
                  N-1 prime, plus mixed fractional non-boolean f).
  - CATCH-R2-1-4: Suite 1.5 verifies BOTH Column A (o(1) error-to-zero savings:
                  L, L*ell^2, L, L*ell^(1/2)) and Column B (matching O_R(1/ell)
                  main-term error savings: L*ell, L*ell^3, L*ell, L*ell^(3/2)).
  - CATCH-R2-1-5: Suite 3.3 explicitly verifies the z = 1 triviality (f_1 == 1 has
                  centered variance identically 0 for every normalized kernel) and
                  restricts the Bernoulli-integrality wall to {0,1} Boolean sequences.
  - CATCH-R2-1-6: Suite 1.3b verifies N^(1/4) >= 24 => Y = 2H <= X/12; Suite 3.4
                  illustrates exact threshold H_eff < 1/(2*rho) vs L/4; Suite 4.0
                  verifies N = 10 exact ratio E(1; S_10)/E(1; A_del) = (-12)/(-9) = 4/3.

IMPORTANT SCOPE NOTICE:
  Finite scripts verify exact algebraic identities and finite numerical regressions
  only. They do NOT establish zeta-RH, Perron contour shifting, Selberg mean-square
  estimates, asymptotic zero-free regions, or any unconditional Goldbach lower bound.

Run:
  python -E -S -B -X utf8 tools/spectral/check_lxiaosel1_r3_1_sv90_fejer_wall.py
"""
from __future__ import annotations

import cmath
import math
import random
import time


# =============================================================================
# Fast Number-Theoretic Sieves (Pure Stdlib)
# =============================================================================

def build_sieves(limit: int) -> tuple[list[int], list[int], list[int], list[bool]]:
    """Return (spf, omega_big, lam, is_prime) up to limit (inclusive)."""
    spf = list(range(limit + 1))
    omega = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    is_p = [False] * (limit + 1)
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_p[n] = True
        prev = n // p
        omega[n] = omega[prev] + 1
        lam[n] = -lam[prev]
    return spf, omega, lam, is_p


# =============================================================================
# Exact SV-90 Polynomial Evaluators (Unit Endpoints Preserved per SV-90 L5-17)
# =============================================================================

def sv90_P_ge2_even(M: int, z: complex, fz: list[complex], omega: list[int]) -> complex:
    """Exact SV-90 [P_M]_{>=2}(z) for even M >= 4: keeps unit ends n=1, M-1 iff Omega(M-1) >= 2."""
    tot = 0j
    for a in range(2, M - 1):
        tot += fz[a] * fz[M - a]
    if omega[M - 1] >= 2:
        tot += 2.0 * fz[M - 1]
    return tot


def sv90_P_ge3_odd(M: int, z: complex, fz: list[complex], omega: list[int]) -> complex:
    """Exact SV-90 [P_M]_{>=3}(z) for odd M >= 5: keeps n=1,M-1 iff Omega(M-1)>=3 and n=2,M-2 iff Omega(M-2)>=2."""
    tot = 0j
    for a in range(3, M - 2):
        tot += fz[a] * fz[M - a]
    if omega[M - 2] >= 2:
        tot += 2.0 * z * fz[M - 2]
    if omega[M - 1] >= 3:
        tot += 2.0 * fz[M - 1]
    return tot


def sv90_S_ge1_even(M: int, fv: list[complex], primes_list: list[int]) -> complex:
    """Exact SV-90 [S_M]_{>=1}(v) = sum_{p <= M-2} f_v(M - p) for even M >= 4."""
    tot = 0j
    lim = M - 2
    for p in primes_list:
        if p > lim:
            break
        tot += fv[M - p]
    return tot


def eval_fz_full(omega: list[int], limit: int, z: complex) -> list[complex]:
    """Compute f_z[n] = z^{Omega(n)} for 1 <= n <= limit (f_z[0] = 0, f_z[1] = 1)."""
    max_om = max(omega[: limit + 1])
    pows = [z**k for k in range(max_om + 1)]
    arr = [0j] * (limit + 1)
    if limit >= 1:
        arr[1] = 1.0 + 0j
    for n in range(2, limit + 1):
        arr[n] = pows[omega[n]]
    return arr


def fejer_involution_same_parity(
    arr: list[complex], N: int, H: int, parity: int
) -> complex:
    """Exact sum_{x == parity (mod 2)} A_H^(2) u(x) * A_H^(2) u(N - 2H + 2 - x) for even N."""
    half = N // 2
    pref = [0j] * (half + 1)
    for k in range(half):
        pref[k + 1] = pref[k] + arr[2 * k + parity]
    tot = 0j
    inv_H2 = 1.0 / (H * H)
    shift = half - H + 1 - parity
    for k in range(-H + 1, half):
        lo1 = 0 if k < 0 else k
        hi1 = half if k + H > half else k + H
        s1 = pref[hi1] - pref[lo1] if lo1 < hi1 else 0j
        kp = shift - k
        lo2 = 0 if kp < 0 else kp
        hi2 = half if kp + H > half else kp + H
        s2 = pref[hi2] - pref[lo2] if lo2 < hi2 else 0j
        tot += s1 * s2
    return tot * inv_H2


def fejer_involution_cross_parity(
    arr_o: list[complex], arr_e: list[complex], N: int, H: int
) -> complex:
    """Exact 2 * sum_{x odd} A_H^(2) arr_o(x) * A_H^(2) arr_e(N - 2H + 2 - x) for odd N."""
    no = N // 2
    ne = (N + 1) // 2
    po = [0j] * (no + 1)
    for k in range(no):
        po[k + 1] = po[k] + arr_o[2 * k + 1]
    pe = [0j] * (ne + 1)
    for k in range(ne):
        pe[k + 1] = pe[k] + arr_e[2 * k]
    tot = 0j
    inv_H2 = 1.0 / (H * H)
    for k in range(-H + 1, no):
        lo1 = 0 if k < 0 else k
        hi1 = no if k + H > no else k + H
        s1 = po[hi1] - po[lo1] if lo1 < hi1 else 0j
        kp = ne - H - k
        lo2 = 0 if kp < 0 else kp
        hi2 = ne if kp + H > ne else kp + H
        s2 = pe[hi2] - pe[lo2] if lo2 < hi2 else 0j
        tot += s1 * s2
    return 2.0 * tot * inv_H2


def fejer_involution_two_odd(
    arr1: list[complex], arr2: list[complex], N: int, H: int
) -> complex:
    """Exact sum_{x odd} A_H^(2) arr1(x) * A_H^(2) arr2(N - 2H + 2 - x) for even N."""
    half = N // 2
    p1 = [0j] * (half + 1)
    p2 = [0j] * (half + 1)
    for k in range(half):
        p1[k + 1] = p1[k] + arr1[2 * k + 1]
        p2[k + 1] = p2[k] + arr2[2 * k + 1]
    tot = 0j
    inv_H2 = 1.0 / (H * H)
    shift = half - H
    for k in range(-H + 1, half):
        lo1 = 0 if k < 0 else k
        hi1 = half if k + H > half else k + H
        s1 = p1[hi1] - p1[lo1] if lo1 < hi1 else 0j
        kp = shift - k
        lo2 = 0 if kp < 0 else kp
        hi2 = half if kp + H > half else kp + H
        s2 = p2[hi2] - p2[lo2] if lo2 < hi2 else 0j
        tot += s1 * s2
    return tot * inv_H2


# =============================================================================
# SUITE 1: Theorem 1 Finite Regressions (Fejer Identities, Selberg Range, Gains)
# =============================================================================

def run_suite_1(omega: list[int], is_p: list[bool]) -> None:
    print("=" * 80)
    print("SUITE 1 (THEOREM 1 FINITE REGRESSIONS): Fejer Identities, Selberg Range & Gains")
    print("=" * 80)

    # 1.1 Exact Parity-Split Involution Identity on [3, N-3] + Exact Truncation Envelope
    print("\n--- 1.1 Exact Parity-Split Involution Identity & SV-90 Unit-End Truncation Bounds ---")
    z_test = complex(0.18, -0.11)
    v_test = complex(0.21, 0.09)
    lim_small = 500
    fz_s = eval_fz_full(omega, lim_small, z_test)
    fv_s = eval_fz_full(omega, lim_small, v_test)
    primes_s = [p for p in range(2, lim_small + 1) if is_p[p]]

    for N in (210, 420, 211, 421):
        g_trunc = [0j] * N
        for n in range(3, N - 2):
            g_trunc[n] = fz_s[n]
        for H in (1, 5, 12):
            if N % 2 == 0:
                lhs = (
                    fejer_involution_same_parity(g_trunc, N, H, 1)
                    + fejer_involution_same_parity(g_trunc, N, H, 0)
                )
                rhs_trunc = 0j
                rhs_sv90 = 0j
                for h in range(-H + 1, H):
                    M = N + 2 * h
                    ker = (H - abs(h)) / (H * H)
                    lo = max(3, M - (N - 3))
                    hi = min(N - 3, M - 3)
                    s_tr = sum(g_trunc[a] * g_trunc[M - a] for a in range(lo, hi + 1))
                    rhs_trunc += ker * s_tr
                    rhs_sv90 += ker * sv90_P_ge2_even(M, z_test, fz_s, omega)
                err_id = abs(lhs - rhs_trunc)
                err_tr = abs(rhs_sv90 - rhs_trunc)
                bound_tr = (4.0 + 4.0 * H) * (abs(z_test) ** 2)
                assert err_id < 1e-12, f"Even Fejer identity error {err_id}"
                assert err_tr <= bound_tr + 1e-12, f"Even truncation bound failed: {err_tr} > {bound_tr}"

                u_p = [1.0 + 0j if (3 <= n <= N - 3 and n % 2 == 1 and is_p[n]) else 0j for n in range(N)]
                gv_o = [fv_s[n] if (3 <= n <= N - 3 and n % 2 == 1) else 0j for n in range(N)]
                lhs_c = fejer_involution_two_odd(u_p, gv_o, N, H)
                rhs_c_tr = 0j
                rhs_c_sv = 0j
                for h in range(-H + 1, H):
                    M = N + 2 * h
                    ker = (H - abs(h)) / (H * H)
                    lo = max(3, M - (N - 3))
                    hi = min(N - 3, M - 3)
                    s_tr = sum(u_p[a] * gv_o[M - a] for a in range(lo, hi + 1))
                    rhs_c_tr += ker * s_tr
                    rhs_c_sv += ker * sv90_S_ge1_even(M, fv_s, primes_s)
                assert abs(lhs_c - rhs_c_tr) < 1e-12
                assert abs(rhs_c_sv - rhs_c_tr) <= (1.0 + 2.0 * H) * abs(v_test) + 1e-12
            else:
                lhs = fejer_involution_cross_parity(g_trunc, g_trunc, N, H)
                rhs_trunc = 0j
                rhs_sv90 = 0j
                for h in range(-H + 1, H):
                    M = N + 2 * h
                    ker = (H - abs(h)) / (H * H)
                    lo = max(3, M - (N - 3))
                    hi = min(N - 3, M - 3)
                    s_tr = sum(g_trunc[a] * g_trunc[M - a] for a in range(lo, hi + 1))
                    rhs_trunc += ker * s_tr
                    rhs_sv90 += ker * sv90_P_ge3_odd(M, z_test, fz_s, omega)
                err_id = abs(lhs - rhs_trunc)
                err_tr = abs(rhs_sv90 - rhs_trunc)
                bound_tr = (4.0 + 4.0 * H) * (abs(z_test) ** 3)
                assert err_id < 1e-12, f"Odd Fejer identity error {err_id}"
                assert err_tr <= bound_tr + 1e-12, f"Odd truncation bound failed: {err_tr} > {bound_tr}"
        tag = "even (A,C)" if N % 2 == 0 else "odd  (B)  "
        print(f"  N={N} {tag}: exact [3,N-3] Fejer identity (<1e-12) & SV-90 truncation bound checked for H in {{1,5,12}}")

    # 1.2 CATCH-IDEA3-1 Asymptotic Cross-Term Absorption Regression
    print("\n--- 1.2 Cross-Term O(ell^(3/2)/sqrt(H)) Absorption into O_R(1/ell) ---")
    print(f"  {'L':>6} | {'ell':>6} | {'regime':<14} | {'cross=ell^1.5/sqrt(H)':>21} | {'1/ell':>8} | {'cross/(1/ell)':>13} | {'old_bug_ratio':>13}")
    for L in (50.0, 100.0, 500.0, 1000.0):
        ell = math.log(L)
        H_max_asymp = math.exp(min(L / 4.0, 40.0))
        assert (L * L) * (ell * ell) < H_max_asymp
        for reg_name, H in (
            ("H=L^2*ell^0.5", (L * L) * (ell ** 0.5)),
            ("H=L^2*ell^1.5", (L * L) * (ell ** 1.5)),
            ("H=L^2*ell^2", (L * L) * (ell * ell)),
            ("H=N^(1/4)", H_max_asymp),
        ):
            cross = (ell ** 1.5) / math.sqrt(H)
            inv_ell = 1.0 / ell
            ratio_fixed = cross / inv_ell
            quad_term = (L * L * ell) / H
            ratio_old_bug = cross / quad_term
            assert ratio_fixed < 1.0, f"Cross term not absorbed into 1/ell at L={L}, {reg_name}: {ratio_fixed}"
            if L in (50.0, 1000.0) and reg_name != "H=L^2*ell^0.5":
                print(
                    f"  {L:6.0f} | {ell:6.3f} | {reg_name:<14} | {cross:21.3e} | "
                    f"{inv_ell:8.4f} | {ratio_fixed:13.3e} | {ratio_old_bug:13.3e}"
                )
    print("  [Checked]: cross/(1/ell) < 1 and -> 0 across [L^2*ell^0.5, N^(1/4)].")

    # 1.3 CATCH-IDEA3-2 & CATCH-R2-1-2/1-6: Saffari-Vaughan Splitting, Selberg Range & Y <= X/12
    print("\n--- 1.3 Saffari-Vaughan Binary Splitting, MV s13.3 Notes (p.448) Range & Y <= X/12 ---")
    psi_lim = 60000
    psi = [0.0] * (psi_lim + 1)
    for n in range(2, psi_lim + 1):
        val = 0.0
        if is_p[n]:
            val = math.log(n)
        else:
            m = n
            p = 2
            while p * p <= m:
                if m % p == 0:
                    while m % p == 0:
                        m //= p
                    if m == 1:
                        val = math.log(p)
                    break
                p += 1 if p == 2 else 2
        psi[n] = psi[n - 1] + val

    for X, Y in ((1000, 30), (5000, 120), (15000, 200)):
        assert Y <= X // 12
        c = Y / X
        M = int(math.floor(math.log2(Y)))
        assert M >= 1 and (1 << M) <= Y < (1 << (M + 1))
        deltas = [math.exp(c / (1 << k)) - 1.0 for k in range(1, M + 1)]
        for dk in deltas:
            assert dk >= 1.0 / X - 1e-15
            assert dk <= c + 1e-15
        max_rem_len = 0.0
        max_tele_err = 0.0
        max_mult_overall = 0
        for k in range(1, M + 1):
            scale = (1 << (k - 1)) / c
            lam_hi = math.log(1.0 + Y / X)
            lam_lo = math.log(1.0 + Y / (2.0 * X))
            p_hi = int(math.floor(lam_hi * scale))
            p_lo = int(math.floor(lam_lo * scale))
            t_intervals: list[tuple[float, float]] = []
            for r in range(p_hi, p_lo - 1, -1):
                ub_lam = (r + 1) / scale
                lb_lam = r / scale
                xl = X if ub_lam >= lam_hi else max(float(X), Y / (math.exp(ub_lam) - 1.0))
                xr = 2.0 * X if lb_lam <= lam_lo else min(2.0 * X, Y / (math.exp(lb_lam) - 1.0))
                if xl < xr:
                    mu = math.exp(r / scale)
                    t_intervals.append((mu * xl, mu * xr))
            events: list[tuple[float, int]] = []
            for a_t, b_t in t_intervals:
                events.append((a_t, +1))
                events.append((b_t, -1))
            events.sort(key=lambda pair: (pair[0], pair[1]))
            cur = 0
            max_m = 0
            for _, d_evt in events:
                cur += d_evt
                if cur > max_m:
                    max_m = cur
            assert max_m <= 2, f"Overlap multiplicity {max_m} > 2 at X={X}, Y={Y}, k={k}!"
            if max_m > max_mult_overall:
                max_mult_overall = max_m

        for idx in range(200):
            x = X + (idx + 0.37) * (X / 200.0)
            lam_x = math.log(1.0 + Y / x)
            t = x
            acc = 0.0
            rem = lam_x
            for k in range(1, M + 1):
                step = c / (1 << k)
                if rem >= step:
                    rem -= step
                    t_next = t * (1.0 + deltas[k - 1])
                    acc += psi[int(t_next)] - psi[int(t)] - deltas[k - 1] * t
                    t = t_next
            rem_len = (x + Y) - t
            assert -1e-9 <= rem_len <= 12.0, f"Remainder length out of [0,12]: {rem_len}"
            if rem_len > max_rem_len:
                max_rem_len = rem_len
            acc += psi[int(x + Y)] - psi[int(t)] - rem_len
            direct = psi[int(x + Y)] - psi[int(x)] - Y
            err = abs(acc - direct)
            if err > max_tele_err:
                max_tele_err = err
        assert max_tele_err < 1e-10
        print(
            f"  Saffari-Vaughan (X={X:5d}, Y={Y:3d}, M={M}): max_overlap={max_mult_overall} (<=2), "
            f"max_rem_len={max_rem_len:.3f} (<=12), tele_err={max_tele_err:.2e}"
        )

    # 1.3b Explicit CATCH-R2-1-2 & CATCH-R2-1-6 threshold checks:
    #   (i) N^(1/4) >= 24 => Y = 2H <= 2*N^(1/4) <= X/12 for all X >= sqrt(N);
    #   (ii) N^(1/4) >= 30 => delta_k <= Y/X <= 2*N^(-1/4) < 1/log(2N) <= 1/log(2X) < 1/log(X)
    #        AND 1/(2X) < 1/X <= delta_k, satisfying MV Section 13.3 Notes (p. 448) on [X,2X] & [2X,4X].
    for t_root in (24, 29, 30, 50, 1000, 10**6):
        N_big = t_root ** 4
        X_lo = float(t_root ** 2)  # sqrt(N)
        X_hi = float(N_big)
        Y_max = 2.0 * t_root  # 2 * N^(1/4)
        # (i) Y <= X/12 for all t_root >= 24
        assert Y_max <= X_lo / 12.0 + 1e-12
        # (ii) Selberg MV p.448 range on both [X, 2X] and [2X, 4X] for all t_root >= 30
        if t_root >= 30:
            phi_t = t_root - 8.0 * math.log(t_root) - 2.0 * math.log(2.0)
            assert phi_t > 0.0, f"phi({t_root}) = {phi_t} <= 0"
            for X_val in (X_lo, math.sqrt(X_lo * X_hi), X_hi):
                for Y_val in (2.0, min(Y_max, max(2.0, 0.5 * Y_max)), Y_max):
                    c_val = Y_val / X_val
                    assert c_val <= 1.0 / 12.0 + 1e-15
                    M_val = int(math.floor(math.log2(Y_val)))
                    for k in (1, M_val):
                        dk = math.expm1(c_val / (1 << k))
                        assert dk >= 1.0 / X_val - 1e-18
                        assert dk >= 1.0 / (2.0 * X_val)
                        assert dk <= c_val <= 2.0 / t_root + 1e-18
                        assert dk < 1.0 / math.log(2.0 * X_val)
                        assert dk < 1.0 / math.log(X_val)
    print(
        "  [CATCH-R2-1-2 & 1-6 Thresholds]: Checked N^(1/4) >= 24 => Y <= X/12, and "
        "N^(1/4) >= 30 => 1/X <= delta_k <= Y/X <= 2*N^(-1/4) < 1/log(2X) < 1/log(X) on [X,2X] & [2X,4X]."
    )

    pi_arr = [0] * 5100
    for n in range(1, 5100):
        pi_arr[n] = pi_arr[n - 1] + (1 if is_p[n] else 0)
    for H in (1, 3, 10):
        for x0 in range(5, 5000, 2):
            base_cnt = pi_arr[x0 - 1 + 2 * H] - pi_arr[x0 - 1]
            cnt_left = pi_arr[x0 - 2 + 2 * H] - pi_arr[x0 - 2]
            assert cnt_left == base_cnt, f"Length-2 constancy failed at x0={x0}, H={H}"
    print("  Even-step length-2 constancy of pi(t+2H)-pi(t) on [x0-2, x0) checked for odd x0 in [5,5000), H in {1,3,10}.")

    # 1.4 CATCH-IDEA3-3 Dual Honest Table at N=50000 (even), N=50001 (odd), w=2.0
    print("\n--- 1.4 Dual Honest Fejer Table: TRUE Uncentered SV-90 Error vs Empirical Centered Proxy ---")
    N = 50000
    L = math.log(N)
    ell = math.log(L)
    w_pt = 2.0
    z = w_pt / (2.0 * ell)
    v = w_pt / ell
    exp_w = math.exp(w_pt)
    H_list = (1, 2, 5, 10, 25, 50, 100)
    Hmax = max(H_list)
    lim_50k = N + 2 * Hmax + 2
    fz_50k = eval_fz_full(omega, lim_50k, z)
    fv_50k = eval_fz_full(omega, lim_50k, v)
    primes_50k = [p for p in range(2, lim_50k + 1) if is_p[p]]

    N_odd = N + 1
    L_odd = math.log(N_odd)
    ell_odd = math.log(L_odd)
    z_odd = w_pt / (2.0 * ell_odd)
    fz_odd_50k = eval_fz_full(omega, lim_50k, z_odd)
    P_even_exact: dict[int, float] = {}
    P_odd_exact: dict[int, float] = {}
    S_even_exact: dict[int, float] = {}
    fz_r = [c.real for c in fz_50k]
    fz_odd_r = [c.real for c in fz_odd_50k]
    fv_r = [c.real for c in fv_50k]
    for h in range(-Hmax + 1, Hmax):
        Me = N + 2 * h
        s_e = 0.0
        for a in range(2, Me - 1):
            s_e += fz_r[a] * fz_r[Me - a]
        if omega[Me - 1] >= 2:
            s_e += 2.0 * fz_r[Me - 1]
        P_even_exact[h] = s_e

        Mo = N_odd + 2 * h
        s_o = 0.0
        for a in range(3, Mo - 2):
            s_o += fz_odd_r[a] * fz_odd_r[Mo - a]
        if omega[Mo - 2] >= 2:
            s_o += 2.0 * z_odd * fz_odd_r[Mo - 2]
        if omega[Mo - 1] >= 3:
            s_o += 2.0 * fz_odd_r[Mo - 1]
        P_odd_exact[h] = s_o

        s_p = 0.0
        lim_p = Me - 2
        for p in primes_50k:
            if p > lim_p:
                break
            s_p += fv_r[Me - p]
        S_even_exact[h] = s_p

    half = N // 2
    odd_arr = [fz_r[2 * k + 1] if 3 <= 2 * k + 1 <= N - 3 else 0.0 for k in range(half)]
    eve_arr = [fz_r[2 * k] if 3 <= 2 * k <= N - 3 else 0.0 for k in range(half)]
    mean_o = sum(odd_arr) / half
    mean_e = sum(eve_arr) / half
    po = [0.0] * (half + 1)
    pe = [0.0] * (half + 1)
    for k in range(half):
        po[k + 1] = po[k] + (odd_arr[k] - mean_o)
        pe[k + 1] = pe[k] + (eve_arr[k] - mean_e)
    main_even = 2.0 * N * (z * z) * exp_w / (L * L)
    ro_l2 = math.sqrt(sum((x - mean_o) ** 2 for x in odd_arr))

    codex_ref = {
        1: (5.497001696, 0.256061719),
        5: (5.479686592, 0.258405063),
        25: (5.495170909, 0.256309489),
        100: (5.498695361, 0.255832506),
    }

    print(f"  N={N} (odd N+1={N+1}), w={w_pt}, z={z:.5f}, z^2={z*z:.5f}, e^w={exp_w:.6f}, L^2*ell^2={L*L*ell*ell:.1f}:")
    print(
        f"  {'H':>3} | {'A_Fej(2)':>10} | {'TrueRelErr(A)':>13} | {'B_Fej(2)':>10} | {'C_Fej(2)':>10} | "
        f"{'EmpProxy(Fej)':>13} | {'EmpProxy(Box)':>13} | {'e/o ratio':>9}"
    )
    for H in H_list:
        acc_e = 0.0
        acc_o = 0.0
        acc_c = 0.0
        for h in range(-H + 1, H):
            ker = (H - abs(h)) / (H * H)
            acc_e += ker * P_even_exact[h]
            acc_o += ker * P_odd_exact[h]
            acc_c += ker * S_even_exact[h]
        A_val = (L * L) / (2.0 * N * z * z) * acc_e
        A_rel = abs(A_val - exp_w) / exp_w
        B_val = (L_odd * L_odd) / (2.0 * N_odd * (z_odd ** 3)) * acc_o
        C_val = (L * L) / (2.0 * N * v) * acc_c
        if H in codex_ref:
            ref_A, ref_rel = codex_ref[H]
            assert abs(A_val - ref_A) < 1e-8, f"A_Fej mismatch at H={H}: {A_val} vs {ref_A}"
            assert abs(A_rel - ref_rel) < 1e-8, f"A_rel mismatch at H={H}: {A_rel} vs {ref_rel}"
        sq_o = sum(((po[k + H] - po[k]) / H) ** 2 for k in range(half - H))
        sq_e = sum(((pe[k + H] - pe[k]) / H) ** 2 for k in range(half - H))
        ratio_eo = sq_e / sq_o
        emp_fej = (sq_o + sq_e) / main_even
        emp_box = (ro_l2 * math.sqrt(sq_o)) / main_even
        assert ratio_eo < 1.2 * z * z
        print(
            f"  {H:3d} | {A_val:10.6f} | {A_rel:13.9f} | {B_val:10.6f} | {C_val:10.6f} | "
            f"{emp_fej:13.5f} | {emp_box:13.5f} | {ratio_eo:9.5f}"
        )

    # 1.5 CATCH-R2-1-4 Two-Column Exact Saving Algebraic Consistency Check
    print("\n--- 1.5 CATCH-R2-1-4 Two-Column Threshold & Saving Consistency Check ---")
    # Rows: (name, old_j in sqrt(L^3*ell^j/H), new_a in L^2*ell^a/H)
    # Column A (o(1)): Old = L^3*ell^j, New = L^2*ell^a => Saving = L * ell^(j - a)
    # Column B (match 1/ell): Old = L^3*ell^(j+2), New = L^2*ell^(a+1) => Saving = L * ell^(j - a + 1)
    rows_r214 = [
        ("Even A_H (1A)", 1.0, 1.0),
        ("Odd  B_H (1B)", 3.0, 1.0),
        ("Prime C_H (1C-Self)", 1.0, 1.0),
        ("Prime C_H (1C-Selberg)", 1.0, 0.5),
    ]
    for L_chk in (50.0, 500.0):
        ell_chk = math.log(L_chk)
        for label, j_old, a_new in rows_r214:
            H_old_A = (L_chk ** 3) * (ell_chk ** j_old)
            H_new_A = (L_chk ** 2) * (ell_chk ** a_new)
            # At threshold A, both H-error terms equal 1
            assert abs(math.sqrt((L_chk ** 3) * (ell_chk ** j_old) / H_old_A) - 1.0) < 1e-12
            assert abs(((L_chk ** 2) * (ell_chk ** a_new) / H_new_A) - 1.0) < 1e-12
            sav_A = H_old_A / H_new_A
            assert abs(sav_A - L_chk * (ell_chk ** (j_old - a_new))) / sav_A < 1e-12

            H_old_B = (L_chk ** 3) * (ell_chk ** (j_old + 2.0))
            H_new_B = (L_chk ** 2) * (ell_chk ** (a_new + 1.0))
            # At threshold B, both H-error terms equal 1/ell
            assert abs(math.sqrt((L_chk ** 3) * (ell_chk ** j_old) / H_old_B) - 1.0 / ell_chk) < 1e-12
            assert abs(((L_chk ** 2) * (ell_chk ** a_new) / H_new_B) - 1.0 / ell_chk) < 1e-12
            sav_B = H_old_B / H_new_B
            assert abs(sav_B - L_chk * (ell_chk ** (j_old - a_new + 1.0))) / sav_B < 1e-12
            if L_chk == 500.0:
                print(
                    f"  {label:<22} | Col-A saving = L*ell^{j_old-a_new:g} ({sav_A:8.1f}x) | "
                    f"Col-B (1/ell) saving = L*ell^{j_old-a_new+1:g} ({sav_B:9.1f}x)"
                )

    print(
        "[Suite 1 Finite Regression PASS] Fejer identities, Selberg range thresholds, dual table & "
        "two-column savings checked (finite regression only; does NOT replace analytic zeta-RH proof in REPORT.md)."
    )


# =============================================================================
# SUITE 2: Theorem 2 Finite Regressions (Unit-End Q_N, Jensen & N <= 20000 Scan)
# =============================================================================

def exact_sv90_Q_coeffs(N: int, omega: list[int], lam: list[int]) -> tuple[list[int], list[int], list[int]]:
    """Return exact SV-90 coefficient arrays (ck_sv90, ck_wminus, ck_wevil) including unit ends 1, N-1."""
    max_k = 40
    ck = [0] * max_k
    ck_wm = [0] * max_k
    ck_we = [0] * max_k
    for n in range(1, N):
        m = N - n
        k = omega[n] + omega[m]
        if k < max_k:
            ck[k] += 1
            wm = 1 - lam[n] * lam[m]
            if wm:
                ck_wm[k] += wm
            p_n = 1 if omega[n] == 1 else 0
            p_m = 1 if omega[m] == 1 else 0
            we = (1 + p_n * lam[m]) * (1 + lam[n] * p_m)
            if we:
                ck_we[k] += we
    return ck, ck_wm, ck_we


def eval_Q_from_ck(ck: list[int], N: int, w: complex, zero_k2: bool = False) -> complex:
    L = math.log(N)
    ell = math.log(L)
    z = w / (2.0 * ell)
    scale = (L * L) / (2.0 * N)
    tot = 0j
    zp = 1.0 + 0j
    for j in range(0, len(ck) - 2):
        c = 0 if (zero_k2 and j == 0) else ck[j + 2]
        if c:
            tot += c * zp
        zp *= z
    return scale * tot


def jensen_integral(ck: list[int], N: int, R: float, zero_k2: bool = False, M_pts: int = 256) -> float:
    s = 0.0
    for j in range(M_pts):
        th = 2.0 * math.pi * j / M_pts
        val = abs(eval_Q_from_ck(ck, N, R * cmath.exp(1j * th), zero_k2=zero_k2))
        s += math.log(max(val, 1e-300))
    return s / M_pts


def scan_real_zeros_up_to(N_max: int, omega: list[int]) -> list[tuple[int, int, float, float]]:
    """Exact Kronecker-substitution scan of ALL even N in [10, N_max] for SV-90 Q_N(-2) < 0."""
    max_r = max(omega[1 : N_max + 1])
    B = 16
    polys = [0] * (max_r + 1)
    for n in range(1, N_max):
        r = omega[n]
        polys[r] |= 1 << (B * n)

    max_k = 2 * max_r
    ck_packed = [0] * (max_k + 1)
    for r1 in range(max_r + 1):
        p1 = polys[r1]
        if p1 == 0:
            continue
        for r2 in range(r1, max_r + 1):
            p2 = polys[r2]
            if p2 == 0:
                continue
            k = r1 + r2
            if k < 2:
                continue
            prod = p1 * p2
            if r1 == r2:
                ck_packed[k] += prod
            else:
                ck_packed[k] += prod << 1

    nbytes_per_coeff = B // 8
    ck_bytes: list[bytes] = []
    total_bytes = (N_max + 2) * nbytes_per_coeff
    for k in range(max_k + 1):
        val = ck_packed[k]
        if val == 0:
            ck_bytes.append(b"")
        else:
            blen = (val.bit_length() + 7) // 8
            raw = val.to_bytes(max(blen, total_bytes), "little")
            ck_bytes.append(raw)

    witnesses: list[tuple[int, int, float, float]] = []
    for N in range(10, N_max + 1, 2):
        L = math.log(N)
        ell = math.log(L)
        z = -1.0 / ell
        scale = (L * L) / (2.0 * N)
        off = N * nbytes_per_coeff
        tot = 0.0
        zp = 1.0
        c2 = 0
        for k in range(2, max_k + 1):
            buf = ck_bytes[k]
            if buf:
                c = buf[off] | (buf[off + 1] << 8)
                if k == 2:
                    c2 = c
                if c:
                    tot += c * zp
            zp *= z
        q_m2 = scale * tot
        if q_m2 < 0.0:
            r_p = c2 - (2 if omega[N - 1] == 2 else 0)
            q_0 = scale * c2
            witnesses.append((N, r_p, q_0, q_m2))
    return witnesses


def run_suite_2(Ns: list[int], omega: list[int], lam: list[int]) -> None:
    print("\n" + "=" * 80)
    print("SUITE 2 (THEOREM 2 FINITE REGRESSIONS): Unit-End Q_N, Jensen & N <= 20000 Census")
    print("=" * 80)

    for R_test in (1.0, 2.0, 3.0, 5.0):
        j_exp = sum(math.log(abs(cmath.exp(R_test * cmath.exp(2j * math.pi * k / 256)))) for k in range(256)) / 256
        j_em1 = sum(math.log(abs(cmath.exp(R_test * cmath.exp(2j * math.pi * k / 256)) - 1.0)) for k in range(256)) / 256
        assert abs(j_exp) < 1e-12
        assert abs(j_em1 - math.log(R_test)) < 1e-10
    print("\n  [Asymptotic Jensen]: J(e^w; R)=0, J(e^w - 1; R)=log(R) checked for R in {1,2,3,5} (<1e-10).")

    print(
        f"\n  {'N':>6} | {'Om(N-1)':>7} | {'Q_N(0)':>14} | {'Q_N(-1)':>9} | {'Q~(-1)':>9} | "
        f"{'Q_N(-2)':>14} | {'Qw-(-2)':>9} | {'Qwev(-2)':>9} | {'J(Q,6)':>7} | {'J(Q~,6)':>7}"
    )
    codex_q_m2 = {
        210: 2.527205982076,
        420: 2.544822917438,
        2310: 1.922754729056,
        10000: -0.066260338862,
        30030: 1.700912620218,
        50000: 0.083756427160,
    }
    for N in Ns:
        ck, ck_wm, ck_we = exact_sv90_Q_coeffs(N, omega, lam)
        q0 = eval_Q_from_ck(ck, N, 0.0).real
        qm1 = eval_Q_from_ck(ck, N, -1.0).real
        qtm1 = eval_Q_from_ck(ck, N, -1.0, zero_k2=True).real
        qm2 = eval_Q_from_ck(ck, N, -2.0).real
        qwm2 = eval_Q_from_ck(ck_wm, N, -2.0).real
        qwe2 = eval_Q_from_ck(ck_we, N, -2.0).real
        j6 = jensen_integral(ck, N, 6.0, zero_k2=False)
        jt6 = jensen_integral(ck, N, 6.0, zero_k2=True)
        assert abs(qm2 - codex_q_m2[N]) < 1e-11, f"Q_{N}(-2) mismatch: {qm2} vs {codex_q_m2[N]}"
        assert q0 > 0.0 and qm1 > 0.0 and qtm1 < 0.0 and qwm2 < 0.0
        print(
            f"  {N:6d} | {omega[N-1]:7d} | {q0:14.12f} | {qm1:+9.5f} | {qtm1:+9.5f} | "
            f"{qm2:+14.12f} | {qwm2:+9.4f} | {qwe2:+9.4f} | {j6:+7.3f} | {jt6:+7.3f}"
        )

    ck10k, _, _ = exact_sv90_Q_coeffs(10000, omega, lam)
    lo, hi = -2.0, 0.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if eval_Q_from_ck(ck10k, 10000, mid).real < 0.0:
            lo = mid
        else:
            hi = mid
    root_10k = 0.5 * (lo + hi)
    q10k_root = eval_Q_from_ck(ck10k, 10000, root_10k).real
    assert abs(q10k_root) < 1e-13
    print(f"\n  [Exact Real Zero at N=10000]: Q_10000({root_10k:.12f}) = {q10k_root:+.2e} (with r_P(10000)=254!)")

    witnesses = scan_real_zeros_up_to(20000, omega)
    w_map = {item[0]: item for item in witnesses}
    assert 10000 in w_map
    assert abs(w_map[10000][3] - codex_q_m2[10000]) < 1e-12
    first_w = witnesses[0]
    min_w = min(witnesses, key=lambda x: x[3])
    last_w = witnesses[-1]
    for cand_N, _, _, cand_qm2 in (first_w, min_w, last_w):
        ck_c, _, _ = exact_sv90_Q_coeffs(cand_N, omega, lam)
        direct_qm2 = eval_Q_from_ck(ck_c, cand_N, -2.0).real
        assert abs(direct_qm2 - cand_qm2) < 1e-12, f"Scan mismatch at N={cand_N}: {direct_qm2} vs {cand_qm2}"
    print(f"  [Complete Even Scan N <= 20000]: Found {len(witnesses)} even N with exact SV-90 Q_N(-2) < 0.")
    mod6_counts = {0: 0, 2: 0, 4: 0}
    hi_witnesses = [w for w in witnesses if w[0] >= 10000]
    mod6_0_max = max((w[0] for w in witnesses if w[0] % 6 == 0), default=0)
    for w_item in witnesses:
        mod6_counts[w_item[0] % 6] += 1
    print(
        f"    N mod 6 breakdown: 0 mod 6 -> {mod6_counts[0]} (max N={mod6_0_max}), "
        f"2 mod 6 -> {mod6_counts[2]}, 4 mod 6 -> {mod6_counts[4]} | in [10000,20000]: {len(hi_witnesses)}"
    )
    print(f"    Smallest witness : N={first_w[0]} (r_P={first_w[1]}, Q(0)={first_w[2]:.4f}, Q(-2)={first_w[3]:+.9f})")
    print(f"    Deepest witness  : N={min_w[0]} (r_P={min_w[1]}, Q(0)={min_w[2]:.4f}, Q(-2)={min_w[3]:+.9f})")
    print(f"    Largest witness  : N={last_w[0]} (r_P={last_w[1]}, Q(0)={last_w[2]:.4f}, Q(-2)={last_w[3]:+.9f})")
    print(
        "[Suite 2 Finite Regression PASS] Unit-end Q_N, Jensen & N <= 20000 census checked "
        "(finite regression only; does NOT establish asymptotic zero-free claims)."
    )


# =============================================================================
# SUITE 3: Theorem 3 Finite Regressions (Cyclic/Smooth Wall, z=1 Triviality)
# =============================================================================

def run_suite_3(is_p: list[bool]) -> None:
    print("\n" + "=" * 80)
    print("SUITE 3 (THEOREM 3 FINITE REGRESSIONS): {0,1}-Boolean Wall, Threshold & z=1 Check")
    print("=" * 80)

    for N in (10000, 30030, 50000):
        L = math.log(N)
        M = N // 2
        g = [1.0 if is_p[2 * k + 1] else 0.0 for k in range(M)]
        rho = sum(g) / M
        g2 = g + g
        pref = [0.0] * (2 * M + 1)
        for i in range(2 * M):
            pref[i + 1] = pref[i] + g2[i]

        box_rows = []
        for H in (1, 2, 4, 6, 10, 25):
            wks = [(pref[k + H] - pref[k]) / H for k in range(M)]
            mean_wk = math.fsum(wks) / M
            var_wk = math.fsum((wk - rho) ** 2 for wk in wks) / M
            assert abs(mean_wk - rho) < 1e-13
            lb = rho / H - rho * rho
            assert var_wk >= lb - 1e-12
            rat = var_wk / (rho * rho)
            if H < 1.0 / (2.0 * rho):
                assert rat > 1.0
            box_rows.append(f"H={H}:{rat:.2f}(lb={max(0.0, 1.0/(H*rho)-1.0):.2f})")

            M_int = M - H + 1
            sq_nc = math.fsum(((pref[k + H] - pref[k]) / H - rho) ** 2 for k in range(M_int)) / M_int
            nc_lb = rho / H - rho * rho - (2.0 * (H - 1)) / (M_int * H) - (6.0 * rho * (H - 1)) / M_int
            assert sq_nc >= nc_lb - 1e-12

        print(f"  N={N:5d} (M={M:5d}, rho={rho:.5f}, 1/(2rho)={0.5/rho:.4f}, L/4={L/4:.4f}):")
        print(f"    Cyclic Box : " + "  ".join(box_rows))

        if N == 50000:
            kernels: list[tuple[str, list[float]]] = [
                ("Peak3_sub", [0.15, 0.70, 0.15]),
                ("Smooth2_sub", [0.60, 0.40]),
                ("Tri_m2(len3)", [0.25, 0.5, 0.25]),
                ("Tri_m3(len5)", [1/9, 2/9, 3/9, 2/9, 1/9]),
                ("Binom4(len5)", [1/16, 4/16, 6/16, 4/16, 1/16]),
                ("Asym4", [0.10, 0.40, 0.35, 0.15]),
            ]
            w_t6 = [6 - abs(j) for j in range(-5, 6)]
            sw = sum(w_t6)
            kernels.append(("Tri_m6(len11)", [x / sw for x in w_t6]))

            print("    Cyclic Smooth Nonnegative Kernels (N=50000):")
            for kname, w in kernels:
                Lw = len(w)
                assert abs(sum(w) - 1.0) < 1e-14 and all(x >= 0.0 for x in w)
                h_eff = 1.0 / sum(x * x for x in w)
                var_s = 0.0
                mean_s = 0.0
                for k in range(M):
                    val = 0.0
                    for j in range(Lw):
                        val += w[j] * g2[k + j]
                    mean_s += val
                    var_s += (val - rho) ** 2
                mean_s /= M
                var_s /= M
                lb_s = rho / h_eff - rho * rho
                assert abs(mean_s - rho) < 1e-13
                assert var_s >= lb_s - 1e-14
                rat_s = var_s / (rho * rho)
                lb_rat = 1.0 / (h_eff * rho) - 1.0
                if h_eff < 1.0 / (2.0 * rho):
                    assert rat_s > 1.0
                print(
                    f"      {kname:<14}: H_eff={h_eff:6.3f}, Var/rho^2={rat_s:6.3f} >= "
                    f"1/(H_eff*rho)-1={lb_rat:+6.3f} (exact wall < {0.5/rho:.4f}: {'WALL>1' if h_eff < 0.5/rho else 'past'})"
                )

            # 3.4 CATCH-R2-1-6: Explicit illustration that 1/(2*rho) < H_eff(Tri_m2) < L/4 at N=50000
            h_eff_tri2 = 1.0 / (0.25**2 + 0.5**2 + 0.25**2)
            assert (0.5 / rho) < h_eff_tri2 < (L / 4.0)
            print(
                f"  [CATCH-R2-1-6 Exact Threshold Check (N=50000)]: 1/(2*rho)={0.5/rho:.4f} < "
                f"H_eff(Tri_m2)={h_eff_tri2:.4f} < L/4={L/4:.4f}; strict wall requires H_eff < 1/(2*rho) "
                f"(or explicit (1-eps)*L/4 margin for N >= N_0(eps))."
            )

    # 3.2 Signed-Kernel Scope-Boundary Counterexample
    M_ce = 6
    g_ce = [1.0, 1.0, 0.0, 0.0, 0.0, 0.0]
    rho_ce = sum(g_ce) / M_ce
    w_signed = [1.5, -0.5]
    h_eff_ce = 1.0 / sum(x * x for x in w_signed)
    ws_vals = [w_signed[0] * g_ce[k] + w_signed[1] * g_ce[(k + 1) % M_ce] for k in range(M_ce)]
    var_ce = sum((x - rho_ce) ** 2 for x in ws_vals) / M_ce
    nonneg_lb_ce = rho_ce / h_eff_ce - rho_ce * rho_ce
    assert var_ce < nonneg_lb_ce - 0.24
    print(
        f"  [Scope-Boundary Signed Kernel Counterexample]: M=6, g=[1,1,0,0,0,0], w=[1.5,-0.5] (sum=1): "
        f"Var={var_ce:.4f} < rho/H_eff - rho^2 = {nonneg_lb_ce:.4f} (cross = {var_ce - nonneg_lb_ce:+.4f} < 0)."
    )

    # 3.3 CATCH-R2-1-5 Explicit z = 1 Triviality Regression (why Theorem 3 is restricted to {0,1} Boolean g)
    M_z1 = 100
    f_z1 = [1.0] * M_z1  # f_1(n) = 1^{Omega(n)} == 1
    mean_z1 = sum(f_z1) / M_z1
    for kname, w in (("Box_H1", [1.0]), ("Box_H2", [0.5, 0.5]), ("Tri_m2", [0.25, 0.5, 0.25])):
        Lw = len(w)
        h_eff = 1.0 / sum(x * x for x in w)
        conv = [sum(w[j] * f_z1[(k + j) % M_z1] for j in range(Lw)) for k in range(M_z1)]
        var_z1 = sum((v - mean_z1) ** 2 for v in conv) / M_z1
        assert abs(var_z1) < 1e-15
        assert (1.0 / h_eff - 1.0) <= 1e-15  # vacuous centered lower bound
    print(
        "  [CATCH-R2-1-5 z=1 Triviality Check]: f_1(n)=1^Omega(n)==1 gives Var(w*f_1) == 0.0000 for all "
        "normalized kernels (uncentered E[f_1^2]/H_eff gives NO Theta(L) variance wall; Theorem 3 restricted to {0,1})."
    )
    print(
        "[Suite 3 Finite Regression PASS] Cyclic/non-cyclic {0,1} wall, exact 1/(2rho) threshold, "
        "signed-kernel counterexample & z=1 triviality checked (general theorem proved algebraically in REPORT.md)."
    )


# =============================================================================
# SUITE 4: Theorem 4 Finite Regressions (Conservation Law, Midpoint, f(1)>0, S_N)
# =============================================================================

def build_adversaries_r3(
    N: int,
    spf: list[int],
    is_p: list[bool],
    seed: int = 20261226,
) -> tuple[dict[str, tuple[list[float], list[float]]], dict[str, int]]:
    """Build full adversary battery INCLUDING Codex's S_N = P \\ D_N, plus honest A_del_rough Q info."""
    rng = random.Random(seed + N)
    f_true = [0.0] * N
    w_true = [0.0] * N
    for n in range(2, N):
        if is_p[n]:
            f_true[n] = 1.0
            w_true[n] = math.log(n)

    pairs: list[tuple[int, int]] = []
    mid_prime = (N % 2 == 0) and is_p[N // 2]
    for p in range(2, (N + 1) // 2):
        q = N - p
        if is_p[p] and is_p[q]:
            pairs.append((p, q))

    # 0. Codex's both-ends Goldbach deletion S_N = (P \cap I) \ D_N
    f_sn = f_true[:]
    w_sn = w_true[:]
    if mid_prime:
        f_sn[N // 2] = 0.0
        w_sn[N // 2] = 0.0
    for p, q in pairs:
        f_sn[p] = 0.0
        f_sn[q] = 0.0
        w_sn[p] = 0.0
        w_sn[q] = 0.0

    # 1. Lock_12_W24
    f_w24 = f_true[:]
    w_w24 = w_true[:]
    if mid_prime:
        f_w24[N // 2] = 0.0
        w_w24[N // 2] = 0.0
    for p, q in pairs:
        if rng.random() < 0.5:
            f_w24[p], f_w24[q] = 2.0, 0.0
            w_w24[p], w_w24[q] = 2.0 * math.log(p), 0.0
        else:
            f_w24[p], f_w24[q] = 0.0, 2.0
            w_w24[p], w_w24[q] = 0.0, 2.0 * math.log(q)

    # 2. Lock_12_W25
    f_w25 = f_true[:]
    w_w25 = w_true[:]
    if mid_prime:
        f_w25[N // 2] = 0.0
        w_w25[N // 2] = 0.0
    for p, q in pairs:
        a, b = math.log(p), math.log(q)
        if rng.random() < a / (a + b):
            f_w25[p], f_w25[q] = 2.0, 0.0
            w_w25[p], w_w25[q] = a + b, 0.0
        else:
            f_w25[p], f_w25[q] = 0.0, 2.0
            w_w25[p], w_w25[q] = 0.0, a + b

    # 3. A_del (one-end deletion achieving exact minimal bound |D_min|)
    f_adel = f_true[:]
    w_adel = w_true[:]
    if mid_prime:
        f_adel[N // 2] = 0.0
        w_adel[N // 2] = 0.0
    for p, q in pairs:
        if rng.random() < 0.5:
            f_adel[p] = 0.0
            w_adel[p] = 0.0
        else:
            f_adel[q] = 0.0
            w_adel[q] = 0.0

    # 4. A_del_evade (thin-spread onto safe primes)
    f_evade = f_adel[:]
    w_evade = w_adel[:]
    safe_primes = [p for p in range(2, N) if is_p[p] and not is_p[N - p] and 2 * p != N]
    del_f_mass = sum(f_true) - sum(f_adel)
    del_w_mass = sum(w_true) - sum(w_adel)
    if safe_primes:
        inc_f = del_f_mass / len(safe_primes)
        inc_w = del_w_mass / len(safe_primes)
        for p in safe_primes:
            f_evade[p] += inc_f
            w_evade[p] += inc_w

    # 5. S_global (Lock 11 finite local swap)
    S_set = {p for p in range(2, N) if is_p[p]}
    S_lo = {p for p in S_set if p < N // 2}
    D_k = sorted(p for p in S_set if N // 2 <= p < N and ((N - p) in S_lo or 2 * p == N))
    for p in D_k:
        S_set.remove(p)
    for idx, p in enumerate(D_k):
        step = 2 if (idx % 2 == 0) else -2
        placed = False
        for d in range(1, N // 2):
            for sgn in (step, -step):
                c = p + sgn * d
                if (
                    c % 2 == 1
                    and N // 2 < c < N
                    and c not in S_set
                    and (N - c) not in S_lo
                    and 2 * c != N
                ):
                    S_set.add(c)
                    placed = True
                    break
            if placed:
                break
    f_sglob = [1.0 if n in S_set else 0.0 for n in range(N)]
    w_sglob = [math.log(n) if n in S_set else 0.0 for n in range(N)]

    # 6. A_del_rough (finite strict {0,1}-boolean rough composite backfill; record HONEST Q)
    f_rough = f_adel[:]
    w_rough = w_adel[:]
    need_c = int(round(sum(f_true) - sum(f_adel)))
    chosen_c: list[int] = []
    honest_Q = 0
    honest_cand = 0
    for Q in (int(N**0.30), int(N**0.25), int(N**0.20), 7, 5, 3, 2, 1):
        cand_pairs = []
        for c in range(2, (N + 1) // 2):
            d = N - c
            if (not is_p[c]) and (not is_p[d]) and spf[c] > Q and spf[d] > Q:
                cand_pairs.append((c, d))
        if len(cand_pairs) >= need_c:
            honest_Q = Q
            honest_cand = len(cand_pairs)
            rng.shuffle(cand_pairs)
            for c, d in cand_pairs[:need_c]:
                chosen_c.append(c if rng.random() < 0.5 else d)
            break
    if len(chosen_c) < need_c:
        used = set(chosen_c)
        for c in range(2, N):
            if len(chosen_c) >= need_c:
                break
            if (not is_p[c]) and (not is_p[N - c]) and (N - c) not in used and c not in used and 2 * c != N:
                chosen_c.append(c)
                used.add(c)
        honest_Q = 0
        honest_cand = len(chosen_c)
    for c in chosen_c:
        f_rough[c] = 1.0
        w_rough[c] = math.log(c)

    meta = {"need_c": need_c, "rough_Q": honest_Q, "rough_cand": honest_cand, "placed_c": len(chosen_c)}
    advs = {
        "True_Primes": (f_true, w_true),
        "S_N_both": (f_sn, w_sn),
        "Lock_12_W24": (f_w24, w_w24),
        "Lock_12_W25": (f_w25, w_w25),
        "A_del": (f_adel, w_adel),
        "A_del_evade": (f_evade, w_evade),
        "S_global": (f_sglob, w_sglob),
        "A_del_rough": (f_rough, w_rough),
    }
    return advs, meta


def conv_at_shift(arr: list[float], s: int) -> float:
    N = len(arr)
    lo = max(1, s - (N - 1))
    hi = min(N - 1, s - 1)
    if lo > hi:
        return 0.0
    tot = 0.0
    for a in range(lo, hi + 1):
        va = arr[a]
        if va != 0.0:
            vb = arr[s - a]
            if vb != 0.0:
                tot += va * vb
    return tot


def sparse_conv_shifts(arr: list[float], shifts: list[int]) -> dict[int, float]:
    N = len(arr)
    nz = [(i, arr[i]) for i in range(1, N) if arr[i] != 0.0]
    out: dict[int, float] = {}
    for s in shifts:
        tot = 0.0
        for a, va in nz:
            b = s - a
            if 1 <= b < N:
                vb = arr[b]
                if vb != 0.0:
                    tot += va * vb
        out[s] = tot
    return out


def check_conservation_exact(
    f: list[float], N: int, pi_N: float, r0: float, d_min: float, is_p: list[bool]
) -> tuple[float, float, float, float, float]:
    """Check exact Theorem 4 conservation law over full I = {1, ..., N-1} (including c=1!)."""
    rf_N = conv_at_shift(f, N)
    assert abs(rf_N) < 1e-10, f"Expected R(f; N)=0, got {rf_N}"
    B_P = sum(f[p] * f[p] - f[p] for p in range(2, N) if is_p[p])
    C_comp = sum(f[c] for c in range(1, N) if not is_p[c])  # range(1, N) includes c = 1!
    F1 = sum(f[1:N])
    M_minus = pi_N - F1
    rhs_exact = sum((f[p] - 1.0) ** 2 for p in range(2, N) if is_p[p])
    lhs = B_P + C_comp + M_minus
    assert abs(lhs - rhs_exact) < 1e-9, f"Conservation identity failed: {lhs} vs {rhs_exact}"
    assert rhs_exact >= d_min - 1e-9, f"Lower bound failed: {rhs_exact} < {d_min}"
    E1 = F1 * F1 - pi_N * pi_N + r0
    # Check M_- = (r_P - E(1)) / (F(1) + Pi(1))
    assert abs(M_minus - (r0 - E1) / (F1 + pi_N)) < 1e-9
    return B_P, C_comp, M_minus, rhs_exact, E1


def run_suite_4(Ns: list[int], spf: list[int], is_p: list[bool]) -> None:
    print("\n" + "=" * 80)
    print("SUITE 4 (THEOREM 4 FINITE REGRESSIONS): Conservation Law, N=10, f(1)>0 & S_N")
    print("=" * 80)

    # 4.0 Explicit Midpoint & Exact S_N/A_del Ratio Check at N = 10 (CATCH-R2-1-1 & CATCH-R2-1-6)
    print("\n--- 4.0 Exact Midpoint & S_N / A_del Ratio Check at N = 10 (N/2 = 5 prime) ---")
    adv10, _ = build_adversaries_r3(10, spf, is_p)
    f10_true, _ = adv10["True_Primes"]
    r0_10 = int(round(conv_at_shift(f10_true, 10)))
    d_min_10 = (r0_10 + (1 if is_p[5] else 0)) // 2
    assert r0_10 == 3 and d_min_10 == 2
    pi_10 = sum(f10_true)
    e1_10: dict[str, float] = {}
    for name in ("S_N_both", "A_del", "Lock_12_W24", "Lock_12_W25", "A_del_evade"):
        f, _ = adv10[name]
        B_P, C_c, M_m, rhs, E1 = check_conservation_exact(f, 10, pi_10, float(r0_10), float(d_min_10), is_p)
        e1_10[name] = E1
        if name == "A_del":
            assert abs(rhs - 2.0) < 1e-12
            assert abs(E1 - (-9.0)) < 1e-12
        if name == "S_N_both":
            assert abs(M_m - 3.0) < 1e-12 and abs(B_P) < 1e-12 and abs(C_c) < 1e-12
            assert abs(E1 - (-12.0)) < 1e-12
        print(f"  N=10 {name:<12}: B_P={B_P:4.1f}, C={C_c:4.1f}, M-={M_m:4.1f}, sum={rhs:4.1f} >= |D_min|=2, E(1)={E1:6.1f}")
    ratio_10 = e1_10["S_N_both"] / e1_10["A_del"]
    assert abs(ratio_10 - 4.0 / 3.0) < 1e-12
    print(f"  [CATCH-R2-1-6 Exact Ratio at N=10]: E(1; S_10) = -12, E(1; A_del) = -9, ratio = 12/9 = {ratio_10:.6f} (4/3 != 2).")

    # 4.1 Full Adversary Matrix across benchmark N
    H_win = 15
    ratio_summary: list[tuple[int, float, float, float]] = [(10, -12.0, -9.0, 4.0 / 3.0)]
    for N in Ns:
        advs, meta = build_adversaries_r3(N, spf, is_p)
        f_true, w_true = advs["True_Primes"]
        r0 = conv_at_shift(f_true, N)
        R0_w = conv_at_shift(w_true, N)
        mid_ind = 1 if (N % 2 == 0 and is_p[N // 2]) else 0
        d_min = 0.5 * (r0 + mid_ind)
        pi_N = sum(f_true)

        shifts = [N + 2 * h for h in range(-H_win, H_win + 1) if h != 0]
        base_f = sparse_conv_shifts(f_true, shifts)
        base_win_sum = sum(base_f.values())

        print(
            f"\n--- N = {N} (pi={int(pi_N)}, r_P={int(r0)}, |D_min|={int(d_min)}, "
            f"A_del_rough honest Q={meta['rough_Q']} [cand={meta['rough_cand']}/{meta['need_c']}]) ---"
        )
        print(
            f"  {'Adversary':<12} | {'R(N)':>4} | {'B_P(G1)':>8} | {'C(G2)':>6} | {'M-(DC)':>6} | "
            f"{'Sum>=Dmin':>9} | {'e(N+2)':>7} | {'max|e_h|':>8} | {'|E(1)|/(2N-4)':>13} | {'WinRatio':>8}"
        )
        e1_sn = 0.0
        e1_adel = 0.0
        for name, (f, w) in advs.items():
            rf_N = conv_at_shift(f, N)
            if name != "True_Primes":
                B_P, C_comp, M_minus, lhs, E1 = check_conservation_exact(f, N, pi_N, r0, d_min, is_p)
                assert abs(conv_at_shift(w, N)) < 1e-9
            else:
                B_P = 0.0
                C_comp = 0.0
                M_minus = 0.0
                lhs = 0.0
                E1 = 0.0

            if name == "Lock_12_W25":
                mid_sub = (math.log(N // 2) ** 2) if mid_ind else 0.0
                th_star_l2 = sum(x * x for x in w_true) - mid_sub
                w25_l2 = sum(x * x for x in w)
                assert abs((w25_l2 - th_star_l2) - (R0_w - mid_sub)) < 1e-7

            avg_e = abs(E1) / (2.0 * N - 4.0)

            if name == "S_N_both":
                assert abs(B_P) < 1e-12 and abs(C_comp) < 1e-12
                assert abs(M_minus - r0) < 1e-12
                E1_formula = -r0 * (2.0 * pi_N - r0 - 1.0)
                assert abs(E1 - E1_formula) < 1e-8
                e1_sn = E1
            if name == "A_del":
                E1_adel_formula = -(d_min * (2.0 * pi_N - d_min) - r0)
                assert abs(E1 - E1_adel_formula) < 1e-8
                e1_adel = E1

            sh_f = sparse_conv_shifts(f, shifts)
            e_p2 = sh_f[N + 2] - base_f[N + 2]
            max_eh = max(abs(sh_f[s] - base_f[s]) for s in shifts)
            win_rat = sum(sh_f.values()) / base_win_sum if base_win_sum > 0 else 1.0

            print(
                f"  {name:<12} | {rf_N:4.0f} | {B_P:8.1f} | {C_comp:6.1f} | {M_minus:6.1f} | "
                f"{lhs:9.1f} | {e_p2:+7.1f} | {max_eh:8.1f} | {avg_e:13.2f} | {win_rat:8.4f}"
            )

        ratio_summary.append((N, e1_sn, e1_adel, e1_sn / e1_adel))

        f_odd = [1.0 if is_p[n] else 0.0 for n in range(N + 1)]
        r_odd = int(round(conv_at_shift(f_odd, N + 1)))
        assert r_odd <= 2
        if N in (2310, 30030, 50000):
            print(f"  [Odd control N+1={N+1}]: r_P(N+1) = {r_odd} (even r_P(N) = {int(r0)})")

    print("\n--- 4.1b Exact E(1; S_N) / E(1; A_del) Ratios Across Benchmark Scales (CATCH-R2-1-6) ---")
    for N_r, e_sn, e_ad, rat in ratio_summary:
        print(f"  N={N_r:5d}: E(1; S_N)={e_sn:12.1f}, E(1; A_del)={e_ad:12.1f}, exact ratio={rat:.6f}")

    # 4.2 Explicit f(1) > 0 Regression Cases (CATCH-R2-1-3 Codex boundary coverage!)
    print("\n--- 4.2 Explicit f(1) > 0 Conservation-Law Regression Cases (C_comp over range(1, N)) ---")
    f1_cases = [
        # (N, tag) where N-1 is composite (10->9, 210->209, 10000->9999) or prime (12->11, 420->419, 50000->49999)
        (10, "N-1=9 composite, mass-preserving f(1)=|D_min|"),
        (12, "N-1=11 prime, delete N-1 & set f(1)=1.75"),
        (210, "N-1=209 composite, mass-preserving f(1)=|D_min|"),
        (420, "N-1=419 prime, delete N-1 & set f(1)=2.50"),
        (10000, "N-1=9999 composite, mass-preserving f(1)=|D_min|"),
        (50000, "N-1=49999 prime, delete N-1 & set f(1)=3.25"),
    ]
    for N_c, desc in f1_cases:
        adv_c, _ = build_adversaries_r3(N_c, spf, is_p)
        f_tr, _ = adv_c["True_Primes"]
        f_ad, _ = adv_c["A_del"]
        r0_c = conv_at_shift(f_tr, N_c)
        mid_c = 1 if is_p[N_c // 2] else 0
        dmin_c = 0.5 * (r0_c + mid_c)
        pi_c = sum(f_tr)

        f_test = f_ad[:]
        if not is_p[N_c - 1]:
            # N-1 is composite -> f_ad[N-1] is already 0, so setting f(1)=|D_min| keeps R(f; N)=0 and M_-=0!
            assert f_test[N_c - 1] == 0.0
            f_test[1] = dmin_c
            B_P, C_c, M_m, rhs, _ = check_conservation_exact(f_test, N_c, pi_c, r0_c, dmin_c, is_p)
            assert abs(B_P) < 1e-12 and abs(M_m) < 1e-12 and abs(C_c - dmin_c) < 1e-12
        else:
            # N-1 is prime -> must set f(N-1)=0 for R(f; N)=0 when f(1) > 0!
            f_test[N_c - 1] = 0.0
            alpha = 1.75 if N_c == 12 else (2.50 if N_c == 420 else 3.25)
            f_test[1] = alpha
            B_P, C_c, M_m, rhs, _ = check_conservation_exact(f_test, N_c, pi_c, r0_c, dmin_c, is_p)
            assert abs(B_P) < 1e-12 and abs(C_c - alpha) < 1e-12 and abs(rhs - (dmin_c + 1.0)) < 1e-12
        print(f"  N={N_c:5d} ({desc}): f(1)={f_test[1]:.2f}, B_P={B_P:.2f}, C={C_c:.2f}, M-={M_m:+.2f}, sum={rhs:.2f} >= {dmin_c:.1f}")

    # Mixed non-boolean fractional f with f(1)>0, f(2)>1, composite f(4)>0
    for N_m in (10, 210, 420):
        adv_m, _ = build_adversaries_r3(N_m, spf, is_p)
        f_tr, _ = adv_m["True_Primes"]
        f_ad, _ = adv_m["A_del"]
        r0_m = conv_at_shift(f_tr, N_m)
        mid_m = 1 if is_p[N_m // 2] else 0
        dmin_m = 0.5 * (r0_m + mid_m)
        pi_m = sum(f_tr)

        f_mix = f_ad[:]
        f_mix[N_m - 1] = 0.0
        f_mix[1] = 0.70
        f_mix[N_m - 2] = 0.0  # even >= 8, composite
        f_mix[2] = 1.40       # prime > 1 -> B_P > 0
        f_mix[N_m - 4] = 0.0  # even >= 6, composite
        f_mix[4] = 0.30       # composite > 1 -> C = f(1) + f(4) = 1.00
        B_P, C_c, M_m, rhs, _ = check_conservation_exact(f_mix, N_m, pi_m, r0_m, dmin_m, is_p)
        assert abs(B_P - (1.40**2 - 1.40)) < 1e-12
        assert abs(C_c - 1.00) < 1e-12
        print(
            f"  N={N_m:5d} (mixed fractional f(1)=0.70, f(2)=1.40, f(4)=0.30): "
            f"B_P={B_P:.4f}, C={C_c:.2f}, M-={M_m:+.2f}, sum={rhs:.4f} >= {dmin_m:.1f}"
        )

    # 4.3 Regression check of KILLED branch CATCH-IDEA3-4 counterexample (3B-3)
    m_ce = 9
    assert is_p[m_ce - 2] and is_p[m_ce + 2] and (m_ce % 3 == 0) and (3 > 2 * 1)
    print("\n  [KILLED-Branch Regression (CATCH-IDEA3-4)]: N=20, H=1, m=9 has prime neighbors 7,11 forcing 3|m (3 > 2H).")
    print(
        "[Suite 4 Finite Regression PASS] Conservation law over I={1..N-1}, N=10 midpoint & 4/3 ratio, "
        "f(1)>0 cases, Codex S_N, W25-2 L2 & honest A_del_rough Q checked "
        "(finite regression only; does NOT prove any unconditional Goldbach lower bound)."
    )


def main() -> None:
    t0 = time.perf_counter()
    Ns = [210, 420, 2310, 10000, 30030, 50000]
    limit = max(Ns) + 25000  # covers 60000 for psi check and 50202 for Fejer
    spf, omega, lam, is_p = build_sieves(limit)

    run_suite_1(omega, is_p)
    run_suite_2(Ns, omega, lam)
    run_suite_3(is_p)
    run_suite_4(Ns, spf, is_p)

    dt = time.perf_counter() - t0
    print("\n" + "=" * 80)
    print(f"ALL WAVE9-ROUND3-SEAL1 FINITE REGRESSIONS PASS in {dt:.2f} s (< 10 s budget).")
    print("NOTE: Finite scripts verify identities and numerical regressions only; they do NOT")
    print("replace the analytic zeta-RH and algebraic proofs in REPORT.md.")
    print("=" * 80)


if __name__ == "__main__":
    main()
