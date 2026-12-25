#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  notes/algebra/20261225-429349613-全偶数Frey曲线拉格朗日未分歧2Selmer刚性与双通道障碍.md

Verifies:
  1. Thm 1.2: 100% deterministic |Sel_2(E_{p,q})| == 4 vs |Sel_2(E_{p,q1q2})| >= 8 on N = 2^k (k=4..14)
     and ALL 94 odd primes 3 <= R <= 499 (N = 2R).
  2. Thm 1.4: Exact Lagrangian-unramified-at-N parity law across 35 diverse even N (660/660 pairs, 0 errors),
     and 100% deterministic separation in Case A (N = 2^k s^2: dim 2 vs 3) and Case B (all 10 classes
     (v2 in 1..5, N_odd mod 4 in {1,3}): dim 1 vs 2, zero density loss in omega(N)).
  3. Thm 2.1 & 2.2: Exact prime collapse |Sel_2(E_{p,2^k-p})| == 4*tau_{chi_-2=+1}(2^k-p) (odd k >= 5)
     and exact S_+(N) closed form |Sel_2| == tau(m)*tau(n) - 6*1_{P2xP2}*(1 - (eps*2^a2*p1 / q1)).

Runs under `python -E -S -B -X utf8 tools/models/verify_lagrangian_frey_selmer.py`.
"""
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_frey_selmer_key as ref


def compute_lag_unrN_dim(m, n):
    """Exact dim_F2 of Sel_2^{Lag-unr-N}(E_{m,n}), replacing J_l by H^1_unr at all odd l | N."""
    odd_mn = sorted((set(ref.factorize(m)) | set(ref.factorize(n))) - {2})
    gens = [-1, 2] + odd_mn
    k = len(gens)
    eqs = []

    def add_place(D, J_basis, sq_fn):
        ann = []
        for mask in range(1, 1 << D):
            if all((bin(mask & b).count("1") & 1) == 0 for b in J_basis):
                ref.add_to_basis(ann, mask)
        half = D // 2
        g_imgs = [sq_fn(g) for g in gens]
        for a in ann:
            a1, a2 = a & ((1 << half) - 1), a >> half
            row = 0
            for j in range(k):
                if bin(a1 & g_imgs[j]).count("1") & 1:
                    row |= 1 << j
                if bin(a2 & g_imgs[j]).count("1") & 1:
                    row |= 1 << (k + j)
            ref.add_to_basis(eqs, row)

    add_place(2, [3], ref.sq_class_inf)
    add_place(6, ref.local_kummer_2(m, n), ref.sq_class_2)
    for l in odd_mn:
        add_place(4, ref.local_kummer_odd(m, n, l), lambda x, l=l: ref.sq_class_odd(x, l))
    return 2 * k - len(eqs)


def exact_psi_lag(m, N):
    """Exact parity sign psi_N^{Lag}(m) = -w_2(m,N) * rec_sign * (m / N_sqf)."""
    n = N - m
    sqf_odd = 1
    for l, e in ref.factorize(N).items():
        if l != 2 and (e & 1):
            sqf_odd *= l
    rec_sign = 1 if (N % 4 == 2) else (1 if (n % 4 == 1) else -1)
    return (-1) * ref.exact_w2(m, N) * ref.jacobi(m, sqf_odd) * rec_sign


def verify_thm12():
    primes, _ = ref.sieve_primes(17000)
    pp_2k = ps_2k = 0
    for k in range(4, 15):
        N = 1 << k
        for p in primes:
            if p >= N:
                break
            if p == 2 or (p & 7) != 3:
                continue
            assert ref.exact_psi(p, N) == 1
            sqn, fn = ref.is_squarefree(N - p)
            if not sqn:
                continue
            if len(fn) == 1:
                assert ref.compute_sel2_dim(p, N - p) == 2
                pp_2k += 1
            elif len(fn) == 2:
                assert ref.compute_sel2_dim(p, N - p) >= 3
                ps_2k += 1

    pp_2R = ps_2R = R_cnt = 0
    for R in primes:
        if R == 2:
            continue
        if R > 500:
            break
        R_cnt += 1
        N = 2 * R
        for p in primes:
            if p >= N:
                break
            if p == 2 or p == R or (p & 7) != 3 or ref.exact_psi(p, N) != 1:
                continue
            sqn, fn = ref.is_squarefree(N - p)
            if not sqn:
                continue
            if len(fn) == 1:
                assert ref.compute_sel2_dim(p, N - p) == 2
                pp_2R += 1
            elif len(fn) == 2:
                assert ref.compute_sel2_dim(p, N - p) >= 3
                ps_2R += 1
    assert pp_2k >= 150 and R_cnt == 94 and pp_2R == 290 and ps_2R == 436
    print(f"[1/4] Thm 1.2 PASS: N=2^k ({pp_2k}/{pp_2k} |Sel_2|==4, {ps_2k}/{ps_2k} >=8); "
          f"N=2R (all {R_cnt} odd primes<=499: {pp_2R}/{pp_2R} ==4, {ps_2R}/{ps_2R} >=8).")


def verify_thm14_parity_and_universal():
    checked = 0
    test_35 = (
        6, 8, 10, 12, 14, 16, 18, 20, 24, 30, 32, 36, 42, 48, 50, 54, 60, 64, 72,
        90, 96, 98, 100, 120, 128, 150, 180, 210, 256, 300, 450, 512, 1000, 2310, 4620,
    )
    for N in test_35:
        for m in range(1, min(N, 120), 2):
            n = N - m
            if math.gcd(m, n) != 1:
                continue
            sqm, fm = ref.is_squarefree(m)
            sqn, fn = ref.is_squarefree(n)
            if not (sqm and sqn):
                continue
            d_lag = compute_lag_unrN_dim(m, n)
            w_lag = 1 if (d_lag % 2 == 0) else -1
            assert w_lag == exact_psi_lag(m, N) * ref.mu_from_fac(fm) * ref.mu_from_fac(fn)
            checked += 1
    assert checked == 660
    print(f"[2/4] Thm 1.4 parity law PASS: {checked}/660 pairs across 35 diverse even N (0 errors).")

    primes, _ = ref.sieve_primes(45000)
    # Case A: N_sqf == 1 (N = 2^k * s^2)
    totA_pp = totA_ps = 0
    for N, m8 in ((450, 3), (900, 5), (1800, 5), (3600, 3), (7200, 3), (22050, 3)):
        for p in primes:
            if p >= N:
                break
            if p == 2 or N % p == 0 or (p & 7) != m8:
                continue
            assert exact_psi_lag(p, N) == 1
            sqn, fn = ref.is_squarefree(N - p)
            if not sqn:
                continue
            if len(fn) == 1:
                assert compute_lag_unrN_dim(p, N - p) == 2
                totA_pp += 1
            elif len(fn) == 2:
                assert compute_lag_unrN_dim(p, N - p) == 3
                totA_ps += 1

    # Case B: N_sqf > 1 across ALL 10 classes (v2 in 1..5 x N_odd mod 4 in {1,3})
    caseB_Ns = (
        (2 * 1365, 3), (4 * 1365, 5), (8 * 1365, 5), (16 * 1365, 3), (32 * 1365, 3),
        (2 * 1155, 3), (4 * 1155, 3), (8 * 1155, 3), (16 * 1155, 3), (32 * 1155, 3),
    )
    totB_pp = totB_ps = 0
    for N, m8 in caseB_Ns:
        for p in primes:
            if p >= N:
                break
            if p == 2 or N % p == 0 or (p & 7) != m8 or exact_psi_lag(p, N) != -1:
                continue
            sqn, fn = ref.is_squarefree(N - p)
            if not sqn:
                continue
            if len(fn) == 1:
                assert compute_lag_unrN_dim(p, N - p) == 1
                totB_pp += 1
            elif len(fn) == 2:
                assert compute_lag_unrN_dim(p, N - p) == 2
                totB_ps += 1
    assert totA_pp >= 400 and totB_pp == 1195 and totB_ps == 941
    print(f"[3/4] Thm 1.4 universal rigidity PASS: Case A {totA_pp}/{totA_pp} dim=2 vs {totA_ps}/{totA_ps} dim=3; "
          f"Case B (all 10 classes) {totB_pp}/{totB_pp} dim=1 (|Sel|=2) vs {totB_ps}/{totB_ps} dim=2 (|Sel|=4).")


def verify_thm21_and_22():
    primes, _ = ref.sieve_primes(9000)
    # Thm 2.1: Prime collapse on odd k = 5, 7, 9, 11, 13
    c_p = 0
    for k in (5, 7, 9, 11, 13):
        N = 1 << k
        for p in primes:
            if p >= N:
                break
            if (p & 7) != 3:
                continue
            sqn, fn = ref.is_squarefree(N - p)
            if not sqn:
                continue
            r_13 = sum(1 for q in fn if (q & 7) in (1, 3))
            assert (1 << ref.compute_sel2_dim(p, N - p)) == (1 << (2 + r_13))
            c_p += 1

    # Thm 2.2: Exact closed-form on S_+(N) (z = N^{1/3}) for k = 8..12
    c_s = 0
    for k in (8, 9, 10, 11, 12):
        N = 1 << k
        z = int(N ** (1.0 / 3.0))
        for m in range(3, N, 8):
            n = N - m
            sqm, fm = ref.is_squarefree(m)
            sqn, fn = ref.is_squarefree(n)
            if not (sqm and sqn):
                continue
            if min(fm) <= z or min(fn) <= z:
                continue
            sz = 1 << ref.compute_sel2_dim(m, n)
            tau_mn = (1 << len(fm)) * (1 << len(fn))
            if len(fm) == 2 and len(fn) == 2:
                p1 = min(fm)
                q1 = min(fn)
                eps = 1 if (p1 & 7) in (1, 3) else -1
                a2 = 0 if (k % 2 == 0) else (1 if ((eps * p1) & 3) == 3 else 0)
                leg = ref.legendre(eps * (1 << a2) * p1, q1)
                pred = tau_mn - 6 * (1 - leg)
            else:
                pred = tau_mn
            assert sz == pred, (N, m, n, sz, pred)
            c_s += 1
    assert c_p >= 100 and c_s >= 50, (c_p, c_s)
    print(f"[4/4] Thm 2.1 & 2.2 PASS: prime collapse ({c_p} checks) & exact S_+(N) closed form ({c_s} checks, 0 errors).")


if __name__ == "__main__":
    verify_thm12()
    verify_thm14_parity_and_universal()
    verify_thm21_and_22()
    print("All Lagrangian-unramified Frey 2-Selmer checks passed (4/4 suites, 0 errors).")
