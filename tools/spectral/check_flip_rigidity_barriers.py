#!/usr/bin/env python3
"""
Pure-stdlib verification suite for obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md:
  1. Exact L^infty phase-transition thresholds (unary & pair-weight) and f_flip^rand in {0,1,2}.
  2. Composite-preserving pair adversary w_evil = (1 + 1_P*lambda)(1 + lambda*1_P).
  3. Smooth micro-corner conservation law under 3-config balanced-semiprime swap Delta w_bal.
  4. Lichtman Prop 5.2 u-cancellation algebraic lock (153/256 -> 5/8) and d > M Parseval floor.

Runs under `python -E -S -B -X utf8 check_flip_rigidity_barriers.py`.
"""
import cmath
from fractions import Fraction as F
import math
import random


def sieve_tables(limit):
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
        p = spf[i]
        q = i // p
        lam[i] = -lam[q]
        mu[i] = 0 if (q % p == 0) else -mu[q]
    return spf, mu, lam, primes


def test_1_thresholds_and_f_flip():
    print("[1/4] L^infty phase-transition thresholds & prime-supported f_flip^rand...")
    # Exact symbolic thresholds: unary delta >= theta/(4-theta), pair delta >= theta/(2-theta)
    cases = [
        (F(1, 4), "unary", F(1, 15)),
        (F(1, 2), "unary", F(1, 7)),
        (F(1, 1), "unary", F(1, 3)),
        (F(1, 2), "pair", F(1, 3)),
        (F(1, 1), "pair", F(1, 1)),
    ]
    for theta, kind, expected in cases:
        val = theta / (4 - theta) if kind == "unary" else theta / (2 - theta)
        assert val == expected

    N = 50_000
    spf, _, lam, primes = sieve_tables(N)
    is_p = [spf[i] == i and i >= 2 for i in range(N + 1)]
    gold_pairs = [(p, N - p) for p in primes if p <= N - p and is_p[N - p]]
    r_P = sum(1 for p in primes if p < N and is_p[N - p])

    rng = random.Random(20261225)
    f_flip = [0] * N
    for p in primes:
        if p < N:
            f_flip[p] = 1
    for p, q in gold_pairs:
        if p == q:
            f_flip[p] = 0
        elif rng.random() < 0.5:
            f_flip[p], f_flip[q] = 0, 2
        else:
            f_flip[p], f_flip[q] = 2, 0

    assert sum(f_flip[m] * f_flip[N - m] for m in range(1, N)) == 0
    assert set(f_flip).issubset({0, 1, 2})
    assert all(f_flip[n] == 0 for n in range(1, N) if not is_p[n])
    pi_N = sum(1 for p in primes if p < N)
    l2_excess = sum(x * x for x in f_flip) - pi_N
    expected_excess = r_P - (1 if is_p[N // 2] else 0)
    assert l2_excess == expected_excess

    # Check principal chi_0^(ell) up to sqrt(N) and uniform Fourier sample
    diff_pts = [(n, (f_flip[n] - (1 if is_p[n] else 0)) * math.log(n))
                for n in range(2, N) if f_flip[n] != (1 if is_p[n] else 0)]
    sqrtN = math.isqrt(N)
    max_c0 = max(abs(sum(v for n, v in diff_pts if n % ell != 0)) for ell in primes if ell <= sqrtN)
    max_exp = max(
        abs(sum(v * cmath.exp(2j * math.pi * (k / 200.0) * n) for n, v in diff_pts))
        for k in range(200)
    )
    assert max_c0 < 2.0 * math.sqrt(N) * math.log(N)
    assert max_exp < 2.5 * math.sqrt(N) * math.log(N)

    # Check w_hybrid (M = 4/3) hits r_hyb == 0 strictly with max == 4/3
    w_hyb = [0.0] * N
    for p in primes:
        if p < N and not is_p[N - p]:
            w_hyb[p] = 1.0 + lam[N - p] / 3.0
    for p, q in gold_pairs:
        if p != q:
            if rng.random() < 0.5:
                w_hyb[p], w_hyb[q] = 0.0, 4.0 / 3.0
            else:
                w_hyb[p], w_hyb[q] = 4.0 / 3.0, 0.0
    assert sum(w_hyb[m] * w_hyb[N - m] for m in range(1, N)) == 0.0
    assert abs(max(w_hyb) - 4.0 / 3.0) < 1e-12
    print(f"  PASS (N={N}, r_P={r_P}, L2_excess={l2_excess}, max_chi0/sqrtN={max_c0/math.sqrt(N):.2f})")


def test_2_w_evil():
    print("[2/4] Composite-preserving pair adversary w_evil in {0,1,2}...")
    N = 10_000
    spf, _, lam, primes = sieve_tables(N)
    is_p = [spf[i] == i and i >= 2 for i in range(N + 1)]
    r2_evil = 0
    c2_true = c2_evil = 0
    sp_true = sp_evil = 0
    comp_comp_mismatch = 0
    for m in range(1, N):
        n = N - m
        ip_m, ip_n = (1 if is_p[m] else 0), (1 if is_p[n] else 0)
        w_e = (1 + ip_m * lam[n]) * (1 + lam[m] * ip_n)
        assert w_e in (0, 1, 2)
        if not ip_m and not ip_n and w_e != 1:
            comp_comp_mismatch += 1
        if ip_m and ip_n:
            r2_evil += w_e
        c2_true += lam[m] * lam[n]
        c2_evil += lam[m] * lam[n] * w_e
        if ip_m:
            sp_true += lam[n]
            sp_evil += lam[n] * w_e
    pi_N = sum(1 for p in primes if p < N)
    assert r2_evil == 0 and comp_comp_mismatch == 0
    assert abs(c2_evil - c2_true) < 3.0 * pi_N
    assert sp_evil / pi_N > 0.75  # explodes toward +1 while true is ~0
    print(f"  PASS (N={N}: r2_evil=0, comp+comp mismatches=0, |dC2|/N={abs(c2_evil-c2_true)/N:.4f}, sp_evil/pi={sp_evil/pi_N:+.3f})")


def test_3_smooth_microcorner_conservation():
    print("[3/4] Smooth micro-corner conservation law under 3-config balanced swap...")
    N = 200_002
    spf, mu, _, _ = sieve_tables(N)
    lo, hi = N // 3 + 1, (2 * N - 1) // 3
    lenI = hi - lo + 1
    L = math.log(N)
    sq_hi = math.isqrt(hi) + 1
    Q_bal = int(math.isqrt(N) * 0.45)

    F_arr = [0.0] * lenI
    for d in range(1, sq_hi + 1):
        md = mu[d]
        if md == 0:
            continue
        logd = math.log(d)
        start = ((max(lo, d * d + 1) + d - 1) // d) * d
        invL = md / L
        for m in range(start, hi + 1, d):
            if mu[m] != 0:
                F_arr[m - lo] += invL * (0.5 * math.log(m) - logd)

    def is_bal_semi(x):
        if mu[x] != 1 or spf[x] <= Q_bal:
            return False
        p1 = spf[x]
        p2 = x // p1
        return p2 > p1 and spf[p2] == p2

    pp_idx, ps_idx, ss_idx = [], [], []
    for idx in range(lenI):
        m = lo + idx
        n = N - m
        if n < lo or n > hi:
            continue
        pm, pn = (spf[m] == m), (spf[n] == n)
        sm, sn = is_bal_semi(m), is_bal_semi(n)
        if pm and pn:
            pp_idx.append(idx)
        elif (pm and sn) or (sm and pn):
            ps_idx.append(idx)
        elif sm and sn:
            ss_idx.append(idx)

    def sum_forms(indices):
        s_pp = s_2fp = s_ff = s_zz = 0.0
        for idx in indices:
            m = lo + idx
            n = N - m
            j = n - lo
            pm = (math.log(m) / L) if spf[m] == m else 0.0
            pn = (math.log(n) / L) if spf[n] == n else 0.0
            fm, fn = F_arr[idx], F_arr[j]
            zm, zn = -mu[m] * fm, -mu[n] * fn
            s_pp += pm * pn
            s_2fp += fm * pn + fn * pm
            s_ff += fm * fn
            s_zz += zm * zn
        return s_pp, s_2fp, s_ff, s_zz

    pp_v, ps_v, ss_v = sum_forms(pp_idx), sum_forms(ps_idx), sum_forms(ss_idx)
    c_ps = pp_v[1] / ps_v[1]
    c_ss = (pp_v[2] - c_ps * ps_v[2]) / ss_v[2]
    assert abs(-pp_v[1] + c_ps * ps_v[1] + c_ss * ss_v[1]) < 1e-9
    assert abs(-pp_v[2] + c_ps * ps_v[2] + c_ss * ss_v[2]) < 1e-9
    assert abs((-pp_v[3] + c_ps * ps_v[3] + c_ss * ss_v[3]) - (-pp_v[0])) < 1e-9

    for Y in (30, 100, 300):
        logY = math.log(Y)
        Mt = [0.0] * lenI
        Ms = [0.0] * lenI
        for d in range(1, min(Y, sq_hi) + 1):
            md = mu[d]
            if md == 0:
                continue
            logd = math.log(d)
            start = ((max(lo, d * d + 1) + d - 1) // d) * d
            invL = md / L
            c_mt = invL * (logY - logd)
            for m in range(start, hi + 1, d):
                if mu[m] != 0:
                    Mt[m - lo] += c_mt
                    Ms[m - lo] += invL * (0.5 * math.log(m) - logd)
        n_Yrough = sum(1 for idx in range(lenI) if mu[lo + idx] != 0 and spf[lo + idx] > Y)
        nMt2 = sum(x * x for x in Mt)
        nMs2 = sum(x * x for x in Ms)
        dZtZt = dZsZs = 0.0
        for idx, coeff in [(i, -1.0) for i in pp_idx] + [(i, c_ps) for i in ps_idx] + [(i, c_ss) for i in ss_idx]:
            m = lo + idx
            j = (N - m) - lo
            dZtZt += coeff * (mu[m] * Mt[idx]) * (mu[N - m] * Mt[j])
            dZsZs += coeff * (mu[m] * Ms[idx]) * (mu[N - m] * Ms[j])
        cap = (len(pp_idx) + c_ps * len(ps_idx) - c_ss * len(ss_idx)) / n_Yrough
        assert abs(dZtZt) / nMt2 <= cap + 1e-9
        assert abs(dZsZs) / nMs2 <= cap + 1e-9
    print("  PASS")


def test_4_lichtman_u_cancellation_and_parseval():
    print("[4/4] NearBalanced Prop 5.2 u-cancellation lock (153/256 -> 5/8) & d > M Parseval...")
    for th, exp_lvl in ((F(7, 32), F(153, 256)), (F(0), F(5, 8))):
        for u in (F(1, 10), F(1, 5), F(1, 3)):
            for t in (F(1, 8), F(25, 128), F(1, 4)):
                for delta in (F(0), F(1, 100)):
                    lvl = F(3, 5)
                    A1, A2, A3 = u - delta, t, lvl - t - (u - delta)
                    assert 2 * u + A2 + 2 * A3 == 2 * lvl - t + 2 * delta
                    assert th + u + A1 + 5 * A2 + 2 * A3 == th + 2 * lvl + 3 * t + delta
                    assert (
                        2 * th * (u + A3 - A2) + u + A1 + 5 * A2 + 2 * A3
                        == (2 + 2 * th) * lvl + (3 - 4 * th) * t + (1 + 2 * th) * delta
                    )
        t_star = (1 - th) / 4
        lvl_star = (5 - th) / 8
        assert lvl_star == exp_lvl and (2 - (3 - 4 * th) * t_star) / (2 + 2 * th) >= lvl_star

    # Parseval identity at d > M_hi
    N_p = 60_666
    spf, _, _, primes = sieve_tables(N_p)
    M_lo, M_hi = int(N_p ** 0.42), int(N_p ** 0.50)
    ps_M = [p for p in primes if M_lo <= p <= M_hi]
    d_test = 307
    assert d_test > M_hi and spf[d_test] == d_test
    counts = [0.0] * d_test
    for p in ps_M:
        counts[p % d_test] += math.log(p)
    assert abs(sum(c * c for c in counts) - sum(math.log(p) ** 2 for p in ps_M)) < 1e-12
    print("  PASS")


if __name__ == "__main__":
    test_1_thresholds_and_f_flip()
    test_2_w_evil()
    test_3_smooth_microcorner_conservation()
    test_4_lichtman_u_cancellation_and_parseval()
    print("All barrier & rigidity checks passed (4/4 suites, 0 errors).")
