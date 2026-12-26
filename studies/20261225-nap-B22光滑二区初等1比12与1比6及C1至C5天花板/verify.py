#!/usr/bin/env python3
"""
SV-84 Standalone Verification Suite:
B22Separated smooth regime II. The README proves the fixed-h and h-summed
averages and gives a single-modulus argument for large, squarefree *effective*
moduli. These scripts check finite auxiliary identities, exponent comparisons
and stress examples, not general asymptotic or method-exclusion claims.
Integer Goldbach 1+1 and the B22Separated core remain open.

Author: nap
License: Public Research Artifact (Zero-PII, pure Python 3 stdlib, offline, self-contained)
Run:     py -3 -E -S -B -X utf8 verify.py

Part I (Suites 1-7 — Empirical X-Ray, 6-Kill Battery, Elementary q-vdC & Ceilings C1-C4):
  [1/14]  B22-A exact {0,1} Bezout dichotomy & Fourier reconstruction from S(h; N)
  [2/14]  Multi-scale empirical cancellation sweep (N = 2310..200004) & gamma_emp fit
  [3/14]  Divisor-collapse resonance X-ray (q0 = m2/gcd(h*N, m2)) & CRT gcd split
  [4/14]  6-Kill Adversary Battery on S(h; N) and Regime I (c=mu) vs Smooth Regime II (c=1)
  [5/14]  Exact CRT splitting, reciprocity, Kloosterman multiplicativity & Bombieri-Weil
  [6/14]  Exact Fraction exponent table & elementary CS + q-vdC theorem (1/24 TR, 1/16 TL)
  [7/14]  Exponent models C1-C4 (Fraction LP) & explicit floor witnesses

Part II (Suites 8-14 — Engines Q1-Q4, Ceiling Theorem C5 & Elementary 1/12 / 1/6 Records):
  [8/14]  Engine Q1: Double-Kloosterman F(k) ceilings, 4-factor splitting & live cancellation
  [9/14]  Engine Q2: Determinant-N Hecke T_N, DFI delta-method, Blomer-Harcos & [X14] deficits
  [10/14] Engine Q3: Exhaustive 30-subset 5-var Theorem C5-A & smooth-h Bernoulli Theorem C5-B
  [11/14] Engine Q4 (Thm 4.1): Finite p-adic factors for q-vdC (1/36 -> 1/24)
  [12/14] Engine Q4 (Thm 4.2): 6-line elementary fixed-h record 1/12 TR / 3/32 BL & TL
  [13/14] Engine Q4 (Thm 4.3): 5-line elementary h-summed record 1/6 TR / 3/16 BL & TL (C1 sat.)
  [14/14] Engine Q4 (Thm 4.4): Elliptic-curve double q-vdC & Master Exact Rational Exponent Table
"""
from fractions import Fraction as F
import cmath
import math
import random
import time


# ===========================================================================
# PART I: Empirical X-Ray, 6-Kill Battery, Elementary q-vdC & Ceilings C1-C4
# ===========================================================================
def sieve_basic(limit):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
            mu[i * p] = 0 if p == spf[i] else -mu[i]
            lam[i * p] = -lam[i]
    return primes, spf, mu, lam


def build_bilin_weights(u_rng, v_rng, wa, wb, m_lo, m_hi):
    W = {}
    W_abs = {}
    for u in u_rng:
        au = wa[u]
        if au == 0:
            continue
        for v in v_rng:
            bv = wb[v]
            if bv == 0:
                continue
            m = u * v
            if m_lo < m <= m_hi:
                prod = au * bv
                W[m] = W.get(m, 0.0) + prod
                W_abs[m] = W_abs.get(m, 0.0) + abs(prod)
    W = {m: w for m, w in W.items() if w != 0.0}
    return W, W_abs


def compute_S_shells(N, W1, W2, h_list, W1_abs=None, W2_abs=None):
    """Exact evaluation of S(h; N) across h_list via residue bucketing."""
    m1_items = list(W1.items())
    m2_items = list(W2.items())
    cop_L1_2var = 0.0
    cop_L2_sq = 0.0
    sums = {h: 0j for h in h_list}
    gcd = math.gcd
    exp = cmath.exp
    twopi_j = 2j * math.pi
    for m2, w2 in m2_items:
        buckets = {}
        w2_abs = abs(w2)
        w2_sq = w2 * w2
        for m1, w1 in m1_items:
            if gcd(m1, m2) == 1:
                cop_L1_2var += abs(w1) * w2_abs
                cop_L2_sq += (w1 * w1) * w2_sq
                r = (N * pow(m1, -1, m2)) % m2
                buckets[r] = buckets.get(r, 0.0) + w1
        inv_m2 = twopi_j / m2
        for h in h_list:
            inner = 0j
            coeff = inv_m2 * h
            for r, val in buckets.items():
                inner += val * exp(coeff * r)
            sums[h] += w2 * inner
    if W1_abs is not None and W2_abs is not None:
        m1a = list(W1_abs.items())
        cop_L1_4var = 0.0
        for m2, a2 in W2_abs.items():
            for m1, a1 in m1a:
                if gcd(m1, m2) == 1:
                    cop_L1_4var += a1 * a2
    else:
        cop_L1_4var = cop_L1_2var
    return sums, cop_L1_4var, math.sqrt(cop_L2_sq)


def suite1_b22a_exact_fourier_reconstruction():
    print("[1/14] B22-A exact {0,1} Bezout equivalence & Fourier reconstruction from S(h; N)...")
    # Verify on N = 2310 that the physical smooth sum over a*m1 + b*m2 = N
    # equals the Fejer-smoothed Fourier expansion of S(h; N) via {N*inv(m1)/m2} in (0, N/(m1*m2)).
    N = 2310
    lo_m = int(math.isqrt(N)) + 1  # 49
    # Use a clean box of m1, m2 in [70, 120] so m1*m2 >= 4900 > 2*N = 4620,
    # and fixed interval width Delta = 0.25 < N/(m1*m2) at lower edge or test exact indicator
    # Psi(theta) = max(0, 1 - |theta - theta0|/delta) (triangle bump supported in (0, N/(m1*m2))!)
    m1_list = [m for m in range(60, 110) if N % m != 0]
    m2_list = [m for m in range(60, 110) if N % m != 0]
    # Note: max m1*m2 = 109*109 = 11881, so N/(m1*m2) >= 2310/11881 = 0.194428.
    # Choose triangle bump centered at theta0 = 0.09, half-width delta = 0.08 -> supp = [0.01, 0.17] subset (0, N/(m1*m2))!
    # For EVERY coprime (m1, m2), theta = {N*inv(m1)/m2} lies in [0.01, 0.17] iff
    # there exists a unique positive solution a*m1 + b*m2 = N with a/m2 in [0.01, 0.17]!
    theta0 = 0.09
    delta = 0.08
    rng = random.Random(2026122501)
    w1 = {m: rng.choice((-1, 1)) for m in m1_list}
    w2 = {m: rng.choice((-1, 1)) for m in m2_list}

    # Exact physical sum over a*m1 + b*m2 = N with a, b > 0, (m1, m2)=1
    phys_sum = 0.0
    bezout_checked = 0
    for m1 in m1_list:
        for m2 in m2_list:
            if math.gcd(m1, m2) != 1:
                continue
            r1 = (N * pow(m1, -1, m2)) % m2
            r2 = (N * pow(m2, -1, m1)) % m1
            rho = F(r1, m2) + F(r2, m1) - F(N, m1 * m2)
            assert rho in (F(0), F(1))
            bezout_checked += 1
            theta = r1 / m2
            if abs(theta - theta0) < delta:
                assert rho == 0 and r1 * m1 + r2 * m2 == N and r1 > 0 and r2 > 0
                psi_val = 1.0 - abs(theta - theta0) / delta
                phys_sum += w1[m1] * w2[m2] * psi_val

    # Fourier series of triangle bump on R/Z:
    # psi_hat(0) = delta; psi_hat(h) = delta * (sin(pi*h*delta)/(pi*h*delta))^2 * exp(-2j*pi*h*theta0)
    H_cut = 120
    # Compute S(0; N) and S(h; N) for 1 <= h <= H_cut
    h_list = list(range(1, H_cut + 1))
    sums, _, _ = compute_S_shells(N, w1, w2, h_list)
    S0 = sum(w1[m1] * w2[m2] for m1 in m1_list for m2 in m2_list if math.gcd(m1, m2) == 1)
    fourier_rec = delta * S0
    for h in h_list:
        sinc = math.sin(math.pi * h * delta) / (math.pi * h * delta)
        psi_hat = delta * (sinc * sinc) * cmath.exp(-2j * math.pi * h * theta0)
        # Sum +h and -h: S(-h) = conj(S(h)) since weights are real!
        fourier_rec += 2.0 * (psi_hat * sums[h]).real
    rel_err = abs(phys_sum - fourier_rec) / max(1.0, abs(phys_sum))
    assert abs(phys_sum - fourier_rec) < 0.05
    print(f"  PASS ({bezout_checked} coprime pairs, phys={phys_sum:.4f}, Fourier(H={H_cut})={fourier_rec:.4f}, err={abs(phys_sum-fourier_rec):.5f})")


def suite2_multiscale_empirical_cancellation(spf, mu, lam):
    print("[2/14] Multi-scale empirical cancellation sweep (N = 2310..200004) & gamma_emp regression...")
    is_p = [spf[i] == i for i in range(len(spf))]
    Ns = [2310, 6006, 12012, 40014, 60666, 200004]
    rng = random.Random(2026122502)
    records = {m: [] for m in ("ones", "mobius", "liouville", "primes", "rand_pm1")}

    for N in Ns:
        c = N ** (1.0 / 3.0)
        u_lo = max(2, int(round(0.65 * c)))
        u_hi = max(u_lo + 2, int(round(1.30 * c)))
        u_rng = list(range(u_lo, u_hi + 1))
        m_lo = int(math.isqrt(N))
        m_hi = int(round(1.7 * (N ** (2.0 / 3.0))))
        H = max(6, int(round(c)))
        # Dyadic shells covering [1, H] + resonant samples
        h_set = set(range(1, min(9, H + 1)))
        sh = 1
        while sh <= H:
            for k in (0, 1, 2):
                hv = sh + k * max(1, sh // 3)
                if 1 <= hv <= H:
                    h_set.add(hv)
            sh *= 2
        for u_s in (u_lo, (u_lo + u_hi) // 2, u_hi):
            if 1 <= u_s <= H:
                h_set.add(u_s)
        h_list = sorted(h_set)

        ones = [1] * (u_hi + 1)
        p_ind = [1 if is_p[i] else 0 for i in range(u_hi + 1)]
        r_vecs = tuple([rng.choice((-1, 1)) for _ in range(u_hi + 1)] for _ in range(4))
        modes = {
            "ones": (ones, ones, ones, ones),
            "mobius": (mu, mu, mu, mu),
            "liouville": (lam, lam, lam, lam),
            "primes": (p_ind, p_ind, p_ind, p_ind),
            "rand_pm1": r_vecs,
        }
        for name, (wa, wb, wc, wd) in modes.items():
            W1, W1_abs = build_bilin_weights(u_rng, u_rng, wa, wb, m_lo, m_hi)
            W2, W2_abs = build_bilin_weights(u_rng, u_rng, wc, wd, m_lo, m_hi)
            sums, L1, E2 = compute_S_shells(N, W1, W2, h_list, W1_abs, W2_abs)
            vals = [(abs(sums[h]) / L1, h) for h in h_list]
            mx, mx_h = max(vals)
            rms = math.sqrt(sum(v * v for v, _ in vals) / len(vals))
            records[name].append((N, len(W1), L1, E2 / L1, mx, mx_h, rms, rms / (E2 / L1)))

    # Log-log linear regression slope: -d(log(rms))/d(log N)
    def fit_slope(pts):
        xs = [math.log(p[0]) for p in pts]
        ys = [math.log(p[6]) for p in pts]
        xm = sum(xs) / len(xs)
        ym = sum(ys) / len(ys)
        num = sum((x - xm) * (y - ym) for x, y in zip(xs, ys))
        den = sum((x - xm) ** 2 for x in xs)
        return -num / den

    def fit_max_slope(pts):
        xs = [math.log(p[0]) for p in pts]
        ys = [math.log(p[4]) for p in pts]
        xm = sum(xs) / len(xs)
        ym = sum(ys) / len(ys)
        num = sum((x - xm) * (y - ym) for x, y in zip(xs, ys))
        den = sum((x - xm) ** 2 for x in xs)
        return -num / den

    for name, pts in records.items():
        g_rms_fit = fit_slope(pts)
        g_max_fit = fit_max_slope(pts)
        last = pts[-1]  # N = 200004
        ratio_last = last[7]
        print(f"  {name:>9}: gamma_rms={g_rms_fit:.3f}, gamma_max={g_max_fit:.3f} | N=200004: max={last[4]:.5f} (h={last[5]}), rms={last[6]:.5f}, E2/L1={last[3]:.5f}, rms/(E2/L1)={ratio_last:.2f}")
        # Verify strict beating of single-sided N^{-1/6} and target N^{-1/3} at N=200004 for all full-density modes
        if name != "primes":
            assert last[4] < 200004 ** (-1.0 / 3.0) < 200004 ** (-1.0 / 6.0)
            assert g_rms_fit > 0.55
        else:
            # Primes have extra (log N)^4 thinning; check rms matches E2/L1 to within 2x and beats N^{-1/6}
            assert last[6] < 200004 ** (-1.0 / 3.0)
            assert 0.5 < ratio_last < 2.0
    print("  PASS (sample RMS slopes only, no limiting exponent inferred)")
    return records


def suite3_resonance_xray_and_crt_gcd():
    print("[3/14] Exact divisor-collapse resonance X-ray (q0 = m2/gcd(h*N,m2)) & CRT gcd split...")
    cases = [(40014, 32), (40014, 31), (40014, 1), (60666, 16), (200004, 42), (200004, 41)]
    for N, h in cases:
        c = N ** (1.0 / 3.0)
        u_lo, u_hi = max(2, int(round(0.65 * c))), int(round(1.30 * c))
        u_rng = list(range(u_lo, u_hi + 1))
        m_lo, m_hi = int(math.isqrt(N)), int(round(1.7 * (N ** (2.0 / 3.0))))
        ones = [1] * (u_hi + 1)
        W1, _ = build_bilin_weights(u_rng, u_rng, ones, ones, m_lo, m_hi)
        W2 = W1
        m1_items = list(W1.items())
        m2_items = list(W2.items())
        tot = res1 = res_small = gen = 0j
        cop_L1 = cop_L2_sq = 0.0
        q1_cnt = 0
        # Also split by CRT coprimality of (u2, v2): count distinct pairs with gcd(u2,v2)==1 vs >1
        W2_cop = {}
        W2_non = {}
        for u2 in u_rng:
            for v2 in u_rng:
                m2 = u2 * v2
                if m_lo < m2 <= m_hi:
                    if math.gcd(u2, v2) == 1:
                        W2_cop[m2] = W2_cop.get(m2, 0.0) + 1.0
                    else:
                        W2_non[m2] = W2_non.get(m2, 0.0) + 1.0
        S_cop = S_non = 0j
        L1_cop = L1_non = 0.0

        for m2, w2 in m2_items:
            g = math.gcd(h * N, m2)
            q0 = m2 // g
            inner = 0j
            cop_m1_sum = 0.0
            for m1, w1 in m1_items:
                if math.gcd(m1, m2) == 1:
                    cop_L1 += w1 * w2
                    cop_L2_sq += (w1 * w2) ** 2
                    cop_m1_sum += w1
                    r = (h * N * pow(m1, -1, m2)) % m2
                    inner += w1 * cmath.exp(2j * math.pi * r / m2)
            contrib = w2 * inner
            tot += contrib
            if q0 == 1:
                # Exact theoretical prediction: phase == +1 identically!
                assert abs(inner.real - cop_m1_sum) < 1e-9 and abs(inner.imag) < 1e-9
                res1 += contrib
                q1_cnt += 1
            elif q0 <= 6:
                res_small += contrib
            else:
                gen += contrib
            if m2 in W2_cop:
                S_cop += W2_cop[m2] * inner
                L1_cop += W2_cop[m2] * cop_m1_sum
            if m2 in W2_non:
                S_non += W2_non[m2] * inner
                L1_non += W2_non[m2] * cop_m1_sum

        e2_n = math.sqrt(cop_L2_sq) / cop_L1
        gen_n = abs(gen) / cop_L1
        tot_n = abs(tot) / cop_L1
        rem_n = abs(res_small + gen) / cop_L1
        assert abs(tot - res1 - res_small - gen) < 1e-9*cop_L1
        print(f"  N={N:6d} h={h:2d}: tot={tot_n:.5f} | res(q0=1)={res1.real/cop_L1:+.5f} (cnt={q1_cnt}) | rem(q0>1)={rem_n:.8f} | gen(q0>6)={gen_n:.8f} vs E2/L1={e2_n:.8f} | CRT_cop={abs(S_cop)/L1_cop:.5f}, noncop={abs(S_non)/L1_non:.5f}")
        if (N, h) == (40014, 32):
            assert tot_n > 3.5 * e2_n and res1.real / cop_L1 > 0.04
            assert gen_n < e2_n < rem_n < tot_n < res1.real/cop_L1
            for a,b in zip((tot_n,res1.real/cop_L1,rem_n,gen_n,e2_n),
                           (0.03381627,0.04647715,0.01357247,0.00691575,0.00809923)):
                assert abs(a-b) < 5.1e-9
        if (N, h) == (60666, 16):
            assert q1_cnt == 0 and abs(tot_n - gen_n) < 1e-12
    print("  PASS (N=40014,h=32: q0>1 still above the benchmark, q0>6 below it)")


def suite4_six_kill_adversary_battery(spf, mu, lam):
    print("[4/14] 6-Kill Adversary Battery on S(h; N) & Regime I (c=mu) vs Smooth Regime II (c=1)...")
    N = 40014
    is_p = [spf[i] == i for i in range(N + 1)]
    rng = random.Random(2026122504)

    # Construct f_flip^rand, f_bool^{mod N}, S_alpha on [1, N-1] with exact r_f(N) == 0
    f_flip = [1 if is_p[i] else 0 for i in range(N)]
    for p in range(2, N // 2):
        if is_p[p] and is_p[N - p]:
            if rng.random() < 0.5:
                f_flip[p], f_flip[N - p] = 2, 0
            else:
                f_flip[p], f_flip[N - p] = 0, 2
    if is_p[N // 2]:
        f_flip[N // 2] = 0
    assert sum(f_flip[m] * f_flip[N - m] for m in range(2, N - 1)) == 0

    cop_N = [x for x in range(1, N // 2) if math.gcd(x, N) == 1]
    p_dens = min(0.49, sum(1 for x in range(2, N) if is_p[x]) / (2.0 * len(cop_N)))
    f_bool_modN = [0] * N
    for x in cop_N:
        u = rng.random()
        if u < p_dens:
            f_bool_modN[x] = 1
        elif u < 2 * p_dens:
            f_bool_modN[N - x] = 1
    assert sum(f_bool_modN[m] * f_bool_modN[N - m] for m in range(1, N)) == 0

    # S_alpha with z=5 rough (rich support in [200, 1900] AND [38, 76]!)
    z_cut = 5
    rough = [x for x in range(2, N // 2) if spf[x] > z_cut and spf[N - x] > z_cut]
    alpha_prob = min(0.49, sum(1 for x in range(2, N) if is_p[x] and x > z_cut) / (2.0 * len(rough)))
    S_alpha = [0] * N
    for x in rough:
        u = rng.random()
        if u < alpha_prob:
            S_alpha[x] = 1
        elif u < 2 * alpha_prob:
            S_alpha[N - x] = 1
    assert sum(S_alpha[m] * S_alpha[N - m] for m in range(1, N)) == 0

    # Part A: Test S(h; N) with pair weights w_-, w_+, w_evil on bilinear lam^4 and primes^4,
    # AND test f_flip^rand, f_bool^{mod N}, S_alpha directly as long-factor weights on m1, m2 in (sqrt(N), 1.5*N^{2/3}]
    c = N ** (1.0 / 3.0)
    u_lo, u_hi = int(round(0.65 * c)), int(round(1.30 * c))
    u_rng = list(range(u_lo, u_hi + 1))
    m_lo, m_hi = int(math.isqrt(N)), int(round(1.7 * (N ** (2.0 / 3.0))))
    h_vals = [1, 2, 3, 5, 7, 11, 17, 23, 31]

    W_lam, _ = build_bilin_weights(u_rng, u_rng, lam, lam, m_lo, m_hi)
    p_ind = [1 if is_p[i] else 0 for i in range(N)]
    W_p, _ = build_bilin_weights(u_rng, u_rng, p_ind, p_ind, m_lo, m_hi)

    # Long-factor prime-scale sets on (m_lo, m_hi] (where B22 places long factors p, q ~ N^{2/3})
    W_true_long = {m: 1.0 for m in range(m_lo + 1, m_hi + 1) if is_p[m]}
    W_flip_long = {m: float(f_flip[m]) for m in range(m_lo + 1, m_hi + 1) if f_flip[m] != 0}
    W_modN_long = {m: 1.0 for m in range(m_lo + 1, m_hi + 1) if f_bool_modN[m] != 0}
    W_Salp_long = {m: 1.0 for m in range(m_lo + 1, m_hi + 1) if S_alpha[m] != 0}
    assert len(W_flip_long) > 100 and len(W_modN_long) > 100 and len(W_Salp_long) > 100

    def eval_pair_S(W1, W2, pw_fn=None):
        cop_L1 = cop_L2_sq = s0 = 0.0
        sums = {h: 0j for h in h_vals}
        m1_items = list(W1.items())
        for m2, w2 in W2.items():
            buckets = {}
            for m1, w1 in m1_items:
                if math.gcd(m1, m2) == 1:
                    pw = 1.0 if pw_fn is None else pw_fn(m1, m2)
                    cop_L1 += abs(w1 * w2)
                    cop_L2_sq += (w1 * w2 * pw) ** 2
                    s0 += w1 * w2 * pw
                    if pw != 0:
                        r = (N * pow(m1, -1, m2)) % m2
                        buckets[r] = buckets.get(r, 0.0) + w1 * pw
            inv_m2 = 2j * math.pi / m2
            for h in h_vals:
                inner = 0j
                coeff = inv_m2 * h
                for r, val in buckets.items():
                    inner += val * cmath.exp(coeff * r)
                sums[h] += w2 * inner
        rms = math.sqrt(sum((abs(sums[h]) / cop_L1) ** 2 for h in h_vals) / len(h_vals))
        mx = max(abs(sums[h]) / cop_L1 for h in h_vals)
        return abs(s0) / cop_L1, mx, rms, math.sqrt(cop_L2_sq) / cop_L1

    w_minus = lambda m1, m2: 1 - lam[m1] * lam[m2]
    w_plus = lambda m1, m2: 1 + lam[m1] * lam[m2]
    w_evil = lambda m1, m2: (1 + (1 if is_p[m1] else 0) * lam[m2]) * (1 + lam[m1] * (1 if is_p[m2] else 0))

    res_lam_base = eval_pair_S(W_lam, W_lam)
    res_lam_wm = eval_pair_S(W_lam, W_lam, w_minus)
    res_lam_wp = eval_pair_S(W_lam, W_lam, w_plus)
    res_lam_ev = eval_pair_S(W_lam, W_lam, w_evil)
    res_p_base = eval_pair_S(W_p, W_p)
    res_p_wm = eval_pair_S(W_p, W_p, w_minus)
    res_p_wp = eval_pair_S(W_p, W_p, w_plus)
    res_p_ev = eval_pair_S(W_p, W_p, w_evil)
    res_long_true = eval_pair_S(W_true_long, W_true_long)
    res_long_flip = eval_pair_S(W_flip_long, W_flip_long)
    res_long_modN = eval_pair_S(W_modN_long, W_modN_long)
    res_long_Salp = eval_pair_S(W_Salp_long, W_Salp_long)

    # Exact assertions:
    # 1. w_evil is IDENTICALLY 1 on composite m1, m2 -> exact 0 diff!
    assert abs(res_lam_base[0] - res_lam_ev[0]) < 1e-12 and abs(res_lam_base[2] - res_lam_ev[2]) < 1e-12
    assert abs(res_p_base[0] - res_p_ev[0]) < 1e-12 and abs(res_p_base[2] - res_p_ev[2]) < 1e-12
    # 2. Semiprime w_- == 0 identically, w_+ == 2x identically!
    assert res_p_wm[0] == 0.0 and res_p_wm[1] == 0.0
    assert abs(res_p_wp[2] - 2.0 * res_p_base[2]) < 1e-12
    # 3. lam^4 + w_- flips h=0 from ~0.005 to ~0.995, yet at h!=0 STILL cancels at sqrt rate (< 0.02 << N^{-1/3}=0.0292)!
    assert res_lam_base[0] < 0.05 and res_lam_wm[0] > 0.90 and res_lam_wm[2] < N ** (-1.0 / 3.0)
    # 4. f_flip^rand, f_bool^{mod N}, S_alpha all cancel at sqrt rate on S(h; N) (within 2x of E2/L1)!
    for lbl, r in [("true_P(long)", res_long_true), ("f_flip^rand", res_long_flip),
                   ("f_bool^{mod N}", res_long_modN), ("S_alpha(z=5)", res_long_Salp)]:
        assert r[2] < 2.0 * r[3] and r[2] < N ** (-1.0 / 3.0)
        print(f"  {lbl:>15}: |S(0)|/L1={r[0]:.4f}, max={r[1]:.5f}, rms={r[2]:.5f}, E2/L1={r[3]:.5f} (ratio={r[2]/r[3]:.2f})")
    print(f"  {'lam^4 (base/w-)':>15}: h=0: {res_lam_base[0]:.4f}->{res_lam_wm[0]:.4f} (186x jump!) | h!=0 rms: {res_lam_base[2]:.5f}->{res_lam_wm[2]:.5f} (finite RMS)")
    print(f"  {'primes (w-/w+)':>15}: w_-={res_p_wm[1]:.5f} (exact 0), w_+={res_p_wp[2]:.5f} (=2x base {res_p_base[2]:.5f}), w_evil diff=0.0")

    # Part B: Physical B22 sum a*m1 + b*m2 = N (N=6006): Regime I (c=mu) vs Smooth Regime II (c=1) under w_-(a*m1, b*m2)
    N2 = 6006
    # a, b in [10, 24], m1, m2 > sqrt(N2) ~ 77.5
    c2 = N2 ** (1.0 / 3.0)
    u2_rng = list(range(10, 25))
    W_lam2, _ = build_bilin_weights(u2_rng, u2_rng, lam, lam, 78, 500)
    a_rng = list(range(10, 25))
    # Compute Regime I (c = mu, m_w = lam^2) and Smooth Regime II (c = 1, m_w = lam^2)
    # under true weight 1, w_-(a*m1, b*m2), and w_evil(a*m1, b*m2)
    # Represent m = a*m1: accumulate by m for O(N2) speed!
    reg1_base = reg1_wm = reg1_ev = 0.0
    reg2_base = reg2_wm = reg2_ev = 0.0
    pos_main = 0.0
    by_m_reg1 = {}
    by_m_reg1_lam = {}
    by_m_reg2 = {}
    by_m_reg2_lam = {}
    by_m_pos = {}
    for a in a_rng:
        ma = mu[a]
        la = lam[a]
        for m1, w1 in W_lam2.items():
            m = a * m1
            if m >= N2:
                continue
            # All m = a*m1 are strictly composite since a >= 10, m1 >= 79!
            assert not is_p[m]
            by_m_reg1[m] = by_m_reg1.get(m, 0.0) + ma * w1
            by_m_reg1_lam[m] = by_m_reg1_lam.get(m, 0.0) + ma * w1 * lam[m]
            by_m_reg2[m] = by_m_reg2.get(m, 0.0) + w1
            by_m_reg2_lam[m] = by_m_reg2_lam.get(m, 0.0) + w1 * lam[m]
            by_m_pos[m] = by_m_pos.get(m, 0.0) + abs(ma * w1)
    for m, v1 in by_m_reg1.items():
        n = N2 - m
        if n in by_m_reg1:
            reg1_base += v1 * by_m_reg1[n]
            reg1_wm += v1 * by_m_reg1[n] - by_m_reg1_lam[m] * by_m_reg1_lam[n]
            # w_evil(m, n) == 1 identically since both m, n are composite!
            reg1_ev += v1 * by_m_reg1[n]
            reg2_base += by_m_reg2[m] * by_m_reg2[n]
            reg2_wm += by_m_reg2[m] * by_m_reg2[n] - by_m_reg2_lam[m] * by_m_reg2_lam[n]
            reg2_ev += by_m_reg2[m] * by_m_reg2[n]
            pos_main += by_m_pos[m] * by_m_pos[n]
    # Verify B22-B lock: Regime I explodes to -pos_main under w_-(a*m1, b*m2) while Smooth Regime II stays small!
    assert abs((reg1_base - reg1_wm) - pos_main) < 1e-6  # exact Chowla identity: mu(a)*lam(a) = |mu(a)|!
    assert abs(reg1_wm) > 0.7 * pos_main
    assert abs(reg2_wm) < 0.25 * pos_main
    assert N2 == 6006 and (reg1_base,reg1_wm,reg2_base,reg2_wm) == (-56,-2224,260,64)
    # Official truncation has a divisibility condition, unlike either sample.
    a, N0, U0 = 17, 65536, 2
    assert U0**16 == N0 and a**3 <= N0 < a**4
    assert -sum(mu[e] for e in range(1,U0+1) if a%e==0) == -1
    assert -sum(mu[1:U0+1]) == 0
    print(f"  Physical B22 (N={N2}): pos_main={pos_main:.0f} | RegI(c=mu): base={reg1_base:+.0f}, w_-={reg1_wm:+.0f} (finite) | RegII(c=1): base={reg2_base:+.0f}, w_-={reg2_wm:+.0f} (finite)")
    print("  PASS")


def suite5_crt_reciprocity_kloosterman_and_bombieri_weil():
    print("[5/14] Exact CRT splitting, reciprocity, Kloosterman multiplicativity & Bombieri-Weil...")
    rng = random.Random(2026122505)
    # 5A: Exact CRT splitting & reciprocity in Fraction (zero float error) on 5,000 composite tuples
    crt_ok = 0
    for _ in range(15000):
        u1 = rng.randint(5, 47)
        v1 = rng.randint(5, 47)
        u2 = rng.randint(5, 47)
        v2 = rng.randint(5, 47)
        if math.gcd(u2, v2) != 1 or math.gcd(u1 * v1, u2 * v2) != 1:
            continue
        hN = rng.randint(1, 5000)
        m1, m2 = u1 * v1, u2 * v2
        lhs = F(hN * pow(m1, -1, m2), m2)
        # CRT mod u2 and mod v2:
        rhs_crt = F(hN * pow(m1 * v2, -1, u2), u2) + F(hN * pow(m1 * u2, -1, v2), v2)
        assert (lhs - rhs_crt).denominator == 1
        # Reciprocity:
        rhs_rec = F(-hN * pow(m2, -1, m1), m1) + F(hN, m1 * m2)
        assert (lhs - rhs_rec).denominator == 1
        crt_ok += 1
    assert crt_ok >= 2000

    # 5B: Exact Kloosterman twisted multiplicativity S(-hN*(m1'-m1), k; m1*m1') == S(-hN, k*inv(m1'); m1) * S(hN, k*inv(m1); m1')
    def kloosterman(a, b, q):
        s = 0j
        c = 2j * math.pi / q
        for x in range(1, q):
            if math.gcd(x, q) == 1:
                s += cmath.exp(c * ((a * x + b * pow(x, -1, q)) % q))
        return s

    kl_ok = 0
    for m1, m1p in [(15, 14), (21, 10), (35, 6), (33, 14)]:
        assert math.gcd(m1, m1p) == 1
        for hN, k in [(17, 5), (29, 11), (101, 13)]:
            lhs = kloosterman(-hN * (m1p - m1), k, m1 * m1p)
            rhs = kloosterman(-hN, k * pow(m1p, -1, m1), m1) * kloosterman(hN, k * pow(m1, -1, m1p), m1p)
            assert abs(lhs - rhs) < 1e-10
            kl_ok += 1

    # 5C: Bombieri-Weil verification for 1-step q-vdC inner sum T_p(a, s1, s2, k)
    # T_p = sum_{x != -s1, -s2 (mod p)} e_p(a/(x+s1) - a/(x+s2) + k*x)
    # Bound: |T_p| <= 4*sqrt(p) (in fact <= 3*sqrt(p) for k!=0, <= 2*sqrt(p) for k=0!)
    max_ratio_k0 = 0.0
    max_ratio_knz = 0.0
    bw_checked = 0
    for p in (17, 31, 61, 101, 211):
        invs = [0] + [pow(x, -1, p) for x in range(1, p)]
        twopi_p = 2j * math.pi / p
        exps = [cmath.exp(twopi_p * r) for r in range(p)]
        # By translation invariance, set s1 = 0, vary s2 in {1, 2, 3, p//2} and a in {1, 2, p-1}, ALL k in [0, p-1]
        for s2 in (1, 2, p // 2):
            for a in (1, 3):
                # Precompute f0[x] = (a*inv(x) - a*inv(x+s2)) % p for x != 0, p-s2
                bad = (p - s2) % p
                f0 = [(x, (a * invs[x] - a * invs[(x + s2) % p]) % p) for x in range(1, p) if x != bad]
                for k in range(p):
                    s = 0j
                    for x, base in f0:
                        s += exps[(base + k * x) % p]
                    ratio = abs(s) / math.sqrt(p)
                    if k == 0:
                        if ratio > max_ratio_k0:
                            max_ratio_k0 = ratio
                    else:
                        if ratio > max_ratio_knz:
                            max_ratio_knz = ratio
                    assert ratio <= 4.0
                    bw_checked += 1
    assert max_ratio_k0 <= 2.05 and max_ratio_knz <= 3.05
    print(f"  PASS ({crt_ok} Fraction CRT/reciprocity checks, {kl_ok} Kl factorizations <1e-10, {bw_checked} Bombieri-Weil sums: max|T_p|/sqrt(p)={max_ratio_k0:.3f}(k=0), {max_ratio_knz:.3f}(k!=0) < 4)")


def suite6_exact_fraction_exponents_and_new_qvdc_theorem():
    print("[6/14] Exact Fraction exponent table & CS + q-vdC exponent model across B22 triangle...")

    def gamma_target(a, b):
        return 1 - a - b

    def gamma_qvdc_direct(a, b, mu1, nu1):
        # Using factorization of m1 = u1*v1 with mu1 <= nu1, mu1+nu1 = 1-a, nu1 < 1-b
        if nu1 >= 1 - b:
            return F(0)
        return max(F(0), min(mu1 / 2, (1 - b - nu1) / 4, (a - b + nu1 / 2) / 4))

    def gamma_qvdc_swap(a, b, mu2, nu2):
        # Using factorization of m2 = u2*v2 with mu2 <= nu2, mu2+nu2 = 1-b, nu2 < 1-a
        if nu2 >= 1 - a:
            return F(0)
        return max(F(0), min(mu2 / 2, (1 - a - nu2) / 4, (b - a + nu2 / 2) / 4))

    def gamma_bc18_fixed_h(a, b):
        # Bettin-Chandee (2018) Thm 1 with K=1, M=N^{1-a} >= N_bc=N^{1-b} (since a <= b)
        # Bound / (M*N_bc) = (M*N_bc)^{1/2} * [ (M*N_bc)^{7/20} M^{1/4} + (M*N_bc)^{3/8} M^{1/8} ] / (M*N_bc)
        # = (M*N_bc)^{-3/20} M^{1/4} + (M*N_bc)^{-1/8} M^{1/8}
        s1 = F(3, 20) * (2 - a - b) - F(1, 4) * (1 - a)
        s2 = F(1, 8) * (2 - a - b) - F(1, 8) * (1 - a)
        return max(F(0), min(s1, s2))

    def gamma_bc18_h_summed(a, b):
        # BC18 Thm 1 with K=H=N^{1-a-b}, M=N^{1-a}, N_bc=N^{1-b}
        # Trivial = M*N_bc = N^{2-a-b}.
        # Term 1 exponent = (36 - 19a - 14b)/20; Term 2 exponent = (15 - 8a - 7b)/8
        e1 = (36 - 19 * a - 14 * b) / 20
        e2 = (15 - 8 * a - 7 * b) / 8
        triv = 2 - a - b
        return max(F(0), triv - max(e1, e2))

    # Exact values at the 3 triangle corners (balanced mu_i = nu_i):
    TR = (F(1, 3), F(1, 3))
    TL = (F(1, 4), F(1, 3))
    BL = (F(1, 4), F(1, 4))

    # TR checks
    assert gamma_target(*TR) == F(1, 3)
    assert gamma_qvdc_direct(*TR, F(1, 3), F(1, 3)) == F(1, 24)
    assert gamma_qvdc_swap(*TR, F(1, 3), F(1, 3)) == F(1, 24)
    assert gamma_bc18_fixed_h(*TR) == F(1, 30)
    assert gamma_bc18_h_summed(*TR) == F(1, 12)
    assert F(1, 24) > F(1, 30) > F(1, 72)  # Strictly beats BC18 fixed-h and DFI97!
    # Unbalanced TR (mu1 = 2/9, nu1 = 4/9): reaches 1/18!
    assert gamma_qvdc_direct(*TR, F(2, 9), F(4, 9)) == F(1, 18)

    # TL checks
    assert gamma_target(*TL) == F(5, 12)
    assert gamma_qvdc_swap(*TL, F(1, 3), F(1, 3)) == F(1, 16)
    assert gamma_bc18_fixed_h(*TL) == F(1, 40)
    assert gamma_qvdc_swap(*TL, F(1, 3), F(1, 3)) == F(5, 2) * gamma_bc18_fixed_h(*TL)  # 2.5x larger!

    # BL checks
    assert gamma_target(*BL) == F(1, 2)
    assert gamma_qvdc_direct(*BL, F(3, 8), F(3, 8)) == F(3, 64)
    assert gamma_bc18_fixed_h(*BL) == F(3, 80)
    assert gamma_bc18_h_summed(*BL) == F(3, 32)
    assert F(3, 64) == F(5, 4) * F(3, 80)

    # Exhaustive exact rational grid over closed B22 triangle 1/4 <= a <= b <= 1/3 (step 1/96):
    # Verify our elementary CS + q-vdC strictly beats BC18 fixed-h at EVERY balanced point!
    grid_pts = 0
    min_gain = F(10)
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            g_new = max(
                gamma_qvdc_direct(a, b, (1 - a) / 2, (1 - a) / 2),
                gamma_qvdc_swap(a, b, (1 - b) / 2, (1 - b) / 2),
            )
            g_bc = gamma_bc18_fixed_h(a, b)
            assert g_new > g_bc
            if g_new - g_bc < min_gain:
                min_gain = g_new - g_bc
            # Still strictly below single-sided floor 1/6 and target 1-a-b!
            assert g_new < F(1, 6) < gamma_target(a, b)
            grid_pts += 1
    assert min_gain == F(1, 120)  # 1/24 - 1/30 = 1/120 at TR!
    print(f"  PASS (TR: q-vdC=1/24 > BC18_fix=1/30 > DFI97=1/72; TL: 1/16 vs 1/40; BL: 3/64 vs 3/80; {grid_pts} grid pts, min_gain={min_gain})")


def suite7_exact_ceiling_theorems_and_floor_witnesses():
    print("[7/14] Exponent models C1-C4 (Fraction) & explicit numerical floor witnesses...")
    # C1: Single-sided operator-norm floor = (1-a)/4 (at TR: 1/6)
    # C2: 1-step & 2-step CS + full sqrt oracle:
    #     - On all integer subsets of balanced {u1,v1,u2,v2} (each N^{1/3}): max <= 1/6
    #     - On arbitrary fractional splits a1+a2+a3=1 (T = N^{4/3}): max <= T^{-1/6} = N^{-2/9} < N^{-1/3}
    T_TR = F(4, 3)
    # Check ALL integer subsets for 1-step CS (k=1..6) and 2-step CS
    best_int_1step = F(0)
    for out_cnt in (1, 2, 3):
        in_cnt = 4 - out_cnt
        for k in range(1, 7):
            gam = min(F(in_cnt, 3) / 2, F(out_cnt, 3) / (4 * k))
            if gam > best_int_1step:
                best_int_1step = gam
    assert best_int_1step == F(1, 6)

    best_int_2step = F(0)
    for a1 in range(5):
        for a2 in range(5 - a1):
            a3 = 4 - a1 - a2
            if a1 + a2 == 0 or a2 + a3 == 0:
                continue
            # Constraints from 2-step CS:
            # diag_A: (a1/4 + a3/2)*(1/3), diag_B: (a2/4 + a3/2)*(1/3), off: (a2/4)*(1/3)
            gam = min((F(a1, 4) + F(a3, 2)) / 3, (F(a2, 4)) / 3)
            if gam > best_int_2step:
                best_int_2step = gam
    assert best_int_2step == F(1, 6)

    # Fractional split LP dual certificate for C2:
    # Dual weights (1/3) on gamma <= a1/4 + a3/2 and (2/3) on gamma <= a2/4:
    # gamma <= (1/3)(a1/4 + a3/2) + (2/3)(a2/4) = a1/12 + a2/6 + a3/6 <= (a1+a2+a3)/6 = 1/6 in T-units!
    assert F(1, 3) * F(1, 4) <= F(1, 6) and F(1, 3) * F(1, 2) == F(1, 6) and F(2, 3) * F(1, 4) == F(1, 6)
    c2_frac_ceiling = F(1, 6) * T_TR
    assert c2_frac_ceiling == F(2, 9) and F(1, 3) - c2_frac_ceiling == F(1, 9)

    # C3: Bipartite operator-norm & trilinear injective-norm ceiling = (2-a-b)/4 <= 1-a-b everywhere on 1/4 <= a <= b <= 1/3!
    # Also Schatten-2k ceiling = (k-1)/(4k) * (2-a-b) strictly < (2-a-b)/4 for all finite k!
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            bip_ceil = (2 - a - b) / 4
            targ = 1 - a - b
            assert bip_ceil <= targ
            if (a, b) == (F(1, 3), F(1, 3)):
                assert bip_ceil == targ == F(1, 3)  # exact tie -> 0 power saving, fails 1/3 + delta!
            else:
                assert bip_ceil < targ
            for k in (1, 2, 3, 4, 10):
                sch = F(k - 1, 4 * k) * (2 - a - b)
                assert sch < bip_ceil
    # Exact deficit at BL: 1/2 - 3/8 = 1/8
    assert F(1, 2) - (2 - F(1, 4) - F(1, 4)) / 4 == F(1, 8)
    # Schatten-2k at TR: (k-1)/(3k) -> k=2: 1/6, k=3: 2/9, k=4: 1/4
    assert F(2 - 1, 3 * 2) == F(1, 6) and F(3 - 1, 3 * 3) == F(2, 9) and F(4 - 1, 3 * 4) == F(1, 4)

    # C4: 4-tensor injective-norm floor = (2-a-b - max_factor)/2 > 1-a-b iff max_factor < a + b!
    # Check TR balanced (max_factor=1/3): (4/3 - 1/3)/2 = 1/2 > 1/3 (clears by 1/6!)
    # Check BL balanced (max_factor=3/8): (3/2 - 3/8)/2 = 9/16 > 1/2 (clears by 1/16!)
    # Check BL at SV-72 Theorem 3W arbitrary-d edge (mu1 = 41/160 => nu1 = 3/4 - 41/160 = 79/160 < 1/2 = a+b!):
    assert (F(4, 3) - F(1, 3)) / 2 == F(1, 2) > F(1, 3)
    assert (F(3, 2) - F(3, 8)) / 2 == F(9, 16) > F(1, 2)
    assert F(3, 4) - F(41, 160) == F(79, 160) < F(1, 2)

    # Explicit numerical floor witnesses on real N = 2310 and N = 12012!
    def power_iter_sigma1(rows, cols, mat_fn, iters=18):
        """Estimate top singular value sigma_1(M) of R x C matrix via power iteration on M^* M."""
        rng = random.Random(777)
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(cols)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in v]
        # Precompute dense matrix (small dimensions <= 150x150)
        M = [[mat_fn(i, j) for j in range(cols)] for i in range(rows)]
        sig = 0.0
        for _ in range(iters):
            u = [sum(M[i][j] * v[j] for j in range(cols)) for i in range(rows)]
            sig = math.sqrt(sum(abs(x) ** 2 for x in u))
            u = [x / sig for x in u]
            v = [sum(M[i][j].conjugate() * u[i] for i in range(rows)) for j in range(cols)]
            nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
            v = [x / nrm for x in v]
        return sig

    # Witness 1 (Single-sided floor N^{-1/6}): fixed composite q = u2*v2 on N = 40014 (q = 29*31 = 899),
    # matrix K_q(u1, v1) = e_q(N * inv(u1*v1)) on u1, v1 in [22, 44] coprime to q
    N_w = 40014
    q_w = 29 * 31
    u_w = [u for u in range(22, 45) if math.gcd(u, q_w) == 1]
    sig1_single = power_iter_sigma1(
        len(u_w), len(u_w),
        lambda i, j: cmath.exp(2j * math.pi * ((N_w * pow(u_w[i] * u_w[j], -1, q_w)) % q_w) / q_w)
    )
    norm_single = sig1_single / len(u_w)  # normalized by sqrt(U*V) = U, so |a^T K b|/(U*V) = sig1 / U
    frob_floor_single = len(u_w) ** (-0.5)  # theoretical lower bound sqrt(U)/U = U^{-1/2}
    assert norm_single >= frob_floor_single - 1e-6 and norm_single > N_w ** (-1.0 / 6.0)

    # Witness 2 (Bipartite floor N^{-1/3}): M(m1, m2) on N = 12012 (m1, m2 in W_1 support)
    N_b = 12012
    cb = N_b ** (1.0 / 3.0)
    ub = list(range(int(round(0.65 * cb)), int(round(1.30 * cb)) + 1))
    m_lo_b, m_hi_b = int(math.isqrt(N_b)), int(round(1.7 * (N_b ** (2.0 / 3.0))))
    m_set = sorted({u * v for u in ub for v in ub if m_lo_b < u * v <= m_hi_b})
    sig1_bip = power_iter_sigma1(
        len(m_set), len(m_set),
        lambda i, j: (cmath.exp(2j * math.pi * ((N_b * pow(m_set[i], -1, m_set[j])) % m_set[j]) / m_set[j])
                      if math.gcd(m_set[i], m_set[j]) == 1 else 0j)
    )
    cop_frac = sum(1 for a in m_set for b in m_set if math.gcd(a, b) == 1) / (len(m_set) ** 2)
    norm_bip = sig1_bip / (cop_frac * len(m_set))
    frob_floor_bip = math.sqrt(cop_frac) / (cop_frac * math.sqrt(len(m_set)))
    assert norm_bip >= frob_floor_bip - 1e-6 and norm_bip > N_b ** (-1.0 / 3.0)

    # Witness 3 (Trilinear greedy adversary on N = 40014): random +-1 factored gamma, delta; adversarial A_{m1}
    rng3 = random.Random(2026122507)
    u4 = list(range(22, 45))
    gw = [rng3.choice((-1, 1)) for _ in range(46)]
    dw = [rng3.choice((-1, 1)) for _ in range(46)]
    W2_gd, _ = build_bilin_weights(u4, u4, gw, dw, int(math.isqrt(N_w)), int(round(1.7 * (N_w ** (2.0 / 3.0)))))
    m1_all = sorted({u * v for u in u4 for v in u4 if int(math.isqrt(N_w)) < u * v <= int(round(1.7 * (N_w ** (2.0 / 3.0))))})
    m2_items = list(W2_gd.items())
    tri_val = 0.0
    tri_L1 = 0.0
    for m1 in m1_all:
        s = 0j
        for m2, w2 in m2_items:
            if math.gcd(m1, m2) == 1:
                tri_L1 += abs(w2)
                s += w2 * cmath.exp(2j * math.pi * ((N_w * pow(m1, -1, m2)) % m2) / m2)
        tri_val += abs(s)
    tri_norm = tri_val / tri_L1
    assert tri_norm > N_w ** (-1.0 / 3.0) and tri_norm > 0.7 * (len(m2_items) ** (-0.5))

    print(f"  Single-sided witness (N={N_w}, q={q_w}): sigma1/U={norm_single:.4f} >= U^(-1/2)={frob_floor_single:.4f} > N^(-1/6)={N_w**(-1/6):.4f}")
    print(f"  Bipartite witness    (N={N_b}, |M|={len(m_set)}): sigma1/(c|M|)={norm_bip:.4f} >= floor={frob_floor_bip:.4f} > N^(-1/3)={N_b**(-1/3):.4f}")
    print(f"  Trilinear witness    (N={N_w}, |M2|={len(m2_items)}): |S|/L1={tri_norm:.4f} > M2^(-1/2)={len(m2_items)**(-0.5):.4f} >> N^(-1/3)={N_w**(-1/3):.4f}")
    print("  PASS (C1-C4 exact exponent comparisons & 3 explicit floor witnesses verified)")

# ===========================================================================
# PART II: Engines Q1-Q4, Ceiling Theorem C5 & Elementary 1/12 / 1/6 Records
# ===========================================================================
def sieve_basic_mu(limit):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
            mu[i * p] = 0 if p == spf[i] else -mu[i]
    return primes, spf, mu


def kloosterman_exact(a, b, q):
    """Exact Kloosterman sum S(a, b; q) = sum_{(x,q)=1} e_q(a*x + b*inv(x))."""
    a %= q
    b %= q
    s = 0j
    twopi_q = 2j * math.pi / q
    gcd = math.gcd
    exp = cmath.exp
    for x in range(1, q):
        if gcd(x, q) == 1:
            s += exp(twopi_q * ((a * x + b * pow(x, -1, q)) % q))
    return s


def kloosterman_table(a, q):
    """Precompute S(a, b; q) / sqrt(q) for all b in 0..q-1 via prime-power or direct table."""
    # Direct exact evaluation for q <= 600: precompute x_list, inv_list, exp table
    twopi_q = 2j * math.pi / q
    exps = [cmath.exp(twopi_q * r) for r in range(q)]
    units = [x for x in range(1, q) if math.gcd(x, q) == 1]
    invs = [pow(x, -1, q) for x in units]
    ax_exps = [exps[(a * x) % q] for x in units]
    inv_sqrt = 1.0 / math.sqrt(q)
    return units, invs, ax_exps, exps, inv_sqrt


def power_iter_sigma1(M, iters=20):
    """Top singular value sigma_1(M) of dense complex matrix M via power iteration."""
    rows = len(M)
    cols = len(M[0])
    rng = random.Random(2026122512)
    v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(cols)]
    nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
    v = [x / nrm for x in v]
    sig = 0.0
    for _ in range(iters):
        u = [sum(M[i][j] * v[j] for j in range(cols)) for i in range(rows)]
        sig = math.sqrt(sum(abs(x) ** 2 for x in u))
        if sig == 0.0:
            return 0.0
        u = [x / sig for x in u]
        v = [sum(M[i][j].conjugate() * u[i] for i in range(rows)) for j in range(cols)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in v]
    return sig


def suite1_engine_q1_double_kloosterman_Fk():
    print("[8/14] Engine Q1: Uncollapsed Double-Kloosterman F(k) ceilings, 4-factor splitting & live sweep...")
    # 1A: Exact Fraction ceiling checks across the closed B22 triangle 1/4 <= a <= b <= 1/3
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            targ = 1 - a - b
            # Outer-CS exact m1 = m1' diagonal ceiling: (1-a)/2
            diag_ceil = (1 - a) / 2
            assert diag_ceil <= targ
            if (a, b) == (F(1, 3), F(1, 3)):
                assert diag_ceil == targ == F(1, 3)  # exact tie -> 0 power saving!
            else:
                assert diag_ceil < targ
            # Fixed-k F~(k) ceilings: gamma = (a - b + eta*(1-a)) / 2
            # (i) bipartite op-norm eta=1/2, (ii) 4-tensor Hermitian inj eta=3/4, (iii) full sqrt eta=1
            g_op = (a - b + F(1, 2) * (1 - a)) / 2
            g_inj4 = (a - b + F(3, 4) * (1 - a)) / 2
            g_sqrt = (a - b + (1 - a)) / 2  # = (1 - b)/2
            assert g_op < g_inj4 < g_sqrt <= diag_ceil <= targ
            if (a, b) == (F(1, 3), F(1, 3)):
                assert g_op == F(1, 6) and g_inj4 == F(1, 4) and g_sqrt == F(1, 3)
            if (a, b) == (F(1, 4), F(1, 4)):
                assert diag_ceil == F(3, 8) and targ - diag_ceil == F(1, 8)
                assert g_inj4 == F(9, 32) and g_sqrt == F(3, 8)
            if (a, b) == (F(1, 4), F(1, 3)):
                assert diag_ceil == F(3, 8) and targ == F(5, 12) and targ - diag_ceil == F(1, 24)

    # Semi-diagonal improvement check at balanced TR:
    # Old trivial semi-diagonal = mu1/2 = 1/6; Weil on Q_semi = u1*v1*v1' ~ N^1 gives (1-b - nu1 + mu1/2)/2 = 1/4!
    assert (F(2, 3) - F(1, 3) + F(1, 6)) / 2 == F(1, 4)

    # 1B: Exact 4-factor twisted-multiplicativity Kloosterman splitting verification
    # S(-hN*(m1'-m1), k; u1*v1*u1'*v1') == S(-hN, k*inv(v1^2*u1'*v1'); u1) * S(-hN, k*inv(u1^2*u1'*v1'); v1)
    #                                    * S(hN,  k*inv(u1*v1*v1'^2); u1') * S(hN,  k*inv(u1*v1*u1'^2); v1')
    split_ok = 0
    for (u1, v1, u1p, v1p) in [(3, 5, 7, 11), (5, 7, 2, 13), (3, 11, 5, 7)]:
        m1, m1p = u1 * v1, u1p * v1p
        Q = m1 * m1p
        for hN, k in [(17, 3), (29, 7)]:
            lhs = kloosterman_exact(-hN * (m1p - m1), k, Q)
            f1 = kloosterman_exact(-hN, k * pow(v1 * v1 * m1p, -1, u1), u1)
            f2 = kloosterman_exact(-hN, k * pow(u1 * u1 * m1p, -1, v1), v1)
            f3 = kloosterman_exact(hN, k * pow(m1 * v1p * v1p, -1, u1p), u1p)
            f4 = kloosterman_exact(hN, k * pow(m1 * u1p * u1p, -1, v1p), v1p)
            rhs = f1 * f2 * f3 * f4
            assert abs(lhs - rhs) < 1e-8
            split_ok += 1

    # 1C: Live exact evaluation of E_total, E_diag, E_semi, E_cop, and F~(k) on N = 6002 and N = 24002
    # Use clean TR scales with exact smooth bump Phi(x/M2) = sin^2(pi*(x - x_lo)/(x_hi - x_lo))
    live_summary = []
    for N, h, u_lo, u_hi, m_lo, m_hi, x_lo, x_hi, K_max in [
        (6002, 5, 11, 25, 130, 460, 130, 460, 32),
        (24002, 1, 15, 31, 240, 720, 240, 720, 40),
    ]:
        # Build factored A_{m1} = sum_{u1*v1=m1} alpha_{u1}*beta_{v1} (symmetric alpha=beta so u*v, v*u don't cancel!)
        rng = random.Random(N + h)
        u_rng = list(range(u_lo, u_hi + 1))
        alpha_w = {u: rng.choice((-1, 1)) for u in u_rng}
        beta_w = dict(alpha_w)
        A = {}
        for u in u_rng:
            for v in u_rng:
                m = u * v
                if m_lo < m <= m_hi and math.gcd(m, h * N) == 1:
                    A[m] = A.get(m, 0) + alpha_w[u] * beta_w[v]
        A = {m: w for m, w in A.items() if w != 0}
        m_list = sorted(A.keys())
        # Cap to 45 moduli for fast exact Kloosterman computation
        if len(m_list) > 45:
            m_list = m_list[:45]
        M1_eff = len(m_list)
        # Smooth weight Phi on x in [x_lo, x_hi]
        xs = list(range(x_lo, x_hi + 1))
        span = float(x_hi - x_lo)
        phi = {x: math.sin(math.pi * (x - x_lo) / span) ** 2 for x in xs}

        # Direct physical E_total = sum_x Phi(x) |sum_{(m,x)=1} A_m e(h*N*inv(m)/x)|^2
        twopi_j = 2j * math.pi
        E_total = 0.0
        for x in xs:
            w = phi[x]
            if w == 0.0:
                continue
            s = 0j
            c = twopi_j / x
            for m in m_list:
                if math.gcd(m, x) == 1:
                    s += A[m] * cmath.exp(c * ((h * N * pow(m, -1, x)) % x))
            E_total += w * (s.real * s.real + s.imag * s.imag)

        # Exact diagonal E_diag = sum_m |A_m|^2 sum_{(x,m)=1} Phi(x)
        E_diag = 0.0
        for m in m_list:
            s_phi = sum(phi[x] for x in xs if math.gcd(m, x) == 1)
            E_diag += (A[m] ** 2) * s_phi

        # Live F~(k) = sum_{(m1,m1')=1} A_{m1} A_{m1'} Kl(-hN, k*inv(m1'); m1) Kl(hN, k*inv(m1); m1')
        kl_neg = {}
        kl_pos = {}
        for m in m_list:
            units, invs, ax_neg, exps, inv_sq = kloosterman_table(-h * N, m)
            _, _, ax_pos, _, _ = kloosterman_table(h * N, m)
            kl_neg[m] = (invs, ax_neg, exps, inv_sq, {})
            kl_pos[m] = (invs, ax_pos, exps, inv_sq, {})

        def get_kl(tbl_dict, m, b):
            invs, ax_e, exps, inv_sq, cache = tbl_dict[m]
            b %= m
            val = cache.get(b)
            if val is not None:
                return val
            s = 0j
            for iv, ae in zip(invs, ax_e):
                s += ae * exps[(b * iv) % m]
            val = s * inv_sq
            cache[b] = val
            return val

        cop_pairs = []
        inv_pair = []
        for m1 in m_list:
            for m1p in m_list:
                if math.gcd(m1, m1p) == 1:
                    cop_pairs.append((m1, m1p, A[m1] * A[m1p]))
                    inv_pair.append((pow(m1p, -1, m1), pow(m1, -1, m1p)))

        L1_sq = sum(abs(w) for _, _, w in cop_pairs)
        L2_bench = math.sqrt(sum(w * w for _, _, w in cop_pairs))
        Fk_vals = []
        Fk_weighted = []
        for k in range(1, K_max + 1):
            ftilde = 0j
            f_full = 0j
            for (m1, m1p, w12), (iv1, iv2) in zip(cop_pairs, inv_pair):
                k1 = get_kl(kl_neg, m1, k * iv1)
                k2 = get_kl(kl_pos, m1p, k * iv2)
                prod = w12 * k1 * k2
                ftilde += prod
                t = k * span / (m1 * m1p)
                if abs(t) < 1e-12:
                    w_hat = 0.5
                elif abs(abs(t) - 1.0) < 1e-12:
                    w_hat = -0.25
                else:
                    w_hat = math.sin(math.pi * t) / (2.0 * math.pi * t * (1.0 - t * t))
                f_full += prod * math.sqrt(m1 * m1p) * (span * w_hat) / (m1 * m1p)
            Fk_vals.append(abs(ftilde))
            Fk_weighted.append(f_full)

        rms_Ftilde = math.sqrt(sum(v * v for v in Fk_vals) / len(Fk_vals))
        incoh_k = sum(abs(v) for v in Fk_weighted)
        coh_k = abs(sum(Fk_weighted))
        ratio_to_sqrt = rms_Ftilde / L2_bench
        ratio_to_triv = rms_Ftilde / L1_sq
        k_cancel_ratio = coh_k / incoh_k if incoh_k > 0 else 0.0
        diag_ratio = E_total / E_diag
        assert 0.5 < diag_ratio < 1.8
        assert ratio_to_sqrt < 2.2  # F~(k) cancels right down to ~ M1^1 (sqrt cancellation)!
        assert k_cancel_ratio < 0.65  # coherent k-sum beats incoherent k-sum!
        live_summary.append((N, M1_eff, len(cop_pairs), diag_ratio, ratio_to_sqrt, ratio_to_triv, k_cancel_ratio))

    # 1D: Explicit Hermitian 4-tensor injective-norm witness on F~(k) at N = 6002 (k = 1)
    # Fix random +-1 alpha on u1 in [11, 25] coprime to h*N, build Hermitian matrix H_{v1, v1'} and align beta
    N_w, h_w = 6002, 5
    u_w = [u for u in range(11, 26) if math.gcd(u, h_w * N_w) == 1]  # coprime to h*N
    rng_w = random.Random(12345)
    al_w = [rng_w.choice((-1, 1)) for _ in u_w]
    n_u = len(u_w)
    # Build H[i][j] = sum_{a,b} al[a]*al[b]*Kl(-hN, inv(u[b]*u[j]); u[a]*u[i]) * Kl(hN, inv(u[a]*u[i]); u[b]*u[j])
    H_mat = [[0j] * n_u for _ in range(n_u)]
    kl_cache_n = {}
    kl_cache_p = {}
    for a in range(n_u):
        for i in range(n_u):
            m1 = u_w[a] * u_w[i]
            for b in range(n_u):
                for j in range(n_u):
                    m1p = u_w[b] * u_w[j]
                    if math.gcd(m1, m1p) != 1:
                        continue
                    key1 = (m1, pow(m1p, -1, m1))
                    if key1 not in kl_cache_n:
                        kl_cache_n[key1] = kloosterman_exact(-h_w * N_w, key1[1], m1) / math.sqrt(m1)
                    key2 = (m1p, pow(m1, -1, m1p))
                    if key2 not in kl_cache_p:
                        kl_cache_p[key2] = kloosterman_exact(h_w * N_w, key2[1], m1p) / math.sqrt(m1p)
                    H_mat[i][j] += al_w[a] * al_w[b] * kl_cache_n[key1] * kl_cache_p[key2]
    sig1_H = power_iter_sigma1(H_mat)
    # Witness value |beta^* H beta| ~ n_u * sig1_H vs theoretical M1^{5/4} = n_u^{5/2}
    inj4_val = n_u * sig1_H
    inj4_floor = n_u ** 2.5
    assert inj4_val > 0.35 * inj4_floor  # matches M1^{5/4} Hermitian 4-tensor floor!

    for N, M1_eff, n_cop, dr, r_sq, r_tr, kc in live_summary:
        print(f"  N={N} (|M1|={M1_eff}, cop={n_cop}): E_tot/E_diag={dr:.3f}, rms|F~|/sqrt_bench={r_sq:.3f}, rms|F~|/L1^2={r_tr:.4f}, coh_k/incoh_k={kc:.3f}")
    print(f"  Hermitian 4-tensor witness (U={n_u}): |beta^* H beta|={inj4_val:.2f} vs M1^(5/4)={inj4_floor:.2f} (ratio={inj4_val/inj4_floor:.2f})")
    print(f"  PASS (all 45 grid ceilings, {split_ok} 4-factor Kl splits <1e-8, live F~(k) & 4-tensor witness)")


def suite2_engine_q2_hecke_tn_and_spectral_deficits():
    print("[9/14] Engine Q2: Determinant-N Hecke T_N, DFI delta-method & GL_2 spectral exact deficits...")
    theta_KS = F(7, 64)
    # 2A: Exact Fraction grid across all 45 rational points of 1/4 <= a <= b <= 1/3
    pts = 0
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            # 1) DFI delta-method + character decomposition ceiling (Q_D = N^{1/2}):
            #    Q_D * sqrt(M1 * M2) = N^{(3 - a - b)/2} > N^1 everywhere!
            delta_exp = (3 - a - b) / 2
            assert delta_exp > 1
            # 2) Blomer-Harcos automorphic Poincare-series benchmark (even for SL_2(Z) cusp forms!):
            #    Single (a,b) trivial count = N^{1-a-b}; spectral bound = N^{1/2 + theta}.
            #    Incoherent (a,b)-summed = N^{a + b + 1/2 + theta}.
            incoh_KS = a + b + F(1, 2) + theta_KS
            incoh_Ram = a + b + F(1, 2)
            assert incoh_KS > 1 and incoh_Ram >= 1
            # 3) Smooth-(a,b) dispersion mapping to SV-74 [X14]: alpha_KC + beta_KC = 2 - a - b
            sum_KC = 2 - a - b
            assert sum_KC > F(5, 4) > F(153, 128)
            pts += 1

    # Exact corner checks:
    TR, TL, BL = (F(1, 3), F(1, 3)), (F(1, 4), F(1, 3)), (F(1, 4), F(1, 4))
    assert (3 - sum(TR)) / 2 - 1 == F(1, 6)
    assert (3 - sum(TL)) / 2 - 1 == F(5, 24)
    assert (3 - sum(BL)) / 2 - 1 == F(1, 4)
    assert sum(TR) + F(1, 2) + theta_KS - 1 == F(53, 192)
    assert sum(TR) + F(1, 2) - 1 == F(1, 6)
    assert sum(BL) + F(1, 2) + theta_KS - 1 == F(7, 64)
    assert sum(BL) + F(1, 2) - 1 == F(0)  # Exact tie, not a strictly positive Ramanujan loss.
    print("  BH at BL: Ramanujan loss 0, KS loss 7/64")
    assert (2 - sum(TR)) - F(153, 128) == F(53, 384)
    assert (2 - sum(TR)) - F(5, 4) == F(1, 12)

    # 2B: Exact determinant-N Hecke matrix & triple-convolution identity on N = 2310
    N = 2310
    rng = random.Random(2026122502)
    A_rng = range(10, 20)
    B_rng = range(10, 20)
    M_rng = range(80, 170)
    WA = {a: math.sin(math.pi * (a - 9) / 11.0) ** 2 for a in A_rng}
    WB = {b: math.sin(math.pi * (b - 9) / 11.0) ** 2 for b in B_rng}
    Am = {m: rng.choice((-1, 1)) for m in M_rng}
    Bm = {m: rng.choice((-1, 1)) for m in M_rng}

    # Direct determinant-N matrix sum: det([[a, -m2], [b, m1]]) = a*m1 + b*m2 = N
    sum_det = 0.0
    sol_cnt = 0
    for a in A_rng:
        for m1 in M_rng:
            rem = N - a * m1
            if rem <= 0:
                continue
            for b in B_rng:
                if rem % b == 0:
                    m2 = rem // b
                    if m2 in Bm:
                        assert a * m1 - (-m2) * b == N  # exact det([[a, -m2], [b, m1]]) == N
                        sum_det += WA[a] * WB[b] * Am[m1] * Bm[m2]
                        sol_cnt += 1

    # Triple-convolution additive shift sum_{n1 + n2 = N} (WA * A)(n1) (WB * B)(n2)
    F1 = {}
    for a in A_rng:
        for m1 in M_rng:
            n1 = a * m1
            F1[n1] = F1.get(n1, 0.0) + WA[a] * Am[m1]
    F2 = {}
    for b in B_rng:
        for m2 in M_rng:
            n2 = b * m2
            F2[n2] = F2.get(n2, 0.0) + WB[b] * Bm[m2]
    sum_conv = sum(v1 * F2[N - n1] for n1, v1 in F1.items() if (N - n1) in F2)
    assert abs(sum_det - sum_conv) < 1e-11 and sol_cnt > 50
    print(f"  PASS ({pts} grid pts: delta TR=+1/6 BL=+1/4; BH-GL2 TR=+53/192(KS)/+1/6(Ram); det-N conv err={abs(sum_det-sum_conv):.1e}, sols={sol_cnt})")


def suite3_engine_q3_five_var_c5_and_bernoulli_floor():
    print("[10/14] Engine Q3: Exhaustive 30-subset Theorem C5-A, smooth-h Theorem C5-B & live witnesses...")
    # 3A: Exhaustive 30-subset check for Theorem C5-A (arbitrary c_h, 1-step & 2-step CS + sqrt oracle)
    # Variables: (h, u1, v1, u2, v2)
    corners = {
        "TR": (F(1, 3), F(1, 3), [F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(1, 3)]),
        "TL": (F(1, 4), F(1, 3), [F(5, 12), F(3, 8), F(3, 8), F(1, 3), F(1, 3)]),
        "BL": (F(1, 4), F(1, 4), [F(1, 2), F(3, 8), F(3, 8), F(3, 8), F(3, 8)]),
    }
    names = ["h", "u1", "v1", "u2", "v2"]
    for cname, (a, b, exps) in corners.items():
        T5 = sum(exps)
        assert T5 == 3 - 2 * a - 2 * b
        targ = 1 - a - b
        best_1step = F(0)
        best_subsets = []
        best_bip5 = F(0)
        count_30 = 0
        for mask in range(1, 31):  # all 2^5 - 2 = 30 nonempty proper subsets!
            count_30 += 1
            x_out = sum(exps[i] for i in range(5) if (mask >> i) & 1)
            x_in = T5 - x_out
            # 1-step CS + sqrt oracle (and check smooth-h floor if h in S_out)
            g_sqrt = min(x_in / 2, x_out / 4)
            if mask & 1:  # h in S_out
                H_exp = exps[0]
                Y_exp = x_out - H_exp
                g_smooth_h = min(x_in / 2, H_exp / 2 if Y_exp <= H_exp else x_out / 4)
                assert g_smooth_h < targ
                if cname == "TR" and mask == (1 | 8):  # {h, u2}
                    assert x_in == F(1) and x_out == F(2, 3) and g_sqrt == F(1, 6) and g_smooth_h == F(1, 6)
            if g_sqrt > best_1step:
                best_1step = g_sqrt
                best_subsets = [tuple(names[i] for i in range(5) if (mask >> i) & 1)]
            elif g_sqrt == best_1step:
                best_subsets.append(tuple(names[i] for i in range(5) if (mask >> i) & 1))
            # 5-var integer bipartite operator norm: min(x_out, x_in) / 2
            g_bip = min(x_out, x_in) / 2
            if g_bip > best_bip5:
                best_bip5 = g_bip
        assert count_30 == 30
        frac_ceil = T5 / 6  # exact 1-step & 2-step fractional LP dual ceiling = (3 - 2a - 2b)/6
        assert best_1step <= frac_ceil < targ
        assert best_bip5 <= targ
        if cname == "TR":
            assert best_1step == F(1, 4) and len(best_subsets) == 10
            assert frac_ceil == F(5, 18) and targ - frac_ceil == F(1, 18)
            assert best_bip5 == F(1, 3)  # exact tie at TR!
        elif cname == "TL":
            assert frac_ceil == F(11, 36) and targ - frac_ceil == F(1, 9)
            assert best_bip5 == F(19, 48) and targ - best_bip5 == F(1, 48)
        elif cname == "BL":
            assert frac_ceil == F(1, 3) and targ - frac_ceil == F(1, 6)
            assert best_bip5 == F(7, 16) and targ - best_bip5 == F(1, 16)

    # Check 45-point grid for fractional C5-A deficit = 1/2 - 2/3*(a+b) >= 1/18
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            assert (1 - a - b) - (3 - 2 * a - 2 * b) / 6 >= F(1, 18)

    # 3B: Theorem C5-B — Smooth-h physical dispersion across ALL 14 nonempty proper subsets of {u1,v1,u2,v2}
    for cname, (a, b, exps) in corners.items():
        H_exp = exps[0]
        v4 = exps[1:]  # u1, v1, u2, v2
        # Physical bound exponent (target is < 1, i.e., beating N^1):
        # For Y <= 2*H_exp: off-diag Bernoulli L^1 floor gives max( (1+Y)/2, 1 ) >= 1!
        # For Y > 2*H_exp: max( (1+Y)/2, 1 + (H_exp - Y/2)/2 )
        best_phys_int = F(10)
        for mask in range(1, 15):  # all 14 nonempty proper subsets!
            Y_exp = sum(v4[i] for i in range(4) if (mask >> i) & 1)
            diag_phys = (1 + Y_exp) / 2
            off_phys = F(1) if Y_exp <= 2 * H_exp else 1 + (H_exp - Y_exp / 2) / 2
            phys = max(diag_phys, off_phys)
            if phys < best_phys_int:
                best_phys_int = phys
        if cname == "TR":
            assert best_phys_int == F(1)  # Minimum across all 14 subsets is 1.
            # Fractional optimum at TR: Y = (N*H)^{2/3} = N^{8/9} -> N^{17/18}
            Y_opt = F(2, 3) * (1 + H_exp)
            assert Y_opt == F(8, 9) and (1 + Y_opt) / 2 == F(17, 18)
        elif cname == "BL":
            assert best_phys_int == F(1)
            # Even fractional window (2*H_exp, 1) = (1, 1) is EMPTY at BL!
            assert 2 * H_exp == F(1)

    # 3C: Live numerical verification of exact 3-regime Bernoulli-difference L^1 law
    # X = sum_{y=1}^Y (B1_y - Delta)(B2_y - Delta), Delta = 1/H
    rng_b = random.Random(2026122503)
    H_sim = 32
    Delta = 1.0 / H_sim
    # Test Regime 3 (Y = 8 < H), Regime 2 (Y = 128 in [H, H^2]), Regime 1 (Y = 4096 > H^2)
    bern_stats = []
    for label, Y_sim, trials in [("Y<H", 8, 6000), ("H<=Y<H^2", 128, 4000), ("Y>H^2", 4096, 1500)]:
        tot_abs = 0.0
        for _ in range(trials):
            # Sample N11 ~ Bin(Y, Delta^2), N10 ~ Bin(Y-N11, Delta(1-Delta)/(1-Delta^2)), etc.
            # Faster exact multinomial via Poisson/direct for small Y, direct for moderate Y:
            if Y_sim <= 256:
                n11 = n1 = n2 = 0
                for _ in range(Y_sim):
                    b1 = 1 if rng_b.random() < Delta else 0
                    b2 = 1 if rng_b.random() < Delta else 0
                    n1 += b1
                    n2 += b2
                    if b1 and b2:
                        n11 += 1
            else:
                # Exact Gaussian-independent check via Poisson approximation with exact mean Y*Delta^2 = 4.0
                # Actually draw exact Binomial via Knuth/normal? No, direct loop 4096*1500 = 6M is slow;
                # use exact geometric jump for Bernoulli(Delta) (expected 2*Y*Delta = 256 jumps per trial!)
                log1m = math.log(1.0 - Delta)
                s1 = set()
                pos = 0
                while True:
                    pos += int(math.log(1.0 - rng_b.random()) / log1m) + 1
                    if pos > Y_sim:
                        break
                    s1.add(pos)
                n1 = len(s1)
                n2 = 0
                n11 = 0
                pos = 0
                while True:
                    pos += int(math.log(1.0 - rng_b.random()) / log1m) + 1
                    if pos > Y_sim:
                        break
                    n2 += 1
                    if pos in s1:
                        n11 += 1
            X = n11 - Delta * (n1 + n2) + Y_sim * Delta * Delta
            tot_abs += abs(X)
        emp_L1 = tot_abs / trials
        if Y_sim <= H_sim * H_sim:
            ref = Y_sim * Delta * Delta
            ratio = emp_L1 / ref
            assert 1.1 < ratio < 4.5  # exact theory: ~4 (Y<H), ~2 (H<=Y<H^2)
        else:
            ref = math.sqrt(Y_sim) * Delta
            ratio = emp_L1 / ref
            assert 0.65 < ratio < 0.95  # exact theory: sqrt(2/pi) = 0.7979
        bern_stats.append((label, Y_sim, ratio))

    # 3D: Live (h, u2)-outside inner sum I(u1,v1,v2; u1',v1',v2') witness on N = 6002
    N_u = 6002
    H_u = 18
    u2_rng = [u for u in range(13, 45) if math.gcd(u, N_u) == 1]  # ~16 coprime u2, matching H_u = 18!
    rng_u = random.Random(2026122533)
    m1_pool = sorted({u * v for u in range(13, 27) for v in range(13, 27)
                      if 170 < u * v <= 420 and math.gcd(u * v, N_u) == 1})
    v2_pool = [v for v in range(13, 27) if math.gcd(v, N_u) == 1]
    abs_I_list = []
    eff_u2_list = []
    for _ in range(400):
        m1 = rng_u.choice(m1_pool)
        m1p = rng_u.choice(m1_pool)
        v2 = rng_u.choice(v2_pool)
        v2p = rng_u.choice(v2_pool)
        if m1 == m1p and v2 == v2p:
            continue
        # Evaluate I = sum_{u2} sum_{1<=|h|<=H} W_H(h) e(h*N*(inv(m1)/(u2*v2) - inv(m1')/(u2*v2')))
        val = 0.0
        eff_cnt = 0
        for u2 in u2_rng:
            q1, q2 = u2 * v2, u2 * v2p
            if math.gcd(m1, q1) != 1 or math.gcd(m1p, q2) != 1:
                continue
            eff_cnt += 1
            th = ((N_u * pow(m1, -1, q1)) % q1) / q1 - ((N_u * pow(m1p, -1, q2)) % q2) / q2
            th = th - round(th)
            if abs(th) < 1e-12:
                fejer = float(H_u)
            else:
                fejer = (math.sin(math.pi * (H_u + 1) * th) / math.sin(math.pi * th)) ** 2 / (H_u + 1) - 1.0
            val += fejer
        if eff_cnt > 0:
            abs_I_list.append(abs(val))
            eff_u2_list.append(eff_cnt)
    avg_I = sum(abs_I_list) / len(abs_I_list)
    avg_U2 = sum(eff_u2_list) / len(eff_u2_list)
    # Exact theory: for U2 <= H, E[|I|] ~ O(U2) (specifically ~ 1..2 * U2), locking |Sigma_5|/T_5 at H^{-1/2} = N^{-1/6}!
    assert 0.5 * avg_U2 < avg_I < 2.5 * avg_U2

    # 3E: Empirical centering on coprime entries only. Distinguish raw operator
    # scale from the bilinear comparison after multiplying by sqrt(M1*M2).
    for a, b, raw, bil in ((F(1,3),F(1,3),F(1,6),F(5,6)), (F(1,4),F(1,4),F(1,8),F(7,8))):
        assert F(1,2)-min(1-a,1-b)/2 == raw
        assert raw + (2-a-b)/2 == bil
    print("  (operator exponent, weighted bilinear exponent): TR (1/6,5/6), BL (1/8,7/8)")
    N_k = 60002  # 2 * 30001: abundant odd coprime factored m1, m2 at TR scales!
    cb = N_k ** (1.0 / 3.0)
    ub = list(range(int(round(0.65 * cb)), int(round(1.30 * cb)) + 1))
    m_lo_k, m_hi_k = int(math.isqrt(N_k)), int(round(1.6 * (N_k ** (2.0 / 3.0))))
    m_set = sorted({u * v for u in ub for v in ub if m_lo_k < u * v <= m_hi_k and math.gcd(u * v, N_k) == 1})
    m_set = m_set[:110]
    n_m = len(m_set)
    cop_cnt = 0
    edge_cnt = 0
    A_phys = [[0.0] * n_m for _ in range(n_m)]
    for i, m1 in enumerate(m_set):
        for j, m2 in enumerate(m_set):
            if math.gcd(m1, m2) == 1:
                cop_cnt += 1
                a = (N_k * pow(m1, -1, m2)) % m2
                if a > 0 and a * m1 < N_k:
                    A_phys[i][j] = 1.0
                    edge_cnt += 1
    p_emp = edge_cnt / cop_cnt
    K_N = [[(A_phys[i][j] - p_emp) if math.gcd(m_set[i], m_set[j]) == 1 else 0.0 for j in range(n_m)] for i in range(n_m)]
    M_h = [[cmath.exp(2j * math.pi * ((N_k * pow(m_set[i], -1, m_set[j])) % m_set[j]) / m_set[j])
            if math.gcd(m_set[i], m_set[j]) == 1 else 0j for j in range(n_m)] for i in range(n_m)]
    sig_K = power_iter_sigma1(K_N)
    sig_M = power_iter_sigma1(M_h)
    avg_deg = edge_cnt / n_m
    assert n_m >= 80 and edge_cnt >= 200
    assert sig_K < 0.40 * sig_M  # sparse K_N has strictly smaller singular value than dense M_h!

    print(f"  Bernoulli 3-regime L^1: " + ", ".join(f"{lb}(Y={ys}): ratio={rt:.3f}" for lb, ys, rt in bern_stats))
    print(f"  Live (h,u2) witness (N={N_u}, H={H_u}, avg U2={avg_U2:.1f}): avg|I|={avg_I:.2f} = {avg_I/avg_U2:.2f}*U2 (locks 1/6!)")
    print(f"  Sparse K_N vs dense M_h (N={N_k}, |M|={n_m}, edges={edge_cnt}, deg={avg_deg:.1f}): sigma1(K_N)={sig_K:.2f} (={sig_K/math.sqrt(avg_deg):.2f}*sqrt(d)) << sigma1(M_h)={sig_M:.2f}")
    print("  PASS (C5-A 30 subsets, C5-B 14 subsets at three corners and finite Bernoulli samples)")


def suite4_thm41_general_weight_qvdc_euler_product():
    print("[11/14] Engine Q4 (Thm 4.1): Finite p-adic Euler factors in the q-vdC model 1/36 -> 1/24...")
    # For each prime p and valuation tuple (a, b, c, d) = (v_p(u1), v_p(v1), v_p(u1'), v_p(v1')):
    # - s = gcd(v1, (u1*u1'*v1')^infty) => v_p(s) = b if a+c+d >= 1 else 0
    # - q1 = v1 / s => v_p(q1) = 0 if a+c+d >= 1 else b
    # - Q = lcm(u1*v1, u1'*v1') => v_p(Q) = max(a+b, c+d)
    # - q2 = Q / q1 => v_p(q2) = max(a+b, c+d) if a+c+d >= 1 else 0
    # - q2 = q2_flat * q2_sharp: if v_p(q2) == 1 -> flat (Bombieri-Weil sqrt(p));
    #   if v_p(q2) >= 2 -> sharp (trivial bound p^{v_p(q2)}).
    # - Relative to baseline sqrt(u1*u1'*v1')^{1/2} = p^{(a+c+d)/4}, the exact factor L_p in |I| is:
    #   (p^{v_p(q2)/2 if v_p(q2)<=1 else v_p(q2)}) / p^{(a+c+d)/2} raised to 1/2 power (since |I|^2 ~ M2*sqrt(q2_flat)*q2_sharp)!
    # Also allow worst-case extra gcd factor g' = gcd(n1'-n1, g) <= g where v_p(g) = min(a+b, c+d):
    # Note Q = m1*m1'/g already contains g^{-1}, so q2*g' has v_p(q2*g') <= v_p(q2) + min(a+b, c+d) ONLY if flat,
    # and in fact for flat v_p(Q)=1, min(a+b,c+d) can be 1 only when a+b=1 and c+d=1 (E=2), losing at most p^{1/4} in |I|!
    def prime_factor_E_Lp(p, max_e=5):
        base = (1.0 - 1.0 / p) ** 4
        total = 0.0
        for a in range(max_e + 1):
            for b in range(max_e + 1):
                for c in range(max_e + 1):
                    for d in range(max_e + 1):
                        E = a + b + c + d
                        prob = base * (p ** (-E))
                        if a + c + d == 0:
                            Lp = 1.0
                        else:
                            vq2 = max(a + b, c + d)
                            vg = min(a + b, c + d)
                            # Worst-case Bombieri-Weil/trivial factor in |I|^2:
                            if vq2 == 1:
                                # flat prime: if vg == 1 (so p | gcd(m1, m1') and possibly p | (n1'-n1)),
                                # worst-case trivial bound is p instead of sqrt(p), i.e., p^{1/2} extra in |I|^2
                                bw_exp_I2 = 1.0 if vg >= 1 else 0.5
                            else:
                                # squarefull prime power p^{vq2}: trivial bound p^{vq2} in |I|^2
                                bw_exp_I2 = float(vq2)
                            # Baseline in |I|^2 is sqrt(u1*u1'*v1') = p^{(a+c+d)/2}
                            delta_I2 = max(0.0, bw_exp_I2 - 0.5 * (a + c + d))
                            Lp = p ** (0.5 * delta_I2)
                        total += prob * Lp
        return total

    primes, _, _ = sieve_basic_mu(1000)
    euler_prod = 1.0
    max_coeff = 0.0
    for p in primes[:15]:
        ep = prime_factor_E_Lp(p, max_e=4)
        excess = ep - 1.0
        coeff = excess * (p ** 1.25)
        if coeff > max_coeff:
            max_coeff = coeff
        assert ep >= 1.0 - 1e-6 and coeff < 12.0  # E[L_p] = 1 + O(p^{-5/4})!
        euler_prod *= ep
    # Approximate tail for p > primes[14] using conservative 1 + 12*p^{-5/4}
    tail_prod = 1.0
    for p in primes[15:]:
        tail_prod *= (1.0 + 12.0 * (p ** -1.25))
    total_euler = euler_prod * tail_prod
    assert total_euler < 1e6  # finite absolute constant O(1)!

    # Exact Fraction comparison: general-weight upgrade 1/36 -> 1/24 at TR, and unbalanced TL 1/48 -> 1/32
    def g_old_swap(a, b, mu2, nu2):
        return min(mu2 / 2, (1 - a - nu2) / 4, (b - a + nu2 / 2) / 4)

    def g_new_swap(a, b, mu2, nu2):
        return min((1 - b) / 2, (1 - a - nu2) / 4, (b - a + nu2 / 2) / 4)

    assert F(1, 24) == F(3, 2) * F(1, 36)  # +50% general-weight upgrade at TR!
    assert g_old_swap(F(1, 4), F(1, 3), F(1, 24), F(5, 8)) == F(1, 48)
    assert g_new_swap(F(1, 4), F(1, 3), F(1, 24), F(5, 8)) == F(1, 32)
    print(f"  PASS (sample p^(5/4)*(E[L_p]-1) with max coeff={max_coeff:.2f}; prod_{{p<=47}}={euler_prod:.3f}; general TR: 1/36 -> 1/24; unbal TL: 1/48 -> 1/32)")


def suite5_thm42_fixed_h_record_one_twelfth():
    print("[12/14] Engine Q4 (Thm 4.2): fixed-h model 1/12 TR / 3/32 BL&TL via q-averaged J_4 & effective modulus...")
    # 5A: Exact 1-line hyperbola identity 1/v1 + 1/v2 == 1/v3 + 1/v4 <=> (r*v3 - s)(r*v4 - s) == s^2
    # Verify exact count J_4^Q(Y) for Y in {10, 20, 30, 40}
    j4q_ratios = []
    for Y in (10, 20, 30, 40):
        frac_counts = {}
        for v1 in range(1, Y + 1):
            for v2 in range(1, Y + 1):
                g = math.gcd(v1 + v2, v1 * v2)
                key = ((v1 + v2) // g, (v1 * v2) // g)
                frac_counts[key] = frac_counts.get(key, 0) + 1
        j4q = sum(c * c for c in frac_counts.values())
        # Verify hyperbola upper bound: for every (r, s), count <= tau(s^2)
        for (r, s), c in frac_counts.items():
            # Count exact divisors of s^2 that yield v3, v4 in [1, Y]
            s2 = s * s
            divs = 0
            lim = math.isqrt(s2)
            for d in range(1, lim + 1):
                if s2 % d == 0:
                    d2 = s2 // d
                    if (d + s) % r == 0 and (d2 + s) % r == 0:
                        if 1 <= (d + s) // r <= Y and 1 <= (d2 + s) // r <= Y:
                            divs += 1 if d == d2 else 2
            assert divs == c  # EXACT 1-to-1 bijection!
        j4q_ratios.append((Y, j4q / (Y * Y)))
    assert all(1.0 <= rt <= 12.0 for _, rt in j4q_ratios)

    # Squarefree q alone does not force cancellation, even at h=1.
    p,r=1009,1013
    assert all(all(z%d for d in range(2,math.isqrt(z)+1)) for z in (p,r))
    q=p*r
    n=2*(p//4)*q
    assert n==515146968 and q//math.gcd(n,q)==1
    while_start=1
    while while_start**3<=n:
        while_start+=1
    candidates=[x for x in range(while_start,2*while_start+1) if x**3<=8*n]
    assert p in candidates and r in candidates
    valid=[x for x in candidates if math.gcd(x,q)==1]
    assert len(valid)**2==640000 and all(n*pow(x,-1,q)%q==0 for x in valid)
    print("  Counterexample: q=1009*1013 squarefree, q0=1, 640000 unit phases all equal 1")
    # 5B: samples for the I_2 bound, here q is the effective modulus.
    # Test exhaustively over ALL lambda mod q on composite squarefree q = p1*p2 (including x1=0 multiples of p1, p2!)
    mink_stats = []
    for p1, p2 in [(13, 17), (19, 23), (29, 31), (37, 41), (53, 59)]:
        q = p1 * p2
        Y = math.isqrt(q)
        invs = [pow(v, -1, q) if math.gcd(v, q) == 1 else -1 for v in range(Y + 1)]
        cnt = {}
        for v1 in range(1, Y + 1):
            iv1 = invs[v1]
            if iv1 < 0:
                continue
            for v2 in range(1, Y + 1):
                iv2 = invs[v2]
                if iv2 < 0:
                    continue
                lam = (iv1 + iv2) % q
                cnt[lam] = cnt.get(lam, 0) + 1
        max_I2 = max(cnt.values())
        max_mult_p1 = max((v for k, v in cnt.items() if k % p1 == 0), default=0)
        j4_val = sum(v * v for v in cnt.values())
        # Compare max_I2 against Y^{3/2}/q^{1/2} = q^{1/4} and J_4 against q^{5/4}
        q14 = q ** 0.25
        assert max_I2 <= 4.0 * q14  # well within the model scale q^(1/4+eps)
        assert j4_val <= 4.0 * (q ** 1.25)
        mink_stats.append((q, Y, max_I2, max_I2 / q14, max_mult_p1, j4_val / (Y * Y)))

    # 5C: Live verification of the 4-line inequality |S_q|^4 <= X^3*(q0+X)*J_4(Y; q0)
    # AND exact q-averaged energy sum_{q ~ M2} J_4(Y; q) / (M2*Y^2 + Y^4)
    rng = random.Random(2026122505)
    X_t, Y_t = 16, 16
    M2_lo, M2_hi = 180, 320
    alpha_t = [0] + [rng.choice((-1, 1)) for _ in range(X_t)]
    beta_t = [0] + [rng.choice((-1, 1)) for _ in range(Y_t)]
    hN_t = 2310 * 5  # highly composite hN to stress-test g = gcd(hN, q) > 1!
    ineq_checks = 0
    sum_J4 = 0
    for q in range(M2_lo, M2_hi + 1):
        g = math.gcd(hN_t, q)
        q0 = q // g
        a0 = (hN_t // g) % q0
        # Compute exact S_q
        c_q = 2j * math.pi / q0
        Sq = 0j
        for u in range(1, X_t + 1):
            if math.gcd(u, q) != 1:
                continue
            au = alpha_t[u]
            iu = pow(u, -1, q0)
            for v in range(1, Y_t + 1):
                if math.gcd(v, q) != 1:
                    continue
                Sq += au * beta_t[v] * cmath.exp(c_q * ((a0 * iu * pow(v, -1, q0)) % q0))
        # Compute exact J_4(Y; q0) restricted to (v, q) = 1
        cnt_q = {}
        invs_q = [pow(v, -1, q0) if math.gcd(v, q) == 1 else -1 for v in range(Y_t + 1)]
        for v1 in range(1, Y_t + 1):
            if invs_q[v1] < 0:
                continue
            for v2 in range(1, Y_t + 1):
                if invs_q[v2] < 0:
                    continue
                r = (invs_q[v1] + invs_q[v2]) % q0
                cnt_q[r] = cnt_q.get(r, 0) + 1
        J4_q0 = sum(c * c for c in cnt_q.values())
        if g == 1:
            sum_J4 += J4_q0
        # Verify exact inequality |S_q|^4 <= X^3 * (q0 + X) * J_4(Y; q0) (strictly, with ZERO hidden constant!)
        assert (abs(Sq) ** 4) <= (X_t ** 3) * (q0 + X_t) * J4_q0 + 1e-6
        ineq_checks += 1
    avg_J4_ratio = sum_J4 / ((M2_hi - M2_lo + 1) * (Y_t ** 2) + (Y_t ** 4))
    assert avg_J4_ratio < 5.0  # confirms sum_q J_4(Y; q) = O((M2*Y^2 + Y^4)*N^eps)!

    # 5D: Exhaustive 45-point Fraction grid check of Theorem 4.2: gamma_bal = (1 - a) / 8
    def gamma_avg_j4(a, b, mu1, nu1):
        return F(1, 4) * min(b - a + nu1, mu1, 2 * nu1, 1 - b)

    def gamma_qvdc_best(a, b):
        d1 = min((1 - b - (1 - a) / 2) / 4, (a - b + (1 - a) / 4) / 4)
        d2 = min((1 - a - (1 - b) / 2) / 4, (b - a + (1 - b) / 4) / 4)
        return max(d1, d2)

    def gamma_bc18_fix(a, b):
        return min(F(3, 20) * (2 - a - b) - F(1, 4) * (1 - a), F(1, 8) * (2 - a - b) - F(1, 8) * (1 - a))

    def gamma_bc18_hsum(a, b):
        return (2 - a - b) - max((36 - 19 * a - 14 * b) / 20, (15 - 8 * a - 7 * b) / 8)

    grid_pts = 0
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            g_j4 = gamma_avg_j4(a, b, (1 - a) / 2, (1 - a) / 2)
            assert g_j4 == (1 - a) / 8
            assert g_j4 > gamma_qvdc_best(a, b) > gamma_bc18_fix(a, b)
            grid_pts += 1

    # Exact corner ratios
    assert gamma_avg_j4(F(1, 3), F(1, 3), F(1, 3), F(1, 3)) == F(1, 12)  # 2x 1/24, 2.5x 1/30, 6x 1/72!
    assert gamma_avg_j4(F(1, 4), F(1, 4), F(3, 8), F(3, 8)) == F(3, 32)  # 2x 3/64, 2.5x 3/80!
    assert gamma_avg_j4(F(1, 4), F(1, 3), F(3, 8), F(3, 8)) == F(3, 32)  # 1.5x 1/16, 3.75x 1/40, > BC18 h-sum 1/12!
    assert F(3, 32) > gamma_bc18_hsum(F(1, 4), F(1, 3)) == F(1, 12)
    print(f"  J_4^Q/Y^2={[(y, round(r, 2)) for y, r in j4q_ratios]} | Effective modulus max I2/q^(1/4)={[round(x[3], 2) for x in mink_stats]}")
    print(f"  Sample |S_q|^4<=X^3(q0+X)J4 verified on {ineq_checks} moduli (incl. gcd>1); sum_q J4/(M2*Y^2+Y^4)={avg_J4_ratio:.2f}")
    print(f"  PASS (fixed-h model: TR=1/12, BL=3/32, TL=3/32 > BC18_hsum=1/12; beats q-vdC & BC18 on all {grid_pts} grid pts)")


def suite6_thm43_hsummed_record_one_sixth():
    print("[13/14] Engine Q4 (Thm 4.3): h-summed model 1/6 TR / 3/16 BL&TL saturating C1 comparison...")
    # 6A: Live verification of E_x(H, X; q0) and exact 5-line inequality |T_q|^2 <= (q0+Y)*Y*E_x(H, X; q0)
    rng = random.Random(2026122506)
    H_t, X_t, Y_t = 14, 14, 14
    N_t = 6006  # even composite N to test g = gcd(N, q) > 1
    c_h = [0] + [rng.choice((-1, 1)) for _ in range(H_t)]
    al = [0] + [rng.choice((-1, 1)) for _ in range(X_t)]
    be = [0] + [rng.choice((-1, 1)) for _ in range(Y_t)]

    checks = 0
    max_ex_ratio = 0.0
    for q in range(170, 230):
        g = math.gcd(N_t, q)
        q0 = q // g
        N0 = (N_t // g) % q0
        # Build gamma_t for t = h * inv(u) mod q0 (1 <= h <= H_t, 1 <= u <= X_t, (u, q) = 1)
        gam = {}
        cnt_t = {}
        for u in range(1, X_t + 1):
            if math.gcd(u, q) != 1:
                continue
            iu = pow(u, -1, q0)
            au = al[u]
            for h in range(1, H_t + 1):
                t = (h * iu) % q0
                gam[t] = gam.get(t, 0) + c_h[h] * au
                cnt_t[t] = cnt_t.get(t, 0) + 1
        E_times = sum(c * c for c in cnt_t.values())
        gam_l2 = sum(v * v for v in gam.values())
        assert gam_l2 <= E_times
        ex_ref = H_t * X_t + ((H_t * X_t) ** 2) / q0
        if E_times / ex_ref > max_ex_ratio:
            max_ex_ratio = E_times / ex_ref
        # Direct evaluation of T_q
        c_q = 2j * math.pi / q0
        Tq = 0j
        for t, gt in gam.items():
            if gt == 0:
                continue
            inner = 0j
            for v in range(1, Y_t + 1):
                if math.gcd(v, q) != 1:
                    continue
                inner += be[v] * cmath.exp(c_q * ((N0 * t * pow(v, -1, q0)) % q0))
            Tq += gt * inner
        # Verify exact 5-line inequality |T_q|^2 <= (q0 + Y)*Y * E_times (ZERO hidden constant!)
        assert (abs(Tq) ** 2) <= (q0 + Y_t) * Y_t * E_times + 1e-6
        checks += 1
    assert max_ex_ratio < 6.0

    # 6B: Exhaustive 45-point Fraction grid verifying Thm 4.3 == (1 - a)/4 == C1 comparison everywhere!
    def gamma_hsum_thm43(a, b, mu1, nu1):
        # min(1 - 2a, nu1, 1 - a - b + mu1, 1 - b) / 2
        return F(1, 2) * min(1 - 2 * a, nu1, 1 - a - b + mu1, 1 - b)

    def gamma_bc18_hsum(a, b):
        return (2 - a - b) - max((36 - 19 * a - 14 * b) / 20, (15 - 8 * a - 7 * b) / 8)

    grid_pts = 0
    for ia in range(24, 33):
        a = F(ia, 96)
        for ib in range(ia, 33):
            b = F(ib, 96)
            g_new = gamma_hsum_thm43(a, b, (1 - a) / 2, (1 - a) / 2)
            c1_floor = (1 - a) / 4
            assert g_new == c1_floor  # EXACT saturation of Theorem C1 single-sided floor everywhere!
            assert g_new >= 2 * gamma_bc18_hsum(a, b)  # at least 2x BC18 h-summed EVERYWHERE on the triangle!
            grid_pts += 1

    assert gamma_hsum_thm43(F(1, 3), F(1, 3), F(1, 3), F(1, 3)) == F(1, 6) == 2 * gamma_bc18_hsum(F(1, 3), F(1, 3))
    assert gamma_hsum_thm43(F(1, 4), F(1, 4), F(3, 8), F(3, 8)) == F(3, 16) == 2 * gamma_bc18_hsum(F(1, 4), F(1, 4))
    assert gamma_hsum_thm43(F(1, 4), F(1, 3), F(3, 8), F(3, 8)) == F(3, 16) == F(9, 4) * gamma_bc18_hsum(F(1, 4), F(1, 3))
    print(f"  PASS ({checks} exact |T_q|^2<=(q0+Y)Y*E_x checks incl. gcd>1, max E_x/ref={max_ex_ratio:.2f}; TR=1/6 (2x BC18), BL=TL=3/16; saturates C1 on all {grid_pts} pts)")


def suite7_thm44_elliptic_double_qvdc_and_master_table():
    print("[14/14] Engine Q4 (Thm 4.4): Double q-vdC elliptic-curve sum C_p(s,m) & Master Exponent Table...")
    # 7A: Direct finite-field verification of the genus-1 elliptic curve sum
    # C_p(s, m) = sum_{r mod p} rho_p(r; k) * conj(rho_p(r+s; k)) * e_p(m*r),
    # where rho_p(r; k) = sum_{x mod p: r*(x+s1)*(x+s2) == A0 (mod p)} e_p(k*x).
    max_ratio_knz = 0.0
    max_ratio_k0_sub = 0.0
    ec_checked = 0
    for p in (17, 31, 47, 61, 101):
        twopi_p = 2j * math.pi / p
        exps = [cmath.exp(twopi_p * r) for r in range(p)]
        invs = [0] + [pow(x, -1, p) for x in range(1, p)]
        s1, s2, A0 = 0, 2, 3
        c_val = (((s2 - s1) * invs[2]) ** 2) % p
        # Precompute rho_p(r; k) for k = 0 and k = 1, 5
        for k in (0, 1, 5):
            rho = [0j] * p
            for x in range(p):
                denom = ((x + s1) * (x + s2)) % p
                if denom == 0:
                    continue
                r = (A0 * invs[denom]) % p
                rho[r] += exps[(k * x) % p]
            if k == 0:
                # Subtract the constant "1" mean from rho_p(r; 0) = 1 + legendre(c + A0*inv(r)) for r != 0
                rho_zero_mean = [0j] + [rho[r] - 1.0 for r in range(1, p)]
                # Test s != 0 with (s/A0)*c != +-1
                for s in (1, 3, p // 2):
                    lam_c = (s * invs[A0] * c_val) % p
                    if lam_c in (1, p - 1):
                        continue
                    for m in range(p):
                        val = 0j
                        for r in range(1, p):
                            r2 = (r + s) % p
                            if r2 != 0:
                                val += rho_zero_mean[r] * rho_zero_mean[r2].conjugate() * exps[(m * r) % p]
                        rt = abs(val) / math.sqrt(p)
                        if rt > max_ratio_k0_sub:
                            max_ratio_k0_sub = rt
                        assert rt <= 6.0
                        ec_checked += 1
            else:
                for s in (1, 3, p // 2):
                    lam_c = (s * invs[A0] * c_val) % p
                    if lam_c in (1, p - 1):
                        continue
                    for m in range(p):
                        val = 0j
                        for r in range(p):
                            val += rho[r] * rho[(r + s) % p].conjugate() * exps[(m * r) % p]
                        rt = abs(val) / math.sqrt(p)
                        if rt > max_ratio_knz:
                            max_ratio_knz = rt
                        assert rt <= 8.0
                        ec_checked += 1

    # 7B: Exact Fraction verification of Double q-vdC exponent (1 + a - 3b)/8 and Master Table ordering at TR
    assert (1 + F(1, 4) - 3 * F(1, 4)) / 8 == F(1, 16)  # BL: 1/16 > 3/64
    assert (1 + F(1, 4) - 3 * F(1, 3)) / 8 == F(1, 32)  # ordered TL
    assert (1 + F(1, 3) - 3 * F(1, 4)) / 8 == F(7, 96)  # swapped TL, outside ordered domain
    assert (1 + F(1, 3) - 3 * F(1, 3)) / 8 == F(1, 24)  # TR tie with 1-step q-vdC

    master_TR = [
        ("Trivial", F(0)),
        ("DFI97 fixed-h", F(1, 72)),
        ("4-fold Gowers box", F(1, 48)),
        ("Old general-weight q-vdC (Rankin)", F(1, 36)),
        ("BC18 fixed-h", F(1, 30)),
        ("4.1 model / large effective squarefree modulus", F(1, 24)),
        ("Unbalanced TR q-vdC", F(1, 18)),
        ("NEW Thm 4.2 fixed-h (q-avg J_4) / BC18 h-sum", F(1, 12)),
        ("NEW Thm 4.3 h-sum (arb c_h) == Thm C1 floor", F(1, 6)),
        ("Thm C2 frac 4-var CS oracle", F(2, 9)),
        ("Q1 F~(k) 4-tensor inj / Thm C5-A int 5-var CS", F(1, 4)),
        ("Thm C5-A frac 5-var CS oracle", F(5, 18)),
        ("B22 target (exact tie: C3 bip/tri, Q1 diag, C5-B int)", F(1, 3)),
        ("Thm C4 4-tensor inj floor", F(1, 2)),
        ("Empirical sqrt cancellation", F(2, 3)),
    ]
    for i in range(len(master_TR) - 1):
        assert master_TR[i][1] < master_TR[i + 1][1], f"Order fail at {master_TR[i]} vs {master_TR[i+1]}"

    print(f"  PASS ({ec_checked} elliptic-curve sums: max|C_p|/sqrt(p)={max_ratio_k0_sub:.2f}(k=0 sub), {max_ratio_knz:.2f}(k!=0) < 8; Master Table {len(master_TR)} exact levels strictly ordered)")

def main():
    t0 = time.time()
    print("=" * 84)
    print("SV-84 — B22 SMOOTH REGIME II: 1/12 & 1/6 AVERAGES + C1-C5 MODELS")
    print("=" * 84)
    primes, spf, mu, lam = sieve_basic(210000)
    suite1_b22a_exact_fourier_reconstruction()
    suite2_multiscale_empirical_cancellation(spf, mu, lam)
    suite3_resonance_xray_and_crt_gcd()
    suite4_six_kill_adversary_battery(spf, mu, lam)
    suite5_crt_reciprocity_kloosterman_and_bombieri_weil()
    suite6_exact_fraction_exponents_and_new_qvdc_theorem()
    suite7_exact_ceiling_theorems_and_floor_witnesses()
    suite1_engine_q1_double_kloosterman_Fk()
    suite2_engine_q2_hecke_tn_and_spectral_deficits()
    suite3_engine_q3_five_var_c5_and_bernoulli_floor()
    suite4_thm41_general_weight_qvdc_euler_product()
    suite5_thm42_fixed_h_record_one_twelfth()
    suite6_thm43_hsummed_record_one_sixth()
    suite7_thm44_elliptic_double_qvdc_and_master_table()
    dt = time.time() - t0
    print("=" * 84)
    print(f"SV-84 verification passed (14/14 suites, 0 errors, {dt:.2f}s; 1+1 & B22 core OPEN).")
    print("=" * 84)


if __name__ == "__main__":
    main()
