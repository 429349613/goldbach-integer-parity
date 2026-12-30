#!/usr/bin/env python3
"""
Finite-scale deterministic regression replay for the R4-1 (Gate 1+2 Minimax)
and R5-1 (Gate 3 Multiplicative Irreducibility Hierarchy vs. f_shadow) package (v7).

Note on epistemic scope: these five suites check finite instances, boundary
witnesses, and explicit analytic constants only; finite checks carry no
general asymptotic proof credit.

Regression coverage preserves all 41 prior closed Bundle-1, sealed-signoff, Batch-2,
Batch-5, Batch-8, Batch-12, Batch-15, and Batch-19 checks and adds exact pure-Fraction
certifications closing both Batch-23 minor findings (B23-T1-1, B23-T1-2) plus X4
rounding-marker polish:
  - B23-T1-1: Exact rational integration of the continuous SV-91 Tier I profile on
        [1/3, 1/2] certifying c_H in (1.7867838131718, 1.7867838131719) and
        alpha_* = 2/c_H - 1 in (0.1193295939085, 0.1193295939086), verifying
        c_H*(1+0.11933) > 2.00000072 > 2 while c_H*(1+0.11932) < 2.
  - B23-T1-2: Exact rational continuous-peak conductor cutoffs 359/512 (Tier I at
        u=103/256, peak 153/256 vs printed 477/800, excess 9/12800) and 711/1024
        (cond. SV-86 at u=199/512, peak 313/512 vs printed 213/352, excess 35/11264).
  - Retained B15-T2-1, B15-T2-2, B19-T2-1, Batch-12 (Residual X5, B12-T1-1, B12-T1-2),
        and Batch-8 (Residual N1, X1..X5) regression suites.

Pure Python 3.12 stdlib only; zero network, subprocess, or file-write side effects.
Run with:
  python -E -S -B -X utf8 tools/models/check_lxiaosel1_r4_1_boolean_minimax_wall.py
"""

import math
import time
from collections import defaultdict
from fractions import Fraction
from itertools import compress


# =============================================================================
# 0. Core Number-Theoretic, Model P1/P2/L & Exact FFT Primitives
# =============================================================================

def sieve_primes_spf(n: int):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0] = 0
    if n >= 1:
        is_p[1] = 0
    spf = [0] * (n + 1)
    if n >= 1:
        spf[1] = 1
    for i in range(2, n + 1):
        if is_p[i]:
            spf[i] = i
            ii = i * i
            if ii <= n:
                for j in range(ii, n + 1, i):
                    if is_p[j]:
                        is_p[j] = 0
                        spf[j] = i
    return is_p, spf


def mobius_sieve(n: int):
    mu = [1] * (n + 1)
    mu[0] = 0
    is_p = bytearray(b"\x01") * (n + 1)
    for i in range(2, n + 1):
        if is_p[i]:
            for j in range(i, n + 1, i):
                is_p[j] = 0
                mu[j] = -mu[j]
            i2 = i * i
            if i2 <= n:
                for j in range(i2, n + 1, i2):
                    mu[j] = 0
    return mu


def is_prime_power(x: int, spf) -> bool:
    if x < 2:
        return False
    p = spf[x]
    while x % p == 0:
        x //= p
    return x == 1


def omega_Omega_sqf(n: int, spf):
    om = 0
    Om = 0
    sqf = True
    x = n
    while x > 1:
        p = spf[x]
        om += 1
        cnt = 0
        while x % p == 0:
            x //= p
            Om += 1
            cnt += 1
        if cnt > 1:
            sqf = False
    return om, Om, sqf


def build_base(N: int, is_p):
    logs = [0.0] * (N + 1)
    for n in range(2, N + 1):
        logs[n] = math.log(n)
    Lam = [0.0] * (N + 1)
    w_pp = [0.0] * (N + 1)
    is_pp = bytearray(N + 1)
    primes = []
    for p in range(2, N + 1):
        if is_p[p]:
            primes.append(p)
            lp = logs[p]
            pk = p
            while pk <= N:
                is_pp[pk] = 1
                Lam[pk] = lp
                w_pp[pk] = lp
                pk *= p
    for n in range(2, N + 1):
        if not is_pp[n]:
            w_pp[n] = logs[n]
    return logs, Lam, w_pp, is_pp, primes


def eval_model(f, N: int, logs, weights=None, mode: str = "lift", allow_unit: bool = False):
    """Evaluate Model P1 ('lift') or direct weighted model ('direct'). Enforces f(1)=0 by default."""
    if not allow_unit:
        assert f[1] == 0, "Unit convention violation: f(1) must be 0"
    g = [0.0] * (N + 1)
    if mode == "lift":
        for s in range(2, N + 1):
            if f[s]:
                ls = logs[s]
                sk = s
                while sk <= N:
                    g[sk] += ls
                    sk *= s
    else:
        for d in range(1, N + 1):
            if f[d]:
                g[d] = weights[d]
    e = [-logs[n] for n in range(N + 1)]
    e[0] = 0.0
    for d in range(1, N + 1):
        gd = g[d]
        if gd != 0.0:
            for m in range(d, N + 1, d):
                e[m] += gd
    L1 = sum(abs(e[n]) for n in range(1, N + 1))
    L2_sq = sum(e[n] * e[n] for n in range(1, N + 1))
    dc = sum(e[n] for n in range(1, N + 1))
    rf = sum(f[n] * f[N - n] for n in range(1, N))
    return g, e, L1, L2_sq, dc, rf


def delta_theta_full(f, N: int, is_p, logs) -> float:
    """Exact full PNT discrepancy Delta_theta_f = sum_{n=2}^N f(n) log n - theta(N) (includes n=N)."""
    return (
        sum(logs[n] for n in range(2, N + 1) if f[n])
        - sum(logs[n] for n in range(2, N + 1) if is_p[n])
    )


def compute_mult_axioms(f, e, N: int, allow_unit: bool = False):
    """Compute I_2, I_inf, A, T_bilin. Enforces f(1)=0 unless allow_unit=True (for N=27 test)."""
    if not allow_unit:
        assert f[1] == 0, "Unit convention violation: f(1) must be 0"
    supp_ge2 = [n for n in range(2, N + 1) if f[n]]
    I2 = 0
    A = 0
    T_bilin = 0.0
    for d in supp_ge2:
        for m in range(2 * d, N + 1, d):
            T_bilin += e[m]
            if f[m]:
                A += 1
                if f[m // d]:
                    I2 += 1
    if allow_unit and f[1]:
        I_inf = sum(1 for n in range(1, N + 1) if f[n])
        return I2, I_inf, A, T_bilin
    gen = bytearray(N + 1)
    reach = bytearray(N + 1)
    for x in supp_ge2:
        reach[x] = 1
    for n in range(2, N + 1):
        if reach[n]:
            lim = N // n
            for x in supp_ge2:
                if x > lim:
                    break
                nx = n * x
                gen[nx] = 1
                reach[nx] = 1
    I_inf = sum(1 for x in supp_ge2 if gen[x])
    return I2, I_inf, A, T_bilin


def precompute_twiddles(M: int):
    tw = {}
    length = 2
    while length <= M:
        half = length >> 1
        step = 2.0 * math.pi / length
        tw[length] = [complex(math.cos(step * k), math.sin(step * k)) for k in range(half)]
        length <<= 1
    return tw


def fft_radix2(a, tw, inv: bool = False):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        half = length >> 1
        t = tw[length]
        if inv:
            t = [z.conjugate() for z in t]
        for i in range(0, n, length):
            j0 = i + half
            for k in range(half):
                ik = i + k
                jk = j0 + k
                u = a[ik]
                v = a[jk] * t[k]
                a[ik] = u + v
                a[jk] = u - v
        length <<= 1
    if inv:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n
    return a


def build_major_arc_mask(N: int, M: int):
    Q = max(2, int(math.sqrt(N) / math.log(N)))
    delta = Q / N
    mask = bytearray(M)
    for q in range(1, Q + 1):
        for a in range(q):
            if math.gcd(a, q) == 1:
                center = (a / q) * M
                rad = delta * M
                for k in range(int(math.floor(center - rad)), int(math.ceil(center + rad)) + 1):
                    mask[k % M] = 1
    return mask, Q, sum(mask) / M


def compute_arcs_parseval(e, N: int, M: int, tw, maj_mask):
    buf = [0.0j] * M
    for n in range(1, N + 1):
        buf[n] = complex(e[n], 0.0)
    ehat = fft_radix2(buf, tw, False)
    tot = sum(z.real * z.real + z.imag * z.imag for z in ehat) / M
    dc_e = (ehat[0].real * ehat[0].real + ehat[0].imag * ehat[0].imag) / M
    maj_e = sum(
        ehat[k].real * ehat[k].real + ehat[k].imag * ehat[k].imag
        for k in range(M) if maj_mask[k]
    ) / M
    return tot, dc_e, maj_e, tot - maj_e, ehat


def primitive_root_prime(q: int) -> int:
    phi = q - 1
    facs = []
    x = phi
    d = 2
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        facs.append(x)
    for g in range(2, q):
        if all(pow(g, phi // p, q) != 1 for p in facs):
            return g
    raise ValueError(f"No primitive root for q={q}")


def bluestein_dft(x):
    n = len(x)
    M = 1
    while M < 2 * n - 1:
        M <<= 1
    tw = precompute_twiddles(M)
    c = [
        complex(math.cos(math.pi * ((j * j) % (2 * n)) / n),
                math.sin(math.pi * ((j * j) % (2 * n)) / n))
        for j in range(n)
    ]
    A = [0.0j] * M
    B = [0.0j] * M
    for j in range(n):
        A[j] = x[j] * c[j]
    B[0] = c[0].conjugate()
    for j in range(1, n):
        cj = c[j].conjugate()
        B[j] = cj
        B[M - j] = cj
    fft_radix2(A, tw, False)
    fft_radix2(B, tw, False)
    C = [A[i] * B[i] for i in range(M)]
    fft_radix2(C, tw, True)
    return [C[k] * c[k] for k in range(n)]


def char_spectrum_prime(e, N: int, q: int):
    g = primitive_root_prime(q)
    res = [0.0] * q
    for n in range(1, N + 1):
        res[n % q] += e[n]
    phi = q - 1
    x = [0.0] * phi
    pw = 1
    for j in range(phi):
        x[j] = res[pw]
        pw = (pw * g) % q
    S = bluestein_dft(x)
    direct_l2 = sum(res[a] * res[a] for a in range(1, q))
    m2 = sum(z.real * z.real + z.imag * z.imag for z in S) / phi
    m4 = sum((z.real * z.real + z.imag * z.imag) ** 2 for z in S) / phi
    m2_np = sum(z.real * z.real + z.imag * z.imag for z in S[1:]) / (phi - 1) if phi > 1 else 0.0
    max_np = max((abs(z) for z in S[1:]), default=0.0)
    rel_err = abs(m2 - direct_l2) / max(direct_l2, 1e-30)
    kurt = m4 / (m2 * m2) if m2 > 1e-30 else 0.0
    return rel_err, m2, math.sqrt(m2_np), max_np, kurt


def compute_bv_delta(g, Lam, N: int, is_p):
    q0 = 3
    while N % q0 == 0 or not is_p[q0]:
        q0 += 2
    Q_bv = max(5, int(math.sqrt(N) / math.log(N)), q0)
    bv_delta = 0.0
    for q in range(2, Q_bv + 1):
        dd = [0.0] * q
        for n in range(2, N + 1):
            dv = g[n] - Lam[n]
            if dv != 0.0:
                dd[n % q] += dv
        bv_delta += max(abs(dd[a]) for a in range(q) if math.gcd(a, q) == 1)
    return Q_bv, q0, bv_delta


# =============================================================================
# 1. Exact ZFC Bounds & Constructive Adversaries
# =============================================================================

def compute_B_sp_plus(N: int, s: int, is_p, spf, logs, exclude_p_eq_s: bool = True) -> float:
    """Part 2B lower bound B_sp^+(N, s) with p != s properly excluded (Catch #6)."""
    D_lo = [p for p in range(2, N // 2 + 1) if is_p[p] and is_p[N - p]]
    ls = logs[s]
    lim = N // s
    b1 = ls
    for m in range(2, lim + 1):
        if m % s != 0:
            lm = logs[spf[m]]
            b1 += ls if ls < lm else lm
    for p in D_lo:
        if exclude_p_eq_s and p == s:
            continue
        lp = logs[p]
        if p > lim:
            b1 += lp
        elif p > s:
            b1 += lp - ls
    return b1


def compute_thm2c_bounds(N: int, is_p, spf, logs, max_pt: int = 19):
    primes_small = [p for p in range(2, min(math.isqrt(N), max_pt) + 1) if is_p[p]]
    D_lo = [p for p in range(2, N // 2 + 1) if is_p[p] and is_p[N - p]]
    D_hi = [q for q in range(N // 2, N) if is_p[q] and is_p[N - q]]
    M_minus = sum(logs[p] for p in D_lo)
    if N % 2 == 0:
        if N == 4:
            M_plus_star = logs[2]
        else:
            mid = N // 2
            M_plus_star = sum(logs[q] for q in D_hi if q > mid) + (
                (logs[mid] + logs[2]) if is_p[mid] else 0.0
            )
    else:
        M_plus_star = sum(logs[q] for q in D_hi)

    B1_plus = {}
    for s in primes_small:
        if s >= N / 2:
            continue
        B1_plus[s] = compute_B_sp_plus(N, s, is_p, spf, logs, exclude_p_eq_s=True)

    best_lb1, best_pt = M_minus, 0
    rB1 = 1e30
    for pt in primes_small:
        if pt not in B1_plus:
            break
        rB1 = min(rB1, B1_plus[pt])
        M1_pt = 0.0
        for p in D_lo:
            if N % 2 == 0 and p == N // 2:
                M1_pt += logs[p] + (logs[2] if pt >= 2 else 0.0)
            elif p <= pt:
                M1_pt += logs[N - p]
            else:
                lim_r = min(pt, N // p)
                alt1 = logs[p] + sum(logs[r] for r in primes_small if r <= lim_r)
                M1_pt += min(logs[N - p], alt1)
        v1 = min(rB1, M1_pt)
        if v1 > best_lb1:
            best_lb1, best_pt = v1, pt

    lb_log_L1 = 0.0
    for n in range(2, N + 1):
        p = spf[n]
        if p * n > N:
            continue
        x = n
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        if v % 2 == 1:
            lb_log_L1 += logs[p]
    return M_minus, M_plus_star, best_lb1, best_pt, lb_log_L1


def build_f_hi_star(N: int, is_p):
    f = [1 if (2 <= n < N and is_p[n]) else 0 for n in range(N + 1)]
    for q in range(N // 2, N):
        if f[q] and f[N - q]:
            f[q] = 0
    if N % 2 == 0 and N >= 4 and is_p[N // 2]:
        f[N] = 1
    return f


def build_f_shadow_pointwise_match(N: int, is_p):
    """
    Theorem 3A (for ALL even N >= 48):
    Maps each regular q in D_N^{>} to c_q = q - 1 inside the linear-size ambient
    admissible even-number pool U_even(N), shifting <= 2 exceptions to unused
    {6k+2} slots within distance <= 18. Chosen set C has size |D_N^{>}|.
    Matched discrepancy E obeys |E| <= (2|D_N^{>}|+72)/N.
    Full Delta_theta_f = E (N/2 not prime) or E + log 2 (N/2 prime, f(N)=1).
    """
    assert N % 2 == 0 and N >= 48
    f = [1 if (2 <= n < N and is_p[n]) else 0 for n in range(N + 1)]
    D_gt = [q for q in range(N // 2 + 1, N) if is_p[q] and is_p[N - q]]
    for q in D_gt:
        f[q] = 0
    if is_p[N // 2]:
        f[N // 2] = 0
        f[N] = 1
    C = []
    used = set()
    exc = []
    for q in D_gt:
        c = q - 1
        if c > N // 2 and c <= N - 4 and (c & (c - 1)) != 0:
            C.append(c)
            used.add(c)
        else:
            exc.append(q)
    assert len(exc) <= 2
    for q in exc:
        picked = None
        for dist in range(1, 19):
            for cand in (q - dist, q + dist):
                if (
                    N // 2 < cand <= N - 4
                    and cand % 6 == 2
                    and (cand & (cand - 1)) != 0
                    and cand not in used
                ):
                    picked = cand
                    break
            if picked is not None:
                break
        assert picked is not None, f"No local slot for exception q={q} at N={N}"
        C.append(picked)
        used.add(picked)
    for c in C:
        f[c] = 1
    return f, D_gt, C


def exact_mod210_bad_block_count(N: int):
    """Exact count of bad mod-210 blocks (containing 2^a p^b, p in {3,5,7}, a,b>=1) plus tail I_0."""
    start = N // 2 + 1
    end = N - 4
    B = (end - start + 1) // 210
    bad_full = set()
    for p in (3, 5, 7):
        pb = p
        while 2 * pb <= end:
            z = 2 * pb
            while z <= N // 2:
                z <<= 1
            if z <= end:
                blk = (z - start) // 210
                if blk < B:
                    bad_full.add(blk)
            pb *= p
    return B, len(bad_full) + 1


def build_f_shadow3_mod210_match(N: int, is_p, spf):
    """
    Theorem 3B (for ALL even N >= 80000; also works at N >= 10000; B15-T2-1):
    Mod-210 block matching of target interval (N/2, N - 3] (B full blocks + tail I_0
    of length 1..210) into the linear-size ambient admissible even-number backfill pool
    U_{210}^{(3)}(N) = {c in (N/2, N-4] : 2|c, gcd(c,105)>1, omega(c)>=3}.
    Chosen set C has size |D_N^{>}|. Attaches remainder tail I_0 to last full window.
    """
    assert N % 2 == 0 and N >= 10000
    f = [1 if (2 <= n < N and is_p[n]) else 0 for n in range(N + 1)]
    D_gt = [q for q in range(N // 2 + 1, N) if is_p[q] and is_p[N - q]]
    for q in D_gt:
        f[q] = 0
    if is_p[N // 2]:
        f[N // 2] = 0
        f[N] = 1

    start = N // 2 + 1
    pool_end = N - 4  # even backfill pool U_{210}^{(3)}(N) stays inside (N/2, N - 4]
    target_end = N - 3  # target interval (N/2, N - 3] partitioned into B full blocks + tail I_0
    n_blocks = (pool_end - start + 1) // 210
    C = []
    pairs = []
    spares_by_blk = []
    unmatched = []
    bad_full_count = 0
    q_set = set(D_gt)

    for b in range(n_blocks):
        lo = start + 210 * b
        hi = lo + 209
        qs = [q for q in range(lo, hi + 1) if q in q_set]
        us = []
        for c in range(lo if lo % 2 == 0 else lo + 1, hi + 1, 2):
            if c % 3 == 0 or c % 5 == 0 or c % 7 == 0:
                om, _, _ = omega_Omega_sqf(c, spf)
                if om >= 3:
                    us.append(c)
        if len(us) == 57:
            used_u = [False] * 57
            for q in qs:
                best_k = min((k for k in range(57) if not used_u[k]), key=lambda k: abs(us[k] - q))
                used_u[best_k] = True
                C.append(us[best_k])
                pairs.append((q, us[best_k]))
            spares_by_blk.append((b, [us[k] for k in range(57) if not used_u[k]]))
        else:
            bad_full_count += 1
            spares_by_blk.append((b, []))
            for q in qs:
                unmatched.append((b, q))
    B_bad = bad_full_count + 1
    rem_lo = start + 210 * n_blocks
    tail_len = target_end - rem_lo + 1
    assert 1 <= tail_len <= 210
    for q in range(rem_lo, target_end + 1):
        if q in q_set:
            unmatched.append((n_blocks - 1, q))
    spare_idx = [0] * n_blocks
    for b0, q in unmatched:
        found = None
        for d in range(n_blocks):
            for cand_b in (b0 - d, b0 + d):
                if 0 <= cand_b < n_blocks:
                    lst = spares_by_blk[cand_b][1]
                    if spare_idx[cand_b] < len(lst):
                        found = lst[spare_idx[cand_b]]
                        spare_idx[cand_b] += 1
                        break
            if found is not None:
                break
        assert found is not None
        C.append(found)
        pairs.append((q, found))
    assert len(C) == len(D_gt) and len(set(C)) == len(C)
    for c in C:
        f[c] = 1
    return f, D_gt, C, pairs, B_bad


def build_shadow_bv_sealed(N: int, is_p, spf, logs, min_omega: int = 2, require_sqf: bool = False):
    """[EMPIRICAL] finite-scale greedy BV-reduced shadow adversary (distinct omega(c) >= min_omega)."""
    f = build_f_hi_star(N, is_p)
    D_hi = [q for q in range(N // 2, N) if is_p[q] and is_p[N - q]]
    q0 = 3
    while N % q0 == 0 or not is_p[q0]:
        q0 += 2
    Q_bv = max(5, int(math.sqrt(N) / math.log(N)), q0)

    rough_cut = min(Q_bv, max(2, int(N ** (1.0 / 3.0))))
    while True:
        cands = []
        for c in range(N // 2 + 1, N):
            if is_p[c] or is_prime_power(c, spf) or spf[c] <= rough_cut or f[N - c] != 0:
                continue
            if min_omega > 2 or require_sqf:
                om, _, sqf = omega_Omega_sqf(c, spf)
                if om < min_omega:
                    continue
                if require_sqf and (not sqf or om != min_omega):
                    continue
            cands.append(c)
        need = [0] * q0
        have = [0] * q0
        for d in D_hi:
            need[d % q0] += 1
        for c in cands:
            have[c % q0] += 1
        if len(cands) >= len(D_hi) and (
            all(have[r] >= need[r] for r in range(1, q0)) or rough_cut <= 1
        ):
            break
        if rough_cut <= 1:
            break
        rough_cut -= 1

    moduli = list(range(2, Q_bv + 1))
    res = {q: [0.0] * q for q in moduli}
    total_def = 0.0
    for d in D_hi:
        ld = logs[d]
        total_def -= ld
        for q in moduli:
            res[q][d % q] -= ld
    buckets = defaultdict(list)
    for idx, c in enumerate(cands):
        buckets[c % q0].append(idx)
    used = bytearray(len(cands))
    logs_c = [logs[c] for c in cands]
    w_q = {q: (25.0 if q == q0 else 1.5 / (q - 1)) for q in moduli}
    w_tot = 12.0

    for d in D_hi:
        r = d % q0
        b = buckets[r] if any(not used[i] for i in buckets[r][:40]) else range(len(cands))
        best_idx = None
        best_dl = 1e30
        scanned = 0
        for idx in b:
            if used[idx]:
                continue
            c = cands[idx]
            lc = logs_c[idx]
            dl = w_tot * (2.0 * total_def * lc + lc * lc)
            for q in moduli:
                rq = res[q][c % q]
                dl += w_q[q] * (2.0 * rq * lc + lc * lc)
            if dl < best_dl:
                best_dl = dl
                best_idx = idx
            scanned += 1
            if scanned >= 140:
                break
        if best_idx is not None:
            used[best_idx] = 1
            c = cands[best_idx]
            lc = logs_c[best_idx]
            f[c] = 1
            total_def += lc
            for q in moduli:
                res[q][c % q] += lc
    return f, rough_cut


def build_f_irr_comp_aligned(N: int, is_p, logs, q_choice: int = None):
    """
    Theorem 3C (Catch #3): Level 2 exact I_inf(f) == 0 via single deleted odd prime q < N/2.
    Aligned with f[1] = 0 and f[N] = 0 ALWAYS (even when N/2 is prime).
    """
    f = [1 if (2 <= n < N and is_p[n]) else 0 for n in range(N + 1)]
    D_hi = [d for d in range(N // 2, N) if is_p[d] and is_p[N - d]]
    for d in D_hi:
        f[d] = 0
    M_plus = sum(logs[d] for d in D_hi)
    if q_choice is None:
        best_q = None
        for q in range(3, N // 4 + 1):
            if not is_p[q]:
                continue
            cnt = 0
            step = 2 * q
            start = ((N // 2) // step + 1) * step
            for c in range(start, N - 3, step):
                if (c // q) % q != 0:
                    cnt += 1
            if cnt >= len(D_hi) + 2:
                best_q = q
            else:
                if best_q is not None:
                    break
        q_choice = best_q
    assert q_choice is not None and q_choice < N // 2
    f[q_choice] = 0
    step = 2 * q_choice
    start = ((N // 2) // step + 1) * step
    cands = [c for c in range(start, N - 3, step) if (c // q_choice) % q_choice != 0]
    need = M_plus + logs[q_choice]
    acc = 0.0
    for c in cands:
        if acc + 0.5 * logs[c] >= need:
            break
        f[c] = 1
        acc += logs[c]
    return q_choice, f


def build_f_anti_core_weak(N: int, is_p):
    """Theorem 4C(i): Fixed core D0={2,3,5,7}, C0=10 semiprimes (k10 ~= +0.250246)."""
    D0 = [2, 3, 5, 7]
    C0 = [4, 6, 9, 10, 14, 15, 21, 25, 35, 49]
    f = [1 if (2 <= n < N and is_p[n]) else 0 for n in range(N + 1)]
    for q in range(N // 2, N):
        if is_p[q] and is_p[N - q]:
            f[q] = 0
    for p in D0:
        f[p] = 0
    for c in C0:
        f[c] = 1
        if N - c < N:
            f[N - c] = 0
    return f


def build_f_anti_pnt_growing_r2(N: int, is_p, logs, keep_fN_prime: bool = True):
    """
    Theorem 4A(2) exact r=2 growing-prime construction (M1 / Sealed #9 fix):
      Q = 0.5 * sqrt((N / K0') * log(2N / K0')), q1 in (Q, 6Q/5], q2 in (6Q/5, 36Q/25],
      partner primes p in P_adm subset open interval (N/(2*q1), (N-4)/q2),
      keeping f(N) = 1_P(N) (when keep_fN_prime=True; False reproduces old M1 defect).
    """
    D_hi = [q for q in range(N // 2, N) if is_p[q] and is_p[N - q]]
    Mp = sum(logs[q] for q in D_hi)
    K0p = Mp + 2.0 * logs[N]
    Q = 0.5 * math.sqrt((N / K0p) * math.log(2.0 * N / K0p))
    q1 = next(p for p in range(int(Q) + 1, int(1.2 * Q) + 1) if is_p[p])
    q2 = next(p for p in range(int(1.2 * Q) + 1, int(1.44 * Q) + 1) if is_p[p])
    lo = N // (2 * q1) + 1
    hi = (N - 5) // q2  # strictly open upper endpoint: q2 * p < N - 4
    adm = [
        p for p in range(max(lo, q2 + 1), hi + 1)
        if is_p[p] and not is_p[N - p] and not is_p[N - q1 * p] and not is_p[N - q2 * p]
    ]
    upper_inc = N if keep_fN_prime else (N - 1)
    f = [1 if (2 <= n <= upper_inc and is_p[n]) else 0 for n in range(N + 1)]
    for q in D_hi:
        f[q] = 0
    f[q1] = 0
    f[q2] = 0
    target = Mp + logs[q1] + logs[q2]
    acc = 0.0
    chosen = []
    for p in adm:
        dp = logs[q1 * p] + logs[q2 * p] - logs[p]
        if abs(acc + dp - target) < abs(acc - target):
            acc += dp
            chosen.append(p)
            if acc >= target:
                break
        else:
            break
    for p in chosen:
        f[p] = 0
        f[q1 * p] = 1
        f[q2 * p] = 1
    return Q, q1, q2, len(adm), chosen, K0p, f


def build_f_anti_pnt_nosmall(N: int, is_p, logs, qs):
    """[EMPIRICAL] Finite-scale growing-base antichain using ONLY primes >= 11 (zero primes <= 7 deleted)."""
    D_hi = [q for q in range(N // 2, N) if is_p[q] and is_p[N - q]]
    Mp = sum(logs[q] for q in D_hi)
    f = [1 if (2 <= n <= N and is_p[n]) else 0 for n in range(N + 1)]
    for q in D_hi:
        f[q] = 0
    for q in qs:
        f[q] = 0
    need = Mp + sum(logs[q] for q in qs)
    gain = 0.0
    used_c = set()
    for p in range((N - 5) // qs[0], qs[-1], -1):
        if not is_p[p] or f[p] == 0:
            continue
        adds = [
            q * p for q in qs
            if q * p < N and 2 * q * p != N and f[N - q * p] == 0 and (N - q * p) not in used_c
        ]
        adds = [c for c in adds if (N - c) not in adds]
        net = sum(logs[c] for c in adds) - logs[p]
        if net > 0.0:
            if gain + net >= need:
                sub = []
                cur = -logs[p]
                for c in adds:
                    if gain + cur + 0.5 * logs[c] < need:
                        sub.append(c)
                        cur += logs[c]
                if sub and abs(gain + cur - need) < abs(gain - need):
                    f[p] = 0
                    for c in sub:
                        f[c] = 1
                        used_c.add(c)
                    gain += cur
                break
            f[p] = 0
            for c in adds:
                f[c] = 1
                used_c.add(c)
            gain += net
    return f


def build_f_anti_pnt_empirical(N: int, is_p, logs):
    """[EMPIRICAL] Finite-scale small-prime heuristic antichain (Suite 5 comparison only; NOT asymptotic)."""
    D_hi = [q for q in range(N // 2, N) if is_p[q] and is_p[N - q]]
    M_plus = sum(logs[q] for q in D_hi)
    f_base = [1 if (2 <= n <= N and is_p[n]) else 0 for n in range(N + 1)]
    for q in D_hi:
        f_base[q] = 0
    best = (1e30, None)
    for qs in ([2, 3], [2, 3, 5], [5, 7, 11]):
        hi = N // qs[-1]
        lo = qs[-1] + 1
        if lo >= hi:
            continue
        f = f_base[:]
        for q in qs:
            f[q] = 0
        need = M_plus + sum(logs[q] for q in qs)
        gain = 0.0
        for p in range(hi, lo - 1, -1):
            if not is_p[p] or f[p] == 0:
                continue
            adds = [q * p for q in qs if q * p < N and 2 * q * p != N and f[N - q * p] == 0]
            adds = [c for c in adds if (N - c) not in adds]
            net = sum(logs[c] for c in adds) - logs[p]
            if net > 0.0:
                f[p] = 0
                for c in adds:
                    f[c] = 1
                gain += net
                if gain >= need:
                    break
        if gain >= need:
            _, _, L1, _, _, rf = eval_model(f, N, logs, mode="lift")
            if rf == 0 and L1 < best[0]:
                best = (L1, (qs, f))
    return best[1]


def compute_c_disc_bounds(limit: int = 5_000_000):
    """
    Compute Model-L rough-number series partial sum through `limit` (and 30030, plus
    (97, 5) finite truncation) with rigorous partial-summation tail bound using
    theta(t) <= t log 4 and the decreasing Euler product.
    """
    half = (limit - 1) // 2
    sieve = bytearray(b"\x01") * (half + 1)
    sieve[0] = 0
    for i in range(1, (math.isqrt(limit) - 1) // 2 + 1):
        if sieve[i]:
            p = 2 * i + 1
            sieve[(p * p) // 2 :: p] = b"\x00" * ((half - (p * p) // 2) // p + 1)

    log = math.log
    prod = 0.5
    lp2 = log(2.0)
    theta_val = lp2
    s = lp2 / 3.0 * prod
    trunc97 = lp2 * sum(1.0 / (2 ** (2 * a)) for a in range(1, 6)) * prod
    s30k = s
    p30k = prod
    for p in compress(range(1, limit + 1, 2), sieve):
        lp = log(p)
        theta_val += lp
        prod *= 1.0 - 1.0 / p
        s += lp / (p * p - 1.0) * prod
        if p <= 97:
            geo5 = sum(1.0 / (p ** (2 * a)) for a in range(1, 6))
            trunc97 += lp * geo5 * prod
        if p <= 30030:
            s30k = s
            p30k = prod

    def tail_upper_bound(X: int, P_X: float) -> float:
        return P_X * log(4.0) * (X / (X * X - 1.0) + 0.5 * log((X + 1.0) / (X - 1.0)))

    def sharper_tail_upper_bound(X: int, P_X: float, th_X: float) -> float:
        return P_X * (log(4.0) * (X / (X * X - 1.0) + 1.0 / (X - 1.0)) - th_X / (X * X - 1.0))

    return (
        trunc97,
        s30k,
        tail_upper_bound(30030, p30k),
        s,
        tail_upper_bound(limit, prod),
        sharper_tail_upper_bound(limit, prod, theta_val),
    )


# =============================================================================
# 2. Five Finite Regression Suites (Finite Checks Only)
# =============================================================================

def suite_1_bruteforce_unit_doublecount_thm2c():
    print("[SUITE 1] Brute-Force N=4..16 + Active N=30 (N3), Unit (#7), Empty-Pair (N1), #6, m1, Thm 2C & Model L (M2,m3,N6)")
    total_anti = 0
    small_n_case1_hits = 0
    for N in (4, 6, 8, 10, 12, 14, 16):
        is_p, spf = sieve_primes_spf(N)
        logs, _, _, _, _ = build_base(N, is_p)
        M_minus, M_plus_star, lb1, _, _ = compute_thm2c_bounds(N, is_p, spf, logs)
        pairs = [(a, N - a) for a in range(2, N // 2)]
        f = [0] * (N + 1)
        best_p1 = 1e9
        best_anti = 1e9
        n_anti = 0
        any_dc_nonneg = False

        def rec(idx):
            nonlocal best_p1, best_anti, n_anti, any_dc_nonneg, small_n_case1_hits
            if idx == len(pairs):
                for fNm1 in (0, 1):
                    f[N - 1] = fNm1
                    for fN in (0, 1):
                        f[N] = fN
                        _, e, L1, L2_sq, dc, rf = eval_model(f, N, logs, mode="lift")
                        assert rf == 0 and L1 + 1e-9 >= lb1
                        if L1 < best_p1:
                            best_p1 = L1
                        is_a = True
                        for d in range(2, N // 2 + 1):
                            if f[d]:
                                for m in range(2 * d, N + 1, d):
                                    if f[m]:
                                        is_a = False
                                        break
                            if not is_a:
                                break
                        if is_a:
                            n_anti += 1
                            if L1 < best_anti:
                                best_anti = L1
                            if dc >= -1e-9:
                                any_dc_nonneg = True
                            D_lo = [p for p in range(2, N // 2 + 1) if is_p[p] and not f[p]]
                            U_set = {p for p in range(2, N + 1) if is_p[p] and f[p]}
                            sig = sum(1.0 / p for p in D_lo)
                            dth = delta_theta_full(f, N, is_p, logs)
                            # Lemma 1.1: exact U/D factorization
                            for n in range(1, N + 1):
                                b, x = n, n
                                while x > 1:
                                    p = spf[x]
                                    if p in U_set:
                                        while b % p == 0:
                                            b //= p
                                    while x % p == 0:
                                        x //= p
                                assert abs(e[n] - e[b]) < 1e-12
                            # Lemma 1.2: upgraded small-prime explosion
                            if D_lo:
                                smin = D_lo[0]
                                cnt_p = (N // smin) - (N // (smin * smin))
                                assert L1 + 1e-11 >= cnt_p * logs[smin]
                                assert L2_sq + 1e-11 >= 0.5 * cnt_p * (logs[smin] ** 2)
                            # Lemma 1.3: exact coefficient-1 semiprime-PNT identity
                            rhs_s = sum(
                                min(logs[p], logs[r])
                                for p in D_lo for r in range(2, N // p + 1) if is_p[r]
                            )
                            assert L1 + dth + 1e-11 >= rhs_s
                            # Lemma 1.4: exact antichain DC-impossibility for sigma <= 1/8
                            if sig <= 0.125 + 1e-12:
                                assert dc <= -M_minus + 1e-11
                            # N3: track Case-I qualifying inputs on N <= 16 (expected 0: composites >= 25 > 16)
                            if sig <= 0.25 and D_lo:
                                K_c = sum(logs[c] for c in range(4, N + 1) if f[c] and not is_p[c])
                                if K_c > 0.0:
                                    small_n_case1_hits += 1
                return
            a, b = pairs[idx]
            for fa, fb in ((0, 0), (1, 0), (0, 1)):
                f[a], f[b] = fa, fb
                rec(idx + 1)
            f[a] = f[b] = 0

        rec(0)
        total_anti += n_anti
        assert not any_dc_nonneg
        if N == 10:
            assert abs(best_p1 - math.log(60)) < 1e-9 and best_p1 < M_plus_star - 0.1
            assert abs(best_anti - math.log(120)) < 1e-9
        else:
            assert abs(best_p1 - M_plus_star) < 1e-9
    assert total_anti == 1216 and small_n_case1_hits == 0

    # N3 Active Regression: Case-I (sigma <= 1/4, D_lo != empty, K > 0) at N=30, supp={2,3,7,11,13,25,29}
    active_branch_hits = 0
    ip30, _ = sieve_primes_spf(30)
    lg30, _, _, _, _ = build_base(30, ip30)
    supp30 = {2, 3, 7, 11, 13, 25, 29}
    f30_c1 = [1 if n in supp30 else 0 for n in range(31)]
    _, e30_c1, L1_30c1, _, _, rf30_c1 = eval_model(f30_c1, 30, lg30, mode="lift")
    _, _, A30_c1, _ = compute_mult_axioms(f30_c1, e30_c1, 30)
    Dlo_30 = [p for p in range(2, 16) if ip30[p] and not f30_c1[p]]
    sig_30 = sum(1.0 / p for p in Dlo_30)
    K_30 = sum(lg30[c] for c in range(4, 31) if f30_c1[c] and not ip30[c])
    assert rf30_c1 == 0 and A30_c1 == 0 and Dlo_30 == [5] and sig_30 <= 0.25 and abs(K_30 - 2.0 * lg30[5]) < 1e-12
    if sig_30 <= 0.25 and Dlo_30 and K_30 > 0.0:
        active_branch_hits += 1
        rhs_30_c1 = math.sqrt(30.0 * K_30 * lg30[Dlo_30[0]]) / (2.0 * math.sqrt(2.0))
        assert abs(rhs_30_c1 - math.sqrt(7.5) * lg30[5]) < 1e-12
        assert abs(L1_30c1 - (5.0 * lg30[5] + math.log(17 * 19 * 23))) < 1e-12
        assert L1_30c1 > rhs_30_c1
    assert active_branch_hits >= 1

    # m1 Regression (Part 1): Lemma 1.1 requires r_f=0 for DC <= -M_-(D_N); primes at N=10 witness
    ip10, _ = sieve_primes_spf(10)
    lg10, _, _, _, _ = build_base(10, ip10)
    f10_p = [1 if ip10[n] else 0 for n in range(11)]
    _, e10_p, L1_10p, _, dc_10p, rf_10p = eval_model(f10_p, 10, lg10, mode="lift")
    _, _, A_10p, _ = compute_mult_axioms(f10_p, e10_p, 10)
    M_minus_10 = lg10[3] + lg10[5]  # D_10^- = {3, 5}
    assert A_10p == 0 and rf_10p == 3 and L1_10p < 1e-12 and abs(dc_10p) < 1e-12 and dc_10p > -M_minus_10
    print(f"  [N3,m1] 7 even N=4..16 ({total_anti} antichains, 4 lemmas, N=10 ex., N<=16 Case-I hits={small_n_case1_hits}); "
          f"active N=30 (hits={active_branch_hits}): L1={L1_30c1:.6f}>sqrt(7.5)log5={rhs_30_c1:.6f}; Lem 1.1 N=10 rf={rf_10p} OK")

    # Catch #7 + N1 Regression: Unit convention witness at N=27 + Empty-pair scope controls
    ip27, _ = sieve_primes_spf(27)
    lg27, _, _, _, _ = build_base(27, ip27)
    f27_unit = [1 if (n == 1 or (2 <= n < 27 and ip27[n])) else 0 for n in range(28)]
    _, e27u, L1_27u, _, dc_27u, rf_27u = eval_model(f27_unit, 27, lg27, mode="lift", allow_unit=True)
    I2_27u, Iinf_27u, A_27u, _ = compute_mult_axioms(f27_unit, e27u, 27, allow_unit=True)
    assert rf_27u == 0 and L1_27u < 1e-12 and abs(dc_27u) < 1e-12 and A_27u == 0 and Iinf_27u == 10
    for N in (27, 35, 10001):
        is_p, _ = sieve_primes_spf(N)
        logs, _, _, _, _ = build_base(N, is_p)
        D_N = [p for p in range(2, N - 1) if is_p[p] and is_p[N - p]]
        assert D_N == []
        fP = [1 if (2 <= n <= N and is_p[n]) else 0 for n in range(N + 1)]
        _, eP, L1, _, dc, rf = eval_model(fP, N, logs, mode="lift")
        assert rf == 0 and L1 < 1e-11 and abs(dc) < 1e-11
        if N == 27:
            I2_27, Iinf_27, A_27, _ = compute_mult_axioms(fP, eP, 27)
            dth_27 = delta_theta_full(fP, 27, is_p, logs)
            assert I2_27 == 0 and Iinf_27 == 0 and A_27 == 0 and abs(dth_27) < 1e-12
            # N1 Counterexample 1: Model L at N=27 (D_27=empty) does NOT collapse to 0
            _, _, L1_27_log, _, _, _ = eval_model(fP, 27, logs, weights=logs, mode="direct")
            assert abs(L1_27_log - 12.935359) < 1e-5
            for f2 in (0, 1):
                for f4 in (0, 1):
                    e2 = (f2 - 1) * logs[2]
                    e4 = (f2 + 2 * f4 - 2) * logs[2]
                    assert abs(e2) + abs(e4) >= logs[2] - 1e-12
        if N == 10001:
            # N1 Counterexample 2: Model P1 at N=10001 (D_10001=empty) deleting 7 primes + 10 core semiprimes
            f_n1 = fP[:]
            for p_rem in (2, 3, 5, 7, 9949, 9967, 9973):
                assert is_p[p_rem]
                f_n1[p_rem] = 0
            for c_add in (4, 6, 9, 10, 14, 15, 21, 25, 35, 49):
                f_n1[c_add] = 1
            _, _, L1_n1, _, dc_n1, rf_n1 = eval_model(f_n1, 10001, logs, mode="lift")
            A_n1 = sum(1 for d in range(2, 10001 // 2 + 1) if f_n1[d] for m in range(2 * d, 10002, d) if f_n1[m])
            dth_n1 = delta_theta_full(f_n1, 10001, is_p, logs)
            lem12_n1 = (10001 // 2 - 10001 // 4) * logs[2]
            assert rf_n1 == 0 and A_n1 == 0
            assert abs(dth_n1 - (-6.231469)) < 1e-5 and abs(dc_n1 - 2454.392200) < 1e-5 and dc_n1 > 0.0
            assert abs(lem12_n1 - 1732.867951) < 1e-5 and L1_n1 >= lem12_n1

    # Residual N1 Boundary Witness: N = 959 = 7 * 137 in Model P2 taking indicator of ALL prime powers
    ip959, spf959 = sieve_primes_spf(959)
    lg959, Lam959, wpp959, is_pp959, _ = build_base(959, ip959)
    assert 959 == 7 * 137 and ip959[7] and ip959[137]
    D_959 = [p for p in range(2, 958) if ip959[p] and ip959[959 - p]]
    assert D_959 == []
    even_pps_959 = [n for n in range(2, 960, 2) if is_pp959[n]]
    assert even_pps_959 == [1 << k for k in range(1, 10)]
    comps_959 = [959 - n for n in even_pps_959]
    assert comps_959 == [957, 955, 951, 943, 927, 895, 831, 703, 447]
    for c_v in comps_959:
        assert not is_pp959[c_v] and omega_Omega_sqf(c_v, spf959)[0] >= 2
    f959_pp = [1 if is_pp959[n] else 0 for n in range(960)]
    g959_pp, e959_pp, L1_959_pp, _, dc_959_pp, rf_959_pp = eval_model(f959_pp, 959, lg959, weights=wpp959, mode="direct")
    assert rf_959_pp == 0 and L1_959_pp < 1e-12 and abs(dc_959_pp) < 1e-12
    assert all(abs(g959_pp[n] - Lam959[n]) < 1e-12 and abs(e959_pp[n]) < 1e-12 for n in range(1, 960))
    print(f"  [CATCH #7,N1] N=27 f(1)=1 I_inf={Iinf_27u} -> f(1)=0; D_27=empty Model L pair(2,4)>=log2 (prime={L1_27_log:.4f}); "
          f"D_10001=empty core: r=A=0, dTh={dth_n1:.6f}, DC=+{dc_n1:.4f}, L1={L1_n1:.2f}>=Lem12={lem12_n1:.4f}; "
          f"N=959=7*137 P2 all-pp: rf=0, g^pp=Lambda, e=0 OK")

    # Catch #6 Regression: N=12, s=5 double-count witness in Part 2B
    ip12, spf12 = sieve_primes_spf(12)
    lg12, _, _, _, _ = build_base(12, ip12)
    f12 = [1 if n in (2, 3, 7, 11) else 0 for n in range(13)]
    _, _, L1_12, _, _, rf_12 = eval_model(f12, 12, lg12, mode="lift")
    b_buggy = compute_B_sp_plus(12, 5, ip12, spf12, lg12, exclude_p_eq_s=False)
    b_fixed = compute_B_sp_plus(12, 5, ip12, spf12, lg12, exclude_p_eq_s=True)
    assert rf_12 == 0 and abs(L1_12 - 2.0 * lg12[5]) < 1e-12
    assert abs(b_buggy - (2.0 * lg12[5] + lg12[2])) < 1e-12 and b_buggy > L1_12
    assert abs(b_fixed - (lg12[5] + lg12[2])) < 1e-12 and b_fixed <= L1_12 + 1e-12
    print(f"  [CATCH #6] N=12,s=5: rf=0, L1=2log5={L1_12:.6f}, old={b_buggy:.6f}>L1, fixed={b_fixed:.6f}<=L1 OK")

    # m3 Regression (Part 1): N=8 edge case where removing N-4 removes 4 itself; bound starts at even N>=10
    ip8, _ = sieve_primes_spf(8)
    lg8, _, _, _, _ = build_base(8, ip8)
    fP8 = [1 if ip8[n] else 0 for n in range(9)]
    _, _, L1_p8, _, _, _ = eval_model(fP8, 8, lg8, weights=lg8, mode="direct")
    f4_8 = build_f_hi_star(8, ip8)
    f4_8[4] = 1
    f4_8[8 - 4] = 0  # removes 4 itself!
    _, _, L1_48, _, _, rf4_8 = eval_model(f4_8, 8, lg8, weights=lg8, mode="direct")
    assert rf4_8 == 0 and f4_8[4] == 0 and abs((L1_48 - L1_p8) - math.log(5)) < 1e-12
    # Confirm Thm 1(3) bound holds at even N=10 (first even N where N-4 != 4)
    _, M_star_10, _, _, _ = compute_thm2c_bounds(10, ip10, sieve_primes_spf(10)[1], lg10)
    _, _, L1_p10_log, _, _, _ = eval_model(f10_p, 10, lg10, weights=lg10, mode="direct")
    f4_10 = build_f_hi_star(10, ip10)
    f4_10[4] = 1
    f4_10[10 - 4] = 0
    _, _, L1_410_log, _, _, rf4_10 = eval_model(f4_10, 10, lg10, weights=lg10, mode="direct")
    assert rf4_10 == 0 and f4_10[4] == 1 and L1_410_log <= L1_p10_log - 2.0 * lg10[2] * (10 // 8) + M_star_10 + 1e-12

    # M2 + N6 + X4 Regression: Model-L series c_disc ~= 0.204223 (<= 5e6 partial sum + tail_upper_bound < 2.02e-8)
    c_disc_trunc, c_disc_30k, tail_ub_30k, c_disc_5m, tail_ub_5m, sharper_ub_5m = compute_c_disc_bounds(5_000_000)
    assert abs(c_disc_trunc - 0.2031047062) < 1e-9
    assert abs(c_disc_30k - 0.204221164615) < 1e-10 and tail_ub_30k < 5.03e-6
    assert abs(c_disc_5m - 0.204222820208) < 1e-11 and tail_ub_5m < 2.02e-8 and sharper_ub_5m < 1.291e-8
    assert 0.20422282 < c_disc_5m < c_disc_5m + sharper_ub_5m < c_disc_5m + tail_ub_5m < 0.20422285

    # Model P1 Thm 2C exact minimax certification + Model L finite scope (m3) across N=100..30030
    rows = []
    diffs_L = {}
    for N in (100, 500, 1000, 2000, 10000, 30030):
        is_p, spf = sieve_primes_spf(N)
        logs, _, _, _, _ = build_base(N, is_p)
        _, M_star, lb1, pt1, lb_log = compute_thm2c_bounds(N, is_p, spf, logs, max_pt=13)
        f_hi = build_f_hi_star(N, is_p)
        _, _, L1_hi, _, _, rf = eval_model(f_hi, N, logs, mode="lift")
        assert rf == 0 and abs(lb1 - M_star) < 1e-8 and abs(L1_hi - M_star) < 1e-8
        fP = [1 if is_p[n] else 0 for n in range(N + 1)]
        _, _, L1_p_log, _, _, _ = eval_model(fP, N, logs, weights=logs, mode="direct")
        f4 = f_hi[:]
        f4[4] = 1
        f4[N - 4] = 0
        _, _, L1_4_log, _, _, rf4 = eval_model(f4, N, logs, weights=logs, mode="direct")
        assert rf4 == 0 and f4[4] == 1 and L1_p_log >= lb_log - 1e-8 and L1_4_log >= lb_log - 1e-8
        rhs_84 = L1_p_log - 2.0 * logs[2] * (N // 8) + M_star
        assert L1_4_log <= rhs_84 + 1e-8
        diff_L = L1_4_log - L1_p_log
        diffs_L[N] = diff_L
        if N in (500, 1000, 2000, 10000):
            assert diff_L < 0.0
        else:
            assert diff_L > 0.0
        rows.append(f"N={N}:M*={M_star:.1f}(pt={pt1},r=1.000000)")
    assert abs(diffs_L[100] - 6.384576134853) < 1e-6
    assert abs(diffs_L[30030] - 2878.138691526) < 1e-4
    print("  Thm 2C: " + "; ".join(rows) + " OK")
    print(f"  [M2,m3,N6,X4] c_disc(<=5e6)~={c_disc_5m:.12f} (tail_upper_bound~={tail_ub_5m:.4e}<2.02e-8, sharper_ub~={sharper_ub_5m:.4e}<1.291e-8, ~=0.204223; trunc97~={c_disc_trunc:.6f}); "
          f"N=8 removes 4 (+{L1_48-L1_p8:.4f}); Model L d(100)={diffs_L[100]:+.6f}, d(30030)={diffs_L[30030]:+.6f} OK")


def suite_2_catch1_midpoint_p2_6p_n50():
    print("[SUITE 2] CATCH #1 (N=146 Midpoint & Norm Eq. N1), X2, X5 (N=68 t=2), #8/Std (N=50), X1 (N=12 P2) & 6p L2")
    N = 10000
    is_p, _ = sieve_primes_spf(N)
    logs, _, _, _, _ = build_base(N, is_p)
    D_gt = [q for q in range(N // 2 + 1, N) if is_p[q] and is_p[N - q]]
    C_codex = []
    for c in range(N // 2 + 2, N - 2, 2):
        if (c & (c - 1)) == 0:
            continue
        C_codex.append(c)
        if len(C_codex) == len(D_gt):
            break
    delta_codex = sum(logs[c] for c in C_codex) - sum(logs[q] for q in D_gt)
    assert len(D_gt) == 127 and C_codex == list(range(5002, 5255, 2))
    assert abs(delta_codex - (-50.000851)) < 1e-5
    print(f"  CATCH-1-1/X2 N=10000 arbitrary C={{5002,5004,...,5254}} (t={len(C_codex)} even): E=dTheta={delta_codex:.6f} OK")

    ip_500, _ = sieve_primes_spf(500)
    lg_500, Lam_500, _, _, _ = build_base(500, ip_500)
    max_E_small = 0.0
    n_prime_mid = 0
    n_nonprime_mid = 0
    for Ns in range(48, 500, 2):
        fm, Dg, Cm = build_f_shadow_pointwise_match(Ns, ip_500)
        gm, em, L1m, L2m, dcm, rfm = eval_model(fm, Ns, lg_500, mode="lift")
        M_gt = sum(lg_500[q] for q in Dg)
        M2_gt = sum(lg_500[q] ** 2 for q in Dg)
        E_match = sum(lg_500[c] for c in Cm) - M_gt
        full_dth = delta_theta_full(fm, Ns, ip_500, lg_500)
        bnd = (2 * len(Dg) + 72) / Ns
        assert rfm == 0 and abs(E_match) <= bnd + 1e-12
        if not ip_500[Ns // 2]:
            n_nonprime_mid += 1
            delta_L1 = sum(abs(gm[n] - Lam_500[n]) for n in range(1, Ns + 1))
            assert all(abs(em[n]) < 1e-12 for n in range(1, Ns // 2 + 1))
            assert abs(L1m - delta_L1) < 1e-10  # N1: norm equality without 0/0 division
            assert abs(full_dth - E_match) < 1e-12
            assert abs(dcm - E_match) < 1e-10
            assert abs(L1m - (2 * M_gt + E_match)) < 1e-10
            assert abs(L2m - 2 * M2_gt) <= 2 * lg_500[Ns] * bnd + 1e-10
        else:
            n_prime_mid += 1
            p_mid = Ns // 2
            assert all(abs(em[n]) < 1e-12 for n in range(1, p_mid))
            assert abs(em[p_mid] - (-lg_500[p_mid])) < 1e-12
            assert abs(em[Ns] - lg_500[2]) < 1e-12
            assert abs(full_dth - (E_match + lg_500[2])) < 1e-12
            assert abs(dcm - (E_match - lg_500[p_mid] + lg_500[2])) < 1e-10
            assert abs(L1m - (2 * M_gt + E_match + lg_500[Ns])) < 1e-10
            if Ns == 146:
                assert len(Dg) == 5 and abs(E_match - (-0.04683728330831727)) < 1e-12
                assert abs(full_dth - 0.6463098972516264) < 1e-12 and full_dth > 82.0 / 146.0
                e146_val, dth146_val, dc146_val = E_match, full_dth, dcm
        max_E_small = max(max_E_small, abs(E_match))

    large_msgs = []
    for Nl in (1000, 2000, 10000, 30030, 80000):
        ip_l, _ = sieve_primes_spf(Nl)
        assert not ip_l[Nl // 2]
        lg_l, Lam_l, _, _, _ = build_base(Nl, ip_l)
        fm, Dg, Cm = build_f_shadow_pointwise_match(Nl, ip_l)
        gm, em, L1m, L2m, dcm, rfm = eval_model(fm, Nl, lg_l, mode="lift")
        delta_L1 = sum(abs(gm[n] - Lam_l[n]) for n in range(1, Nl + 1))
        M_gt = sum(lg_l[q] for q in Dg)
        M2_gt = sum(lg_l[q] ** 2 for q in Dg)
        E_match = sum(lg_l[c] for c in Cm) - M_gt
        full_dth = delta_theta_full(fm, Nl, ip_l, lg_l)
        bnd = (2 * len(Dg) + 72) / Nl
        refl = sum(em[m] * em[Nl - m] for m in range(1, Nl))
        assert rfm == 0 and abs(E_match) <= bnd + 1e-12 and abs(refl) < 1e-10
        assert abs(L1m - delta_L1) < 1e-9
        assert abs(full_dth - E_match) < 1e-10 and abs(dcm - E_match) < 1e-9
        assert abs(L1m - (2 * M_gt + E_match)) < 1e-9
        assert abs(L2m - 2 * M2_gt) <= 2 * lg_l[Nl] * bnd + 1e-9
        large_msgs.append(f"N={Nl}:|E|={abs(E_match):.4f}<={bnd:.4f}")
    print(f"  [CATCH #1,N1] N=146(2*73): E={e146_val:.7f}, full_dTh={dth146_val:.7f}>82/146, DC={dc146_val:.4f}; "
          f"all N=48..498 ({n_nonprime_mid} nonprime + {n_prime_mid} prime mid, max|E|={max_E_small:.4f}) OK")
    print("    Thm 3A nonprime large: " + "; ".join(large_msgs))

    # N1: verify norm equality when both norms vanish (0 == 0, no 0/0 division) and empty sliding-window t=0 trivial case
    g0_27, _, L1_0_27, _, _, rf_0_27 = eval_model([1 if (2 <= n <= 27 and ip_500[n]) else 0 for n in range(28)], 27, lg_500, mode="lift")
    delta_L1_0_27 = sum(abs(g0_27[n] - Lam_500[n]) for n in range(1, 28))
    assert rf_0_27 == 0 and L1_0_27 < 1e-12 and delta_L1_0_27 < 1e-12 and abs(L1_0_27 - delta_L1_0_27) < 1e-12

    def sliding_window_best(U_ev, D_gt, lg_arr):
        t_len = len(D_gt)
        if t_len == 0:
            return 0.0, []  # N1: empty-window trivial case
        T_s = sum(lg_arr[q] for q in D_gt)
        pref = [0.0]
        for c in U_ev:
            pref.append(pref[-1] + lg_arr[c])
        best_j = min(range(len(U_ev) - t_len + 1), key=lambda j: abs((pref[j + t_len] - pref[j]) - T_s))
        return abs((pref[best_j + t_len] - pref[best_j]) - T_s), U_ev[best_j : best_j + t_len]

    # Residual X5 + B12-T1-1: explicit N=68 (t=2 < 4), direct third-slot check at N=72 (excluded 64, slots 68,66,62),
    # corrected piecewise upper-edge complement bounds across all 222 scales, and true global max across all 222 scales.
    assert sliding_window_best([32, 34, 36], [], lg_500) == (0.0, [])
    sw_max = -1.0
    sw_max_N = 0
    sw_max_t = 0
    sw_max_win = []
    max_lo_disp = 0
    max_hi_disp = 0
    seen_cases = set()
    sw_scales = list(range(60, 500, 2)) + [1000, 10000]
    assert len(sw_scales) == 222
    for Nsw in sw_scales:
        if Nsw <= 500:
            ipw, lgw = ip_500, lg_500
        else:
            ipw, _ = sieve_primes_spf(Nsw)
            lgw = [0.0] + [math.log(n) for n in range(1, Nsw + 1)]
        Dw = [q for q in range(Nsw // 2 + 1, Nsw) if ipw[q] and ipw[Nsw - q]]
        U_ev = [c for c in range(Nsw // 2 + 1, Nsw - 3) if c % 2 == 0 and (c & (c - 1)) != 0]
        t_sw = len(Dw)
        del_pows = [c for c in range(Nsw // 2 + 1, Nsw - 3) if c % 2 == 0 and (c & (c - 1)) == 0]
        assert len(del_pows) <= 1
        del_pow2 = del_pows[0] if del_pows else None
        if Nsw == 68:
            assert Dw == [37, 61] and t_sw == 2 < 4
        if Nsw == 72:
            assert Dw == [41, 43, 53, 59, 61, 67] and del_pow2 == 64
            assert U_ev[-1] == 68 and U_ev[-2] == 66 and U_ev[-3] == 62
            assert 72 - 62 == 10 > 2 * 3 + 2 and 72 - 62 == 2 * 3 + 4
        if t_sw >= 1:
            lo_disp = sum(max(0, U_ev[i] - Dw[i]) for i in range(min(4, t_sw)))
            hi_disp = sum(max(0, Dw[t_sw - 1 - i] - U_ev[len(U_ev) - 1 - i]) for i in range(min(5, t_sw)))
            ps = [Nsw - q for q in reversed(Dw)]
            for idx1 in range(6, t_sw + 1):
                assert ps[idx1 - 1] >= 2 * idx1 + 5
            if del_pow2 is None or del_pow2 <= Nsw - 8:
                seen_cases.add("le_N_minus_8_or_none")
                for idx1 in range(1, min(len(U_ev), t_sw) + 1):
                    ub_c = (2 * idx1 + 2) if idx1 <= 2 else (2 * idx1 + 4)
                    assert Nsw - U_ev[-idx1] <= ub_c
                assert hi_disp <= 7
            elif del_pow2 == Nsw - 4:
                for idx1 in range(1, min(len(U_ev), t_sw) + 1):
                    assert Nsw - U_ev[-idx1] == 2 * idx1 + 4
                if Nsw % 3 == 0:
                    seen_cases.add("N_minus_4_mod3_0")
                    assert 3 not in ps and hi_disp <= 2
                else:
                    seen_cases.add("N_minus_4_mod3_2")
                    assert Nsw % 3 == 2 and 5 not in ps and hi_disp <= 4
            else:
                assert del_pow2 == Nsw - 6
                assert Nsw - U_ev[-1] == 4
                for idx1 in range(2, min(len(U_ev), t_sw) + 1):
                    assert Nsw - U_ev[-idx1] == 2 * idx1 + 4
                if Nsw % 3 == 1:
                    seen_cases.add("N_minus_6_mod3_1")
                    assert 7 not in ps and hi_disp <= 4
                else:
                    seen_cases.add("N_minus_6_mod3_2")
                    assert Nsw % 3 == 2 and 5 not in ps and hi_disp <= 2
            assert lo_disp <= 8 and hi_disp <= 8
            max_lo_disp = max(max_lo_disp, lo_disp)
            max_hi_disp = max(max_hi_disp, hi_disp)
            S_W0 = sum(lgw[c] for c in U_ev[:t_sw])
            S_Wlast = sum(lgw[c] for c in U_ev[-t_sw:])
            M_gt_sw = sum(lgw[q] for q in Dw)
            assert S_W0 - M_gt_sw <= 16.0 / Nsw + 1e-12
            assert M_gt_sw - S_Wlast <= 16.0 / Nsw + 1e-12
        best_err, best_win = sliding_window_best(U_ev, Dw, lgw)
        assert best_err <= 0.5 * math.log(2) + 1e-12
        if best_err > sw_max:
            sw_max = best_err
            sw_max_N = Nsw
            sw_max_t = t_sw
            sw_max_win = best_win
    assert len(seen_cases) == 5
    D84_exact = [q for q in range(43, 84) if ip_500[q] and ip_500[84 - q]]
    assert sw_max_N == 84 and sw_max_t == 8 and sw_max_win == [54, 56, 58, 60, 62, 66, 68, 70]
    assert math.prod(sw_max_win) == 204976280678400 and math.prod(D84_exact) == 179248331148767
    assert abs(sw_max - math.log(204976280678400 / 179248331148767)) < 1e-12
    assert abs(sw_max - 0.1341220991881782) < 1e-12
    print(f"  Thm 3A(2) Sliding-Window (222 scales; X5 N=68,72 piecewise OK): max_disp=({max_lo_disp},{max_hi_disp})<=8, max|E|={sw_max:.6f} (N={sw_max_N},t={sw_max_t}) < (log 2)/2 OK")

    # Catch #8 + Standards Clarification: N=50 3A I2, deleted q=47, undeleted q=41, AND arbitrary extra deletion q=41
    ip50, _ = sieve_primes_spf(50)
    lg50, _, _, _, _ = build_base(50, ip50)
    f50, D50, C50 = build_f_shadow_pointwise_match(50, ip50)
    _, e50, _, L2_50, _, rf50 = eval_model(f50, 50, lg50, mode="lift")
    I2_50, _, _, _ = compute_mult_axioms(f50, e50, 50)
    assert rf50 == 0 and 46 in C50 and f50[2] == 1 and f50[23] == 1 and I2_50 == 2
    rel47, m2_47, _, _, _ = char_spectrum_prime(e50, 50, 47)
    rel41, m2_41, _, _, _ = char_spectrum_prime(e50, 50, 41)
    assert rel47 < 1e-12 and rel41 < 1e-12
    assert abs(e50[47] - (-lg50[47])) < 1e-12 and abs(m2_47 - (L2_50 - lg50[47] ** 2)) < 1e-10
    assert abs(e50[41]) < 1e-12 and abs(m2_41 - L2_50) < 1e-10
    frac47 = m2_47 / L2_50
    assert frac47 < 0.87
    # Standards clarification witness: additionally delete q=41 (41 not in D_50^>)
    assert 41 not in D50
    f50_d41 = f50[:]
    f50_d41[41] = 0
    _, e50_d41, _, L2_50_d41, _, rf50_d41 = eval_model(f50_d41, 50, lg50, mode="lift")
    assert rf50_d41 == 0 and all(abs(e50_d41[n]) < 1e-12 for n in range(1, 26))
    rel41_d, m2_41_d, _, _, _ = char_spectrum_prime(e50_d41, 50, 41)
    assert rel41_d < 1e-12 and abs(e50_d41[41] - (-lg50[41])) < 1e-12
    assert abs(m2_41_d - (L2_50_d41 - lg50[41] ** 2)) < 1e-10 and m2_41_d < L2_50_d41
    frac41_d = m2_41_d / L2_50_d41
    print(f"  [CATCH #8,Std] N=50 3A: 46=2*23->I2={I2_50}; q=47:{100*frac47:.2f}%, q=41:{100*m2_41/L2_50:.2f}%; "
          f"extra del41 (notin D_50^>): e(41)=-log41, M2/L2^2={100*frac41_d:.2f}% OK")

    ip30, _ = sieve_primes_spf(30)
    lg30, _, wpp30, _, _ = build_base(30, ip30)
    f30_p = [1 if (2 <= n < 30 and ip30[n]) else 0 for n in range(31)]
    for q in (17, 19, 23):
        f30_p[q] = 0
    for c in (18, 20, 24):
        f30_p[c] = 1
    _, e30_p2, _, _, _, rf30 = eval_model(f30_p, 30, lg30, weights=wpp30, mode="direct")
    assert rf30 == 0 and abs(e30_p2[4] - (-math.log(2))) < 1e-12

    # X1 Witness: N = 12, supp = {2, 3, 5, 11, 12} in Model P2 (lower half primes only, all proper prime powers absent,
    # rf = 0, e(4) = -log 2 != 0, yet global norms ||delta||_1 == ||e||_1 == log 1008 via cancellation at 8 vs 12)
    ip12_x1, _ = sieve_primes_spf(12)
    lg12_x1, Lam12_x1, wpp12_x1, _, _ = build_base(12, ip12_x1)
    f12_x1 = [1 if n in (2, 3, 5, 11, 12) else 0 for n in range(13)]
    assert [n for n in range(1, 7) if f12_x1[n]] == [2, 3, 5]
    g12_x1, e12_x1, L1_12_x1, _, _, rf12_x1 = eval_model(f12_x1, 12, lg12_x1, weights=wpp12_x1, mode="direct")
    delta12_x1 = [g12_x1[n] - Lam12_x1[n] for n in range(13)]
    delta_L1_12_x1 = sum(abs(delta12_x1[n]) for n in range(1, 13))
    assert rf12_x1 == 0 and abs(e12_x1[4] - (-math.log(2))) < 1e-12
    for coord, exp_d, exp_e in ((4, 0.5, 0.5), (7, 1.0 / 7.0, 1.0 / 7.0), (8, 0.5, 0.25), (9, 1.0 / 3.0, 1.0 / 3.0), (12, 12.0, 6.0)):
        assert abs(math.exp(delta12_x1[coord]) - exp_d) < 1e-12
        assert abs(math.exp(e12_x1[coord]) - exp_e) < 1e-12
    assert abs(delta_L1_12_x1 - math.log(1008)) < 1e-12 and abs(L1_12_x1 - math.log(1008)) < 1e-12
    assert f"{math.log(1008):.10f}" == "6.9157234486" and f"{math.log(1008):.9f}" == "6.915723449"

    for Nc, pc in ((100, 11), (500, 47)):
        ipc, _ = sieve_primes_spf(Nc)
        lgc, _, _, _, _ = build_base(Nc, ipc)
        lb_4 = 2.0 * lgc[pc] ** 2 + lgc[2] ** 2
        for f2p in (0, 1):
            for f3p in (0, 1):
                fc = [1 if (2 <= n < Nc and ipc[n]) else 0 for n in range(Nc + 1)]
                fc[pc] = 0
                fc[2 * pc] = f2p
                fc[3 * pc] = f3p
                _, ec, _, _, _, _ = eval_model(fc, Nc, lgc, mode="lift")
                assert ec[pc] ** 2 + ec[2 * pc] ** 2 + ec[3 * pc] ** 2 + ec[6 * pc] ** 2 >= lb_4 - 1e-12
    print(f"  CATCH-1-2/X1 P2 e30(4)={e30_p2[4]:.9f}==-log2 & N=12 {{2,3,5,11,12}} ||d||1=||e||1=log1008={L1_12_x1:.6f}; 6p L2 OK")


def suite_3_catch2_blocks_catch5_omega3():
    print("[SUITE 3] CATCH #2 (Mod-210 Blocks to 10^11), CATCH-1-5 & N4 (N=30 f(4)=0, prime N=103, Thm 3B, Sqf)")
    ip30, spf30 = sieve_primes_spf(30)
    lg30, _, _, _, _ = build_base(30, ip30)
    D30, C30 = [17, 19, 23], [18, 20, 24]
    f30 = [1 if (2 <= n < 30 and ip30[n] and n not in D30) else 0 for n in range(31)]
    for c in C30:
        f30[c] = 1
        om, Om, _ = omega_Omega_sqf(c, spf30)
        assert Om >= 3 and om == 2
    assert f30[4] == 0  # N4: composite 4 in [2, 15) is unsupported; primes in [2, 15) are supported
    assert all(f30[p] == 1 for p in range(2, 15) if ip30[p])
    _, e30, _, _, _, rf30 = eval_model(f30, 30, lg30, mode="lift")
    I2_30, _, _, T30 = compute_mult_axioms(f30, e30, 30)
    M30 = sum(lg30[q] for q in D30)
    assert rf30 == 0 and I2_30 == 0 and abs(T30 - 18.128315723596) < 1e-9 and T30 < 3 * M30

    # N4 Regression: Prime-N witness N=103, C={70}, N-70=33, D_103^+={101}
    ip103, spf103 = sieve_primes_spf(103)
    lg103, _, _, _, _ = build_base(103, ip103)
    D103_hi = [q for q in range(103 // 2, 103) if ip103[q] and ip103[103 - q]]
    assert ip103[103] and D103_hi == [101] and not ip103[103 - 70]
    om70, _, sqf70 = omega_Omega_sqf(70, spf103)
    assert om70 == 3 and sqf70
    f103 = [1 if (2 <= n < 103 and ip103[n] and n not in D103_hi) else 0 for n in range(104)]
    f103[70] = 1
    _, e103, _, _, _, rf103 = eval_model(f103, 103, lg103, mode="lift")
    I2_103, _, _, T103 = compute_mult_axioms(f103, e103, 103)
    dth103 = delta_theta_full(f103, 103, ip103, lg103)
    rhs103 = 3.0 * (lg103[101] + dth103)
    assert rf103 == 0 and I2_103 == 0
    assert abs(T103 - 3.0 * lg103[70]) < 1e-12
    assert abs(rhs103 - (3.0 * lg103[70] - 3.0 * lg103[103])) < 1e-12
    print(f"  [CATCH-1-5,N4] N=30 (f(4)=0): T={T30:.6f}<3M+={3*M30:.6f}; "
          f"prime N=103,C={{70}}: T=3log70={T103:.6f} vs 3(M++dTh)={rhs103:.6f} OK")

    alpha_357 = 1.0 / math.log(3) + 1.0 / math.log(5) + 1.0 / math.log(7)
    blk_msgs = []
    for Nb in (80000, 200000, 10**6, 10**7, 10**8, 10**11):
        B_tot, B_bad = exact_mod210_bad_block_count(Nb)
        ub_bad = 1.0 + alpha_357 * math.log(Nb)
        lhs = 7.0 * ub_bad
        rhs = (Nb / 2.0 - 4.0) / 210.0 - 1.0
        assert B_bad <= ub_bad + 1e-12 and 7 * B_bad < B_tot and lhs < rhs <= B_tot
        if Nb == 10**7:
            assert B_bad == 30 and 7 * B_bad == 210 < B_tot
        if Nb in (80000, 10**7, 10**11):
            blk_msgs.append(f"N={Nb}:B_bad={B_bad}<={ub_bad:.1f},7B_bad={7*B_bad}<B={B_tot}")
    assert (1.0 / 420.0 - 7.0 * alpha_357 / 80000.0) > 0.0022
    print("  [CATCH #2] Mod-210 blocks (b>=1): " + "; ".join(blk_msgs) + " OK")

    msgs = []
    for Nm in (10000, 10018, 30030, 80000):
        ipm, spfm = sieve_primes_spf(Nm)
        lgm = [0.0] + [math.log(n) for n in range(1, Nm + 1)]
        fm, Dg, Cm, pairs, B_bad = build_f_shadow3_mod210_match(Nm, ipm, spfm)
        _, em, L1m, _, dcm, rfm = eval_model(fm, Nm, lgm, mode="lift")
        M_gt = sum(lgm[q] for q in Dg)
        E_match = sum(lgm[c] for c in Cm) - M_gt
        full_dth = delta_theta_full(fm, Nm, ipm, lgm)
        max_dist = max((abs(c - q) for q, c in pairs), default=0)
        if Nm >= 80000:
            assert max_dist <= 210 * (7 * B_bad + 1)
            th_bnd = (420.0 * len(Dg) + 48.0 * B_bad * 420.0 * (7 * B_bad + 1)) / Nm
            assert abs(E_match) <= th_bnd + 1e-12
            if Nm == 80000:
                # B15-T2-1: target 79997 = N-3 (partner 3) lies in tail I_0 = (79900, 79997] above pool_end = 79996
                assert ipm[79997] and ipm[3] and (79997 in Dg) and all(c <= 79996 for c in Cm)
                assert any(q == 79997 and c <= 79996 for q, c in pairs)
        T_b = 0.0
        I2_m = 0
        for d in range(2, Nm + 1):
            if fm[d]:
                for mult in range(2 * d, Nm + 1, d):
                    T_b += em[mult]
                    if fm[mult] and fm[mult // d]:
                        I2_m += 1
        assert rfm == 0 and I2_m == 0
        if not ipm[Nm // 2]:
            assert all(abs(em[n]) < 1e-12 for n in range(1, Nm // 2 + 1))
            assert abs(full_dth - E_match) < 1e-9 and abs(dcm - E_match) < 1e-8
            assert abs(L1m - (2 * M_gt + E_match)) < 1e-8
            assert T_b >= 3.0 * (M_gt + E_match) - 1e-8
        else:
            p_mid = Nm // 2
            assert abs(full_dth - (E_match + lgm[2])) < 1e-9
            assert abs(dcm - (E_match - lgm[p_mid] + lgm[2])) < 1e-8
            assert T_b >= 3.0 * (M_gt + E_match) + lgm[2] - 1e-8
        msgs.append(f"N={Nm}({'P' if ipm[Nm//2] else 'C'}):|E|={abs(E_match):.3f},I2=0,Tb={T_b:.0f}")
    print("  Thm 3B Mod-210 (om>=3): " + "; ".join(msgs) + " OK")

    sqf_msgs = []
    for Ns in (1000, 10000, 30030):
        ips, spfs = sieve_primes_spf(Ns)
        lgs, _, _, _, _ = build_base(Ns, ips)
        fs, _ = build_shadow_bv_sealed(Ns, ips, spfs, lgs, min_omega=3, require_sqf=True)
        _, es, _, _, _, rfs = eval_model(fs, Ns, lgs, mode="lift")
        I2s, _, _, Ts = compute_mult_axioms(fs, es, Ns)
        Dg = [q for q in range(Ns // 2 + 1, Ns) if ips[q] and ips[Ns - q]]
        M_gt = sum(lgs[q] for q in Dg)
        dth = delta_theta_full(fs, Ns, ips, lgs)
        assert rfs == 0 and I2s == 0 and abs(Ts - 3.0 * (M_gt + dth)) < 1e-10
        sqf_msgs.append(f"N={Ns}:err={abs(Ts-3*(M_gt+dth)):.1e}")
    print("  Sqf om=3 exact identity: " + "; ".join(sqf_msgs) + " OK")


def suite_4_catch3_catch4_catch5_m1_m2():
    print("[SUITE 4] CATCH #3 (f_irr), #5 (Thm 4C), #4/m1/m2/N6 (Brun+Phi_U+Bathtub), M1/#9/N2/N5 (Growing & Cutoff 1025)")
    # 4.1 Catch #3 Regression: f_irr_comp (f(N)=0 always, nonprime + prime midpoints)
    irr_msgs = []
    for N in (146, 1000, 1018, 10000, 30030):
        ip, _ = sieve_primes_spf(N)
        lg, _, _, _, _ = build_base(N, ip)
        q, fi = build_f_irr_comp_aligned(N, ip, lg)
        assert fi[1] == 0 and fi[N] == 0
        _, ei, L1i, _, _, rfi = eval_model(fi, N, lg, mode="lift")
        I2i, Iinf, _, _ = compute_mult_axioms(fi, ei, N)
        D_hi = [d for d in range(N // 2, N) if ip[d] and ip[N - d]]
        M_p = sum(lg[d] for d in D_hi)
        dth = delta_theta_full(fi, N, ip, lg)
        mid_pen = lg[N // 2] if ip[N // 2] else 0.0
        ub = N * lg[q] / (q - 1) + 2.0 * M_p + mid_pen + lg[q] + 0.5 * lg[N]
        assert rfi == 0 and I2i == 0 and Iinf == 0
        assert abs(dth) <= 0.5 * lg[N] + 1e-9 and L1i <= ub + 1e-8
        if N in (146, 1018, 10000, 30030):
            irr_msgs.append(f"N={N}({'P' if ip[N//2] else 'C'},q={q}):Iinf=0,dTh={dth:+.2f},L1/N={L1i/N:.3f}<=ub/N={ub/N:.3f}")
    print("  [CATCH #3] f_irr (f(N)=0): " + "; ".join(irr_msgs) + " OK")

    # 4.2 Catch #5 Regression: Thm 4C Weak-DC (DC > 0 >= -M_-) + exact k8/2 & S0'+3*k8 + Lem 1.2 LB
    D0 = [2, 3, 5, 7]
    C0_10 = [4, 6, 9, 10, 14, 15, 21, 25, 35, 49]
    C0_8 = [4, 6, 9, 10, 14, 15, 21, 25]
    neg = sum(math.log(p) / (p - 1) for p in D0)
    pos10 = sum(math.log(c) / (c - 1) for c in C0_10)
    pos8 = sum(math.log(c) / (c - 1) for c in C0_8)
    k10, k8 = pos10 - neg, pos8 - neg
    S0, S0p = pos10 + neg, pos8 + neg
    assert k10 > 0.25 and 0.0645 < k8 < 1.0 / 12.0 and S0 < 4.19 and S0p + 3.0 * k8 < 4.20
    core_msgs = []
    for N in (1000, 2000, 10000, 50000):
        ip, _ = sieve_primes_spf(N)
        lg = [0.0] + [math.log(n) for n in range(1, N + 1)]
        fc = build_f_anti_core_weak(N, ip)
        _, _, L1c, _, dcc, rfc = eval_model(fc, N, lg, mode="lift")
        A_c = sum(1 for d in range(2, N // 2 + 1) if fc[d] for m in range(2 * d, N + 1, d) if fc[m])
        M_minus = sum(lg[p] for p in range(2, N // 2 + 1) if ip[p] and ip[N - p])
        dth = delta_theta_full(fc, N, ip, lg)
        lem12_lb = (N // 2 - N // 4) * lg[2]
        assert rfc == 0 and A_c == 0 and dcc > 0.0 >= -M_minus
        assert dth <= 25.0 and lem12_lb - 1e-9 <= L1c <= 4.20 * N
        # X3 / B15-T2-2 outward bracket check [1.0272, 1.1080] (N=1000 gives 1.1079234916... ~= 1.10792349)
        assert 1.0272 <= L1c / N <= 1.1080
        if N == 1000:
            assert 1.1079234916 < L1c / N < 1.1079234918
        if N in (1000, 50000):
            core_msgs.append(f"N={N}:DC=+{dcc:.1f}>0>=-M-,L1/N={L1c/N:.6f}>=Lem12")
    print(f"  [CATCH #5,X3] Thm 4C (k10=+{k10:.5f}, k8/2={k8/2:.5f}<1/12, S0'+3k8={S0p+3*k8:.4f}<4.20): "
          + "; ".join(core_msgs) + " OK")

    # 4.3 Catch #4 + m1 (Phi_U range) + m2 + N6 (outward constants <0.69, <1.12e-6) + N2 (9975 pair count)
    N_MAX_S4 = 100153
    ip_big, _ = sieve_primes_spf(N_MAX_S4)
    lg_big = [0.0] + [math.log(n) for n in range(1, N_MAX_S4 + 1)]
    pr_big = [p for p in range(2, N_MAX_S4 + 1) if ip_big[p]]

    # m1 Part 2: Phi_U(x) witness at N=30, U={2,3,7,11,13,29}, C={25} (sigma=1/5)
    U30 = (2, 3, 7, 11, 13, 29)
    def is_U30_smooth(m: int) -> bool:
        for p in U30:
            while m % p == 0:
                m //= p
        return m == 1
    phi_u_1000 = sum(1 for m in range(1, 1001) if is_U30_smooth(m))
    assert phi_u_1000 == 167  # out-of-range x = 1000 > N/2 = 15 fails x/2
    for x2 in range(2, 31):  # x = x2 / 2 in [1.0, 15.0] = [1, N/2]
        xv = 0.5 * x2
        phi_x = sum(1 for m in range(1, int(xv) + 1) if is_U30_smooth(m))
        assert phi_x >= 0.5 * xv - 1e-12
        if xv >= 4.0:
            assert math.floor(xv) - 0.25 * xv >= 0.5 * xv - 1e-12

    s_bot = sum(1.0 / p for p in pr_big if 11 <= p <= 289)
    mx_mid = max(sum(1.0 / p for p in pr_big if n < p <= (n + 1) ** 2) for n in range(17, 290))
    err_lo = sum(4.0 / math.factorial(10 + 2 * j) for j in range(25))
    prod_up = 1.0
    for j in range(25):
        prod_up *= 1.0 + 4.0 / math.factorial(2 + 2 * j)
    assert abs(prod_up - 3.519797505076999) < 1e-11 and prod_up < 3.52 < 4.0
    # N6 outward-rounded bounds (explicitly verifying old inward values 0.6889 and 1.11e-6 are exceeded)
    assert abs(mx_mid - 0.6889354104) < 1e-9 and 0.6889 < mx_mid < 0.69
    assert abs(err_lo - 1.11068954654e-6) < 1e-14 and 1.11e-6 < err_lo < 1.12e-6
    assert s_bot < 0.8333 < 0.85

    # R175 regression: min(1, log p/log(N/p)) >= delta
    N_test = 10**12
    delta = 1.0 / 600.0
    p_hi, r_lo = 10**8, 10**3
    old_mid = (math.log(p_hi) / math.log(N_test / p_hi)) * math.log(r_lo)
    fixed_mid = min(1.0, math.log(p_hi) / math.log(N_test / p_hi)) * math.log(r_lo)
    assert old_mid > math.log(r_lo) and fixed_mid == math.log(r_lo) >= delta * math.log(r_lo)

    # m2: inf_{x>=2} theta(x)/x = lim_{x->3^-} theta(x)/x = log(2)/3 > 0.23; x>=101 > 0.84
    th, inf_th, min_ge101 = 0.0, 1e9, 1e9
    for p in pr_big:
        if p > 500:
            break
        if p > 2:
            left_lim = th / p
            inf_th = min(inf_th, left_lim)
            if p > 101:
                min_ge101 = min(min_ge101, left_lim)
        th += lg_big[p]
    assert abs(inf_th - math.log(2) / 3.0) < 1e-12 and inf_th > 0.231 and min_ge101 > 0.843
    assert 36.0 * math.exp(0.5772156649) / 600.0 < 0.11

    M_sum = 0.0
    min_R, max_R = 1e9, -1e9
    for n in range(2, 90000):
        if ip_big[n]:
            if n >= 11:
                min_R = min(min_R, M_sum - lg_big[n])
            M_sum += lg_big[n] / n
        if n >= 11:
            R_n = M_sum - lg_big[n]
            min_R = min(min_R, R_n)
            max_R = max(max_R, R_n)
    assert min_R > -2.34 and max_R < 0.70
    c_bt_lo = 0.96 * min((3.0 / 16.0) * math.exp(-3.0 / 16.0), 3.0 * math.exp(-3.0))
    c_bt_hi = 0.96 * (1.0 - 2.18 * math.exp(-(3.0 - 1.345))) * math.exp(-1.345)
    c_IIb = 0.5 * 0.14 * math.log(11)  # >= when s_min = 11; X3 outward > 0.1678 (0.16785267 < 0.1679)
    c_IIa = 0.23 * delta / 16.0 - 1e-5
    assert c_bt_lo > 0.14 and c_bt_hi > 0.14 and 0.1678 < c_IIb < 0.1679 and c_IIa > 1.39e-5 > 1e-5

    c0_val = 1e-5
    def psi_4a(Nv: float, Kv: float) -> float:
        if Kv == 0.0:
            return 0.0
        if Kv <= (2.0 * math.log(5.0) / 25.0) * Nv:
            return min(0.25 * math.sqrt(Nv * Kv * math.log(2.0 * Nv / Kv)), c0_val * Nv)
        return c0_val * Nv
    assert psi_4a(1e12, 0.0) == 0.0
    assert abs(psi_4a(1e12, 10.0) - 0.25 * math.sqrt(1e12 * 10.0 * math.log(2e11))) < 1e-6
    assert psi_4a(1e12, 0.2 * 1e12) == c0_val * 1e12 < (math.log(5.0) / 10.0) * 1e12

    # N2 pair-count audit at N=9975: one unordered pair {2, 9973} (two entries D_9975={2,9973}, lower set {2})
    D_9975 = [p for p in range(2, 9975 - 1) if ip_big[p] and ip_big[9975 - p]]
    D_9975_lo = [p for p in D_9975 if p <= 9975 // 2]
    D_9975_hi = [p for p in D_9975 if p >= 9975 // 2]
    assert D_9975 == [2, 9973] and D_9975_lo == [2] and D_9975_hi == [9973]

    # N5 Finite cutoff check for Thm 4A(2): log(N/2) + 2 log N > 2.9 log N <=> N > 1024 (N >= 1025)
    assert ip_big[3] and ip_big[997] and ip_big[1021]  # 3+997=1000, 3+1021=1024 nonempty pair sets
    assert math.log(1000 / 2.0) + 2.0 * math.log(1000) < 2.9 * math.log(1000)
    assert abs((math.log(1024 / 2.0) + 2.0 * math.log(1024)) - 2.9 * math.log(1024)) < 1e-12
    assert math.log(1025 / 2.0) + 2.0 * math.log(1025) > 2.9 * math.log(1025)

    print(f"  [CATCH #4,m1,m2,N5,N6,X3] Phi_U30(1000)={phi_u_1000}, inf_th(3^-)={inf_th:.6f}, mid={mx_mid:.6f}<0.69, "
          f"err_lo={err_lo:.3e}<1.12e-6, C0={prod_up:.7f}<4, IIb={c_IIb:.6f}>0.1678, IIa={c_IIa:.2e}>1e-5, cutoff(1024 eq, 1025 strict) OK")

    # 4.4 M1 / Sealed #9 / N2 Regression: Thm 4A(2) exact r=2 with f(N)=1_P(N) on BOTH composite & prime N
    m1_msgs = []
    for Nt in (9975, 10009, 100153):
        Qt, q1t, q2t, nadmt, cht, K0pt, ft = build_f_anti_pnt_growing_r2(Nt, ip_big, lg_big, keep_fN_prime=True)
        assert ft[Nt] == (1 if ip_big[Nt] else 0)
        _, et, L1t, _, dct, rft = eval_model(ft, Nt, lg_big, mode="lift")
        At = sum(1 for d in range(2, Nt // 2 + 1) if ft[d] for m in range(2 * d, Nt + 1, d) if ft[m])
        dtht = delta_theta_full(ft, Nt, ip_big, lg_big)
        tol_t = 0.75 * lg_big[Nt]
        ub_t = 6.0 * math.sqrt(Nt * K0pt * math.log(2.0 * Nt / K0pt))
        assert rft == 0 and At == 0 and abs(dtht) < tol_t
        assert abs(dct + L1t) < 1e-7 and L1t <= ub_t
        assert all(et[n] <= 1e-11 for n in range(1, Nt + 1))
        if ip_big[Nt]:
            assert abs(et[Nt]) < 1e-12  # zero error restored at prime N
            _, _, _, _, _, _, ft_old = build_f_anti_pnt_growing_r2(Nt, ip_big, lg_big, keep_fN_prime=False)
            dth_old = delta_theta_full(ft_old, Nt, ip_big, lg_big)
            assert abs(dth_old) > tol_t
            if Nt == 10009:
                assert q1t == 29 and q2t == 31 and nadmt == 27 and cht == [173]
                assert abs(dtht - (-4.057748532593)) < 1e-6 and abs(dth_old - (-13.268988499812)) < 1e-6
                m1_msgs.append(f"N=10009(P):dTh={dtht:+.4f}(old={dth_old:+.4f})")
            elif Nt == 100153:
                assert q1t == 83 and q2t == 97 and nadmt == 63 and cht == [607]
                # B15-T2-2: exact symbolic Delta_theta = log(607 / 100151) = -5.1059055350... ~= -5.105906
                assert abs(dtht - math.log(607.0 / 100151.0)) < 1e-11
                assert abs(dtht - (-5.105905535007)) < 1e-6
                assert abs(dth_old - (-16.620359830720)) < 1e-6
                assert abs(tol_t - 8.635840721785) < 1e-6
                m1_msgs.append(f"N=100153(P,q=83,97,|adm|=63):f(N)=1,e(N)=0,dTh={dtht:+.6f} in +-8.6358(old={dth_old:+.6f})")
        else:
            # N2: explicitly assert DC = -2614.509880 < -log 2 (count + 4A(2) example; NOT weak-DC / Thm 4B)
            assert q1t == 29 and q2t == 31 and nadmt == 27 and cht == [173]
            assert abs(dct - (-2614.509880)) < 1e-4 and dct < -lg_big[2]
            m1_msgs.append(f"N=9975(C,1 pair {{2,9973}},count+4A(2) NOT 4B):dTh={dtht:+.4f},DC={dct:.2f}<-log2,L1={L1t:.0f}<={ub_t:.0f}")

    # [EMPIRICAL] Even-N growing-base witness deleting ZERO primes <= 7 (qs all >= 11)
    qs_ge11 = [11, 13, 17, 19, 23, 29, 31]
    ev_msgs = []
    for Ne in (10000, 80000):
        fe = build_f_anti_pnt_nosmall(Ne, ip_big, lg_big, qs_ge11)
        assert all(fe[p] == 1 for p in (2, 3, 5, 7))
        _, _, L1e, _, dce, rfe = eval_model(fe, Ne, lg_big, mode="lift")
        Ae = sum(1 for d in range(2, Ne // 2 + 1) if fe[d] for m in range(2 * d, Ne + 1, d) if fe[m])
        dthe = delta_theta_full(fe, Ne, ip_big, lg_big)
        Mp_e = sum(lg_big[q] for q in range(Ne // 2, Ne) if ip_big[q] and ip_big[Ne - q])
        K0p_e = Mp_e + 2.0 * lg_big[Ne]
        ub_e = 6.0 * math.sqrt(Ne * K0p_e * math.log(2.0 * Ne / K0p_e))
        assert rfe == 0 and Ae == 0 and abs(dthe) <= lg_big[Ne] and abs(dce + L1e) < 1e-7 and L1e <= ub_e
        ev_msgs.append(f"N={Ne}(q>=11):A=0,dTh={dthe:+.2f},L1/N={L1e/Ne:.4f}<=ub/N={ub_e/Ne:.4f}")
    print("  [M1/#9,N2] Thm 4A(2) r=2: " + "; ".join(m1_msgs) + " OK")
    print("    Even [EMP] (q>=11): " + "; ".join(ev_msgs) + " OK")

    # 4.5 B23-T1-1 & B23-T1-2 Exact Pure-Fraction Certification of Pinned SV-91 Profile
    def log_rat_iv_unit(t: Fraction) -> tuple[Fraction, Fraction]:
        """Exact rational enclosure of log(t) for 1 <= t <= 2 via 2*atanh((t-1)/(t+1)) to degree 39."""
        assert Fraction(1) <= t <= Fraction(2)
        z = (t - 1) / (t + 1)
        z2 = z * z
        zp = z
        lo = Fraction(0)
        for deg in range(1, 40, 2):
            lo += Fraction(2, deg) * zp
            zp *= z2
        rem = (2 * zp) / (41 * (1 - z2))
        return lo, lo + rem

    log2_lo, log2_hi = log_rat_iv_unit(Fraction(2))

    def log_rat_iv(x: Fraction) -> tuple[Fraction, Fraction]:
        assert x > 0
        k = 0
        y = x
        while y >= 2:
            y /= 2
            k += 1
        while y < 1:
            y *= 2
            k -= 1
        yl, yh = log_rat_iv_unit(y)
        if k >= 0:
            return yl + k * log2_lo, yh + k * log2_hi
        return yl + k * log2_hi, yh + k * log2_lo

    def iv_add(a_iv, b_iv):
        return a_iv[0] + b_iv[0], a_iv[1] + b_iv[1]

    def iv_sub(a_iv, b_iv):
        return a_iv[0] - b_iv[1], a_iv[1] - b_iv[0]

    def iv_scale(c: Fraction, a_iv):
        return (c * a_iv[0], c * a_iv[1]) if c >= 0 else (c * a_iv[1], c * a_iv[0])

    # Continuous Tier I profile: theta(u) = min(1 - u, 2/3, a + b*u) on [1/3, 1/2], crossing at x_cross = 103/256
    a_sv = Fraction(57, 160)
    b_sv = Fraction(3, 5)
    x_cross = Fraction(103, 256)
    assert a_sv + b_sv * x_cross == 1 - x_cross == Fraction(153, 256) < Fraction(2, 3)

    def prim_left(u: Fraction):
        t1 = iv_scale(Fraction(1) / a_sv, log_rat_iv(u))
        t2 = iv_scale(-Fraction(1) / (a_sv + b_sv), log_rat_iv(1 - u))
        t3 = iv_scale(-b_sv / (a_sv * (a_sv + b_sv)), log_rat_iv(a_sv + b_sv * u))
        return iv_add(iv_add(t1, t2), t3)

    def prim_right(u: Fraction):
        l_iv = log_rat_iv(u / (1 - u))
        c_r = Fraction(1) / (1 - u)
        return l_iv[0] + c_r, l_iv[1] + c_r

    int_iv = iv_add(iv_sub(prim_left(x_cross), prim_left(Fraction(1, 3))),
                    iv_sub(prim_right(Fraction(1, 2)), prim_right(x_cross)))
    cH_lo, cH_hi = int_iv[0] / log2_hi, int_iv[1] / log2_lo
    alpha_lo, alpha_hi = Fraction(2) / cH_hi - 1, Fraction(2) / cH_lo - 1
    assert Fraction(17867838131718, 10**13) < cH_lo <= cH_hi < Fraction(17867838131719, 10**13)
    assert Fraction(1193295939085, 10**13) < alpha_lo <= alpha_hi < Fraction(1193295939086, 10**13)
    # B23-T1-1: printed rounded 0.11933 fails strict slack (exceeds 2), whereas 0.11932 leaves strict slack
    assert cH_lo * Fraction(111933, 100000) > Fraction(200000072, 10**8) > Fraction(2)
    assert Fraction(1786784, 10**6) * Fraction(111933, 10**5) == Fraction(6250002921, 3125000000) > Fraction(2)
    assert cH_hi * Fraction(111932, 100000) < Fraction(2)
    # B23-T1-2: continuous-peak conductor cutoffs vs printed unverified values (both Tier I & cond. SV-86)
    th1_pk = Fraction(153, 256)
    cut1_true, cut1_prt = 1 - th1_pk / 2, Fraction(1123, 1600)
    assert th1_pk > Fraction(477, 800) and cut1_true == Fraction(359, 512)
    assert cut1_prt - cut1_true == Fraction(9, 12800)
    assert (cut1_prt - Fraction(1, 10000)) + th1_pk / 2 - 1 == Fraction(193, 320000) > 0
    b1_sv86, b2_sv86, u2_cross = Fraction(883, 3840), Fraction(57, 256), Fraction(199, 512)
    assert b1_sv86 < Fraction(1, 4) and Fraction(9, 64) <= b2_sv86 <= Fraction(1, 4)
    th2_pk = u2_cross + b2_sv86
    cut2_true, cut2_prt = 1 - th2_pk / 2, Fraction(491, 704)
    assert th2_pk == 1 - u2_cross == Fraction(313, 512) > Fraction(213, 352) and cut2_true == Fraction(711, 1024)
    assert cut2_prt - cut2_true == Fraction(35, 11264)
    assert (cut2_prt - Fraction(1, 10000)) + th2_pk / 2 - 1 == Fraction(21171, 7040000) > 0
    print("  [B23-T1-1,2] SV-91 exact Fraction: c_H in (1.7867838131718,1.7867838131719), "
          "a* in (0.1193295939085,0.1193295939086) [0.11933>2, 0.11932<2]; cutoffs 359/512 & 711/1024 OK")


def suite_5_empirical_hierarchy_fft_darkmatter():
    print("[SUITE 5] [EMPIRICAL] Four-Level Hierarchy, Exact Parseval/Vaughan & Unsigned Dark-Matter Mean")
    for N in (1000, 10000):
        ip, spf = sieve_primes_spf(N)
        lg, Lam, _, _, _ = build_base(N, ip)
        mu = mobius_sieve(N)
        M_fft = 1
        while M_fft < 2 * N:
            M_fft <<= 1
        tw = precompute_twiddles(M_fft)
        maj_mask, Q_arc, meas = build_major_arc_mask(N, M_fft)
        D_gt = [q for q in range(N // 2 + 1, N) if ip[q] and ip[N - q]]
        M_p = sum(lg[q] for q in D_gt)

        f_sh, _ = build_shadow_bv_sealed(N, ip, spf, lg, min_omega=2)
        f_sh3, _ = build_shadow_bv_sealed(N, ip, spf, lg, min_omega=3)
        q_irr, f_irr = build_f_irr_comp_aligned(N, ip, lg)
        _, f_apnt = build_f_anti_pnt_empirical(N, ip, lg)
        f_core = build_f_anti_core_weak(N, ip)

        comps = [
            ("f_shadow(L0)", f_sh),
            ("f_shadow3(L1)", f_sh3),
            (f"f_irr(L2,q={q_irr})", f_irr),
            ("f_anti_emp(L3)", f_apnt),
            ("f_core_dc(L3)", f_core),
        ]
        print(f"  -- N={N} (M_fft={M_fft}, Q_arc={Q_arc}, meas={100*meas:.1f}%, M+={M_p:.1f}) --")
        for name, fc in comps:
            gc, ec, L1, L2sq, dc, rf = eval_model(fc, N, lg, mode="lift")
            assert rf == 0
            I2, Iinf, A, Tb = compute_mult_axioms(fc, ec, N)
            dth = delta_theta_full(fc, N, ip, lg)
            _, _, bv_d = compute_bv_delta(gc, Lam, N, ip)
            tot_fft, _, maj_e, _, _ = compute_arcs_parseval(ec, N, M_fft, tw, maj_mask)
            assert abs(tot_fft - L2sq) / max(L2sq, 1e-30) < 1e-12
            if name.startswith("f_shadow3"):
                rhs_3md = 3.0 * (M_p + dth)
                assert I2 == 0 and Tb >= rhs_3md - 1e-8
                if N == 1000:
                    # X3 / B12-T1-2: exact symbolic T = 3*(M_+ + dTh) = 3*log(prod c) = 558.8204039...
                    # (computed before rounding, displayed to one decimal as 558.8)
                    assert abs(Tb - rhs_3md) < 1e-9 and abs(rhs_3md - 558.8204039079009) < 1e-9
                    assert f"{rhs_3md:.1f}" == "558.8"
            if name.startswith("f_irr"):
                assert I2 == 0 and Iinf == 0
            if "anti" in name or "core" in name:
                assert A == 0
            print(f"    {name:15s}: L1/N={L1/N:.4f} DC={dc:+8.1f} dTh={dth:+7.1f} "
                  f"BVd={bv_d:6.1f} Maj={100*maj_e/tot_fft:4.1f}% I2={I2:3d} Iinf={Iinf:3d} A={A:3d} Tb={Tb:+8.1f}")

        g_sh, e_sh, _, L2_sh, _, _ = eval_model(f_sh, N, lg, mode="lift")
        U = math.isqrt(N)
        V = U
        e_leU = [0.0] * (N + 1)
        e_gtU = [0.0] * (N + 1)
        for d in range(1, N + 1):
            dv = g_sh[d] - Lam[d]
            if dv != 0.0:
                target = e_leU if d <= U else e_gtU
                for m in range(d, N + 1, d):
                    target[m] += dv
        max_hyp = max(abs(e_sh[n] - (e_leU[n] + e_gtU[n])) for n in range(1, N + 1))
        mu1_gt1 = [0.0] * (N + 1)
        for d in range(1, U + 1):
            md = mu[d]
            if md:
                for m in range(d, N + 1, d):
                    mu1_gt1[m] += md
        mu1_gt1[1] = 0.0
        v_Lam = [0.0] * (N + 1)
        for n in range(1, V + 1):
            v_Lam[n] += Lam[n]
        for d in range(1, U + 1):
            md = mu[d]
            if md:
                for k in range(1, N // d + 1):
                    v_Lam[d * k] += md * lg[k]
        muLam = [0.0] * (N + 1)
        for d in range(1, U + 1):
            md = mu[d]
            if md:
                for k in range(1, min(V, N // d) + 1):
                    if Lam[k]:
                        muLam[d * k] += md * Lam[k]
        for d in range(1, N + 1):
            if muLam[d]:
                for m in range(d, N + 1, d):
                    v_Lam[m] -= muLam[d]
        for a in range(2, N + 1):
            va = mu1_gt1[a]
            if va:
                for b in range(V + 1, N // a + 1):
                    if Lam[b]:
                        v_Lam[a * b] -= va * Lam[b]
        max_vgh = max(abs(Lam[n] - v_Lam[n]) for n in range(1, N + 1))
        assert max_hyp < 1e-12 and max_vgh < 1e-11

        q_dark = 997 if N == 1000 else 9973
        L2_norm = math.sqrt(L2_sh)
        err_lo, _, rms_lo, mx_lo, _ = char_spectrum_prime(e_sh, N, 3)
        err_dk, m2_dk, rms_dk, mx_dk, k4_dk = char_spectrum_prime(e_sh, N, q_dark)
        assert err_lo < 1e-12 and err_dk < 1e-12
        assert abs(m2_dk - (L2_sh - e_sh[q_dark] ** 2)) < 1e-9
        if N == 1000:
            assert abs(e_sh[997] - (-lg[997])) < 1e-12 and m2_dk < L2_sh
        else:
            assert abs(e_sh[9973]) < 1e-12 and abs(m2_dk - L2_sh) < 1e-9
        print(f"    FFT/Vaughan/Dark(f_shadow): hyp={max_hyp:.1e} vgh={max_vgh:.1e} "
              f"q=3(rms/L2={rms_lo/L2_norm:.3f}) "
              f"q={q_dark}(e(q)={e_sh[q_dark]:.1f},rms/L2={rms_dk/L2_norm:.3f},k4={k4_dk:.2f}[EMP])")


def main():
    t0 = time.perf_counter()
    print("=== R4-1 + R5-1 Finite Regression Replay v7 (5 Suites; Finite Checks Only, No General Proof Credit) ===")
    suite_1_bruteforce_unit_doublecount_thm2c()
    suite_2_catch1_midpoint_p2_6p_n50()
    suite_3_catch2_blocks_catch5_omega3()
    suite_4_catch3_catch4_catch5_m1_m2()
    suite_5_empirical_hierarchy_fft_darkmatter()
    dt = time.perf_counter() - t0
    print(f"=== FINITE REGRESSION SUMMARY: 5/5 SUITES OK (0 errors, {dt:.3f} s; finite checks carry no general proof credit) ===")


if __name__ == "__main__":
    main()
