"""Wave9R3-SEAL3 (unnumbered supplement) Finite Verification:
Direct Counter-Attack on Codex's S_N via TRUE Gate (2) Global Unique Factorization
(1 * Lambda = log) & SV-90 Sec. 10.2/10.3 — All 12 Codex Round-2 Catches Resolved.

Pure Python 3.12 stdlib only (no third-party packages, no file writes, no network).
Run with:
  python.exe -E -S -B -X utf8 tools/models/check_lxiaosel1_r3_3_gate2_ring_law_wall.py

Honesty banner:
  Fixed-even binary Goldbach (1+1) is NOT proved (OPEN), and the pointwise
  sieve parity wall w_- = 1 - lambda*lambda is NOT broken (0% parity elimination).
  This script verifies unconditional ZFC identities, exact lower bounds,
  adversarial separations across 15 zero-Goldbach counterfeits on 11 even scales
  plus 3 odd controls, AND every single regression/counterexample from Codex Round-2
  (CATCH-R2-3-1 through CATCH-R2-3-12 + signed g_c boundary test at N = 100).
"""
from __future__ import annotations

import bisect
import math
import random
import time


# ---------------------------------------------------------------------------
# Fast Arithmetic Tables (pure stdlib)
# ---------------------------------------------------------------------------

def build_tables(
    limit: int,
) -> tuple[bytearray, list[int], list[int], list[int], list[float], list[float]]:
    """Return (is_p, spf, lam, mu, Lambda, log_arr) up to limit inclusive."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    spf = list(range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                if is_p[j]:
                    is_p[j] = 0
                    spf[j] = i

    lam = [1] * (limit + 1)
    mu = [1] * (limit + 1)
    lam[0] = 0
    mu[0] = 0
    for n in range(2, limit + 1):
        p = spf[n]
        prev = n // p
        lam[n] = -lam[prev]
        mu[n] = 0 if (prev % p == 0) else -mu[prev]

    log_arr = [0.0] * (limit + 1)
    for n in range(1, limit + 1):
        log_arr[n] = math.log(n)

    Lam = [0.0] * (limit + 1)
    for p in range(2, limit + 1):
        if is_p[p]:
            lp = log_arr[p]
            pk = p
            while pk <= limit:
                Lam[pk] = lp
                pk *= p

    return is_p, spf, lam, mu, Lam, log_arr


def smallest_nondividing_odd_prime(N: int, is_p: bytearray) -> int:
    """Return smallest odd prime q not dividing N."""
    q = 3
    while True:
        if is_p[q] and N % q != 0:
            return q
        q += 2


def chi3(n: int) -> int:
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


# ---------------------------------------------------------------------------
# 100% NON-COMPARATIVE Gate (2) Ring-Law Functionals (ZERO calls to is_prime!)
# ---------------------------------------------------------------------------

def intrinsic_prime_power_lift(S: bytearray, N: int, log_arr: list[float]) -> list[float]:
    """Map ANY candidate subset S subseteq [2, N-1] to tilde_Lambda_S on [0..N].

    tilde_Lambda_S(n) = sum_{s in S, k >= 1, s^k = n} log(s).
    Strictly non-comparative: NEVER inspects is_prime!
    On S = P cap [2, N-1], tilde_Lambda_S == Lambda identically on [1..N] (for composite N >= 4).
    """
    g = [0.0] * (N + 1)
    for s in range(2, N):
        if S[s]:
            ls = log_arr[s]
            sk = s
            while sk <= N:
                g[sk] += ls
                sk *= s
    return g


def ring_convolution_1_star(g: list[float], N: int) -> list[float]:
    """Compute (1 * g)(n) = sum_{d | n} g(d) for 1 <= n <= N in O(N log N)."""
    conv = [0.0] * (N + 1)
    for d in range(1, N + 1):
        gd = g[d]
        if gd != 0.0:
            for m in range(d, N + 1, d):
                conv[m] += gd
    return conv


def ring_residuals_1d(
    g: list[float], N: int, log_arr: list[float], M_cut: int | None = None
) -> dict[str, object]:
    """Compute 100% non-comparative Gate (2) ring residuals on [1..M_cut] (default M_cut=N).

    Returns R_L1, R_L2, R_L2_ltN, e_hat_0, R_refl, bil_e_RNe, err.
    """
    M = N if M_cut is None else M_cut
    conv = ring_convolution_1_star(g, N)
    err = [0.0] * (N + 1)
    r_l1 = 0.0
    r_l2 = 0.0
    e0 = 0.0
    for n in range(1, M + 1):
        en = conv[n] - log_arr[n]
        err[n] = en
        r_l1 += abs(en)
        r_l2 += en * en
        e0 += en

    r_l2_lt_n = r_l2 - (err[N] * err[N] if M == N else 0.0)

    r_refl = 0.0
    bil = 0.0
    for m in range(1, N):
        nm = N - m
        r_refl += abs(conv[m] * conv[nm] - log_arr[m] * log_arr[nm])
        if M == N:
            bil += err[m] * err[nm]

    return {
        "R_L1": r_l1,
        "R_L2": r_l2,
        "R_L2_ltN": r_l2_lt_n,
        "e_hat_0": e0,
        "R_refl": r_refl,
        "bil_e_RNe": bil,
        "err": err,
    }


def exact_integer_ring_check(S: bytearray, N: int) -> int:
    """Bit-exact integer check of prod_{s in S, k >= 1, s^k | n} s == n for 1 <= n <= N.

    Returns count of integers n in [1..N] violating exact unique factorization.
    Zero floating-point error, zero calls to is_prime!
    """
    prod = [1] * (N + 1)
    for s in range(2, N):
        if S[s]:
            sk = s
            while sk <= N:
                for m in range(sk, N + 1, sk):
                    prod[m] *= s
                sk *= s
    return sum(1 for n in range(1, N + 1) if prod[n] != n)


def compute_Z_short(N: int, is_p: bytearray, log_arr: list[float]) -> list[float]:
    """IDEA4 short-divisor proxy Z(n) = (1/log N) sum_{d|n, 1<d<=sqrt(N)} Lambda(d)."""
    L = log_arr[N]
    Y = math.isqrt(N)
    Z = [0.0] * (N + 1)
    Z[1] = 1.0
    for p in range(2, Y + 1):
        if is_p[p]:
            lp = log_arr[p] / L
            pk = p
            while pk <= Y:
                for m in range(2 * pk, N + 1, pk):
                    Z[m] += lp
                pk *= p
    return Z


def ap_T_q(w: list[float], N: int, q: int) -> float:
    """100% non-comparative mod-q AP discrepancy:
    T_q(w) = sum_{n<N, n==N mod q} w(n) - (1/(q-1)) sum_{n<N, gcd(n,q)==1} w(n).
    """
    target = N % q
    s_target = 0.0
    s_cop = 0.0
    for n in range(1, N):
        wn = w[n]
        if wn != 0.0:
            r = n % q
            if r != 0:
                s_cop += wn
                if r == target:
                    s_target += wn
    return s_target - s_cop / (q - 1)


def v_bool_1d(g: list[float], N: int, log_arr: list[float]) -> float:
    """Boolean idempotence defect on log-normalized prime-level weight f(n) = g(n)/log(n)."""
    lo = N // 3 + 1
    hi = (2 * N) // 3
    tot = 0.0
    for n in range(lo, hi + 1):
        f = g[n] / log_arr[n]
        tot += (f * (1.0 - f)) ** 2
    return tot


def eval_V_star_quick(S: bytearray, N: int, is_p: bytearray) -> int:
    """Exact IDEA4 V_star(S; N, H_max) on I = (N/3, 2N/3] (fast residue-bucket check)."""
    lo = N // 3 + 1
    hi = (2 * N) // 3
    Y = math.isqrt(N)
    m_min = N - hi
    m_max = N - lo
    H_max = max(1, min((m_min - Y - 1) // 2, (N - 1 - m_max) // 2))

    elems = [q for q in range(2, N) if S[q]]
    odd_primes = [r for r in range(3, Y + 1, 2) if is_p[r]]
    b2: list[list[int]] = [[], []]
    for q in elems:
        b2[q & 1].append(q)
    buckets: dict[int, list[list[int]]] = {}
    for r in odd_primes:
        mod = 2 * r
        br: list[list[int]] = [[] for _ in range(mod)]
        for q in elems:
            br[q % mod].append(q)
        buckets[r] = br

    def has_hit(arr: list[int], m: int, H: int) -> bool:
        i1 = bisect.bisect_left(arr, m - 2 * H)
        i2 = bisect.bisect_right(arr, m + 2 * H)
        return (i2 - i1) > 0

    v_star = 0
    for p in range(lo, hi + 1):
        if not S[p]:
            continue
        m = N - p
        if S[m]:
            continue
        if not has_hit(b2[m & 1], m, H_max):
            continue
        ok = True
        for r in odd_primes:
            if not has_hit(buckets[r][m % (2 * r)], m, H_max):
                ok = False
                break
        if ok:
            v_star += 1
    return v_star


# ---------------------------------------------------------------------------
# All 15 Adversary Builders (100% Faithful to Repo & Codex Red-Team)
# ---------------------------------------------------------------------------

def build_true_P(N: int, is_p: bytearray) -> bytearray:
    S = bytearray(N)
    for n in range(2, N):
        if is_p[n]:
            S[n] = 1
    return S


def build_codex_SN(N: int, is_p: bytearray) -> tuple[bytearray, list[int]]:
    r"""Codex's killer S_N = (P cap [2, N-1]) \ D_N (both-ends Goldbach deletion)."""
    S = build_true_P(N, is_p)
    D_N = [p for p in range(2, N - 1) if is_p[p] and is_p[N - p]]
    for p in D_N:
        S[p] = 0
    return S, D_N


def build_codex_SN_pp(N: int, is_p: bytearray) -> tuple[bytearray, set[int]]:
    """Stronger S_N^{pp}: deletes all primes participating in prime-power pairs p^k + q^l = N."""
    S, D_N = build_codex_SN(N, is_p)
    D_pp = set(D_N)
    pp_base = [0] * N
    for p in range(2, N):
        if is_p[p]:
            pk = p
            while pk < N:
                pp_base[pk] = p
                pk *= p
    for a in range(2, N // 2 + 1):
        b = N - a
        pa, pb = pp_base[a], pp_base[b]
        if pa and pb:
            S[pa] = 0
            S[pb] = 0
            D_pp.add(pa)
            D_pp.add(pb)
    return S, D_pp


def build_SN_reopt(
    N: int,
    is_p: bytearray,
    spf: list[int],
    log_arr: list[float],
    balanced_only: bool = False,
) -> tuple[bytearray, dict[str, float]]:
    """Finite empirical re-optimized {0,1}-boolean construction S_N^{reopt}: start from
    Codex's S_N and backfill rough composites (or balanced semiprimes) matching total
    theta-mass and residue classes mod q0 ONLY, keeping r_S(N) = 0.
    """
    S, D_N = build_codex_SN(N, is_p)
    q0 = smallest_nondividing_odd_prime(N, is_p)

    need_mass = [0.0] * q0
    for p in D_N:
        need_mass[p % q0] += log_arr[p]

    Y0 = round(N ** (1.0 / 3.0))

    def is_semiprime(x: int) -> bool:
        p1 = spf[x]
        if p1 == x or p1 < 2:
            return False
        return bool(is_p[x // p1])

    Q_tiers = (
        [Y0, max(7, int(N ** 0.25)), 7, 5, 3, 2, 1]
        if balanced_only
        else [int(N ** 0.30), int(N ** 0.25), int(N ** 0.20), 11, 7, 5, 3, 2, 1]
    )

    used_pair = bytearray(N // 2 + 1)
    cur_mass = [0.0] * q0
    inserted: list[int] = []
    bal_count = 0

    for tier_idx, Q_cut in enumerate(Q_tiers):
        if all(cur_mass[r] >= need_mass[r] - 0.5 * log_arr[N] for r in range(q0)):
            break
        cands_by_res: list[list[int]] = [[] for _ in range(q0)]
        for a in range(2, (N + 1) // 2):
            if used_pair[a]:
                continue
            b = N - a
            for x, y in ((a, b), (b, a)):
                if (not is_p[x]) and (not S[x]) and (not S[y]):
                    if balanced_only and tier_idx == 0:
                        if spf[x] > Q_cut and is_semiprime(x):
                            cands_by_res[x % q0].append(x)
                    else:
                        if spf[x] > Q_cut:
                            cands_by_res[x % q0].append(x)

        for r in range(q0):
            if cur_mass[r] >= need_mass[r] - 0.5 * log_arr[N]:
                continue
            pool = cands_by_res[r]
            pool.sort(reverse=True)
            for x in pool:
                if cur_mass[r] >= need_mass[r] - 0.5 * log_arr[N]:
                    break
                pair_id = min(x, N - x)
                if used_pair[pair_id]:
                    continue
                S[x] = 1
                used_pair[pair_id] = 1
                cur_mass[r] += log_arr[x]
                inserted.append(x)
                if spf[x] > Y0 and is_semiprime(x):
                    bal_count += 1

    for a in range(2, N):
        assert not (S[a] and S[N - a]), f"S_N_reopt leaked pair at N={N}: {a}+{N-a}"

    min_spf = min((spf[c] for c in inserted), default=0)
    info = {
        "q0": float(q0),
        "inserted_cnt": float(len(inserted)),
        "bal_cnt": float(bal_count),
        "min_spf": float(min_spf),
        "mass_err": sum(cur_mass) - sum(need_mass),
    }
    return S, info


def build_A_del(N: int, is_p: bytearray) -> bytearray:
    S = build_true_P(N, is_p)
    for p in range(N // 2, N):
        if S[p] and S[N - p]:
            S[p] = 0
    return S


def build_S_global(N: int, is_p: bytearray) -> bytearray:
    """Faithful Lock 11 (IP-33): delete upper GP primes, insert nearest odd composites."""
    S = build_true_P(N, is_p)
    half = N // 2
    S_lo = {x for x in range(2, half) if S[x]}
    D_k = [p for p in range(half, N) if S[p] and ((N - p) in S_lo or 2 * p == N)]
    for p in D_k:
        S[p] = 0
    for idx, p in enumerate(D_k):
        step = 2 if (idx % 2 == 0) else -2
        found = False
        for sgn in (step, -step):
            for d in range(1, half):
                c = p + sgn * d
                if (c & 1) and half < c < N and (not S[c]) and ((N - c) not in S_lo) and (2 * c != N):
                    S[c] = 1
                    found = True
                    break
            if found:
                break
        assert found, f"S_global failed at N={N}, p={p}"
    return S


def build_A_dark_2mir(N: int, is_p: bytearray) -> bytearray:
    """Faithful IP-36 Theorem 2.2: A_del + K_0 even composites b = 2*q."""
    S = build_true_P(N, is_p)
    half = N // 2
    deleted = 0
    for p in range(half, N):
        if S[p] and S[N - p]:
            S[p] = 0
            deleted += 1
    inserted = 0
    cand_q = list(range(half // 2 + 1, N // 2)) + list(range(half // 2, 1, -1))
    for pass_prime in (True, False):
        for q in cand_q:
            if inserted == deleted:
                break
            if pass_prime and not is_p[q]:
                continue
            if (not pass_prime) and (q % 2 == 0 or is_p[q]):
                continue
            b = 2 * q
            if 2 < b < N and (not S[b]) and (not S[N - b]) and (2 * b != N):
                S[b] = 1
                inserted += 1
    assert inserted == deleted, f"A_dark_2mir failed at N={N}"
    return S


def build_A_del_rough_comp(N: int, is_p: bytearray, spf: list[int]) -> tuple[bytearray, int]:
    """Faithful IDEA3 A_del_rough_comp: delete upper GP primes, backfill with Q-rough composite pairs."""
    rng = random.Random(20261228 + N)
    S = build_A_del(N, is_p)
    need_c = sum(1 for p in range(N // 2, N) if is_p[p] and is_p[N - p])
    chosen: list[int] = []
    chosen_Q = 1
    for Q in (int(N ** 0.30), int(N ** 0.25), int(N ** 0.20), 7, 5, 3, 2, 1):
        cand_pairs = []
        for c in range(2, (N + 1) // 2):
            d = N - c
            if (not is_p[c]) and (not is_p[d]) and spf[c] > Q and spf[d] > Q:
                cand_pairs.append((c, d))
        if len(cand_pairs) >= need_c:
            rng.shuffle(cand_pairs)
            for c, d in cand_pairs[:need_c]:
                chosen.append(c if rng.random() < 0.5 else d)
            chosen_Q = Q
            break
    if len(chosen) < need_c:
        used = set(chosen)
        for c in range(2, N):
            if len(chosen) >= need_c:
                break
            if (not is_p[c]) and (not is_p[N - c]) and c not in used and (N - c) not in used and 2 * c != N:
                chosen.append(c)
                used.add(c)
    for c in chosen:
        S[c] = 1
    return S, chosen_Q


def build_IP14_set(N: int, is_p: bytearray, spf: list[int]) -> bytearray:
    """Faithful IP-14 reflection-coupled y-rough Boolean set with r_S(N)=0."""
    L = math.log(N)
    y_lim = max(2, math.isqrt(math.isqrt(N)))
    y = 2
    Vy = 0.5
    cur_V = 1.0
    for p in range(2, y_lim + 1):
        if is_p[p]:
            nxt_V = cur_V * (1.0 - 1.0 / p)
            if 1.0 / (L * nxt_V) <= 0.45:
                y = p
                Vy = nxt_V
                cur_V = nxt_V
            else:
                break
    delta = min(0.45, 1.0 / (L * Vy))
    rng = random.Random(20261226 + N)
    S = bytearray(N)
    for a in range(2, (N + 1) // 2):
        b = N - a
        ra = spf[a] > y
        rb = spf[b] > y
        if ra and rb:
            u = rng.random()
            if u < delta:
                S[a] = 1
            elif u < 2.0 * delta:
                S[b] = 1
        elif ra:
            if rng.random() < delta:
                S[a] = 1
        elif rb:
            if rng.random() < delta:
                S[b] = 1
    return S


def build_Lock12_star_sym(
    N: int, is_p: bytearray, Lam: list[float], log_arr: list[float], mode: str
) -> list[float]:
    """Faithful SV-90 Sec. 8 Lock_12_star_sym (W24-2 fair-coin or W25-2 mass-preserving)."""
    rng = random.Random(20261230 + N + (0 if mode == "W24" else 17))
    g = Lam[: N + 1]
    half = N // 2
    if is_p[half]:
        g[half] = 0.0
    for p in range(2, half):
        q = N - p
        if is_p[p] and is_p[q]:
            a = log_arr[p]
            b = log_arr[q]
            if mode == "W24":
                if rng.random() < 0.5:
                    g[p], g[q] = 2.0 * a, 0.0
                else:
                    g[p], g[q] = 0.0, 2.0 * b
            else:
                if rng.random() < a / (a + b):
                    g[p], g[q] = a + b, 0.0
                else:
                    g[p], g[q] = 0.0, a + b
    return g


def build_A_del_Q(
    N: int, is_p: bytearray, spf: list[int], Lam: list[float], log_arr: list[float]
) -> tuple[list[float], int, float]:
    """Faithful IP-39 Lock 2 A_del^(Q) on central window [N/4, 3N/4]."""
    rng = random.Random(20261231 + N)
    L = log_arr[N]
    Q = max(3, int(math.exp(L / max(1.0, math.log(L)))))
    lo = N // 4
    hi = N - lo
    g = Lam[: N + 1]

    G_set = [p for p in range(lo, hi + 1) if is_p[p] and is_p[N - p] and math.gcd(p, 2 * N) == 1]
    B_set = [p for p in range(lo, hi + 1) if is_p[p] and spf[N - p] > Q and math.gcd(p, 2 * N) == 1]
    M_G = sum(log_arr[p] for p in G_set)
    M_B = sum(log_arr[p] for p in B_set)
    delta = (M_G / (2.0 * M_B)) if M_B > 0.0 else 0.0
    delta = min(delta, 0.5)
    scale = 1.0 / (1.0 - delta) if delta < 1.0 else 1.0

    G_lookup = set(G_set)
    B_lookup = set(B_set)
    if is_p[N // 2]:
        g[N // 2] = 0.0
    for p in range(lo, N // 2):
        q = N - p
        if p in G_lookup and q in G_lookup:
            if rng.random() < 0.5:
                g[p] = log_arr[p] * scale
                g[q] = 0.0
            else:
                g[p] = 0.0
                g[q] = log_arr[q] * scale
    for p in range(lo, hi + 1):
        if is_p[p] and math.gcd(p, 2 * N) == 1 and p not in G_lookup:
            if p in B_lookup:
                g[p] = log_arr[p] * scale
            else:
                if rng.random() < delta:
                    g[p] = 0.0
                else:
                    g[p] = log_arr[p] * scale
    for p in range(2, lo):
        q = N - p
        if is_p[p] and is_p[q]:
            g[q] = 0.0
    return g, Q, delta


# ---------------------------------------------------------------------------
# Fast Pure-Python Radix-2 FFT (exact Parseval & Major/Minor Arc Split)
# ---------------------------------------------------------------------------

def fft_radix2(a: list[complex]) -> list[complex]:
    """Iterative Cooley-Tukey radix-2 FFT (len(a) must be a power of 2)."""
    n = len(a)
    res = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            res[i], res[j] = res[j], res[i]
    length = 2
    while length <= n:
        ang = 2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return res


def major_arc_mask(M: int, N: int, Q: int) -> bytearray:
    """Boolean mask of frequencies j in [0, M) in major arcs M(Q): ||j/M - a/q|| <= Q/N."""
    mask = bytearray(M)
    rad = Q / N
    for q in range(1, Q + 1):
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            center = a / q
            j_lo = math.ceil((center - rad) * M)
            j_hi = math.floor((center + rad) * M)
            for j in range(j_lo, j_hi + 1):
                mask[j % M] = 1
    return mask


# ---------------------------------------------------------------------------
# Suite 1: Exact ZFC Ring-Law Identities & Bleed 1 on Codex's S_N
# ---------------------------------------------------------------------------

def suite1_SN_bleed1(
    is_p: bytearray, log_arr: list[float]
) -> None:
    print("=== Suite 1: Bleed 1 — Exact Gate (2) Global Ring-Law Deficit on Codex's S_N ===")
    scales = [210, 420, 1024, 2310, 4096, 10000, 16384, 30030, 50000, 65536, 100000]
    print(
        f"  {'N':>7s} | {'|D_N|':>5s} | {'R_L1(S_N)':>11s} | {'R_L1/N':>7s} | "
        f"{'R_L1(p>sqrtN)/N':>15s} | {'R_L2(S_N)':>12s} | {'R_L2/(NL)':>9s} | "
        f"{'V_star':>6s} | {'R_Lam(S_N)':>10s}"
    )
    for N in scales:
        P = build_true_P(N, is_p)
        assert exact_integer_ring_check(P, N) == 0, f"True P failed integer ring check at N={N}"
        g_P = intrinsic_prime_power_lift(P, N, log_arr)
        res_P = ring_residuals_1d(g_P, N, log_arr)
        assert float(res_P["R_L1"]) < 1e-8 and float(res_P["R_L2"]) < 1e-8 and float(res_P["R_refl"]) < 1e-7

        S_N, D_N = build_codex_SN(N, is_p)
        r_SN = sum(1 for a in range(2, N) if S_N[a] and S_N[N - a])
        assert r_SN == 0
        r_P = sum(1 for a in range(2, N) if P[a] and P[N - a])
        assert len(D_N) == r_P

        Z = compute_Z_short(N, is_p, log_arr)
        Y = math.isqrt(N)
        v_comp = sum(Z[n] for n in range(Y + 1, N) if S_N[n])
        assert v_comp == 0.0
        v_star = eval_V_star_quick(S_N, N, is_p)
        assert v_star == 0, f"Expected V_star(S_N)==0 at N={N}, got {v_star}"

        g_SN = intrinsic_prime_power_lift(S_N, N, log_arr)
        res_SN = ring_residuals_1d(g_SN, N, log_arr)

        exact_formula = 0.0
        diag_L2 = 0.0
        no_small_L1 = 0.0
        half_sum_lb = 0.0
        for p in D_N:
            lp = log_arr[p]
            pk = p
            cnt = 0
            while pk <= N:
                cnt += N // pk
                pk *= p
            exact_formula += lp * cnt
            diag_L2 += (N // p) * (lp * lp)
            half_sum_lb += (N / 2.0) * lp / p
            if p > Y:
                no_small_L1 += lp * (N // p)

        r_l1 = float(res_SN["R_L1"])
        r_l2 = float(res_SN["R_L2"])
        assert abs(r_l1 - exact_formula) < 1e-6
        assert abs(float(res_SN["e_hat_0"]) + exact_formula) < 1e-6
        assert r_l2 >= diag_L2 - 1e-6
        # Theorem 3.1 (CATCH-R2-3-5): >= universally, strict > iff D_N != empty
        if D_N:
            assert r_l1 > half_sum_lb
        else:
            assert r_l1 == 0.0 and half_sum_lb == 0.0

        r_lam_SN = sum(g_SN[a] * g_SN[N - a] for a in range(1, N))
        r_theta_SN = sum(log_arr[a] * log_arr[N - a] for a in range(2, N) if S_N[a] and S_N[N - a])
        assert r_theta_SN == 0.0

        # Non-decreasing check for S_N^{pp} (CATCH-R2-3-6: strict iff D_N^{pp} \ D_N != empty)
        S_pp, D_pp = build_codex_SN_pp(N, is_p)
        g_pp = intrinsic_prime_power_lift(S_pp, N, log_arr)
        assert sum(g_pp[a] * g_pp[N - a] for a in range(1, N)) == 0.0
        res_pp = ring_residuals_1d(g_pp, N, log_arr)
        r_l1_pp = float(res_pp["R_L1"])
        if len(D_pp) > len(D_N):
            assert r_l1_pp > r_l1 + 1e-9
        else:
            assert abs(r_l1_pp - r_l1) < 1e-9

        L = log_arr[N]
        print(
            f"  {N:7d} | {len(D_N):5d} | {r_l1:11.2f} | {r_l1/N:7.4f} | "
            f"{no_small_L1/N:15.4f} | {r_l2:12.2f} | {r_l2/(N*L):9.4f} | "
            f"{v_star:6d} | {r_lam_SN:10.2f}"
        )

    # Explicit N = 28 prime-power witness
    S28, D28 = build_codex_SN(28, is_p)
    g28 = intrinsic_prime_power_lift(S28, 28, log_arr)
    r_lam_28 = sum(g28[a] * g28[28 - a] for a in range(1, 28))
    assert abs(r_lam_28 - 2.0 * math.log(3) * math.log(19)) < 1e-12
    print(f"  [Prime-power hygiene] N=28: r_S28(28)=0, R(tilde_Lambda_S28; 28)={r_lam_28:.6f} == 2*log(3)*log(19)")

    for N_odd in (10001, 30031, 30033):
        P_odd = build_true_P(N_odd, is_p)
        assert exact_integer_ring_check(P_odd, N_odd) == 0
        g_odd = intrinsic_prime_power_lift(P_odd, N_odd, log_arr)
        res_odd = ring_residuals_1d(g_odd, N_odd, log_arr)
        assert float(res_odd["R_L1"]) < 1e-8 and float(res_odd["R_L2"]) < 1e-8 and float(res_odd["R_refl"]) < 1e-7
        print(f"  [ODD CONTROL] N={N_odd}: exact_int_viol=0, R_L1={float(res_odd['R_L1']):.2e}, R_refl={float(res_odd['R_refl']):.2e}")
    print("[Suite 1 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 2: Bleed 2 — Exact Mod-3 / Smallest q0 AP Deficit & Pigeonhole Checks
# ---------------------------------------------------------------------------

def suite2_SN_bleed2_characters(is_p: bytearray, log_arr: list[float]) -> None:
    print("=== Suite 2: Bleed 2 — Exact Mod-3 / q0 AP Deficit (Theorem 3.3) & Unconditional Pigeonhole ===")
    scales = [210, 420, 1024, 2310, 4096, 10000, 16384, 30030, 50000, 65536, 100000]
    print(
        f"  {'N':>7s} | {'q0':>3s} | {'M(D_N)':>9s} | {'sqrt(N)L':>9s} | "
        f"{'T_q0(P)':>9s} | {'T_q0(S_N)':>10s} | {'|T(SN)/T(P)|':>12s} | {'chi3_err':>10s}"
    )
    for N in scales:
        S_N, D_N = build_codex_SN(N, is_p)
        q0 = smallest_nondividing_odd_prime(N, is_p)
        w_P = [log_arr[n] if is_p[n] else 0.0 for n in range(N)]
        w_SN = [log_arr[n] if S_N[n] else 0.0 for n in range(N)]
        M_DN = sum(log_arr[p] for p in D_N)

        tq_P = ap_T_q(w_P, N, q0)
        tq_SN = ap_T_q(w_SN, N, q0)
        exc_q0 = (log_arr[N - q0] + log_arr[q0] / (q0 - 1)) if is_p[N - q0] else 0.0
        exact_diff = M_DN / (q0 - 1) - exc_q0
        assert abs((tq_SN - tq_P) - exact_diff) < 1e-9, f"T_q0 identity failed at N={N}"

        chi3_str = "3 | N"
        if N % 3 != 0:
            lhs_chi3 = sum((w_SN[n] - w_P[n]) * chi3(n) for n in range(1, N))
            exc_3 = (log_arr[3] + 2.0 * log_arr[N - 3]) if is_p[N - 3] else 0.0
            rhs_chi3 = chi3(N) * M_DN - chi3(N) * exc_3
            assert abs(lhs_chi3 - rhs_chi3) < 1e-9, f"chi_3 identity failed at N={N}"
            chi3_str = f"{abs(lhs_chi3 - rhs_chi3):.1e}"

        ratio = abs(tq_SN) / max(1e-9, abs(tq_P))
        print(
            f"  {N:7d} | {q0:3d} | {M_DN:9.2f} | {math.sqrt(N)*log_arr[N]:9.2f} | "
            f"{tq_P:+9.2f} | {tq_SN:+10.2f} | {ratio:11.2f}x | {chi3_str:>10s}"
        )

    # Unconditional pigeonhole on M = 2000 (N == 2 mod 6 in (M, 5M/2]) — BOTH full AND p > sqrt(5M/2) (CATCH-R2-3-7!)
    M = 2000
    Ns = [n for n in range(M + 2, (5 * M) // 2 + 1, 2) if n % 3 == 2]
    p_lo_large = math.isqrt((5 * M) // 2) + 1  # strictly > sqrt(5M/2) >= sqrt(N) for ALL N in (M, 5M/2]!
    assert p_lo_large * p_lo_large > (5 * M) // 2
    tot_ratio = 0.0
    tot_large = 0.0
    for N in Ns:
        _, D_N = build_codex_SN(N, is_p)
        Y = math.isqrt(N)
        r_l1 = 0.0
        r_large = 0.0
        for p in D_N:
            lp = log_arr[p]
            pk = p
            while pk <= N:
                r_l1 += lp * (N // pk)
                pk *= p
            if p > Y:
                r_large += lp * (N // p)
        tot_ratio += r_l1 / N
        tot_large += r_large / N
    avg_ratio = tot_ratio / len(Ns)
    avg_large = tot_large / len(Ns)

    sum_p_inv = sum(log_arr[p] / p for p in range(7, M // 2 + 1) if is_p[p] and p % 3 == 1)
    sum_p_inv_large = sum(log_arr[p] / p for p in range(p_lo_large, M // 2 + 1) if is_p[p] and p % 3 == 1)
    sum_q = sum(q for q in range(M, 2 * M + 1) if is_p[q] and q % 3 == 1)
    pigeonhole_lb = (sum_p_inv * sum_q) / (2.5 * M * len(Ns))
    pigeonhole_lb_large = (sum_p_inv_large * sum_q) / (2.5 * M * len(Ns))
    assert avg_ratio > pigeonhole_lb > 0.25
    assert avg_large > pigeonhole_lb_large > 0.15
    print(
        f"  [Unconditional Pigeonhole M={M}, {len(Ns)} evens N==2 mod 6 in (M, 5M/2]]: "
        f"full avg={avg_ratio:.4f} > LB={pigeonhole_lb:.4f} | "
        f"large-only (p>sqrt(5M/2)={p_lo_large}) avg={avg_large:.4f} > LB={pigeonhole_lb_large:.4f}"
    )
    print("[Suite 2 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 3: Complete 15-Adversary Unified Scorecard (ALL 11 Even Scales)
# ---------------------------------------------------------------------------

def suite3_full_adversary_matrix(
    is_p: bytearray, spf: list[int], lam: list[int], Lam: list[float], log_arr: list[float]
) -> None:
    print("=== Suite 3: Complete 15-Adversary Gate (1)+(2)+AP Scorecard (ALL 11 Even Scales) ===")
    all_even_scales = (210, 420, 1024, 2310, 4096, 10000, 16384, 30030, 50000, 65536, 100000)
    full_print_scales = {210, 2310, 10000, 16384, 30030, 50000, 65536, 100000}
    for N in all_even_scales:
        q0 = smallest_nondividing_odd_prime(N, is_p)
        Y = math.isqrt(N)
        Z = compute_Z_short(N, is_p, log_arr)
        P = build_true_P(N, is_p)
        S_N, D_N = build_codex_SN(N, is_p)
        S_reopt_Q, info_Q = build_SN_reopt(N, is_p, spf, log_arr, balanced_only=False)
        S_reopt_bal, info_bal = build_SN_reopt(N, is_p, spf, log_arr, balanced_only=True)
        S_adel = build_A_del(N, is_p)
        S_sglob = build_S_global(N, is_p)
        S_2mir = build_A_dark_2mir(N, is_p)
        S_rough, Q_rough = build_A_del_rough_comp(N, is_p, spf)
        S_ip14 = build_IP14_set(N, is_p, spf)

        g_P = intrinsic_prime_power_lift(P, N, log_arr)
        g_W24 = build_Lock12_star_sym(N, is_p, Lam, log_arr, "W24")
        g_W25 = build_Lock12_star_sym(N, is_p, Lam, log_arr, "W25")
        g_AdelQ, Q_l2, _ = build_A_del_Q(N, is_p, spf, Lam, log_arr)

        lb_L1 = sum(log_arr[p] for p in D_N if p <= N // 2)
        lb_L2 = sum(log_arr[p] ** 2 for p in D_N if p <= N // 2)
        r_theta = sum(log_arr[p] * log_arr[N - p] for p in D_N)
        R_Lam_N = sum(Lam[m] * Lam[N - m] for m in range(1, N))
        theta_true = sum(log_arr[p] for p in range(2, N) if is_p[p])

        verbose = N in full_print_scales
        if verbose:
            print(
                f"\n  --- Scale N = {N} (q0={q0}, |D_N|={len(D_N)}, "
                f"Thm3.2 LB_L1={lb_L1:.1f}, r_theta={r_theta:.1f}, R_Lam={R_Lam_N:.1f}) ---"
            )
            print(
                f"    {'Adversary':16s} | {'dTheta':>9s} | {'T_q0':>9s} | {'V_bool':>8s} | "
                f"{'V_comp':>7s} | {'R_L1':>11s} | {'R_L2':>12s} | {'R_refl':>12s} | {'e_hat(0)':>11s}"
            )

        models_1d: list[tuple[str, list[float], bytearray | None]] = [
            ("True Lambda", g_P, P),
            ("Codex S_N", intrinsic_prime_power_lift(S_N, N, log_arr), S_N),
            ("S_N_reopt(Q)", intrinsic_prime_power_lift(S_reopt_Q, N, log_arr), S_reopt_Q),
            ("S_N_reopt(bal)", intrinsic_prime_power_lift(S_reopt_bal, N, log_arr), S_reopt_bal),
            ("A_del (hi)", intrinsic_prime_power_lift(S_adel, N, log_arr), S_adel),
            ("Lock11 S_glob", intrinsic_prime_power_lift(S_sglob, N, log_arr), S_sglob),
            ("A_dark^2mir", intrinsic_prime_power_lift(S_2mir, N, log_arr), S_2mir),
            (f"A_del_rough(Q{Q_rough})", intrinsic_prime_power_lift(S_rough, N, log_arr), S_rough),
            ("IP-14 (rough)", intrinsic_prime_power_lift(S_ip14, N, log_arr), S_ip14),
            ("Lock12 W24-2", g_W24, None),
            ("Lock12 W25-2", g_W25, None),
            (f"A_del^(Q={Q_l2})", g_AdelQ, None),
        ]

        min_adv_L1 = float("inf")
        min_adv_refl = float("inf")
        for name, g, S_opt in models_1d:
            r_p_g = sum(g[p] * g[N - p] for p in D_N)
            if name != "True Lambda":
                assert r_p_g == 0.0, f"{name} leaked prime pair at N={N}: {r_p_g}"
            assert g[1] == 0.0

            res = ring_residuals_1d(g, N, log_arr)
            r_l1 = float(res["R_L1"])
            r_l2 = float(res["R_L2"])
            r_refl = float(res["R_refl"])
            e_hat_0 = float(res["e_hat_0"])

            if S_opt is not None:
                w_lin = [log_arr[n] if S_opt[n] else 0.0 for n in range(N)]
                v_c = sum(Z[n] for n in range(Y + 1, N) if S_opt[n])
                vb = 0.0
            else:
                w_lin = [g[n] - (Lam[n] - (log_arr[n] if is_p[n] else 0.0)) for n in range(N)]
                v_c = 0.0
                vb = v_bool_1d(w_lin + [0.0], N, log_arr)

            dtheta = sum(w_lin[2:N]) - theta_true
            tq = ap_T_q(w_lin, N, q0)

            if name == "True Lambda":
                assert r_l1 < 1e-8 and r_l2 < 1e-8 and r_refl < 1e-7
            else:
                assert r_l1 >= lb_L1 - 1e-6
                assert r_l2 >= lb_L2 - 1e-6
                assert r_refl >= r_theta - 1e-6
                min_adv_L1 = min(min_adv_L1, r_l1)
                min_adv_refl = min(min_adv_refl, r_refl)

            if verbose:
                print(
                    f"    {name:16s} | {dtheta:+9.1f} | {tq:+9.2f} | {vb:8.1f} | "
                    f"{v_c:7.1f} | {r_l1:11.1f} | {r_l2:12.1f} | "
                    f"{r_refl:12.1f} | {e_hat_0:+11.1f}"
                )

        w_reopt_Q = [log_arr[n] if S_reopt_Q[n] else 0.0 for n in range(N)]
        w_reopt_bal = [log_arr[n] if S_reopt_bal[n] else 0.0 for n in range(N)]
        w_true = [log_arr[n] if is_p[n] else 0.0 for n in range(N)]
        if N >= 1024:
            assert abs(sum(w_reopt_Q) - sum(w_true)) < 2.0 * q0 * log_arr[N]
            assert abs(ap_T_q(w_reopt_Q, N, q0) - ap_T_q(w_true, N, q0)) < 2.0 * log_arr[N]

        Y0_cube = int(N ** (1.0 / 3.0))

        def div_excess_sum(w_cand: list[float], q_lim: int) -> tuple[float, float]:
            tot = 0.0
            mx = 0.0
            for q in range(2, q_lim + 1):
                if is_p[q]:
                    s = sum(w_cand[m] - w_true[m] for m in range(q, N, q))
                    as_ = abs(s)
                    tot += as_
                    if as_ > mx:
                        mx = as_
            return tot, mx

        tot_q3, mx_q3 = div_excess_sum(w_reopt_Q, Y0_cube)
        tot_b3, mx_b3 = div_excess_sum(w_reopt_bal, Y0_cube)
        tot_b2, mx_b2 = div_excess_sum(w_reopt_bal, Y)

        # Verify Theorem 3.4 Vise Jaw 3 exact ZFC counting bound M(C_{P^- <= Q}) <= theta(Q) + sum_{q<=Q} |sum_{q|a} Delta(a)|
        for S_cand, w_cand, Q_chk in (
            (S_reopt_Q, w_reopt_Q, Y0_cube),
            (S_reopt_bal, w_reopt_bal, Y0_cube),
            (S_reopt_bal, w_reopt_bal, Y),
        ):
            m_low = sum(log_arr[c] for c in range(4, N) if S_cand[c] and (not is_p[c]) and spf[c] <= Q_chk)
            th_Q = sum(log_arr[q] for q in range(2, Q_chk + 1) if is_p[q])
            tot_exc, _ = div_excess_sum(w_cand, Q_chk)
            assert m_low <= th_Q + tot_exc + 1e-8

        r_refl_delPP = sum(Lam[m] * Lam[N - m] for m in range(1, N))
        r_refl_wminus_top = sum(abs(lam[m] * lam[N - m]) * Lam[m] * Lam[N - m] for m in range(1, N))
        assert abs(r_refl_delPP - R_Lam_N) < 1e-9
        assert abs(r_refl_wminus_top - R_Lam_N) < 1e-9
        lam_Lam = [lam[n] * Lam[n] for n in range(N + 1)]
        conv_lam = ring_convolution_1_star(lam_Lam, N)
        r_refl_wminus_glob = sum(abs(conv_lam[m] * conv_lam[N - m]) for m in range(1, N))
        assert r_refl_wminus_glob >= r_theta - 1e-6
        r_refl_wevil_top = r_theta

        if verbose:
            if N <= 16384:
                vs_q = eval_V_star_quick(S_reopt_Q, N, is_p)
                vs_b = eval_V_star_quick(S_reopt_bal, N, is_p)
                vs_str = f" | V_star(Q)={vs_q}, V_star(bal)={vs_b}"
            else:
                vs_str = ""
            print(
                f"    [Reopt diag N={N}] Q-reopt: ins={int(info_Q['inserted_cnt'])}, min_spf={int(info_Q['min_spf'])}, "
                f"Sec10.3(q<=N^1/3) sum={tot_q3:.1f} max={mx_q3:.1f} | "
                f"bal-reopt: ins={int(info_bal['inserted_cnt'])}, bal_semi={int(info_bal['bal_cnt'])}, "
                f"q<=N^1/3 max={mx_b3:.1f}, q<=sqrtN sum={tot_b2:.1f} max={mx_b2:.1f}{vs_str}"
            )
            print(
                f"    {'W_delPP (2D)':16s} | {'---':>9s} | {'---':>9s} | {'0.0':>8s} | "
                f"{'0.0':>7s} | {'---':>11s} | {'---':>12s} | {r_refl_delPP:12.1f} | {'(exact R_Lam)':>11s}"
            )
            print(
                f"    {'W_-^top (2D)':16s} | {'---':>9s} | {'---':>9s} | {'>0 (G1)':>8s} | "
                f"{'---':>7s} | {'---':>11s} | {'---':>12s} | {r_refl_wminus_top:12.1f} | {'(exact R_Lam)':>11s}"
            )
            print(
                f"    {'W_-^glob (2D)':16s} | {'---':>9s} | {'---':>9s} | {'>0 (G1)':>8s} | "
                f"{'---':>7s} | {'---':>11s} | {'---':>12s} | {r_refl_wminus_glob:12.1f} | {'(Theta(NL^2))':>11s}"
            )
            print(
                f"    {'W_evil^top (2D)':16s} | {'---':>9s} | {'---':>9s} | {'>0 (G1)':>8s} | "
                f"{'---':>7s} | {'---':>11s} | {'---':>12s} | {r_refl_wevil_top:12.1f} | {'(>= r_theta)':>11s}"
            )
        else:
            print(
                f"  [Compact PASS N={N:5d}] 15/15 adversaries killed | True Lambda=0.0 | "
                f"min_1D R_L1={min_adv_L1:7.1f} (>= LB {lb_L1:6.1f}) | "
                f"min R_refl={min_adv_refl:9.1f} (>= r_theta {r_theta:7.1f})"
            )

    print("\n[Suite 3 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 4: Theorem 3.2 Arbitrary g(1) = c >= 0 Active-Interval Convexity Check
# ---------------------------------------------------------------------------

def suite4_arbitrary_g1_convexity(is_p: bytearray, log_arr: list[float]) -> None:
    print("=== Suite 4: Theorem 3.2 Arbitrary g(1) = c >= 0 Active-Interval Convexity ===")
    for N in (100, 10000, 16384, 65536):
        lo, hi = N // 4, (3 * N) // 4
        K_mid = sum(1 for p in range(lo, N // 2 + 1) if is_p[p] and is_p[N - p] and (N - p) <= hi)
        assert 1 <= K_mid < N / 4.0 - 1.0
        c_star = math.log(K_mid + 1)
        log_N4 = math.log(N / 4.0)
        assert 0.0 < c_star < log_N4
        F_star = K_mid * (1.0 + math.log(N / (4.0 * (K_mid + 1)))) - math.log(K_mid + 1)

        def F_eval(c: float) -> float:
            u = min(c, log_arr[N])
            return max(0.0, math.exp(u) - u - 1.0) + K_mid * max(0.0, log_N4 - c)

        min_exact = float("inf")
        # Check active interval [0, log(N/4)] (strictly convex) AND saturated tail [log(N/4), 2*log(N)] (non-decreasing)
        for step in range(1, 200):
            c = log_N4 * step / 200.0
            K = min(N, int(math.exp(c)))
            disc_sum = K * c - sum(log_arr[1 : K + 1])
            integ_lb = math.exp(c) - c - 1.0
            assert disc_sum >= integ_lb - 1e-9
            exact_val = disc_sum + K_mid * max(0.0, log_N4 - c)
            assert exact_val >= F_star - 1e-8
            if exact_val < min_exact:
                min_exact = exact_val

        # Verify saturated tail c >= log(N/4) is non-decreasing and >= F(log(N/4)) > F(c_star)
        prev_val = F_eval(log_N4)
        assert prev_val > F_star
        for step in range(1, 50):
            c = log_N4 + (2.0 * log_arr[N] - log_N4) * step / 50.0
            cur_val = F_eval(c)
            assert cur_val >= prev_val - 1e-12
            prev_val = cur_val

        print(
            f"  N={N:6d}: K_mid={K_mid:4d}, c*={c_star:.4f} < log(N/4)={log_N4:.4f}, "
            f"F(c*)={F_star:9.4f} <= discrete min={min_exact:9.4f} < F(log(N/4))={F_eval(log_N4):9.2f}"
        )
    print("[Suite 4 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 5: Scale Truncation Cutoff + Exact Radix-2 FFT Major/Minor Arc Split
# ---------------------------------------------------------------------------

def suite5_truncation_and_fft(
    is_p: bytearray, spf: list[int], Lam: list[float], log_arr: list[float]
) -> None:
    print("=== Suite 5: Scale Truncation & Exact Radix-2 FFT Parseval / Arc Split ===")

    for N in (10000, 65536):
        S_N, _ = build_codex_SN(N, is_p)
        S_adel = build_A_del(N, is_p)
        S_sglob = build_S_global(N, is_p)
        g_SN = intrinsic_prime_power_lift(S_N, N, log_arr)
        g_adel = intrinsic_prime_power_lift(S_adel, N, log_arr)
        g_sglob = intrinsic_prime_power_lift(S_sglob, N, log_arr)
        g_W24 = build_Lock12_star_sym(N, is_p, Lam, log_arr, "W24")

        print(f"  [Scale Truncation N={N}] R_L1(g; M):")
        for name, g in (("Codex S_N", g_SN), ("A_del (hi)", g_adel), ("S_global", g_sglob), ("Lock12 W24", g_W24)):
            vals = [float(ring_residuals_1d(g, N, log_arr, M_cut=M)["R_L1"]) for M in (N // 4, N // 2, (3 * N) // 4, N)]
            if name in ("A_del (hi)", "S_global") and (not is_p[N // 2]):
                assert vals[0] < 1e-8 and vals[1] < 1e-8
            else:
                assert vals[1] > 0.0
            print(
                f"    {name:12s}: M=N/4: {vals[0]:9.1f} | M=N/2: {vals[1]:9.1f} | "
                f"M=3N/4: {vals[2]:9.1f} | M=N: {vals[3]:9.1f}"
            )

    print("\n  [Exact Radix-2 FFT Parseval (e_hat_{<N} & e_hat_{<=N}), Arc Split & Bilinear <e, R_N e>]:")
    for N in (1024, 4096, 16384):
        M_fft = 2 * N
        Q1 = max(2, int(N ** 0.25))
        Q2 = max(2, int(math.sqrt(N) / log_arr[N]))
        mask1 = major_arc_mask(M_fft, N, Q1)
        mask2 = major_arc_mask(M_fft, N, Q2)
        meas1 = sum(mask1) / M_fft
        meas2 = sum(mask2) / M_fft

        S_N, D_N = build_codex_SN(N, is_p)
        S_reopt, _ = build_SN_reopt(N, is_p, spf, log_arr, balanced_only=False)
        S_adel = build_A_del(N, is_p)
        S_sglob = build_S_global(N, is_p)
        S_2mir = build_A_dark_2mir(N, is_p)
        S_rough, _ = build_A_del_rough_comp(N, is_p, spf)
        g_W24 = build_Lock12_star_sym(N, is_p, Lam, log_arr, "W24")
        g_W25 = build_Lock12_star_sym(N, is_p, Lam, log_arr, "W25")
        r_theta = sum(log_arr[p] * log_arr[N - p] for p in D_N)

        print(
            f"  --- FFT Scale N = {N} (M_fft={M_fft}, Q1=N^(1/4)={Q1} [meas={100*meas1:.2f}%], "
            f"Q2=sqrt(N)/L={Q2} [meas={100*meas2:.2f}%], r_theta={r_theta:.1f}) ---"
        )
        print(
            f"    {'Adversary':14s} | {'R_L2(<N)':>11s} | {'|e(N)|^2':>8s} | {'DC_frac':>7s} | "
            f"{'Maj(Q1)%':>8s} | {'Maj(Q2)%':>8s} | {'Min(Q2)%':>8s} | {'<e, R_N e>':>12s}"
        )
        fft_models = [
            ("Codex S_N", intrinsic_prime_power_lift(S_N, N, log_arr)),
            ("S_N_reopt(Q)", intrinsic_prime_power_lift(S_reopt, N, log_arr)),
            ("A_del (hi)", intrinsic_prime_power_lift(S_adel, N, log_arr)),
            ("Lock11 S_glob", intrinsic_prime_power_lift(S_sglob, N, log_arr)),
            ("A_dark^2mir", intrinsic_prime_power_lift(S_2mir, N, log_arr)),
            ("A_del_rough", intrinsic_prime_power_lift(S_rough, N, log_arr)),
            ("Lock12 W24-2", g_W24),
            ("Lock12 W25-2", g_W25),
        ]
        for name, g in fft_models:
            res = ring_residuals_1d(g, N, log_arr)
            err = res["err"]
            assert isinstance(err, list)
            vec_lt = [0.0j] * M_fft
            for n in range(1, N):
                vec_lt[n] = complex(err[n], 0.0)
            spec_lt = fft_radix2(vec_lt)

            l2_lt_direct = float(res["R_L2_ltN"])
            l2_full_direct = float(res["R_L2"])
            eN_sq = err[N] * err[N]
            l2_lt_fft = sum((s.real * s.real + s.imag * s.imag) for s in spec_lt) / M_fft
            assert abs(l2_lt_direct - l2_lt_fft) < 1e-6 * max(1.0, l2_lt_direct)
            assert abs((l2_full_direct - l2_lt_fft) - eN_sq) < 1e-6 * max(1.0, l2_full_direct)

            bil_fft = sum((spec_lt[j] * spec_lt[j]).real * (1.0 if (j % 2 == 0) else -1.0) for j in range(M_fft)) / M_fft
            bil_direct = float(res["bil_e_RNe"])
            assert abs(bil_fft - bil_direct) < 1e-6 * max(1.0, l2_lt_direct)

            if name == "Codex S_N":
                assert bil_direct >= r_theta - 1e-6
            elif name == "A_del (hi)":
                assert abs(bil_direct) < 1e-9

            dc_energy = (spec_lt[0].real * spec_lt[0].real + spec_lt[0].imag * spec_lt[0].imag) / M_fft
            maj1 = sum((spec_lt[j].real ** 2 + spec_lt[j].imag ** 2) for j in range(M_fft) if mask1[j]) / M_fft
            maj2 = sum((spec_lt[j].real ** 2 + spec_lt[j].imag ** 2) for j in range(M_fft) if mask2[j]) / M_fft
            min2 = l2_lt_fft - maj2

            print(
                f"    {name:14s} | {l2_lt_direct:11.1f} | {eN_sq:8.2e} | {100*dc_energy/l2_lt_fft:6.2f}% | "
                f"{100*maj1/l2_lt_fft:7.2f}% | {100*maj2/l2_lt_fft:7.2f}% | {100*min2/l2_lt_fft:7.2f}% | "
                f"{bil_direct:+12.1f}"
            )

    print("[Suite 5 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 6: Brutal Honesty Check (0 = 0 Tautology Logical Control on Odd N)
# ---------------------------------------------------------------------------

def suite6_brutal_honesty_control(is_p: bytearray, log_arr: list[float]) -> None:
    print("=== Suite 6: Brutal Honesty Logical Control (Odd Zero-Representation Controls) ===")
    for N_odd in (10001, 30031, 30033):
        lo, hi = N_odd // 3 + 1, (2 * N_odd) // 3
        r_odd = sum(1 for a in range(2, N_odd) if is_p[a] and is_p[N_odd - a])
        r_mid = sum(1 for a in range(lo, hi + 1) if is_p[a] and is_p[N_odd - a])
        assert r_mid == 0
        if N_odd in (10001, 30033):
            assert r_odd == 0
        else:
            assert r_odd == 2 and is_p[30029]
        P = build_true_P(N_odd, is_p)
        g_P = intrinsic_prime_power_lift(P, N_odd, log_arr)
        res = ring_residuals_1d(g_P, N_odd, log_arr)
        q0 = smallest_nondividing_odd_prime(N_odd, is_p)
        w_P = [log_arr[n] if is_p[n] else 0.0 for n in range(N_odd)]
        tq = ap_T_q(w_P, N_odd, q0)
        assert float(res["R_L1"]) < 1e-8 and float(res["R_L2"]) < 1e-8 and float(res["R_refl"]) < 1e-7
        assert abs(float(res["bil_e_RNe"])) < 1e-8
        note = "global r_P=0" if r_odd == 0 else "r_P=2 via 2+30029, r_mid=0"
        print(
            f"  N_odd={N_odd}: r_P={r_odd}, r_mid={r_mid} ({note}; logical control, NOT an even counterexample), "
            f"exact_int_viol={exact_integer_ring_check(P, N_odd)}, R_L1={float(res['R_L1']):.2e}, T_{q0}={tq:+.2f}"
        )
    print("[Suite 6 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# Suite 7: Codex Round-2 All-12-Catches Regression & Boundary Audit Suite
# ---------------------------------------------------------------------------

def suite7_codex_r2_regressions(
    is_p: bytearray, spf: list[int], mu: list[int], Lam: list[float], log_arr: list[float]
) -> None:
    print("=== Suite 7: Codex Round-2 All-12-Catches Regression & Boundary Audit ===")

    # 7.1 CATCH-R2-3-5 (FATAL): Theorem 3.1 >= universally, strict > iff D_N != empty
    # Check D_N == empty case on odd composite N = 10001 (0 == 0 exact tie),
    # and strict > on all even N in [6, 200] where D_N != empty!
    S_10001, D_10001 = build_codex_SN(10001, is_p)
    assert len(D_10001) == 0
    res_10001 = ring_residuals_1d(intrinsic_prime_power_lift(S_10001, 10001, log_arr), 10001, log_arr)
    assert float(res_10001["R_L1"]) < 1e-9  # 0 == 0 when D_N == empty!
    for N_even in range(6, 202, 2):
        SN_e, DN_e = build_codex_SN(N_even, is_p)
        r_l1_e = float(ring_residuals_1d(intrinsic_prime_power_lift(SN_e, N_even, log_arr), N_even, log_arr)["R_L1"])
        lb_e = (N_even / 2.0) * sum(log_arr[p] / p for p in DN_e)
        assert (r_l1_e > lb_e) if DN_e else (r_l1_e == 0.0 and lb_e == 0.0)
    print("  [7.1 CATCH-R2-3-5] PASS: Thm 3.1 >= universally; 0==0 at D_10001=empty; strict > on all even N in [6,200].")

    # 7.2 CATCH-R2-3-6 (MAJOR): N = 328 exact tie for D_N^{pp} == D_N (size 20), vs N = 28 strict >
    S328, D328 = build_codex_SN(328, is_p)
    S328_pp, D328_pp = build_codex_SN_pp(328, is_p)
    assert len(D328) == 20 and len(D328_pp) == 20 and set(D328) == D328_pp and S328 == S328_pp
    l1_328 = float(ring_residuals_1d(intrinsic_prime_power_lift(S328, 328, log_arr), 328, log_arr)["R_L1"])
    l1_328_pp = float(ring_residuals_1d(intrinsic_prime_power_lift(S328_pp, 328, log_arr), 328, log_arr)["R_L1"])
    assert abs(l1_328_pp - l1_328) < 1e-12
    S28, D28 = build_codex_SN(28, is_p)
    S28_pp, D28_pp = build_codex_SN_pp(28, is_p)
    assert D28_pp - set(D28) != set()
    l1_28 = float(ring_residuals_1d(intrinsic_prime_power_lift(S28, 28, log_arr), 28, log_arr)["R_L1"])
    l1_28_pp = float(ring_residuals_1d(intrinsic_prime_power_lift(S28_pp, 28, log_arr), 28, log_arr)["R_L1"])
    assert l1_28_pp > l1_28 + 1.0
    print(
        f"  [7.2 CATCH-R2-3-6] PASS: N=328 exact tie |D_328^pp|==|D_328|==20, "
        f"R_L1={l1_328:.6f}=={l1_328_pp:.6f}; N=28 strict {l1_28:.4f} < {l1_28_pp:.4f}."
    )

    # 7.3 CATCH-R2-3-1 (MAJOR): Three counterexamples refuting universal strict monotonicity of backfill
    ce_specs = [
        (100, [55], 3, math.log(11.0 / 5.0), False),
        (16, [15], 3, math.log(15.0), True),
        (36, [35], 5, math.log(35.0), True),
    ]
    for N_ce, C_ce, q0_ce, expected_drop, check_loose_thresh in ce_specs:
        SN_ce, DN_ce = build_codex_SN(N_ce, is_p)
        SC_ce = bytearray(SN_ce)
        for c in C_ce:
            assert (not is_p[c]) and (spf[c] ** 3 > N_ce)
            SC_ce[c] = 1
        assert sum(1 for a in range(2, N_ce) if SC_ce[a] and SC_ce[N_ce - a]) == 0
        l1_before = float(ring_residuals_1d(intrinsic_prime_power_lift(SN_ce, N_ce, log_arr), N_ce, log_arr)["R_L1"])
        l1_after = float(ring_residuals_1d(intrinsic_prime_power_lift(SC_ce, N_ce, log_arr), N_ce, log_arr)["R_L1"])
        assert l1_after < l1_before
        assert abs((l1_before - l1_after) - expected_drop) < 1e-11
        # Verify surviving local per-point ZFC lower bound in Theorem 3.4 Vise Jaw 1!
        local_lb = sum(log_arr[p] for p in DN_ce)
        for c in C_ce:
            x = c
            while x > 1:
                p = spf[x]
                if SC_ce[p]:
                    local_lb += log_arr[p]
                x //= p
        assert l1_after >= local_lb - 1e-11

        wP = [log_arr[n] if is_p[n] else 0.0 for n in range(N_ce)]
        wC = [log_arr[n] if SC_ce[n] else 0.0 for n in range(N_ce)]
        dM = abs(sum(wC) - sum(wP))
        dT = abs(ap_T_q(wC, N_ce, q0_ce) - ap_T_q(wP, N_ce, q0_ce))
        if check_loose_thresh:
            assert dM < math.sqrt(N_ce) * (log_arr[N_ce] ** 2)
            assert dT < log_arr[N_ce]
        print(
            f"  [7.3 CATCH-R2-3-1] PASS: N={N_ce:3d}, C={C_ce}, q0={q0_ce}: r_S=0, "
            f"R_L1 {l1_before:.6f} -> {l1_after:.6f} (exact drop={l1_before - l1_after:.6f}), "
            f"|dM|={dM:.4f}, |dT_q0|={dT:.4f}, local_LB={local_lb:.4f} <= {l1_after:.4f}."
        )

    # 7.3b CATCH-R2-3-2 (MAJOR): Exact ZFC counting bound M(C_{P^- <= Q}) <= theta(Q) + sum_{q<=Q}|sum_{q|a}Delta(a)|
    S_bal65, info_bal65 = build_SN_reopt(65536, is_p, spf, log_arr, balanced_only=True)
    w_bal65 = [log_arr[n] if S_bal65[n] else 0.0 for n in range(65536)]
    w_P65 = [log_arr[n] if is_p[n] else 0.0 for n in range(65536)]
    for Q_chk, label in ((40, "N^(1/3)=40"), (256, "sqrt(N)=256")):
        m_low = sum(log_arr[c] for c in range(4, 65536) if S_bal65[c] and (not is_p[c]) and spf[c] <= Q_chk)
        th_Q = sum(log_arr[q] for q in range(2, Q_chk + 1) if is_p[q])
        exc_sum = sum(
            abs(sum(w_bal65[m] - w_P65[m] for m in range(q, 65536, q)))
            for q in range(2, Q_chk + 1)
            if is_p[q]
        )
        assert m_low <= th_Q + exc_sum + 1e-8
        if Q_chk == 40:
            assert m_low == 0.0 and int(info_bal65["bal_cnt"]) == int(info_bal65["inserted_cnt"]) == 819
        print(
            f"  [7.3b CATCH-R2-3-2] PASS: N=65536 S_N_reopt(bal) at Q={label}: "
            f"M(C_{{P^-<=Q}})={m_low:.2f} <= theta(Q)+sum|div_Delta|={th_Q + exc_sum:.2f} (819/819 finite construction)."
        )

    # 7.4 CATCH-R2-3-7 (MINOR): Scale cutoff N = 100 (max = N - 3) vs N = 102 (max = N - 5)
    _, D100 = build_codex_SN(100, is_p)
    _, D102 = build_codex_SN(102, is_p)
    assert max(D100) == 97 == 100 - 3
    assert max(D102) == 97 == 102 - 5
    print(f"  [7.4 CATCH-R2-3-7] PASS: max(D_100)={max(D100)}=N-3 vs max(D_102)={max(D102)}=N-5 (N-3 is uniform worst-case).")

    # 7.5 CATCH-R2-3-9 (MAJOR): Composite-modulus divisor-wave identity with lcm(q, d)
    # Exact Codex test: N = 10, q = 4, delta(2) = 1
    N_dw, q_dw = 10, 4
    delta_dw = [0.0] * N_dw
    delta_dw[2] = 1.0
    e_dw = ring_convolution_1_star(delta_dw + [0.0], N_dw)
    lhs_dw = sum(e_dw[n] for n in range(1, N_dw) if n % q_dw == 0) - sum(e_dw[1:N_dw]) / q_dw
    rhs_lcm = sum(
        delta_dw[d] * ((N_dw - 1) // math.lcm(q_dw, d) - ((N_dw - 1) // d) / q_dw)
        for d in range(1, N_dw)
    )
    rhs_buggy_qd = (
        ((q_dw - 1) / q_dw) * sum(delta_dw[d] * ((N_dw - 1) // d) for d in range(1, N_dw) if d % q_dw == 0)
        + sum(
            delta_dw[d] * ((N_dw - 1) // (q_dw * d) - ((N_dw - 1) // d) / q_dw)
            for d in range(1, N_dw)
            if d % q_dw != 0
        )
    )
    assert abs(lhs_dw - 1.0) < 1e-12 and abs(rhs_lcm - 1.0) < 1e-12 and abs(rhs_buggy_qd - 0.0) < 1e-12
    # General check on S_1000 across prime & composite q
    S1000, _ = build_codex_SN(1000, is_p)
    g1000 = intrinsic_prime_power_lift(S1000, 1000, log_arr)
    delta1000 = [g1000[d] - Lam[d] for d in range(1000)]
    e1000 = ring_convolution_1_star(delta1000 + [0.0], 1000)
    for q_test in (2, 3, 4, 6, 8, 9, 10, 12, 15, 20):
        lhs_t = sum(e1000[n] for n in range(1, 1000) if n % q_test == 0) - sum(e1000[1:1000]) / q_test
        rhs_t = (
            ((q_test - 1) / q_test) * sum(delta1000[d] * (999 // d) for d in range(1, 1000) if d % q_test == 0)
            + sum(
                delta1000[d] * (999 // math.lcm(q_test, d) - (999 // d) / q_test)
                for d in range(1, 1000)
                if d % q_test != 0
            )
        )
        assert abs(lhs_t - rhs_t) < 1e-9, f"Composite-q identity failed at q={q_test}"
    print(
        f"  [7.5 CATCH-R2-3-9] PASS: N=10, q=4, delta(2)=1: LHS={lhs_dw:.1f}, lcm={rhs_lcm:.1f} "
        f"(old qd={rhs_buggy_qd:.1f}); 10 composite/prime moduli verified on S_1000."
    )

    # 7.6 CATCH-R2-3-10 (MAJOR): Exact Parseval endpoint |e(N)|^2 at N = 10, S_10
    S10, _ = build_codex_SN(10, is_p)
    res10 = ring_residuals_1d(intrinsic_prime_power_lift(S10, 10, log_arr), 10, log_arr)
    err10 = res10["err"]
    assert isinstance(err10, list)
    assert abs(err10[10] + math.log(5.0)) < 1e-12
    full10 = float(res10["R_L2"])
    trunc10 = float(res10["R_L2_ltN"])
    assert abs((full10 - trunc10) - (math.log(5.0) ** 2)) < 1e-12
    # Also verify BOTH e_hat_{<=10} and e_hat_{<10} via exact radix-2 FFT (M_fft = 32)
    M_fft10 = 32
    vec_full10 = [0.0j] * M_fft10
    vec_trunc10 = [0.0j] * M_fft10
    for n in range(1, 11):
        vec_full10[n] = complex(err10[n], 0.0)
        if n < 10:
            vec_trunc10[n] = complex(err10[n], 0.0)
    spec_full10 = fft_radix2(vec_full10)
    spec_trunc10 = fft_radix2(vec_trunc10)
    fft_full10 = sum(s.real ** 2 + s.imag ** 2 for s in spec_full10) / M_fft10
    fft_trunc10 = sum(s.real ** 2 + s.imag ** 2 for s in spec_trunc10) / M_fft10
    assert abs(fft_full10 - full10) < 1e-12 and abs(fft_trunc10 - trunc10) < 1e-12
    print(
        f"  [7.6 CATCH-R2-3-10] PASS: N=10, S_10: full={full10:.8f}, trunc(<10)={trunc10:.8f}, "
        f"diff={full10 - trunc10:.8f} == (log 5)^2={math.log(5.0)**2:.8f} (FFT verified)."
    )

    # 7.7 Signed g_c = Lambda + c*mu Boundary Test at N = 100 (Sharpness of g >= 0 in Theorem 3.2)
    A100 = len(D100)
    B100 = sum(log_arr[p] for p in D100)
    C100 = sum(log_arr[p] * log_arr[100 - p] for p in D100)
    disc100 = B100 * B100 - A100 * C100
    assert disc100 > 0.0  # Guaranteed by Chebyshev's rearrangement inequality whenever |D_N| >= 2
    c_minus = (B100 - math.sqrt(disc100)) / A100
    g_signed = [0.0] + [Lam[n] + c_minus * mu[n] for n in range(1, 101)]
    res_signed = ring_residuals_1d(g_signed, 100, log_arr)
    err_signed = res_signed["err"]
    assert isinstance(err_signed, list)
    assert abs(err_signed[1] - c_minus) < 1e-12
    assert max(abs(err_signed[n]) for n in range(2, 101)) < 1e-12
    rp_signed = sum(g_signed[p] * g_signed[100 - p] for p in D100)
    assert abs(rp_signed) < 1e-12
    K_mid_100 = sum(1 for p in range(25, 51) if is_p[p] and is_p[100 - p] and (100 - p) <= 75)
    F_star_100 = K_mid_100 * (1.0 + math.log(100.0 / (4.0 * (K_mid_100 + 1)))) - math.log(K_mid_100 + 1)
    assert float(res_signed["R_L1"]) < F_star_100
    assert g_signed[2] < 0.0  # Proves g >= 0 is violated (sharpness of hypothesis, NOT counterexample!)
    print(
        f"  [7.7 Signed g_c Boundary N=100] PASS: c_-={c_minus:.9f}, R_P(g_c)={rp_signed:.2e}, "
        f"R_L1=|c_-|={float(res_signed['R_L1']):.6f} < Thm3.2_LB={F_star_100:.6f}, "
        f"g_c(2)={g_signed[2]:.6f} < 0 (g>=0 is SHARP!)."
    )

    print("[Suite 7 PASS]\n", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    print(
        "Wave9R3-SEAL3 (unnumbered supplement) Verification: Integer 1+1 NOT proved; w_- parity wall NOT broken.\n",
        flush=True,
    )
    is_p, spf, lam, mu, Lam, log_arr = build_tables(100100)
    suite1_SN_bleed1(is_p, log_arr)
    suite2_SN_bleed2_characters(is_p, log_arr)
    suite3_full_adversary_matrix(is_p, spf, lam, Lam, log_arr)
    suite4_arbitrary_g1_convexity(is_p, log_arr)
    suite5_truncation_and_fft(is_p, spf, Lam, log_arr)
    suite6_brutal_honesty_control(is_p, log_arr)
    suite7_codex_r2_regressions(is_p, spf, mu, Lam, log_arr)
    elapsed = time.perf_counter() - t0
    print(f"ALL WAVE9R3-SEAL3 SUITES PASSED (7/7 suites, 0 errors, elapsed={elapsed:.2f}s).", flush=True)


if __name__ == "__main__":
    main()
