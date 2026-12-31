"""Finite CI certificate & independent clean-room replay verifier for Wave 25
(`g-ip51-det-clique-hecke-2adic-freeze`).

Independently certifies all three Wave 25 obstruction pillars across baselines
(N <= 16384), all 5 canonical odd controls {95, 105, 121, 1001, 1019}, and all
4 unblinded held-out even targets {107854, 246784, 153172, 182490}:

  Pillar 1A: IP-51 projective-determinant 2-factorization equivalence, 4 exact
             degeneracy boundaries, Cramer collinearity classification of k-cliques,
             universal 4-family affine-fiber cliques vs balanced matching collapse.
  Pillar 1B: Unconditional fake-diagonal L^1-negativity and exact squarefree-arc
             Ramanujan-sum Cauchy-Schwarz lift to Theta(#P) = Theta(Y / log Y).
  Pillar 2 : 4-branch SL_2(Z) non-divisibility Hecke T_ell classification,
             SL_2(F_ell) uniformity, 2-adic parity freeze (ell=3 cop_cross===0 vs
             ell>=5 ceiling -> 1/4, including ell|N behavior on 182490 & 2310),
             greedy Pareto frontier (L_inf, L_1, L_2^2 & 2*R_ell^bal shear),
             composite T_15 check, r_core-foliation & spectral |lambda_2|, and
             strictly positive 6-invariant matrix-orbit adversary w_adv.
  Pillar 3 : F_q[T] -> Z ultrametric 0.00% carry bijection vs Archimedean Z
             exact rational uniform carry leakage, det-N interior carry leakage,
             shift boundary floor, and macroscopic box transfer loss.
  Self-Test: 5 explicit failure-injection tests catching forged/corrupted inputs.

Honesty boundary: Fixed-even binary Goldbach (1+1) remains UNPROVED and the
Selberg parity barrier w_- = 1 - lambda x lambda remains UNBROKEN.

Pure Python 3.11+ standard library only; deterministic; runs in < 12 s and
VmHWM < 80 MiB under CLOUD_MEM=80m (and under python -E -S -B -X utf8).
"""
from __future__ import annotations

import argparse
from array import array
from bisect import bisect_left
import cmath
from collections import Counter, defaultdict, deque
from fractions import Fraction
import gc
import math
import sys
import time
import tracemalloc

HELD_OUT: tuple[int, ...] = (107854, 246784, 153172, 182490)
ODD_CONTROLS: tuple[int, ...] = (95, 105, 121, 1001, 1019)


# =============================================================================
# Core Arithmetic Helpers & Memory Measurement
# =============================================================================

def get_vmhwm_mib() -> float | None:
    """Read Linux /proc/self/status VmHWM in MiB; return None on non-Linux/Windows."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) / 1024.0
    except OSError:
        return None
    return None


def make_sieve(limit: int) -> tuple[array, bytearray, array, list[int]]:
    spf = array("I", range(limit + 1))
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                if is_p[j]:
                    is_p[j] = 0
                    spf[j] = i
    liou = array("b", [1]) * (limit + 1)
    liou[0] = 0
    for i in range(2, limit + 1):
        liou[i] = -liou[i // spf[i]]
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return spf, is_p, liou, primes


SPF, IS_PRIME, LIOU, PRIMES = make_sieve(260000)


def factorize(n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    while n > 1:
        p = SPF[n]
        c = 0
        while n % p == 0:
            n //= p
            c += 1
        out.append((p, c))
    return out


def euler_phi(n: int) -> int:
    r = n
    for p, _ in factorize(n):
        r = r // p * (p - 1)
    return r


def mobius(n: int) -> int:
    mu = 1
    for _, e in factorize(n):
        if e >= 2:
            return 0
        mu = -mu
    return mu


def liouville(n: int) -> int:
    if n < len(LIOU):
        return LIOU[n]
    tot = 0
    limit = len(LIOU)
    d = 2
    while d * d <= n and n >= limit:
        while n % d == 0:
            n //= d
            tot += 1
        d += 1 if d == 2 else 2
    if n >= limit:
        return -1 if ((tot + 1) & 1) else 1
    base = LIOU[n]
    return -base if (tot & 1) else base


def smallest_prime_not_div(n: int, min_p: int = 2) -> int:
    for p in PRIMES:
        if p >= min_p and n % p != 0:
            return p
    raise RuntimeError("sieve limit exceeded")


def primes_not_div(n: int, count: int, min_p: int = 3) -> list[int]:
    out: list[int] = []
    for p in PRIMES:
        if p >= min_p and n % p != 0:
            out.append(p)
            if len(out) == count:
                return out
    raise RuntimeError("sieve limit exceeded")


def full_pool(n: int) -> list[int]:
    lo = int(round(n ** (1.0 / 3.0)))
    while lo ** 3 <= n:
        lo += 1
    while (lo - 1) ** 3 > n:
        lo -= 1
    hi = math.isqrt(n)
    return [p for p in PRIMES if lo <= p <= hi and n % p != 0]


def dyadic_pool(n: int, y: int) -> list[int]:
    return [p for p in PRIMES if y <= p <= 2 * y and n % p != 0]


def has_pool_factor(x: int, p_set: set[int]) -> bool:
    t = x
    while t > 1:
        p = SPF[t]
        if p in p_set:
            return True
        while t % p == 0:
            t //= p
    return False


# =============================================================================
# Section 0: Target Factorizations & Canonical Odd Controls Honesty Check
# =============================================================================

def verify_census_and_odd_controls() -> dict:
    expected_factors = {
        107854: [(2, 1), (53927, 1)],
        246784: [(2, 10), (241, 1)],
        153172: [(2, 2), (149, 1), (257, 1)],
        182490: [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (79, 1)],
    }
    for n, exp in expected_factors.items():
        got = factorize(n)
        assert got == exp, f"factorization mismatch for {n}: {got} != {exp}"

    odd_pairs: dict[int, list[tuple[int, int]]] = {}
    for n in ODD_CONTROLS:
        assert n % 2 == 1
        pairs = [(p, n - p) for p in range(2, n // 2 + 1) if IS_PRIME[p] and IS_PRIME[n - p]]
        odd_pairs[n] = pairs
        # Zero odd+odd prime pairs on every odd control
        assert all(p == 2 for p, _ in pairs)
    # 105 = 2 + 103 honesty check; all other 4 odd controls have 0 Goldbach pairs
    assert odd_pairs[105] == [(2, 103)]
    for n in (95, 121, 1001, 1019):
        assert odd_pairs[n] == []
    return {"held_out_factors": expected_factors, "odd_goldbach_pairs": odd_pairs}


# =============================================================================
# Pillar 1A: IP-51 Projective-Determinant Graph, 2-Factorization & Cliques
# =============================================================================

def validate_2fac_edge(N: int, a: int, b: int, m: int, nv: int, r: int, s: int) -> int:
    """Validate exact 2-factorization equivalence bmn - ars = N(b - a) under gcd(a, b) == 1."""
    assert a != b, "same-tag diagonal a == b is fake diagonal, not a graph edge"
    assert math.gcd(a, b) == 1, f"non-coprime tags gcd({a},{b})={math.gcd(a,b)} > 1 break equivalence"
    assert b * m * nv - a * r * s == N * (b - a), "determinant edge equation failed"
    assert (m * nv - N) % a == 0, "a must divide mn - N"
    q1 = (m * nv - N) // a
    assert r * s == N + b * q1, "rs != N + b*q1"
    return q1


def build_gn_2fac(n: int, pool: list[int], m_lo: int, m_hi: int, w_lo: int, w_hi: int) -> dict:
    p_set = set(pool)
    ms = [m for m in range(m_lo + 1, m_hi + 1)
          if math.gcd(m, n) == 1 and not has_pool_factor(m, p_set)]
    ss = [s for s in range(w_lo + 1, w_hi + 1) if math.gcd(s, n) == 1]

    s_div_counts = []
    for s in ss:
        cnt = 0
        t = s
        while t > 1:
            p = SPF[t]
            if p in p_set:
                cnt += 1
            while t % p == 0:
                t //= p
        s_div_counts.append(cnt)
    n_pool = len(pool)
    v_count = 0
    for m in ms:
        for idx, s in enumerate(ss):
            if math.gcd(m, s) == 1:
                v_count += n_pool - s_div_counts[idx]

    by_q1: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    spf_lim = len(SPF)
    for m in ms:
        for nv in ss:
            diff = m * nv - n
            if diff == 0:
                continue
            ad = abs(diff)
            if ad < spf_lim:
                t = ad
                while t > 1:
                    p = SPF[t]
                    if p in p_set:
                        by_q1[diff // p].append((p, m, nv))
                    while t % p == 0:
                        t //= p
            else:
                for p in pool:
                    if diff % p == 0:
                        by_q1[diff // p].append((p, m, nv))

    edges: set[tuple[tuple[int, int, int], tuple[int, int, int]]] = set()
    adj: dict[tuple[int, int, int], set[tuple[int, int, int]]] = defaultdict(set)
    for items in by_q1.values():
        if len(items) < 2:
            continue
        for a, m, nv in items:
            for b, r, s in items:
                if a == b or s % b == 0 or nv % a == 0:
                    continue
                if math.gcd(m, s) != 1 or math.gcd(r, nv) != 1:
                    continue
                v1 = (b, m, s)
                v2 = (a, r, nv)
                e = (v1, v2) if v1 < v2 else (v2, v1)
                if e not in edges:
                    edges.add(e)
                    adj[v1].add(v2)
                    adj[v2].add(v1)

    degs = [len(nb) for nb in adj.values()]
    max_deg = max(degs) if degs else 0
    nb2 = sum(d * (d - 1) // 2 for d in degs)
    tri = non_cm_tri = 0
    for u, nbs in adj.items():
        for v in nbs:
            if u < v:
                for w in (nbs & adj[v]):
                    if v < w:
                        tri += 1
                        if not (u[1] == v[1] == w[1]):
                            non_cm_tri += 1
    girth = math.inf
    if tri > 0:
        girth = 3
    else:
        for start, nbs in adj.items():
            if len(nbs) < 2:
                continue
            dist = {start: 0}
            parent = {start: None}
            q = deque([start])
            while q:
                u = q.popleft()
                du = dist[u]
                if 2 * du + 1 >= girth:
                    break
                for v in adj[u]:
                    if v not in dist:
                        dist[v] = du + 1
                        parent[v] = u
                        q.append(v)
                    elif parent[u] != v:
                        cyc = du + dist[v] + 1
                        if cyc < girth:
                            girth = cyc
    edge_corr = 0.0
    pos_e = neg_e = 0
    if edges:
        s_corr = 0
        for (b, m, s), (a, r, nv) in edges:
            val = (liouville(b) * liouville(m) * liouville(s)) * (
                liouville(a) * liouville(r) * liouville(nv)
            )
            s_corr += val
            if val > 0:
                pos_e += 1
            else:
                neg_e += 1
        edge_corr = s_corr / len(edges)

    return {
        "V": v_count,
        "E": len(edges),
        "edges": edges,
        "max_deg": max_deg,
        "nb2": nb2,
        "tri": tri,
        "non_cm_tri": non_cm_tri,
        "girth": girth,
        "edge_corr": edge_corr,
        "pos_e": pos_e,
        "neg_e": neg_e,
        "theta_lb_ratio": (v_count - len(edges)) / v_count if v_count else 1.0,
    }


def build_gn_direct_proj(n: int, pool: list[int], m_lo: int, m_hi: int, w_lo: int, w_hi: int) -> set:
    p_set = set(pool)
    by_slope: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for m in range(m_lo + 1, m_hi + 1):
        if math.gcd(m, n) != 1 or has_pool_factor(m, p_set):
            continue
        for s in range(w_lo + 1, w_hi + 1):
            if math.gcd(s, n) != 1 or math.gcd(m, s) != 1:
                continue
            for b in pool:
                if s % b != 0:
                    slope = (s * pow(b * m, -1, n)) % n
                    by_slope[slope].append((b, m, s))
    edges = set()
    for bucket in by_slope.values():
        L = len(bucket)
        for i in range(L):
            b, m, s = bucket[i]
            for j in range(i + 1, L):
                a, r, nv = bucket[j]
                if a != b and b * m * nv - a * r * s == n * (b - a):
                    v1, v2 = (b, m, s), (a, r, nv)
                    edges.add((v1, v2) if v1 < v2 else (v2, v1))
    return edges


def verify_pillar_1a() -> dict:
    # 1. Four exact degeneracy boundaries (attack.md Thm 1.1)
    # B1: Non-coprime tags N=100, a=6, b=10, mn=103, rs=105 -> det holds, q1=1/2 non-integer
    assert 10 * 103 - 6 * 105 == 100 * (10 - 6) and (103 - 100) % 6 != 0
    # B4: Non-primitive vertex N=10000, a=83, b=59, q1=-83, (m,n,r,s)=(51,61,63,81)
    q1_b4 = validate_2fac_edge(10000, 83, 59, 51, 61, 63, 81)
    assert q1_b4 == -83 and math.gcd(59 * 51, 81) == 3 and (59 - 83) % 3 == 0

    # 2. Direct projective vs 2-factorization exact 0 symmetric difference
    for n, exp_ve in ((1001, (460, 0)), (2310, (150, 0)), (4096, (2754, 31)), (10000, (6934, 63))):
        pool = full_pool(n)
        M = math.isqrt(n // 2)
        g2 = build_gn_2fac(n, pool, M, 2 * M, M, 2 * M)
        ed_dir = build_gn_direct_proj(n, pool, M, 2 * M, M, 2 * M)
        assert len(g2["edges"] ^ ed_dir) == 0
        assert (g2["V"], g2["E"]) == exp_ve and g2["max_deg"] <= 1

    for n in HELD_OUT:
        pool = full_pool(n)
        sq = math.isqrt(n)
        g2 = build_gn_2fac(n, pool, 10, 25, sq - 30, sq + 30)
        ed_dir = build_gn_direct_proj(n, pool, 10, 25, sq - 30, sq + 30)
        assert len(g2["edges"] ^ ed_dir) == 0 and g2["non_cm_tri"] == 0

    # 3. Balanced box matching collapse (N<=16384) & sparse forest (held-out) + primorial artifact
    bal_stats = {}
    for n in (6930, 13860, 16384) + HELD_OUT:
        pool = full_pool(n)
        M = math.isqrt(n // 2)
        g2 = build_gn_2fac(n, pool, M, 2 * M, M, 2 * M)
        avg_d = 2.0 * g2["E"] / g2["V"]
        if n <= 16384:
            assert g2["max_deg"] <= 1 and g2["nb2"] == 0 and g2["tri"] == 0
        if n in (6930, 13860):
            assert 2 * M < 13 * 13 and g2["neg_e"] == 0 and g2["edge_corr"] == 1.0
        if n in HELD_OUT:
            assert g2["tri"] == 0 and g2["girth"] == math.inf
            assert g2["theta_lb_ratio"] >= 0.98 and avg_d < 0.04
            if n == 182490:
                assert 2 * M > 19 * 19 and abs(g2["edge_corr"]) < 0.20
        bal_stats[n] = (g2["V"], g2["E"], g2["max_deg"], g2["tri"], round(g2["theta_lb_ratio"], 4))

    # 4. Asymmetric box cliques (invent.md P2(2))
    asym_stats = {}
    for n in (8192, 16384) + HELD_OUT:
        pool = full_pool(n)
        M = int(n ** 0.25)
        W = int(0.35 * (n ** 0.75))
        g2 = build_gn_2fac(n, pool, M, 2 * M, W, 2 * W)
        assert g2["non_cm_tri"] == 0
        if n in HELD_OUT:
            assert g2["girth"] == 3 and g2["tri"] > 0 and abs(g2["edge_corr"]) <= 0.10
        asym_stats[n] = (g2["E"], g2["max_deg"], g2["tri"], g2["girth"], round(g2["edge_corr"], 4))

    # 5. Affine-fiber cliques: target.md P1(2) & attack.md Sec 4 on all 4 held-out + odd controls
    p1_stats = {}
    for n in HELD_OUT + (1001, 1019):
        pool = full_pool(n)
        m = smallest_prime_not_div(n, 2)
        by_res: dict[int, list[int]] = defaultdict(list)
        for b in pool:
            if b % m != 0:
                by_res[b % m].append(b)
        B = max(by_res, key=lambda r: (len(by_res[r]), -r))
        B_list = by_res[B]
        q_res = (n * pow(B, -1, m)) % m
        c_max = sum_c = cnt_q = 0
        for q in range(1, (n - 1) // max(pool) + 1):
            if q % m != q_res:
                continue
            cnt_q += 1
            q_cop = (math.gcd(q, n) == 1)
            clq = []
            for b in B_list:
                s = (n - b * q) // m
                if s <= 0:
                    continue
                s_cop = (math.gcd(s, n) == 1)
                assert s_cop == q_cop, "Lemma 1.2a unit equivalence failed"
                if s_cop and math.gcd(m, s) == 1 and s % b != 0:
                    clq.append((b, m, s))
            sz = len(clq)
            if sz >= 3:
                (b1, m1, s1), (b2, m2, s2), (b3, m3, s3) = clq[0], clq[1], clq[2]
                assert (b2 - b3) * b1 * m1 + (b3 - b1) * b2 * m2 + (b1 - b2) * b3 * m3 == 0
                assert (b2 - b3) * s1 + (b3 - b1) * s2 + (b1 - b2) * s3 == 0
            c_max = max(c_max, sz)
            sum_c += sz
        c_avg = sum_c / cnt_q
        scale = (euler_phi(n) / n) * (len(pool) / m)
        ratio = c_avg / scale
        if n in HELD_OUT:
            assert c_max >= max(3.0, 0.5 * len(pool) / m)
            assert 0.5 <= ratio <= 2.0
        p1_stats[n] = (len(pool), m, c_max, round(ratio, 3))

    # attack.md dyadic Good1 check on all 4 held-out targets
    for n, Y, m in ((107854, 160, 5), (246784, 160, 5), (153172, 160, 5), (182490, 200, 13)):
        pool = dyadic_pool(n, Y)
        W = (2 * n) // (5 * m)
        by_res = defaultdict(list)
        for b in pool:
            if b % m != 0:
                by_res[b % m].append(b)
        B = max(by_res, key=lambda r: (len(by_res[r]), -r))
        B_list = by_res[B]
        q_res = (n * pow(B, -1, m)) % m
        q_lo = n // (5 * Y) + 1
        q_hi = (3 * n - 1) // (10 * Y)
        c_max = 0
        for q in range(q_lo, q_hi + 1):
            if q % m != q_res:
                continue
            qc = (math.gcd(q, n) == 1)
            clq = []
            for b in B_list:
                s = (n - b * q) // m
                assert W < s <= 2 * W
                assert (math.gcd(s, n) == 1) == qc
                if qc and math.gcd(m, s) == 1 and s % b != 0:
                    clq.append((b, m, s))
                    cb = (-n * pow(s, -1, b * m)) % (b * m)
                    for h in range(1, m):
                        frac = ((h * cb) % (b * m)) / (b * m)
                        assert min(frac, 1.0 - frac) + 1e-12 >= 1.0 / m - h / b
            c_max = max(c_max, len(clq))
        req = 5 if n != 182490 else 2
        assert c_max >= req

    return {"bal": bal_stats, "asym": asym_stats, "p1_cliques": p1_stats}


# =============================================================================
# Pillar 1B: Fake-Diagonal L^1-Negativity & Squarefree-Arc Ramanujan Lift
# =============================================================================

def radix2_fft(a: list[complex]) -> list[complex]:
    n = len(a)
    out = a[:]
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    length = 2
    while length <= n:
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = out[i + k]
                v = out[i + k + half] * w
                out[i + k] = u + v
                out[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return out


def validate_fake_diag_bounds(pool: list[int], q_max: int, i_minus_2: float) -> float:
    """Validate disjointness & squarefree-arc Ramanujan-sum Cauchy-Schwarz lower bound."""
    M = len(pool)
    p_min, p_max = min(pool), max(pool)
    assert 1 <= q_max < p_min, f"Q={q_max} must be < P_min={p_min} for exact Ramanujan sum c_q(b)=mu(q)"
    assert q_max * q_max < 2 * p_max, f"Q^2={q_max*q_max} violates disjoint arc condition < 2*P_max={2*p_max}"
    s_ip = sum(1.0 / euler_phi(q) for q in range(1, q_max + 1) if mobius(q) != 0)
    s_p = sum(euler_phi(q) for q in range(1, q_max + 1) if mobius(q) != 0)
    lb = (M * M / (4.0 * p_max)) * s_ip - (M / (2.0 * p_max)) * s_p - 2.0
    assert lb <= i_minus_2, f"Lower bound {lb:.4f} exceeds observed I_-(2)={i_minus_2:.4f}"
    return lb


def verify_pillar_1b() -> dict:
    results = {}
    cases = [
        ("N=4096", full_pool(4096), 4096, None),
        ("N=16384", full_pool(16384), 4096, None),
        ("[1024,2048]", [p for p in PRIMES if 1024 <= p <= 2048], 8192, None),
        ("[2048,4096]", [p for p in PRIMES if 2048 <= p <= 4096], 16384, None),
        ("N=107854", full_pool(107854), 8192, (20.0, 0.5)),
        ("N=246784", full_pool(246784), 8192, (33.0, 1.8)),
        ("N=153172", full_pool(153172), 8192, (25.0, 1.0)),
        ("N=182490", full_pool(182490), 8192, (28.0, 1.2)),
    ]
    for label, pool, n_fft, ho_req in cases:
        M = len(pool)
        p_min, p_max = min(pool), max(pool)
        vec = [0.0j] * n_fft
        for b in pool:
            vec[b] = 1.0 + 0.0j
        spec = radix2_fft(vec)
        magsq = [z.real * z.real + z.imag * z.imag for z in spec]
        im = [sum((M - h) - v for v in magsq if v < (M - h)) / n_fft for h in (0, 1, 2)]

        # target.md single-arc & squarefree-arc bounds (arc width 2/(3*P_max))
        lb1_t = M * M / (6.0 * p_max) - 2.0 * M / (3.0 * p_max)
        q_lim_t = min(p_min - 1, math.isqrt((3 * p_max - 1) // 2))
        s_ip_t = s_p_t = 0.0
        best_sqf_t = -1e18
        for q in range(1, q_lim_t + 1):
            if mobius(q) != 0:
                ph = euler_phi(q)
                s_ip_t += 1.0 / ph
                s_p_t += ph
            val = (M * M / (6.0 * p_max)) * s_ip_t - (2.0 * M / (3.0 * p_max)) * s_p_t
            if val > best_sqf_t:
                best_sqf_t = val
        for h in (0, 1, 2):
            assert lb1_t - h <= best_sqf_t - h + 1e-12 <= im[h] <= M - h

        # attack.md bounds (cosine-squared 1/4 + Fejer + Q_* lift)
        q_star = min(p_min - 1, math.isqrt(M // 2))
        lb_sqf_a = validate_fake_diag_bounds(pool, q_star, im[2])
        lb_fej = (M * M / (2.0 * p_max)) * (1.0 + p_min / p_max) - M / p_max - 2.0
        assert lb_fej <= im[2]

        ratio0 = im[0] / M
        lift = best_sqf_t / lb1_t
        if ho_req is not None:
            min_i2, min_lb = ho_req
            assert 0.47 <= ratio0 <= 0.58 and lift > 1.5
            assert im[2] >= min_i2 and lb_sqf_a > min_lb
        results[label] = (M, round(im[0], 2), round(ratio0, 4), round(lift, 2), round(lb_sqf_a, 3))

    # Direct exact Ramanujan sum identity on N=246784
    pool = full_pool(246784)
    eta = 0.00017
    s_eta = sum(cmath.exp(2j * math.pi * eta * b) for b in pool)
    max_ram_err = 0.0
    for q in range(1, 7):
        tot = sum(
            sum(cmath.exp(2j * math.pi * (a / q + eta) * b) for b in pool)
            for a in range(1, q + 1)
            if math.gcd(a, q) == 1
        )
        max_ram_err = max(max_ram_err, abs(tot - mobius(q) * s_eta))
    assert max_ram_err < 1e-10
    return {"pools": results, "max_ramanujan_err": max_ram_err}


# =============================================================================
# Pillar 2: 4-Branch Hecke, 2-Adic Freeze, Pareto, r_core, |lam2|, w_adv
# =============================================================================

def rep_set(ell: int, mode: str) -> list[int]:
    half = (ell - 1) // 2
    if mode == "bal":
        return list(range(-half, half + 1))
    if mode == "even_bal":
        return [2 * k for k in range(-half, half + 1)]
    if mode == "std":
        return list(range(ell))
    if mode == "even+":
        return [2 * k for k in range(ell)]
    raise ValueError(f"unknown mode {mode}")


def hecke_step(m: int, n: int, r: int, s: int, ell: int, i_val: int | None, rep_map: dict[int, int]) -> tuple[int, int, int, int, int | None, int]:
    if i_val is None:
        if m % ell == 0:
            return m // ell, ell * n, r, s, None, 1
        j = rep_map[(s * pow(m, -1, ell)) % ell]
        return m, n + j * r, ell * r, (s - j * m) // ell, j, 2
    if r % ell == 0:
        rp = r // ell
        return m + i_val * rp, n, rp, ell * s - i_val * n, None, 3
    j = rep_map[(-n * pow(r, -1, ell)) % ell]
    np_ = (n + j * r) // ell
    return ell * m + i_val * r, np_, r, s - j * m - i_val * np_, j, 4


def r_core_of(r: int, ell: int) -> int:
    while r % ell == 0:
        r //= ell
    return r


def validate_hecke_odd_transition(
    m: int, nv: int, r: int, s: int, ell: int, i_val: int | None, rep_map: dict[int, int],
    claimed_all_odd: bool, claimed_rp: int | None = None,
) -> tuple[int, int, int, int, int | None, int]:
    """Validate 4-branch A_i g = h B_j, 2-adic all-odd criterion, and r_core conservation."""
    N = m * nv + r * s
    assert N % 2 == 0 and (m & nv & r & s & 1) == 1 and N % ell != 0
    mp, np_, rp, sp, j_val, br = hecke_step(m, nv, r, s, ell, i_val, rep_map)
    assert mp * np_ + rp * sp == N, "determinant not preserved"
    if claimed_rp is not None:
        assert r_core_of(claimed_rp, ell) == r_core_of(r, ell), "r_core foliation violated"
    assert r_core_of(rp, ell) == r_core_of(r, ell), "r_core not conserved"
    even_set = {v for v in rep_map.values() if (v & 1) == 0} | {None}
    is_odd_h = ((mp & 1) & (np_ & 1) & (rp & 1) & (sp & 1)) == 1
    expected_odd = (i_val in even_set) and (j_val in even_set)
    assert is_odd_h == expected_odd, "2-adic GL_2(F_2) rank-1 parity theorem mismatch"
    assert claimed_all_odd == is_odd_h, f"forged parity claim: claimed={claimed_all_odd}, actual={is_odd_h}"
    return mp, np_, rp, sp, j_val, br


def enum_box_points(N: int, lo: int, hi: int, odd_only: bool = False) -> list[tuple[int, int, int, int]]:
    by_a: dict[int, list[tuple[int, int]]] = defaultdict(list)
    m_max = min(hi, (N - 1) // max(lo, 1))
    step = 2 if odd_only else 1
    start_lo = lo if (not odd_only or (lo & 1)) else lo + 1
    for m in range(max(1, start_lo), m_max + 1, step):
        n_hi = min(hi, (N - 1) // m)
        for nv in range(start_lo, n_hi + 1, step):
            by_a[m * nv].append((m, nv))
    pts = []
    for a, mn_list in by_a.items():
        rs_list = by_a.get(N - a)
        if not rs_list:
            continue
        for m, nv in mn_list:
            for r, s in rs_list:
                pts.append((m, nv, r, s))
    return pts


def sample_wide_by_A(N: int, lo: int, hi: int, K: int, rem: int, odd_only: bool = False) -> array:
    """O((N log N)/K) zero-bias slice taking all points in [lo, hi]^4 with (m*n) % K == rem."""
    mn_by_a: dict[int, list[tuple[int, int]]] = defaultdict(list)
    rs_by_a: dict[int, list[int]] = defaultdict(list)
    step_m = 2 if odd_only else 1
    start_lo = lo if (not odd_only or (lo & 1)) else lo + 1
    m_max = min(hi, (N - 1) // max(lo, 1))
    rem_b = (N - rem) % K
    step_nv = 2 * K if odd_only else K
    for m in range(max(1, start_lo), m_max + 1, step_m):
        if m % K == 0:
            continue
        inv_m = pow(m, -1, K)
        n_hi = min(hi, (N - 1) // m)
        if n_hi < start_lo:
            continue
        # Branch 1: m*nv == rem (mod K)
        r1 = (rem * inv_m) % K
        nv1 = start_lo + ((r1 - start_lo) % K)
        if odd_only and (nv1 & 1) == 0:
            nv1 += K
        for nv in range(nv1, n_hi + 1, step_nv):
            mn_by_a[m * nv].append((m, nv))
        # Branch 2: m*nv == N - rem (mod K)
        r2 = (rem_b * inv_m) % K
        nv2 = start_lo + ((r2 - start_lo) % K)
        if odd_only and (nv2 & 1) == 0:
            nv2 += K
        for nv in range(nv2, n_hi + 1, step_nv):
            rs_by_a[N - m * nv].append(m)
    keys = array("Q")
    for a, mn_list in mn_by_a.items():
        r_list = rs_by_a.get(a)
        if not r_list:
            continue
        for m, nv in mn_list:
            base = (m << 30) | (nv << 15)
            for r in r_list:
                keys.append(base | r)
    return keys


def eval_hecke_on_packed(keys: array, N: int, lo: int, hi: int, ell: int, mode: str) -> dict:
    reps = rep_set(ell, mode)
    rep_map = [0] * ell
    for v in reps:
        rep_map[v % ell] = v
    inv_ell = [0] + [pow(x, -1, ell) for x in range(1, ell)]
    even_set = {v for v in reps if (v & 1) == 0}
    mask15 = 0x7FFF
    all_tot = all_in = 0
    odd_tot = odd_in = odd_cross = odd_alg_cross = 0
    cop_tot = cop_same = cop_cross = 0
    rf_num = rf_den = rd_num = rd_den = 0
    n_even = (N & 1) == 0
    liou_tbl = LIOU
    gcd_fn = math.gcd

    for k in keys:
        m = k >> 30
        nv = (k >> 15) & mask15
        r = k & mask15
        mn = m * nv
        rs = N - mn
        s = rs // r
        is_odd_g = ((m & nv & r & s) & 1) == 1
        is_cop_g = gcd_fn(mn, N) == 1
        rc_g = r_core_of(r, ell)
        dg = liou_tbl[mn]
        fg = dg * liou_tbl[rs]

        # Branch 1 / 2 (i = None)
        m_mod = m % ell
        if m_mod == 0:
            mp, np_, rp, sp = m // ell, ell * nv, r, s
            j_even = True
        else:
            j = rep_map[(s * inv_ell[m_mod]) % ell]
            mp, np_, rp, sp = m, nv + j * r, ell * r, (s - j * m) // ell
            j_even = (j & 1) == 0
        assert mp * np_ + rp * sp == N and r_core_of(rp, ell) == rc_g
        is_odd_h = ((mp & np_ & rp & sp) & 1) == 1
        if is_odd_g and n_even:
            assert is_odd_h == j_even
        all_tot += 1
        in_box = (lo <= mp <= hi and lo <= np_ <= hi and lo <= rp <= hi and lo <= sp <= hi)
        mn_p = mp * np_
        is_cross = mn_p != mn
        if in_box:
            all_in += 1
            if is_cross:
                dh = liou_tbl[mn_p]
                fh = dh * liou_tbl[N - mn_p]
                rf_num += fg * fh
                rf_den += 1
                rd_num += dg * dh
                rd_den += 1
        if is_odd_g:
            odd_tot += 1
            if is_odd_h and is_cross:
                odd_alg_cross += 1
            if in_box and is_odd_h:
                odd_in += 1
                if is_cross:
                    odd_cross += 1
        if is_cop_g:
            cop_tot += 1
            if in_box and gcd_fn(mn_p, N) == 1:
                if is_cross:
                    cop_cross += 1
                else:
                    cop_same += 1

        # Branch 3 / 4 (i in reps): compute j once per point!
        r_mod = r % ell
        if r_mod == 0:
            rp3 = r // ell
            ls = ell * s
            for iv in reps:
                mp = m + iv * rp3
                np_ = nv
                rp = rp3
                sp = ls - iv * nv
                assert mp * np_ + rp * sp == N
                is_odd_h = ((mp & np_ & rp & sp) & 1) == 1
                if is_odd_g and n_even:
                    assert is_odd_h == (iv in even_set)
                all_tot += 1
                in_box = (lo <= mp <= hi and lo <= np_ <= hi and lo <= rp <= hi and lo <= sp <= hi)
                mn_p = mp * np_
                is_cross = mn_p != mn
                if in_box:
                    all_in += 1
                    if is_cross:
                        dh = liou_tbl[mn_p]
                        fh = dh * liou_tbl[N - mn_p]
                        rf_num += fg * fh
                        rf_den += 1
                        rd_num += dg * dh
                        rd_den += 1
                if is_odd_g:
                    odd_tot += 1
                    if is_odd_h and is_cross:
                        odd_alg_cross += 1
                    if in_box and is_odd_h:
                        odd_in += 1
                        if is_cross:
                            odd_cross += 1
                if is_cop_g:
                    cop_tot += 1
                    if in_box and gcd_fn(mn_p, N) == 1:
                        if is_cross:
                            cop_cross += 1
                        else:
                            cop_same += 1
        else:
            j = rep_map[(-nv * inv_ell[r_mod]) % ell]
            j_even = (j & 1) == 0
            np4 = (nv + j * r) // ell
            lm = ell * m
            s_jm = s - j * m
            np4_in = (lo <= np4 <= hi)
            r_in = (lo <= r <= hi)
            for iv in reps:
                mp = lm + iv * r
                sp = s_jm - iv * np4
                assert mp * np4 + r * sp == N
                is_odd_h = ((mp & np4 & r & sp) & 1) == 1
                if is_odd_g and n_even:
                    assert is_odd_h == ((iv in even_set) and j_even)
                all_tot += 1
                in_box = (np4_in and r_in and lo <= mp <= hi and lo <= sp <= hi)
                mn_p = mp * np4
                is_cross = mn_p != mn
                if in_box:
                    all_in += 1
                    if is_cross:
                        dh = liou_tbl[mn_p]
                        fh = dh * liou_tbl[N - mn_p]
                        rf_num += fg * fh
                        rf_den += 1
                        rd_num += dg * dh
                        rd_den += 1
                if is_odd_g:
                    odd_tot += 1
                    if is_odd_h and is_cross:
                        odd_alg_cross += 1
                    if in_box and is_odd_h:
                        odd_in += 1
                        if is_cross:
                            odd_cross += 1
                if is_cop_g:
                    cop_tot += 1
                    if in_box and gcd_fn(mn_p, N) == 1:
                        if is_cross:
                            cop_cross += 1
                        else:
                            cop_same += 1
    return {
        "rho_all": all_in / all_tot if all_tot else 0.0,
        "rho_odd": odd_in / odd_tot if odd_tot else 0.0,
        "odd_cross": odd_cross,
        "alg_odd_cross_rate": odd_alg_cross / odd_tot if odd_tot else 0.0,
        "cop_same": cop_same,
        "cop_cross": cop_cross,
        "cop_cross_rate": cop_cross / cop_tot if cop_tot else 0.0,
        "R_cross_F": rf_num / rf_den if rf_den else 0.0,
        "R_cross_D": rd_num / rd_den if rd_den else 0.0,
    }


def fiber_census_and_giant(N: int, lo: int, hi: int, ell: int, odd_only: bool = False) -> dict:
    tau = array("I", [0]) * N
    m_max = min(hi, (N - 1) // max(lo, 1))
    step = 2 if odd_only else 1
    start_lo = lo if (not odd_only or (lo & 1)) else lo + 1
    for m in range(max(1, start_lo), m_max + 1, step):
        n_hi = min(hi, (N - 1) // m)
        if n_hi < start_lo:
            continue
        a = m * start_lo
        inc = m * step
        for _ in range(start_lo, n_hi + 1, step):
            tau[a] += 1
            a += inc
    fiber_counts: Counter[int] = Counter()
    tot_pts = 0
    for r in range(max(1, start_lo), m_max + 1, step):
        rc = r_core_of(r, ell)
        s_hi = min(hi, (N - 1) // r)
        if s_hi < start_lo:
            continue
        b = r * start_lo
        inc = r * step
        c = 0
        for _ in range(start_lo, s_hi + 1, step):
            c += tau[N - b]
            b += inc
        if c:
            fiber_counts[rc] += c
            tot_pts += c
    del tau
    giant_rc, giant_sz = fiber_counts.most_common(1)[0]
    return {"tot_pts": tot_pts, "num_fibers": len(fiber_counts), "giant_rc": giant_rc, "giant_sz": giant_sz}


def build_packed_single_fiber(N: int, lo: int, hi: int, ell: int, target_rc: int, odd_only: bool = False) -> array:
    rs_by_a: dict[int, list[int]] = defaultdict(list)
    step = 2 if odd_only else 1
    start_lo = lo if (not odd_only or (lo & 1)) else lo + 1
    r = target_rc
    r_vals = []
    while r <= hi:
        if r >= lo and (not odd_only or (r & 1)):
            r_vals.append(r)
        r *= ell
    for rv in r_vals:
        s_hi = min(hi, (N - 1) // rv)
        for s in range(start_lo, s_hi + 1, step):
            a = N - rv * s
            if a >= lo * lo:
                rs_by_a[a].append(rv)
    keys = array("Q")
    m_max = min(hi, (N - 1) // max(lo, 1))
    for m in range(max(1, start_lo), m_max + 1, step):
        n_hi = min(hi, (N - 1) // m)
        a = m * start_lo
        inc = m * step
        m_shift = m << 30
        for nv in range(start_lo, n_hi + 1, step):
            r_list = rs_by_a.get(a)
            if r_list:
                base = m_shift | (nv << 15)
                for rv in r_list:
                    keys.append(base | rv)
            a += inc
    return keys


def compute_giant_lambda2_packed(keys: array, N: int, lo: int, hi: int, ell: int, mode: str) -> tuple[int, float]:
    reps = rep_set(ell, mode)
    rep_map = {v % ell: v for v in reps}
    n_pts = len(keys)
    mask15 = 0x7FFF
    edge_u = array("I")
    edge_v = array("I")
    deg_all = array("I", [0]) * n_pts
    for u in range(n_pts):
        k = keys[u]
        m = k >> 30
        nv = (k >> 15) & mask15
        r = k & mask15
        mn = m * nv
        s = (N - mn) // r
        rc_u = r_core_of(r, ell)
        for i_val in [None] + reps:
            mp, np_, rp, sp, _, _ = hecke_step(m, nv, r, s, ell, i_val, rep_map)
            assert r_core_of(rp, ell) == rc_u
            if lo <= mp <= hi and lo <= np_ <= hi and lo <= rp <= hi and lo <= sp <= hi and mp * np_ != mn:
                tk = (mp << 30) | (np_ << 15) | rp
                v = bisect_left(keys, tk)
                if v < n_pts and keys[v] == tk:
                    edge_u.append(u)
                    edge_v.append(v)
                    deg_all[u] += 1
                    deg_all[v] += 1
    offs = array("I", [0]) * (n_pts + 1)
    tot_e2 = 0
    for i in range(n_pts):
        offs[i] = tot_e2
        tot_e2 += deg_all[i]
    offs[n_pts] = tot_e2
    nbrs = array("I", [0]) * tot_e2
    cur = array("I", offs[:-1])
    for idx in range(len(edge_u)):
        u = edge_u[idx]
        v = edge_v[idx]
        nbrs[cur[u]] = v
        cur[u] += 1
        nbrs[cur[v]] = u
        cur[v] += 1
    del edge_u, edge_v, cur
    vis = bytearray(n_pts)
    best_comp = array("I")
    for start in range(n_pts):
        if vis[start] or deg_all[start] == 0:
            continue
        comp = array("I", [start])
        vis[start] = 1
        head = 0
        while head < len(comp):
            u = comp[head]
            head += 1
            for p in range(offs[u], offs[u + 1]):
                v = nbrs[p]
                if not vis[v]:
                    vis[v] = 1
                    comp.append(v)
        if len(comp) > len(best_comp):
            best_comp = comp
    nc = len(best_comp)
    assert nc >= 3
    remap = array("I", [0]) * n_pts
    for i in range(nc):
        remap[best_comp[i]] = i
    c_offs = array("I", [0]) * (nc + 1)
    pos = 0
    for i in range(nc):
        u = best_comp[i]
        c_offs[i] = pos
        pos += offs[u + 1] - offs[u]
    c_offs[nc] = pos
    c_nbrs = array("I", [0]) * pos
    inv_sq = array("d", [0.0]) * nc
    v1 = array("d", [0.0]) * nc
    sum_deg = 0.0
    p_out = 0
    for i in range(nc):
        u = best_comp[i]
        d = offs[u + 1] - offs[u]
        sum_deg += d
        inv_sq[i] = 1.0 / math.sqrt(d)
        v1[i] = math.sqrt(d)
        for p in range(offs[u], offs[u + 1]):
            c_nbrs[p_out] = remap[nbrs[p]]
            p_out += 1
    nrm1 = math.sqrt(sum_deg)
    for i in range(nc):
        v1[i] /= nrm1
    x = array("d", [((i * 1103515245 + 12345) & 0xFFFF) / 32768.0 - 1.0 for i in range(nc)])
    dot = sum(x[i] * v1[i] for i in range(nc))
    for i in range(nc):
        x[i] -= dot * v1[i]
    nx = math.sqrt(sum(v * v for v in x))
    for i in range(nc):
        x[i] /= nx
    y = array("d", [0.0]) * nc
    z = array("d", [0.0]) * nc
    lam2_sq = 0.0
    for _ in range(25):
        for i in range(nc):
            sv = 0.0
            for p in range(c_offs[i], c_offs[i + 1]):
                j = c_nbrs[p]
                sv += x[j] * inv_sq[j]
            y[i] = sv * inv_sq[i]
        dot = 0.0
        for i in range(nc):
            sv = 0.0
            for p in range(c_offs[i], c_offs[i + 1]):
                j = c_nbrs[p]
                sv += y[j] * inv_sq[j]
            zi = sv * inv_sq[i]
            z[i] = zi
            dot += zi * v1[i]
        nz2 = rq = 0.0
        for i in range(nc):
            zi = z[i] - dot * v1[i]
            z[i] = zi
            nz2 += zi * zi
            rq += x[i] * zi
        lam2_sq = rq
        inv_nz = 1.0 / math.sqrt(nz2)
        for i in range(nc):
            x[i] = z[i] * inv_nz
    return nc, math.sqrt(max(0.0, lam2_sq))


def sl2_hnf_orbit(m: int, nv: int, r: int, s: int, N: int) -> tuple[int, int]:
    a, b, u0, u1, v0, v1 = m, r, 1, 0, 0, 1
    while b:
        q = a // b
        a, b, u0, u1, v0, v1 = b, a - q * b, u1, u0 - q * u1, v1, v0 - q * v1
    return (a, (v0 * nv - u0 * s) % (N // a))


def solve_linear(A: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    M = [row[:] + [rhs] for row, rhs in zip(A, b)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        assert abs(pv) > 1e-18, "singular Jacobian"
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        x[r] = (M[r][n] - sum(M[r][c] * x[c] for c in range(r + 1, n))) / M[r][r]
    return x


def validate_adversary_weights(
    w: list[float], is_pdiag: bytearray, orb_lists: list[list[int]],
    edge_sets: tuple[tuple[array, array], ...], target: list[float], tol: float = 1e-12,
) -> float:
    """Independently certify w_adv: 0 on prime diagonal, >0 on survivors, 6 invariants < tol."""
    n_pts = len(w)
    for i in range(n_pts):
        if is_pdiag[i]:
            assert w[i] == 0.0, f"prime-diagonal matrix {i} has nonzero weight {w[i]}"
        else:
            assert w[i] > 0.0, f"survivor matrix {i} has non-positive weight {w[i]}"
    mass_rel = abs(sum(w) - n_pts) / n_pts
    c2 = c3 = 0.0
    for ol in orb_lists:
        s1 = s2 = s3 = 0.0
        for i in ol:
            wi = w[i]
            if wi:
                s1 += wi
                w2 = wi * wi
                s2 += w2
                s3 += w2 * wi
        c2 += s1 * s1 - s2
        c3 += s1 * s1 * s1 - 3.0 * s1 * s2 + 2.0 * s3
    qs = [sum(w[eu[k]] * w[ev[k]] for k in range(len(eu))) for eu, ev in edge_sets]
    got = [c2, c3] + qs
    rels = [mass_rel] + [abs(got[k] - target[k]) / max(1.0, abs(target[k])) for k in range(5)]
    max_rel = max(rels)
    assert max_rel < tol, f"6-invariant relative error {max_rel:.3e} >= {tol:.1e}"
    return max_rel


def build_and_certify_adversary(N: int, lo: int, hi: int, ell1: int, ell2: int, return_state: bool = False) -> dict:
    pts = enum_box_points(N, lo, hi)
    n_pts = len(pts)
    idx_map = {(m << 30) | (nv << 15) | r: i for i, (m, nv, r, _) in enumerate(pts)}
    orbits: dict[tuple[int, int], list[int]] = defaultdict(list)
    is_pdiag = bytearray(n_pts)
    for i, (m, nv, r, s) in enumerate(pts):
        orbits[sl2_hnf_orbit(m, nv, r, s, N)].append(i)
        if IS_PRIME[m] and IS_PRIME[nv]:
            is_pdiag[i] = 1
    orb_lists_all = list(orbits.values())
    del orbits
    orb_sz = array("I", [0]) * n_pts
    for ol in orb_lists_all:
        sz = len(ol)
        for i in ol:
            orb_sz[i] = sz
    # Size-1 orbits contribute identically 0 to C2, C3 and their derivatives!
    orb_lists = [ol for ol in orb_lists_all if len(ol) >= 2]
    del orb_lists_all

    def mk_edges(ell: int, mode: str) -> tuple[array, array, array]:
        reps = rep_set(ell, mode)
        rmap = [0] * ell
        for v in reps:
            rmap[v % ell] = v
        inv_ell = [0] + [pow(x, -1, ell) for x in range(1, ell)]
        eu, ev, deg = array("I"), array("I"), array("I", [0]) * n_pts
        get_idx = idx_map.get
        for u, (m, nv, r, s) in enumerate(pts):
            # i = None
            mm = m % ell
            if mm == 0:
                mp, np_, rp, sp = m // ell, ell * nv, r, s
            else:
                j = rmap[(s * inv_ell[mm]) % ell]
                mp, np_, rp, sp = m, nv + j * r, ell * r, (s - j * m) // ell
            if lo <= mp <= hi and lo <= np_ <= hi and lo <= rp <= hi and lo <= sp <= hi:
                v = get_idx((mp << 30) | (np_ << 15) | rp)
                if v is not None:
                    eu.append(u); ev.append(v); deg[u] += 1; deg[v] += 1
            # i in reps
            rm = r % ell
            if rm == 0:
                rp3 = r // ell
                ls = ell * s
                for iv in reps:
                    mp = m + iv * rp3
                    sp = ls - iv * nv
                    if lo <= mp <= hi and lo <= sp <= hi and lo <= rp3 <= hi:
                        v = get_idx((mp << 30) | (nv << 15) | rp3)
                        if v is not None:
                            eu.append(u); ev.append(v); deg[u] += 1; deg[v] += 1
            else:
                j = rmap[(-nv * inv_ell[rm]) % ell]
                np4 = (nv + j * r) // ell
                if lo <= np4 <= hi:
                    lm = ell * m
                    s_jm = s - j * m
                    base_np = (np4 << 15) | r
                    for iv in reps:
                        mp = lm + iv * r
                        sp = s_jm - iv * np4
                        if lo <= mp <= hi and lo <= sp <= hi:
                            v = get_idx((mp << 30) | base_np)
                            if v is not None:
                                eu.append(u); ev.append(v); deg[u] += 1; deg[v] += 1
        return eu, ev, deg

    eu1, ev1, d1 = mk_edges(ell1, "bal")
    eu2, ev2, d2 = mk_edges(ell2, "bal")
    eu3, ev3, d3 = mk_edges(ell1, "even_bal")
    del idx_map, pts
    edge_sets = ((eu1, ev1), (eu2, ev2), (eu3, ev3))

    def eval_inv(w: list[float]) -> list[float]:
        c2 = c3 = 0.0
        for ol in orb_lists:
            s1 = s2 = s3 = 0.0
            for i in ol:
                wi = w[i]
                if wi:
                    s1 += wi
                    w2 = wi * wi
                    s2 += w2
                    s3 += w2 * wi
            c2 += s1 * s1 - s2
            c3 += s1 * s1 * s1 - 3.0 * s1 * s2 + 2.0 * s3
        return [c2, c3] + [sum(w[eu[k]] * w[ev[k]] for k in range(len(eu))) for eu, ev in edge_sets]

    target = eval_inv([1.0] * n_pts)
    # Single-orbit Cauchy-Schwarz rigidity check: C2(w_orb) < C2(1)
    w_orb = [0.0] * n_pts
    for ol in orb_lists:
        sv = [i for i in ol if not is_pdiag[i]]
        if sv:
            val = len(ol) / len(sv)
            for i in sv:
                w_orb[i] = val
    assert eval_inv(w_orb)[0] < target[0]
    del w_orb

    surv = [i for i in range(n_pts) if not is_pdiag[i]]
    ns = len(surv)
    raw = [
        [float(orb_sz[i]) for i in range(n_pts)],
        [float(orb_sz[i] * orb_sz[i]) for i in range(n_pts)],
        [float(d1[i]) for i in range(n_pts)],
        [float(d2[i]) for i in range(n_pts)],
        [float(d3[i]) for i in range(n_pts)],
    ]
    basis = []
    for f in raw:
        mu = sum(f[i] for i in surv) / ns
        vec = [0.0] * n_pts
        s2 = 0.0
        for i in surv:
            v = f[i] - mu
            vec[i] = v
            s2 += v * v
        sd = math.sqrt(s2 / ns) if s2 > 0 else 1.0
        for i in surv:
            vec[i] /= sd
        basis.append(vec)
    del raw

    w0 = n_pts / ns
    coeffs = [0.0] * 5
    w = [0.0 if is_pdiag[i] else w0 for i in range(n_pts)]
    for _ in range(15):
        cur = eval_inv(w)
        res = [cur[k] - target[k] for k in range(5)]
        if max(abs(res[k]) / max(1.0, abs(target[k])) for k in range(5)) < 1e-13:
            break
        J = [[0.0] * 5 for _ in range(5)]
        for k in range(5):
            bk = basis[k]
            dc2 = dc3 = 0.0
            for ol in orb_lists:
                s1 = s2 = p1 = wp = w2p = 0.0
                for i in ol:
                    wi = w[i]
                    bi = bk[i]
                    if wi or bi:
                        s1 += wi
                        w2 = wi * wi
                        s2 += w2
                        p1 += bi
                        wp += wi * bi
                        w2p += w2 * bi
                dc2 += 2.0 * (s1 * p1 - wp)
                dc3 += 3.0 * ((s1 * s1 - s2) * p1 - 2.0 * s1 * wp + 2.0 * w2p)
            J[0][k] = dc2
            J[1][k] = dc3
            for ei, (eu, ev) in enumerate(edge_sets):
                J[2 + ei][k] = sum(bk[eu[m]] * w[ev[m]] + w[eu[m]] * bk[ev[m]] for m in range(len(eu)))
        step = solve_linear(J, [-r for r in res])
        for k in range(5):
            coeffs[k] += step[k]
        w = [0.0] * n_pts
        for i in surv:
            w[i] = w0 + sum(coeffs[k] * basis[k][i] for k in range(5))

    max_rel = validate_adversary_weights(w, is_pdiag, orb_lists, edge_sets, target, tol=1e-12)
    sw = [w[i] for i in surv]
    out = {
        "n_pts": n_pts,
        "pdiag": sum(is_pdiag),
        "max_rel": max_rel,
        "w_min": min(sw),
        "w_max": max(sw),
    }
    if return_state:
        out["state"] = (w, is_pdiag, orb_lists, edge_sets, target)
    return out


def verify_composite_t15_baseline() -> dict:
    """Verify Corollary 1.3 (composite Hecke T_15 on N=1024 wide box)."""
    N, lo, hi = 1024, 5, 256
    pts = enum_box_points(N, lo, hi)
    divs = (1, 3, 5, 15)
    inv3 = (0, 1, 2)
    inv5 = (0, 1, 3, 2, 4)
    liou_tbl = LIOU
    gcd_fn = math.gcd
    res = {}
    for mode in ("bal", "even_bal"):
        def rset(a: int) -> list[int]:
            if a == 1:
                return [0]
            h = (a - 1) // 2
            return list(range(-h, h + 1)) if mode == "bal" else [2 * k for k in range(-h, h + 1)]
        rsets = {a: rset(a) for a in divs}
        rmaps = {a: [0] * a for a in divs}
        for a in divs:
            for v in rsets[a]:
                rmaps[a][v % a] = v
        all_tot = all_in = odd_tot = odd_in = 0
        f_plus = f_minus = 0
        for m, nv, r, s in pts:
            is_odd_g = ((m & nv & r & s) & 1) == 1
            mn = m * nv
            fg = liou_tbl[mn] * liou_tbl[N - mn] if is_odd_g else 0
            for a in divs:
                d = 15 // a
                am = a * m
                as_ = a * s
                dr = d * r
                dn = d * nv
                for b in rsets[a]:
                    x00 = am + b * r
                    x01 = b * nv - as_
                    x10 = dr
                    x11 = dn
                    dp = gcd_fn(gcd_fn(abs(x00), abs(x10)), 15)
                    ap = 15 // dp
                    u0 = x00 // dp
                    v0 = x10 // dp
                    if ap == 1:
                        bp_mod = 0
                    elif ap == 3:
                        u3 = u0 % 3
                        bp_mod = (-x01 * inv3[u3]) % 3 if u3 else (-x11 * inv3[v0 % 3]) % 3
                    elif ap == 5:
                        u5 = u0 % 5
                        bp_mod = (-x01 * inv5[u5]) % 5 if u5 else (-x11 * inv5[v0 % 5]) % 5
                    else:
                        u3 = u0 % 3
                        r3 = (-x01 * inv3[u3]) % 3 if u3 else (-x11 * inv3[v0 % 3]) % 3
                        u5 = u0 % 5
                        r5 = (-x01 * inv5[u5]) % 5 if u5 else (-x11 * inv5[v0 % 5]) % 5
                        bp_mod = (10 * r3 + 6 * r5) % 15
                    bp = rmaps[ap][bp_mod]
                    mp = u0
                    rp = v0
                    sp = -(x00 * bp + x01 * dp) // 15
                    np_ = (x10 * bp + x11 * dp) // 15
                    assert mp * np_ + rp * sp == N
                    all_tot += 1
                    in_b = (lo <= mp <= hi and lo <= np_ <= hi and lo <= rp <= hi and lo <= sp <= hi)
                    if in_b:
                        all_in += 1
                    if is_odd_g:
                        odd_tot += 1
                        is_odd_h = ((mp & np_ & rp & sp) & 1) == 1
                        assert is_odd_h == ((b & 1) == 0 and (bp & 1) == 0)
                        if in_b and is_odd_h:
                            odd_in += 1
                            if mp * np_ != mn:
                                fh = liou_tbl[mp * np_] * liou_tbl[N - mp * np_]
                                if fg * fh > 0:
                                    f_plus += 1
                                else:
                                    f_minus += 1
        res[mode] = (all_in / all_tot, odd_in / odd_tot, f_plus + f_minus, (f_plus - f_minus) / max(1, f_plus + f_minus))
    assert abs((res["bal"][1] / res["bal"][0]) - 0.25) < 0.05
    assert res["even_bal"][0] < res["bal"][0] * 0.72 and abs(res["even_bal"][3]) < 0.05
    return res


def verify_pillar_2(full_unblind: bool = False) -> dict:
    # 1. Exact SL_2(F_ell) uniformity across ell in {3, 5, 7, 11, 13}
    for ell in (3, 5, 7, 11, 13):
        reps = rep_set(ell, "bal")
        rmap = {v % ell: v for v in reps}
        counts: Counter[tuple[int | None, int | None]] = Counter()
        for m in range(ell):
            for nv in range(ell):
                for r in range(ell):
                    for s in range(ell):
                        if (m * nv + r * s) % ell != 1:
                            continue
                        for iv in [None] + reps:
                            if iv is None:
                                jv = None if m == 0 else rmap[(s * pow(m, -1, ell)) % ell]
                            else:
                                jv = None if r == 0 else rmap[(-nv * pow(r, -1, ell)) % ell]
                            counts[(iv, jv)] += 1
        assert len(counts) == (ell + 1) ** 2 and set(counts.values()) == {ell * (ell - 1)}

    # 2. Greedy Pareto frontier exact Fraction laws & hyperbolic fixed point
    for ell in (3, 5, 7, 11, 13, 17, 19, 23):
        rb = rep_set(ell, "bal")
        re = rep_set(ell, "even_bal")
        rp = rep_set(ell, "even+")
        assert max(abs(x) for x in re) == 2 * max(abs(x) for x in rb)
        assert Fraction(sum(abs(x) for x in re), ell) == 2 * Fraction(sum(abs(x) for x in rb), ell)
        assert Fraction(sum(x * x for x in re), ell) == 4 * Fraction(sum(x * x for x in rb), ell)
        assert Fraction(sum(abs(x * y) for x in re for y in re), ell**3) == 4 * Fraction(sum(abs(x * y) for x in rb for y in rb), ell**3)
        assert max(abs(x) for x in rp) == 4 * max(abs(x) for x in rb)
        assert Fraction(sum(abs(x) for x in rp), ell) == Fraction(ell - 1, 1)
        assert Fraction(sum(x * x for x in rp), ell) == Fraction(2 * (ell - 1) * (2 * ell - 1), 3)
        i_fp, j_fp = -(ell - 1), +(ell - 1)
        assert (ell + i_fp, -ell + i_fp, 1, 1) == (1, -j_fp - ell, 1, -j_fp + ell)
    # Asymptotic greedy Pareto curve at ell=101
    rb101 = rep_set(101, "bal")
    odd_abs = sorted({abs(x) for x in rb101 if (x & 1) == 1}, reverse=True)
    cur = set(rb101)
    l1_0 = sum(abs(x) for x in rb101) / 101.0
    l2_0 = sum(x * x for x in rb101) / 101.0
    linf_0 = max(abs(x) for x in rb101)
    for idx, rv in enumerate(odd_abs, 1):
        cur.remove(rv); cur.remove(-rv)
        cur.add(rv - 101); cur.add(101 - rv)
        t = idx / len(odd_abs)
        ec = sum(1 for x in cur if (x & 1) == 0)
        rho = ((ec + 1) / 102.0) ** 2
        assert abs(max(abs(x) for x in cur) / linf_0 - 2.0 * math.sqrt(rho)) < 0.025
        assert abs((sum(abs(x) for x in cur) / 101.0) / l1_0 - (1.0 + t * t)) < 0.01
        assert abs((sum(x * x for x in cur) / 101.0) / l2_0 - (1.0 + 3.0 * t * t)) < 0.02

    # 3. Composite T_15 check on N=1024 + all 5 canonical odd controls breaking freeze
    t15_res = verify_composite_t15_baseline()
    for n in ODD_CONTROLS:
        lo, hi, ell = (1, n - 1, 11) if n == 105 else (int(n ** 0.2) + 1, int(n ** 0.8), 3)
        pts = enum_box_points(n, lo, hi)
        assert all((p[0] & p[1] & p[2] & p[3] & 1) == 0 for p in pts)
        keys = array("Q", ((m << 30) | (nv << 15) | r for m, nv, r, _ in pts))
        st = eval_hecke_on_packed(keys, n, lo, hi, ell, "bal")
        assert st["cop_cross"] > 0

    # 4. Held-out FULL balanced box: exact even+ odd survival === 0 & ell=3 freeze
    for n in HELD_OUT:
        b_lo = math.isqrt(n - 1) // 2 + 1
        b_hi = 2 * math.isqrt(n)
        ell_star = smallest_prime_not_div(n, 3)
        odd_pts = enum_box_points(n, b_lo, b_hi, odd_only=True)
        keys = array("Q", ((m << 30) | (nv << 15) | r for m, nv, r, _ in odd_pts))
        st_ep = eval_hecke_on_packed(keys, n, b_lo, b_hi, ell_star, "even+")
        st_bal = eval_hecke_on_packed(keys, n, b_lo, b_hi, ell_star, "bal")
        assert st_ep["rho_odd"] == 0.0
        if ell_star == 3:
            assert st_bal["cop_cross"] == 0

    # 5. Held-out zero-bias A-sampled wide box P1/P3/P4
    wide_stats = {}
    for n in HELD_OUT:
        w_lo = int(n ** 0.2) + 1
        w_hi = int(n ** 0.8)
        ell_star = smallest_prime_not_div(n, 3)
        K_all = 997 if n == 107854 else (3989 if n in (246784, 182490) else 1999)
        sub_k = sample_wide_by_A(n, w_lo, w_hi, K_all, 1, odd_only=False)
        st_b = eval_hecke_on_packed(sub_k, n, w_lo, w_hi, ell_star, "bal")
        st_eb = eval_hecke_on_packed(sub_k, n, w_lo, w_hi, ell_star, "even_bal")
        st_ep = eval_hecke_on_packed(sub_k, n, w_lo, w_hi, ell_star, "even+")
        st_sd = eval_hecke_on_packed(sub_k, n, w_lo, w_hi, ell_star, "std")
        assert st_b["rho_all"] > st_eb["rho_all"] > st_ep["rho_all"]
        if ell_star == 3:
            assert st_b["cop_cross"] == 0 and st_eb["cop_cross"] > 0 and st_sd["cop_cross"] > 0
        del sub_k

        K_odd = 251 if n == 107854 else (607 if n in (246784, 182490) else 397)
        odd_k = sample_wide_by_A(n, w_lo, w_hi, K_odd, 1, odd_only=True)
        ell_list = [e for e in (3, 5, 7, 11, 13, 17, 19) if n % e != 0][:5]
        alg_rates = {}
        for ell in ell_list:
            st_e = eval_hecke_on_packed(odd_k, n, w_lo, w_hi, ell, "bal")
            e_fin = 1 + 2 * ((ell - 1) // 4)
            e_tot = e_fin + 1
            alg4_th = (e_tot * e_tot - 4) / ((ell + 1) ** 2)
            br4_ceil = e_fin * (e_fin - 1) / (ell * ell)
            assert abs(st_e["alg_odd_cross_rate"] - alg4_th) < 0.04
            if ell == 3:
                assert st_e["cop_cross"] == 0 and st_e["alg_odd_cross_rate"] == 0.0
            else:
                assert st_e["cop_cross_rate"] < br4_ceil < alg4_th < e_tot * (e_tot - 1) / (ell * ell)
            alg_rates[ell] = round(st_e["alg_odd_cross_rate"], 4)
        if 5 in alg_rates and 7 in alg_rates:
            assert alg_rates[5] > alg_rates[7]
        if 11 in alg_rates and 13 in alg_rates:
            assert alg_rates[13] > alg_rates[11]
        wide_stats[n] = (ell_star, round(st_b["rho_all"], 4), round(st_eb["rho_all"], 4), round(st_ep["rho_all"], 4), alg_rates)
        del odd_k

    # 6. Exact full wide-box r_core foliation census (ALL 4 held-out) + exact giant |lam2|
    fol_stats = {}
    for n in HELD_OUT:
        w_lo = int(n ** 0.2) + 1
        w_hi = int(n ** 0.8)
        ell_star = smallest_prime_not_div(n, 3)
        c_odd = fiber_census_and_giant(n, w_lo, w_hi, ell_star, odd_only=True)
        assert c_odd["num_fibers"] >= 500
        assert c_odd["giant_sz"] / c_odd["tot_pts"] < 0.15
        if n == 107854 or full_unblind:
            gk = build_packed_single_fiber(n, w_lo, w_hi, ell_star, c_odd["giant_rc"], odd_only=True)
            comp_sz, lam2 = compute_giant_lambda2_packed(gk, n, w_lo, w_hi, ell_star, "even_bal")
            assert comp_sz / c_odd["tot_pts"] < 0.15 and lam2 >= 0.96
            fol_stats[n] = (c_odd["num_fibers"], comp_sz, round(lam2, 4))
            del gk
        else:
            fol_stats[n] = (c_odd["num_fibers"], c_odd["giant_sz"], None)
    # Also exact baseline N=2038 ALL bal giant |lam2|
    c2038 = fiber_census_and_giant(2038, 5, 444, 3, odd_only=False)
    g2038 = build_packed_single_fiber(2038, 5, 444, 3, c2038["giant_rc"], odd_only=False)
    comp2038, lam2_2038 = compute_giant_lambda2_packed(g2038, 2038, 5, 444, 3, "bal")
    assert lam2_2038 >= 0.96
    fol_stats[2038] = (c2038["num_fibers"], comp2038, round(lam2_2038, 4))
    del g2038
    gc.collect()

    # 7. Matrix-orbit adversary w_adv (baselines + odd controls + held-out)
    adv_cases = [
        (1024, 5, 256, 3, 5),
        (1001, 4, 251, 3, 5),
        (1019, 4, 254, 3, 5),
        (107854, 155, 700, 3, 5),
    ]
    if full_unblind:
        adv_cases += [
            (153172, 184, 830, 3, 5),
            (246784, 236, 1045, 3, 5),
            (182490, 200, 910, 13, 17),
        ]
    adv_stats = {}
    for n, lo, hi, l1, l2 in adv_cases:
        r = build_and_certify_adversary(n, lo, hi, l1, l2)
        assert r["max_rel"] < 1e-12 and 0.35 <= r["w_min"] <= r["w_max"] <= 4.0
        adv_stats[n] = (r["n_pts"], r["pdiag"], f"{r['max_rel']:.2e}", round(r["w_min"], 4), round(r["w_max"], 4))
        gc.collect()

    return {"t15": t15_res, "wide": wide_stats, "fol": fol_stats, "adv": adv_stats}


# =============================================================================
# Pillar 3: F_q[T] -> Z Ultrametric 0.00% vs Archimedean Carry Loss
# =============================================================================

def poly_trim(a: list[int], q: int) -> tuple[int, ...]:
    a = [c % q for c in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def poly_deg(a: tuple[int, ...]) -> int:
    return len(a) - 1


def poly_add(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    L = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)], q)


def poly_sub(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    L = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(L)], q)


def poly_mul(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[int, ...]:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % q
    return poly_trim(out, q)


def poly_divmod(a: tuple[int, ...], b: tuple[int, ...], q: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    rem = list(a)
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, q)
    if len(rem) - 1 < db:
        return (), a
    quo = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i] % q
        if c:
            fac = (c * inv_lc) % q
            quo[i - db] = fac
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - fac * b[j]) % q
    return poly_trim(quo, q), poly_trim(rem, q)


def all_polys_lt(q: int, deg_lt: int) -> list[tuple[int, ...]]:
    out = []
    for mask in range(q ** deg_lt):
        coeffs = []
        t = mask
        for _ in range(deg_lt):
            coeffs.append(t % q)
            t //= q
        out.append(poly_trim(coeffs, q))
    return out


def check_fq_bijection(q: int, d: int) -> tuple[int, int]:
    F = [0] * (2 * d - 1)
    F[0] = 1
    F[2 * d - 2] = 1
    F_t = tuple(F)
    P_t = (0, 1)
    ms = all_polys_lt(q, d - 1)
    ns = all_polys_lt(q, d)
    by_a: dict[tuple[int, ...], list[tuple[tuple[int, ...], tuple[int, ...]]]] = defaultdict(list)
    for m in ms:
        for nv in ns:
            by_a[poly_mul(m, nv, q)].append((m, nv))
    rs_by_b: dict[tuple[int, ...], list[tuple[tuple[int, ...], tuple[int, ...]]]] = defaultdict(list)
    for r in ns:
        if not r or r[0] == 0:
            continue
        for s in ns:
            rs_by_b[poly_mul(r, s, q)].append((r, s))
    total = survived = 0
    seen_v: Counter[tuple] = Counter()
    for a, mn_list in by_a.items():
        rs_list = rs_by_b.get(poly_sub(F_t, a, q))
        if not rs_list:
            continue
        for m, nv in mn_list:
            for r, s in rs_list:
                nv0 = nv[0] if nv else 0
                j_val = (-nv0 * pow(r[0], -1, q)) % q
                j_p = (j_val,) if j_val else ()
                np_q, np_rem = poly_divmod(poly_add(nv, poly_mul(j_p, r, q), q), P_t, q)
                assert not np_rem
                for i_val in range(q):
                    i_p = (i_val,) if i_val else ()
                    mp = poly_add(poly_mul(P_t, m, q), poly_mul(i_p, r, q), q)
                    sp = poly_sub(poly_sub(s, poly_mul(j_p, m, q), q), poly_mul(i_p, np_q, q), q)
                    total += 1
                    if poly_deg(mp) < d and poly_deg(np_q) < d - 1 and poly_deg(r) < d and poly_deg(sp) < d:
                        survived += 1
                        seen_v[(mp, np_q, r, sp)] += 1
    assert survived == total and all(c == q for c in seen_v.values())
    return survived, total


def validate_z_uniform_carry(q: int, ell: int, N2: int, R: int, claimed_leak: Fraction) -> Fraction:
    reps = rep_set(ell, "bal")
    tot = leaked = sum_jr = 0
    for j in reps:
        for r in range(R, q * R):
            for nv in range(N2, q * N2):
                tot += 1
                sum_jr += abs(j) * r
                if not (N2 <= nv + j * r < q * N2):
                    leaked += 1
    emp = Fraction(leaked, tot)
    th = Fraction(sum_jr, tot * (q - 1) * N2)
    assert emp == th and emp > 0
    assert claimed_leak == emp, f"forged Z carry leak: claimed={claimed_leak}, actual={emp}"
    return emp


def check_z_det_branch2_leak(N: int, q: int, ell: int, M: int, N2: int, R: int) -> tuple[int, float, float, float]:
    reps = rep_set(ell, "bal")
    rmap = {v % ell: v for v in reps}
    cnt = leaked = sum_jr = 0
    for m in range(M, q * M):
        if m % ell == 0:
            continue
        inv_m = pow(m, -1, ell)
        for nv in range(N2, q * N2):
            rem = N - m * nv
            if rem <= 0:
                continue
            for r in range(R, q * R):
                if rem % r == 0:
                    s = rem // r
                    j = rmap[(s * inv_m) % ell]
                    cnt += 1
                    sum_jr += abs(j) * r
                    if not (N2 <= nv + j * r < q * N2):
                        leaked += 1
    emp = leaked / cnt
    th = (sum_jr / cnt) / ((q - 1) * N2)
    return cnt, emp, th, emp / th


def verify_pillar_3(full_unblind: bool = False) -> dict:
    # 1. F_q[T] ultrametric 0.00% bijections
    fq_cases = [(3, 2), (3, 3), (3, 4), (5, 2), (7, 2)]
    if full_unblind:
        fq_cases.append((5, 3))
    fq_res = {}
    for q, d in fq_cases:
        surv, tot = check_fq_bijection(q, d)
        fq_res[f"F_{q}[T],d={d}"] = f"{surv}/{tot}"

    # Also exact F_3[T] monic Branch-2 shell (2,3,2,3) with L=T+1 -> exact 0.00% leak
    # Monic deg-2 * monic deg-3 + monic deg-2 * monic deg-3 has leading term 2*T^5 in F_3[T]
    L_p = (1, 1)  # T + 1
    F_p = (1, 0, 0, 0, 0, 2)  # 2*T^5 + 1, F(-1) = 2 != 0 mod 3 so L \nmid F
    assert poly_divmod(F_p, L_p, 3)[1] != ()
    d2 = [p for p in all_polys_lt(3, 3) if poly_deg(p) == 2 and p[-1] == 1]
    d3 = [p for p in all_polys_lt(3, 4) if poly_deg(p) == 3 and p[-1] == 1]
    mn_map: dict[tuple[int, ...], list[tuple[tuple[int, ...], tuple[int, ...]]]] = defaultdict(list)
    for m in d2:
        for nv in d3:
            mn_map[poly_mul(m, nv, 3)].append((m, nv))
    shell_tot = shell_leak = 0
    for a, mn_list in mn_map.items():
        rs_list = mn_map.get(poly_sub(F_p, a, 3))
        if not rs_list:
            continue
        for m, nv in mn_list:
            _, m_rem = poly_divmod(m, L_p, 3)
            if not m_rem:
                continue
            inv_m = pow(m_rem[0], -1, 3)
            for r, s in rs_list:
                _, s_rem = poly_divmod(s, L_p, 3)
                j_val = ((s_rem[0] if s_rem else 0) * inv_m) % 3
                j_p = (j_val,) if j_val else ()
                np_ = poly_add(nv, poly_mul(j_p, r, 3), 3)
                rp = poly_mul(L_p, r, 3)
                sp, sp_rem = poly_divmod(poly_sub(s, poly_mul(j_p, m, 3), 3), L_p, 3)
                assert not sp_rem
                shell_tot += 1
                if not (poly_deg(m) == 2 and poly_deg(np_) == 3 and poly_deg(rp) == 3 and poly_deg(sp) == 2):
                    shell_leak += 1
    assert shell_tot > 0 and shell_leak == 0

    # 2. Exact Z uniform box Fraction identity (0/1 error)
    for q_b, ell, N2, R, exp_f in (
        (3, 3, 81, 27, Fraction(107, 486)),
        (3, 5, 81, 9, Fraction(7, 54)),
        (2, 3, 128, 32, Fraction(95, 384)),
        (5, 7, 125, 5, Fraction(87, 1750)),
    ):
        validate_z_uniform_carry(q_b, ell, N2, R, exp_f)

    # 3. Held-out det-N interior Branch-2 carry leakage (all 4 targets)
    det_res = {}
    for n in HELD_OUT:
        ell = 13 if n == 182490 else 3
        R = 9 if n == 182490 else 27
        cnt, emp, th, ratio = check_z_det_branch2_leak(n, 3, ell, 9, 243, R)
        assert emp > 0.05 and 0.95 <= ratio <= 1.05
        det_res[n] = (ell, cnt, round(emp, 5), round(ratio, 4))

    # 4. Held-out shift boundary floor & direct Z box transfer loss (invent.md P5)
    shift_res = {}
    for n in HELD_OUT:
        N2 = math.isqrt(n)
        ell = smallest_prime_not_div(n, 3)
        for mode, mult in (("bal", 1), ("even_bal", 2)):
            reps = rep_set(ell, mode)
            out_cnt = sum(1 for i in reps for x in range(N2) if not (0 <= x + i < N2))
            assert Fraction(out_cnt, ell * N2) == Fraction(mult * (ell * ell - 1), 4 * ell * N2)
        rem = N2 % ell
        assert rem != 0
        disc_err = max(rem, ell - rem) / N2
        assert ell / (2 * N2) - 1e-15 <= disc_err <= ell / N2 + 1e-15
        # Direct integer box transfer loss
        m_lim = (N2 + ell - 1) // ell
        by_mn: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for m in range(1, m_lim):
            for nv in range(1, N2):
                a = m * nv
                if a < n:
                    by_mn[a].append((m, nv))
        losses = {}
        for mode in ("bal", "even_bal"):
            reps = rep_set(ell, mode)
            rmap = {v % ell: v for v in reps}
            tot_t = surv_t = 0
            for r in range(1, N2):
                if r % ell == 0:
                    continue
                inv_r = pow(r, -1, ell)
                for s in range(1, N2):
                    mn_list = by_mn.get(n - r * s)
                    if not mn_list:
                        continue
                    for m, nv in mn_list:
                        j = rmap[(-nv * inv_r) % ell]
                        np_ = (nv + j * r) // ell
                        for iv in reps:
                            mp = ell * m + iv * r
                            sp = s - j * m - iv * np_
                            tot_t += 1
                            if 1 <= mp < N2 and 1 <= np_ < m_lim and 1 <= r < N2 and 1 <= sp < N2:
                                surv_t += 1
            losses[mode] = 1.0 - surv_t / tot_t
        assert losses["bal"] >= 0.40 and losses["even_bal"] >= 0.60
        shift_res[n] = (ell, round(losses["bal"] * 100, 1), round(losses["even_bal"] * 100, 1))

    return {"fq": fq_res, "f3_shell": f"{shell_tot}/{shell_tot}", "det_z": det_res, "shift_z": shift_res}


# =============================================================================
# Section 4: 5 Explicit Failure-Injection Tests (Must Catch Corrupted Inputs)
# =============================================================================

def _fi_1_noncoprime_tag() -> None:
    """FI-1 (Pillar 1A): Non-coprime tags (a=6, b=10) forged into 2-factorization validator."""
    validate_2fac_edge(100, 6, 10, 1, 103, 1, 105)


def _fi_2_invalid_q_ramanujan() -> None:
    """FI-2 (Pillar 1B): Violate Q^2 < 2*P_max disjointness / overstate L^1 bound."""
    pool = full_pool(4096)  # P_min=17, P_max=61 -> 2*P_max=122, Q=12 breaks Q^2<122
    validate_fake_diag_bounds(pool, 12, 4.386)


def _fi_3_forged_ell3_parity_and_rcore() -> None:
    """FI-3 (Pillar 2a): Forge odd residue i=1 at ell=3 as all-odd (and mutate r_core)."""
    reps = rep_set(3, "bal")
    rmap = {v % 3: v for v in reps}
    # g = (3, 7, 1, 1003) -> det = 21 + 1003 = 1024 (all odd!)
    validate_hecke_odd_transition(3, 7, 1, 1003, 3, 1, rmap, claimed_all_odd=True)


def _fi_4_corrupted_w_adv() -> None:
    """FI-4 (Pillar 2b): Corrupt w_adv by putting negative weight on a survivor & breaking 6-invariants."""
    adv = build_and_certify_adversary(256, 4, 84, 3, 5, return_state=True)
    w, is_pdiag, orb_lists, edge_sets, target = adv["state"]
    w_bad = w[:]
    first_surv = next(i for i in range(len(w_bad)) if not is_pdiag[i])
    w_bad[first_surv] = -0.25
    validate_adversary_weights(w_bad, is_pdiag, orb_lists, edge_sets, target, tol=1e-12)


def _fi_5_forged_zero_z_carry() -> None:
    """FI-5 (Pillar 3): Forge 0.00% carry leakage on an Archimedean Z q-adic box."""
    validate_z_uniform_carry(3, 3, 81, 27, Fraction(0, 1))


FAILURE_INJECTIONS = (
    ("FI-1_noncoprime_tag_2fac", _fi_1_noncoprime_tag),
    ("FI-2_disjoint_arc_fake_diag", _fi_2_invalid_q_ramanujan),
    ("FI-3_forged_ell3_2adic_parity", _fi_3_forged_ell3_parity_and_rcore),
    ("FI-4_corrupted_negative_w_adv", _fi_4_corrupted_w_adv),
    ("FI-5_forged_zero_Z_carry", _fi_5_forged_zero_z_carry),
)


def run_failure_injections() -> list[tuple[str, str]]:
    caught: list[tuple[str, str]] = []
    for name, fn in FAILURE_INJECTIONS:
        try:
            fn()
        except (AssertionError, ValueError) as exc:
            caught.append((name, f"{type(exc).__name__}: {exc}"))
        else:
            raise AssertionError(f"Failure injection {name} was NOT caught!")
    assert len(caught) == len(FAILURE_INJECTIONS)
    return caught


def run_fast_tracemalloc_cert() -> tuple[float, float]:
    """Measure peak Python-traced memory on a fast multi-pillar cert slice."""
    tracemalloc.start()
    try:
        verify_census_and_odd_controls()
        verify_pillar_1b()
        build_and_certify_adversary(256, 4, 84, 3, 5)
        check_fq_bijection(3, 3)
        validate_z_uniform_carry(3, 3, 81, 27, Fraction(107, 486))
        cur_b, peak_b = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    return cur_b / (1024.0 * 1024.0), peak_b / (1024.0 * 1024.0)


def run_all(full_unblind: bool = False) -> dict:
    if not __debug__:
        raise RuntimeError("Assertions must be enabled (do not run with -O)")
    t0 = time.perf_counter()
    s0 = verify_census_and_odd_controls()
    t1 = time.perf_counter()
    s1a = verify_pillar_1a()
    t2 = time.perf_counter()
    s1b = verify_pillar_1b()
    t3 = time.perf_counter()
    s2 = verify_pillar_2(full_unblind=full_unblind)
    t4 = time.perf_counter()
    s3 = verify_pillar_3(full_unblind=full_unblind)
    t5 = time.perf_counter()
    fi = run_failure_injections()
    t6 = time.perf_counter()
    hwm = get_vmhwm_mib()
    return {
        "census": s0,
        "pillar_1a": s1a,
        "pillar_1b": s1b,
        "pillar_2": s2,
        "pillar_3": s3,
        "failure_injections": fi,
        "timings_s": {
            "p0": round(t1 - t0, 3),
            "p1a": round(t2 - t1, 3),
            "p1b": round(t3 - t2, 3),
            "p2": round(t4 - t3, 3),
            "p3": round(t5 - t4, 3),
            "fi": round(t6 - t5, 3),
        },
        "elapsed_s": t6 - t0,
        "vmhwm_mib": hwm,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Wave 25 finite CI certificate & clean-room replay verifier.")
    parser.add_argument("--self-test", action="store_true", help="Run only the 5 explicit failure-injection tests.")
    parser.add_argument("--tracemalloc", action="store_true", help="Measure peak traced memory on a fast multi-pillar cert.")
    parser.add_argument("--full-unblind", action="store_true", help="Also run heavy held-out w_adv & giant |lam2| sweeps.")
    parser.add_argument("--inject-failure", type=int, choices=range(1, len(FAILURE_INJECTIONS) + 1),
                        help="Intentionally run failure injection k (1..5) uncaught to verify nonzero exit code.")
    args = parser.parse_args(argv)

    if not __debug__:
        raise RuntimeError("Assertions must be enabled (do not run with -O)")

    if args.inject_failure is not None:
        name, fn = FAILURE_INJECTIONS[args.inject_failure - 1]
        print(f"[inject-failure] Running uncaught {name} (expecting nonzero exit)...", flush=True)
        fn()
        return 0

    if args.self_test:
        t0 = time.perf_counter()
        caught = run_failure_injections()
        for name, msg in caught:
            print(f"  [CAUGHT] {name} -> {msg}")
        print(f"SELF-TEST PASS ({len(caught)}/{len(FAILURE_INJECTIONS)} failure injections caught in {time.perf_counter()-t0:.3f}s)")
        return 0

    if args.tracemalloc:
        t0 = time.perf_counter()
        cur_m, peak_m = run_fast_tracemalloc_cert()
        hwm = get_vmhwm_mib()
        hwm_str = f"{hwm:.2f} MiB" if hwm is not None else "unavailable (non-Linux)"
        print(f"TRACEMALLOC FAST CERT PASS in {time.perf_counter()-t0:.3f}s: current={cur_m:.2f} MiB, peak={peak_m:.2f} MiB, VmHWM={hwm_str}")
        return 0

    res = run_all(full_unblind=args.full_unblind)
    hwm = res["vmhwm_mib"]
    hwm_str = f"{hwm:.2f} MiB" if hwm is not None else "unavailable (non-Linux)"
    print(f"Pillar 0  (Census & 5 odd controls, 105=2+103) : PASS")
    print(f"Pillar 1A (IP-51 2-fac, cliques, bal collapse) : PASS (held-out P1: {res['pillar_1a']['p1_cliques']})")
    print(f"Pillar 1B (Fake-diag L^1 & Ramanujan lift)     : PASS (Ram err={res['pillar_1b']['max_ramanujan_err']:.2e})")
    print(f"Pillar 2  (4-br Hecke, 2-adic, Pareto, w_adv)  : PASS (fol={res['pillar_2']['fol']})")
    print(f"Pillar 3  (F_q[T] 0% vs Z carry loss)          : PASS (det_z={res['pillar_3']['det_z']})")
    print(f"Self-Test ({len(res['failure_injections'])}/5 failure injections caught)       : PASS")
    for name, msg in res["failure_injections"]:
        print(f"  [CAUGHT] {name} -> {msg}")
    print(f"ALL WAVE 25 CERTIFICATES PASSED in {res['elapsed_s']:.3f}s | timings={res['timings_s']} | VmHWM={hwm_str}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
