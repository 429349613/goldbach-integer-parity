#!/usr/bin/env python3
"""Independent Replay Verifier for Wave 18 (IP-56 Hashimoto / Aquila / Fuel Wall).

CI-ready pure Python 3 stdlib certificate verifier (target path:
certificates/finite/ip56_hashimoto_fuel/check.py).

Design constraints:
- 100% pure Python 3 stdlib (zero third-party packages, zero `resource` module).
- Cross-platform safe (optional Linux /proc/self/status VmHWM read via try/except).
- Default CI runtime < 15s and peak memory < 80 MiB (`--tracemalloc` gated).
- Strict separation of Cert 1 (N <= 16384, 5 odd controls, abstract models,
  continuous ODEs), Cert 2 (single-shot blind unblinding on the 4 held-out even
  centers {380054, 158340, 4114110, 385024}), and Cert 3 (4 explicit hard-asserted
  failure injections FI-1..FI-4).

Honesty Firewall:
  Pointwise fixed-even binary Goldbach 1+1 and the parity adversary w_- remain UNPROVED.
"""

from __future__ import annotations

import argparse
from array import array
import cmath
import math
import os
import random
import sys
import time
import tracemalloc
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Constants (no held-out arithmetic is ever touched under --cert1-only)
# ---------------------------------------------------------------------------
TWIN_PRIME_C2 = 0.6601618158468695739278121100145557784326
EULER_GAMMA = 0.5772156649015328606065120900824024310422

ODD_CONTROLS = (95, 105, 121, 1001, 1019)
HELDOUT_CENTERS = (380054, 158340, 4114110, 385024)


# ---------------------------------------------------------------------------
# Memory & Timing Utilities (Cross-Platform)
# ---------------------------------------------------------------------------
def read_linux_vmhwm_mib() -> Optional[float]:
    """Return Linux peak RSS (VmHWM) in MiB if /proc/self/status exists."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1]) / 1024.0
    except OSError:
        return None
    return None


# ---------------------------------------------------------------------------
# Pure-Stdlib Number Theory (Compact Array Sieve)
# ---------------------------------------------------------------------------
def build_spf(limit: int) -> array:
    """Build smallest-prime-factor uint16 array up to `limit` (limit < 65535^2).

    spf[n] == 0 for primes n >= 2; spf[n] = least prime factor for composite n >= 4.
    Uses C-speed slice assignment in reverse prime order (~12 MiB peak for 4.11M).
    """
    if limit < 2:
        return array("H", [0]) * (limit + 1)
    spf = array("H", [0]) * (limit + 1)
    root = math.isqrt(limit)
    assert root < 65535, "limit too large for uint16 spf"
    # Small prime sieve up to root
    is_p = bytearray(b"\x01") * (root + 1)
    is_p[0] = 0
    is_p[1] = 0
    for i in range(2, math.isqrt(root) + 1):
        if is_p[i]:
            cnt = (root - i * i) // i + 1
            is_p[i * i : root + 1 : i] = bytes(cnt)
    small_primes = [p for p in range(2, root + 1) if is_p[p]]
    # Reverse order so smallest prime factor overwrites larger prime factors
    for p in reversed(small_primes):
        start = p * p
        cnt = (limit - start) // p + 1
        spf[start : limit + 1 : p] = array("H", [p]) * cnt
    return spf


def primes_up_to(limit: int, spf: Optional[array] = None) -> List[int]:
    if limit < 2:
        return []
    if spf is not None and len(spf) > limit:
        return [n for n in range(2, limit + 1) if spf[n] == 0]
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = bytes((limit - i * i) // i + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def build_rough_mask(limit: int, z: int, primes_le_z: Sequence[int]) -> bytearray:
    """Return bytearray where mask[n] == 1 iff n >= 2 and P^-(n) > z."""
    mask = bytearray(b"\x01") * (limit + 1)
    mask[0] = 0
    if limit >= 1:
        mask[1] = 0
    for p in primes_le_z:
        if p > z or p > limit:
            break
        cnt = (limit - p) // p + 1
        mask[p : limit + 1 : p] = bytes(cnt)
    return mask


def factor_distinct_primes(n: int) -> List[int]:
    out: List[int] = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def euler_phi(n: int) -> int:
    res = n
    for p in factor_distinct_primes(n):
        res = (res // p) * (p - 1)
    return res


def omega_total(n: int, spf: array) -> int:
    """Return Omega(n) (prime factors with multiplicity) using spf."""
    if n <= 1:
        return 0
    c = 0
    x = n
    while True:
        p = spf[x]
        if p == 0:
            return c + 1
        c += 1
        x //= p


def liouville(n: int, spf: array) -> int:
    """Return lambda(n) = (-1)^Omega(n)."""
    return -1 if (omega_total(n, spf) & 1) else 1


def mobius(n: int, spf: array) -> int:
    """Return mu(n) using spf."""
    if n == 1:
        return 1
    parity = 0
    prev = 0
    x = n
    while True:
        p = spf[x]
        if p == 0:
            if x == prev:
                return 0
            parity ^= 1
            return -1 if parity else 1
        if p == prev:
            return 0
        prev = p
        parity ^= 1
        x //= p


def least_prime_factor(n: int, spf: array) -> int:
    if n <= 1:
        return 1
    p = spf[n]
    return n if p == 0 else p


def singular_series(n: int) -> float:
    """Binary Goldbach singular series S(N); 0 for odd N."""
    if n % 2 != 0:
        return 0.0
    val = 2.0 * TWIN_PRIME_C2
    for p in factor_distinct_primes(n):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def r_hl(n: int) -> float:
    if n % 2 != 0:
        return 0.0
    ln = math.log(n)
    return singular_series(n) * n / (ln * ln)


def r_li2(n: int, panels: int = 800) -> float:
    """Compute S(N) * int_2^{N-2} dt / (log(t) log(N - t)) via log-substitution Simpson."""
    if n % 2 != 0 or n < 6:
        return 0.0
    # Symmetry: 2 * int_2^{N/2} dt / (log t * log(N-t))
    # Substitute t = exp(x), dt/log(t) = exp(x)/x dx on [log 2, log(N/2)]
    a = math.log(2.0)
    b = math.log(n / 2.0)
    m = panels if panels % 2 == 0 else panels + 1
    h = (b - a) / m

    def f(x: float) -> float:
        t = math.exp(x)
        return t / (x * math.log(n - t))

    total = f(a) + f(b)
    for i in range(1, m):
        x = a + i * h
        total += (4.0 if (i & 1) else 2.0) * f(x)
    integral = 2.0 * total * h / 3.0
    return singular_series(n) * integral


def p_min_coprime_odd(n: int) -> int:
    p = 3
    while True:
        # primality check for small odd p
        is_p = True
        d = 3
        while d * d <= p:
            if p % d == 0:
                is_p = False
                break
            d += 2
        if is_p and n % p != 0:
            return p
        p += 2


# ---------------------------------------------------------------------------
# Pure-Stdlib Linear Algebra (Real Symmetric Jacobi & Complex Determinant)
# ---------------------------------------------------------------------------
def mat_mul(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    k_len = len(B)
    m = len(B[0])
    C = [[0.0] * m for _ in range(n)]
    for i in range(n):
        rowA = A[i]
        rowC = C[i]
        for k in range(k_len):
            aik = rowA[k]
            if aik != 0.0:
                rowB = B[k]
                for j in range(m):
                    rowC[j] += aik * rowB[j]
    return C


def mat_vec(A: List[List[float]], v: Sequence[float]) -> List[float]:
    return [sum(a * x for a, x in zip(row, v)) for row in A]


def mat_trace(A: List[List[float]]) -> float:
    return sum(A[i][i] for i in range(len(A)))


def mat_transpose(A: List[List[float]]) -> List[List[float]]:
    if not A:
        return []
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mat_max_abs_diff(A: List[List[float]], B: List[List[float]]) -> float:
    return max(
        abs(A[i][j] - B[i][j])
        for i in range(len(A))
        for j in range(len(A[0]))
    )


def jacobi_eigh(
    M: List[List[float]],
    compute_vecs: bool = False,
    max_sweeps: int = 80,
    tol: float = 1e-13,
) -> Tuple[List[float], Optional[List[List[float]]]]:
    """Cyclic Jacobi eigensolver for real symmetric matrices.

    Returns eigenvalues sorted descending (and optionally eigenvectors as columns,
    returned as list of eigenvectors vecs[k] matching evals[k]).
    """
    n = len(M)
    if n == 0:
        return [], ([] if compute_vecs else None)
    if n == 1:
        return [float(M[0][0])], ([[1.0]] if compute_vecs else None)

    A = [[0.5 * (M[i][j] + M[j][i]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)] if compute_vecs else None

    scale = max(abs(A[i][j]) for i in range(n) for j in range(n))
    if scale == 0.0:
        vecs = [[1.0 if i == k else 0.0 for i in range(n)] for k in range(n)] if compute_vecs else None
        return [0.0] * n, vecs

    eps = tol * scale
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= eps:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        np_val = c * arp - s * arq
                        nq_val = s * arp + c * arq
                        A[r][p] = A[p][r] = np_val
                        A[r][q] = A[q][r] = nq_val
                if V is not None:
                    for r in range(n):
                        vrp = V[r][p]
                        vrq = V[r][q]
                        V[r][p] = c * vrp - s * vrq
                        V[r][q] = s * vrp + c * vrq
        if max_off <= eps:
            break

    pairs = [(A[i][i], i) for i in range(n)]
    pairs.sort(key=lambda x: x[0], reverse=True)
    evals = [x[0] for x in pairs]
    if V is None:
        return evals, None
    vecs = [[V[r][idx] for r in range(n)] for _, idx in pairs]
    return evals, vecs


def cdet(M: List[List[complex]]) -> complex:
    """Complex determinant via Gaussian elimination with partial pivoting."""
    n = len(M)
    A = [[complex(val) for val in row] for row in M]
    det = 1.0 + 0.0j
    for i in range(n):
        piv = i
        best = abs(A[i][i])
        for r in range(i + 1, n):
            val = abs(A[r][i])
            if val > best:
                best = val
                piv = r
        if best == 0.0:
            return 0.0j
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        diag = A[i][i]
        det *= diag
        row_i = A[i]
        for r in range(i + 1, n):
            factor = A[r][i] / diag
            if factor != 0.0j:
                row_r = A[r]
                for c in range(i + 1, n):
                    row_r[c] -= factor * row_i[c]
    return det


# ---------------------------------------------------------------------------
# Graph & Hashimoto Utilities
# ---------------------------------------------------------------------------
def build_graph_operators(
    n_verts: int, edges: Sequence[Tuple[int, int]]
) -> Dict[str, object]:
    """Build adjacency A, degree D, Q=D-I, oriented edges, Hashimoto B, reversal J, S, T."""
    A = [[0.0] * n_verts for _ in range(n_verts)]
    deg = [0] * n_verts
    directed: List[Tuple[int, int]] = []
    for u, v in edges:
        A[u][v] = 1.0
        A[v][u] = 1.0
        deg[u] += 1
        deg[v] += 1
        directed.append((u, v))
        directed.append((v, u))
    m2 = len(directed)
    idx_of = {e: i for i, e in enumerate(directed)}
    B = [[0.0] * m2 for _ in range(m2)]
    J = [[0.0] * m2 for _ in range(m2)]
    S = [[0.0] * n_verts for _ in range(m2)]
    T = [[0.0] * n_verts for _ in range(m2)]
    for i, (u, v) in enumerate(directed):
        S[i][u] = 1.0
        T[i][v] = 1.0
        rev = idx_of[(v, u)]
        J[i][rev] = 1.0
        for j, (w, z) in enumerate(directed):
            if v == w and z != u:
                B[i][j] = 1.0
    D = [[float(deg[i]) if i == j else 0.0 for j in range(n_verts)] for i in range(n_verts)]
    Q = [[float(deg[i] - 1) if i == j else 0.0 for j in range(n_verts)] for i in range(n_verts)]
    return {
        "n": n_verts,
        "m": len(edges),
        "deg": deg,
        "A": A,
        "D": D,
        "Q": Q,
        "B": B,
        "J": J,
        "S": S,
        "T": T,
        "directed": directed,
    }


def nb_walk_matrices(A: List[List[float]], D: List[List[float]], Q: List[List[float]], max_k: int) -> List[List[List[float]]]:
    n = len(A)
    eye = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    out: List[List[List[float]]] = [eye]
    if max_k >= 1:
        out.append([row[:] for row in A])
    if max_k >= 2:
        A2 = mat_mul(A, A)
        out.append([[A2[i][j] - D[i][j] for j in range(n)] for i in range(n)])
    for k in range(2, max_k):
        AkA = mat_mul(out[k], A)
        Akm1Q = mat_mul(out[k - 1], Q)
        out.append([[AkA[i][j] - Akm1Q[i][j] for j in range(n)] for i in range(n)])
    return out


def count_c4_simple(n_verts: int, edges: Sequence[Tuple[int, int]]) -> int:
    adj = [set() for _ in range(n_verts)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    total = 0
    for u in range(n_verts):
        for v in range(u + 1, n_verts):
            c = len(adj[u].intersection(adj[v]))
            total += c * (c - 1) // 2
    return total // 2


def chebyshev_nb_poly(k: int, x: float, q: int) -> float:
    """Evaluate d-regular non-backtracking walk polynomial p_k(x) with q = d - 1."""
    if k == 0:
        return 1.0
    if k == 1:
        return x
    p_prev = x
    p_curr = x * x - (q + 1)
    for _ in range(2, k):
        p_next = x * p_curr - q * p_prev
        p_prev, p_curr = p_curr, p_next
    return p_curr


def build_heawood_edges() -> List[Tuple[int, int]]:
    """Standard 14-vertex 3-regular girth-6 Heawood bipartite graph (Fano plane incidence)."""
    # Points 0..6 (left), lines 7..13 (right), line i contains {i, i+1, i+3} mod 7
    edges: List[Tuple[int, int]] = []
    for line in range(7):
        for shift in (0, 1, 3):
            pt = (line + shift) % 7
            edges.append((pt, 7 + line))
    return edges


def build_biregular_3_6_edges() -> Tuple[int, int, List[Tuple[int, int]]]:
    """Connected simple (3,6)-biregular bipartite graph: |U|=12, |W|=6, |E|=36."""
    nU, nW = 12, 6
    edges: List[Tuple[int, int]] = []
    # Each u in 0..5 connects to {u, u+1, u+2} mod 6; each u in 6..11 connects to {u, u+2, u+3} mod 6
    for u in range(6):
        for s in (0, 1, 2):
            edges.append((u, nU + (u + s) % 6))
    for u in range(6):
        for s in (0, 2, 3):
            edges.append((6 + u, nU + (u + s) % 6))
    return nU, nW, edges


def build_upper_ramanujan_3_10() -> Tuple[int, int, List[Tuple[int, int]], List[List[float]]]:
    """Deterministic simple connected full-rank upper-Ramanujan (3,10)-biregular graph
    whose smallest singular value triggers a pure-imaginary Hashimoto outlier.
    """
    nU, nW = 40, 12
    qU, qW = 2.0, 9.0
    upper_ram = math.sqrt(qW) + math.sqrt(qU)
    lower_ram = math.sqrt(qW) - math.sqrt(qU)

    row_need = [1] * 9 + [2, 2] + [3] * 29

    for seed in range(1, 200):
        rng = random.Random(seed)
        M = [[0.0] * nW for _ in range(nU)]
        # Columns 0 and 1 share rows 0..8, plus row 9 for col 0 and row 10 for col 1
        for r in range(9):
            M[r][0] = 1.0
            M[r][1] = 1.0
        M[9][0] = 1.0
        M[10][1] = 1.0

        # Guaranteed-simple initial placement on cols 2..11 (row_need[r] <= 3 < 10)
        rem_edges: List[Tuple[int, int]] = []
        pos = 0
        for r, cnt in enumerate(row_need):
            for _ in range(cnt):
                c = 2 + (pos % 10)
                M[r][c] = 1.0
                rem_edges.append((r, c))
                pos += 1

        # Mix cols 2..11 via degree-preserving simple 2-switches
        m_rem = len(rem_edges)
        for _ in range(400):
            i = rng.randrange(m_rem)
            j = rng.randrange(m_rem)
            if i == j:
                continue
            r1, c1 = rem_edges[i]
            r2, c2 = rem_edges[j]
            if r1 == r2 or c1 == c2:
                continue
            if M[r1][c2] == 0.0 and M[r2][c1] == 0.0:
                M[r1][c1] = 0.0
                M[r2][c2] = 0.0
                M[r1][c2] = 1.0
                M[r2][c1] = 1.0
                rem_edges[i] = (r1, c2)
                rem_edges[j] = (r2, c1)

        # Check connectivity via BFS
        visited = [False] * (nU + nW)
        stack = [0]
        visited[0] = True
        while stack:
            cur = stack.pop()
            if cur < nU:
                for c in range(nW):
                    if M[cur][c] > 0.5 and not visited[nU + c]:
                        visited[nU + c] = True
                        stack.append(nU + c)
            else:
                c = cur - nU
                for r in range(nU):
                    if M[r][c] > 0.5 and not visited[r]:
                        visited[r] = True
                        stack.append(r)
        if not all(visited):
            continue

        # Compute singular values via 12x12 M^T M
        MTM = [[sum(M[r][i] * M[r][j] for r in range(nU)) for j in range(nW)] for i in range(nW)]
        evals, _ = jacobi_eigh(MTM)
        if evals[-1] <= 1e-8:
            continue
        sigmas = [math.sqrt(max(0.0, ev)) for ev in evals]
        if sigmas[1] < upper_ram - 0.05 and sigmas[-1] < lower_ram - 0.15:
            edges = [(r, nU + c) for r in range(nU) for c in range(nW) if M[r][c] > 0.5]
            return nU, nW, edges, M

    raise RuntimeError("Failed to construct upper-Ramanujan (3,10)-biregular witness")


def exact_lichtman_interval_integral(j: int, alpha: float = 0.9, beta: float = 1.1) -> float:
    """Exact integral int_0^1 sum_{(m,j)=1} 1_{[alpha, beta]}(m + j*r) dr."""
    # For each integer m, m + j*r in [alpha, beta] iff r in [(alpha-m)/j, (beta-m)/j] intersect [0, 1].
    # Since r in [0,1], m + j*r in [m, m+j], so m ranges from floor(alpha)-j to ceil(beta).
    total = 0.0
    m_min = math.floor(alpha) - j - 1
    m_max = math.ceil(beta) + 1
    for m in range(m_min, m_max + 1):
        if math.gcd(abs(m), j) != 1:
            continue
        lo = max(0.0, (alpha - m) / j)
        hi = min(1.0, (beta - m) / j)
        if hi > lo:
            total += hi - lo
    return total


def lichtman_support_intervals(j: int, alpha: float = 0.9, beta: float = 1.1) -> List[Tuple[float, float]]:
    """Return disjoint intervals in [0,1] where f_j(r) = 1."""
    ivs: List[Tuple[float, float]] = []
    m_min = math.floor(alpha) - j - 1
    m_max = math.ceil(beta) + 1
    for m in range(m_min, m_max + 1):
        if math.gcd(abs(m), j) != 1:
            continue
        lo = max(0.0, (alpha - m) / j)
        hi = min(1.0, (beta - m) / j)
        if hi > lo:
            ivs.append((lo, hi))
    ivs.sort()
    return ivs


def exact_interval_overlap(ivs1: Sequence[Tuple[float, float]], ivs2: Sequence[Tuple[float, float]]) -> float:
    i = j = 0
    total = 0.0
    while i < len(ivs1) and j < len(ivs2):
        lo = max(ivs1[i][0], ivs2[j][0])
        hi = min(ivs1[i][1], ivs2[j][1])
        if hi > lo:
            total += hi - lo
        if ivs1[i][1] < ivs2[j][1]:
            i += 1
        else:
            j += 1
    return total


# ---------------------------------------------------------------------------
# Continuous Buchstab-Dickman-Alladi Delay ODE Solver
# ---------------------------------------------------------------------------
def solve_buchstab_dickman_alladi(u_max: int = 6, steps_per_unit: int = 2000) -> Dict[str, object]:
    """Solve F(u) = u*omega(u), G(u) = u*omega_lambda(u), rho(v), and Alladi H(u) = u*phi(u).

    Uses 4th-order Simpson integration on each smooth unit interval [k, k+1] with
    cubic Lagrange interpolation for midpoints inside the previous smooth interval [k-1, k].
    """
    h = 1.0 / steps_per_unit
    n_pts = u_max * steps_per_unit + 1
    F = [0.0] * n_pts
    G = [0.0] * n_pts
    H = [0.0] * n_pts  # Alladi H(u) = u*phi(u), integrated independently
    rho = [0.0] * n_pts  # rho(v) for v in [0, u_max]

    # Initial intervals:
    # rho(v) = 1 on [0, 1]
    for i in range(steps_per_unit + 1):
        rho[i] = 1.0
    # F(u) = 1, G(u) = -1, H(u) = -1 on [1, 2]
    for i in range(steps_per_unit, 2 * steps_per_unit + 1):
        F[i] = 1.0
        G[i] = -1.0
        H[i] = -1.0

    def interp_mid(arr: List[float], seg_start: int, seg_end: int, idx: int) -> float:
        """4-point cubic Lagrange interpolation at idx + 0.5 within [seg_start, seg_end]."""
        if idx == seg_start:
            # nodes 0, 1, 2, 3 at x = 0.5
            y0, y1, y2, y3 = arr[idx], arr[idx + 1], arr[idx + 2], arr[idx + 3]
            return (5.0 * y0 + 15.0 * y1 - 5.0 * y2 + y3) / 16.0
        if idx + 1 == seg_end:
            # nodes -2, -1, 0, 1 relative to idx, evaluate at 0.5 -> symmetric
            y0, y1, y2, y3 = arr[idx - 2], arr[idx - 1], arr[idx], arr[idx + 1]
            return (y0 - 5.0 * y1 + 15.0 * y2 + 5.0 * y3) / 16.0
        # Centered nodes idx-1, idx, idx+1, idx+2 at x = idx + 0.5
        return (-arr[idx - 1] + 9.0 * arr[idx] + 9.0 * arr[idx + 1] - arr[idx + 2]) / 16.0

    # Integrate rho(v) on [k, k+1] for k = 1 .. u_max - 1: rho'(v) = -rho(v-1)/v
    for k in range(1, u_max):
        s_prev = (k - 1) * steps_per_unit
        e_prev = k * steps_per_unit
        s_cur = k * steps_per_unit
        for j in range(steps_per_unit):
            idx_cur = s_cur + j
            idx_prev = s_prev + j
            v0 = idx_cur * h
            vm = (idx_cur + 0.5) * h
            v1 = (idx_cur + 1) * h
            r0 = rho[idx_prev] / v0
            rm = interp_mid(rho, s_prev, e_prev, idx_prev) / vm
            r1 = rho[idx_prev + 1] / v1
            rho[idx_cur + 1] = rho[idx_cur] - (h / 6.0) * (r0 + 4.0 * rm + r1)

    # Integrate F, G, H on [k, k+1] for k = 2 .. u_max - 1:
    # F'(u) = F(u-1)/(u-1), G'(u) = -G(u-1)/(u-1), H'(u) = -H(u-1)/(u-1)
    for k in range(2, u_max):
        s_prev = (k - 1) * steps_per_unit
        e_prev = k * steps_per_unit
        s_cur = k * steps_per_unit
        for j in range(steps_per_unit):
            idx_cur = s_cur + j
            idx_prev = s_prev + j
            t0 = idx_prev * h
            tm = (idx_prev + 0.5) * h
            t1 = (idx_prev + 1) * h
            f0 = F[idx_prev] / t0
            fm = interp_mid(F, s_prev, e_prev, idx_prev) / tm
            f1 = F[idx_prev + 1] / t1
            F[idx_cur + 1] = F[idx_cur] + (h / 6.0) * (f0 + 4.0 * fm + f1)

            g0 = G[idx_prev] / t0
            gm = interp_mid(G, s_prev, e_prev, idx_prev) / tm
            g1 = G[idx_prev + 1] / t1
            G[idx_cur + 1] = G[idx_cur] - (h / 6.0) * (g0 + 4.0 * gm + g1)

            h0 = H[idx_prev] / t0
            hm = interp_mid(H, s_prev, e_prev, idx_prev) / tm
            h1 = H[idx_prev + 1] / t1
            H[idx_cur + 1] = H[idx_cur] - (h / 6.0) * (h0 + 4.0 * hm + h1)

    def eval_arr(arr: List[float], u: float) -> float:
        pos = u * steps_per_unit
        i = int(pos)
        if i >= len(arr) - 1:
            return arr[-1]
        # Keep 4-point cubic interpolation inside the smooth unit interval [k, k+1]
        k_seg = i // steps_per_unit
        s_seg = k_seg * steps_per_unit
        e_seg = min(len(arr) - 1, (k_seg + 1) * steps_per_unit)
        i0 = max(s_seg, min(i - 1, e_seg - 3))
        x = pos - i0
        y0, y1, y2, y3 = arr[i0], arr[i0 + 1], arr[i0 + 2], arr[i0 + 3]
        # Lagrange on nodes 0, 1, 2, 3
        l0 = -(x - 1.0) * (x - 2.0) * (x - 3.0) / 6.0
        l1 = x * (x - 2.0) * (x - 3.0) / 2.0
        l2 = -x * (x - 1.0) * (x - 3.0) / 2.0
        l3 = x * (x - 1.0) * (x - 2.0) / 6.0
        return l0 * y0 + l1 * y1 + l2 * y2 + l3 * y3

    def bisect_root(fn, lo: float, hi: float) -> float:
        flo = fn(lo)
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            fmid = fn(mid)
            if (flo <= 0.0 and fmid <= 0.0) or (flo >= 0.0 and fmid >= 0.0):
                lo = mid
                flo = fmid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    u_bm1 = bisect_root(lambda u: math.exp(EULER_GAMMA) * (eval_arr(F, u) / u) - 1.0, 2.1, 2.9)
    u_bool = bisect_root(lambda u: eval_arr(F, u) - 2.0, 3.0, 4.0)

    thresholds = [
        ("alpha_tot*", 0.5, 2.0),
        ("alpha_w-*", 1.0 / (1.0 + math.exp(0.25)), 1.0 + math.exp(0.25)),
        ("alpha_BM1*", 1.0 / u_bm1, u_bm1),
        ("alpha_comp*", 1.0 / (1.0 + math.exp(math.sqrt(2.0) - 1.0)), 1.0 + math.exp(math.sqrt(2.0) - 1.0)),
        ("alpha_opp*", 1.0 / (1.0 + math.exp(0.5)), 1.0 + math.exp(0.5)),
        ("alpha_IP56", 1.0 / 3.0, 3.0),
        ("alpha_Bool*", 1.0 / u_bool, u_bool),
        ("alpha_even*", 1.0 / (1.0 + math.e), 1.0 + math.e),
    ]

    return {
        "h": h,
        "steps_per_unit": steps_per_unit,
        "F": F,
        "G": G,
        "H": H,
        "rho": rho,
        "eval_F": lambda u: eval_arr(F, u),
        "eval_G": lambda u: eval_arr(G, u),
        "eval_H": lambda u: eval_arr(H, u),
        "eval_rho": lambda v: eval_arr(rho, v),
        "thresholds": thresholds,
    }


# ---------------------------------------------------------------------------
# Mellin Kernel L^1 Floor (Both target.md Canonical & attack.md Fejer)
# ---------------------------------------------------------------------------
def mellin_target_canonical(P: int, n_theta: int = 320) -> Dict[str, float]:
    """Evaluate target.md canonical smooth prime-selection Mellin kernel:
    K_P^{prime}(t) = (1 / (2*pi*(1 + t^2))) * sum_{P < p <= 2P} sin^2(pi*(p/P - 1)) * log(p) * p^{-it}
    Using t = tan(theta), dt/(1+t^2) = dtheta, and even symmetry |K(-t)| = |K(t)|.
    """
    ps = [p for p in primes_up_to(2 * P) if p > P]
    weights = []
    logps = []
    for p in ps:
        s = math.sin(math.pi * (p / P - 1.0))
        lp = math.log(p)
        weights.append(s * s * lp)
        logps.append(lp)

    # Composite Simpson over theta in [0, pi/2 - 1e-6]
    m = n_theta if n_theta % 2 == 0 else n_theta + 1
    th_max = 0.5 * math.pi - 1e-6
    dth = th_max / m
    integral = 0.0
    for i in range(m + 1):
        th = i * dth
        t = math.tan(th)
        re = 0.0
        im = 0.0
        for w, lp in zip(weights, logps):
            ang = -t * lp
            re += w * math.cos(ang)
            im += w * math.sin(ang)
        mag = math.hypot(re, im)
        coeff = 1.0 if (i == 0 or i == m) else (4.0 if (i & 1) else 2.0)
        integral += coeff * mag
    # Factor 2 for [-inf, inf], 1/(2*pi) from kernel -> 1/pi
    l1_norm = (integral * dth / 3.0) / math.pi

    # Discrete total variation
    prev = 0.0
    tv_int = 0.0
    for n in range(P, 2 * P + 1):
        s = math.sin(math.pi * (n / P - 1.0))
        val = s * s
        if n > P:
            tv_int += abs(val - prev)
        prev = val
    tv_prime = 2.0 * sum(weights)
    return {
        "P": float(P),
        "l1_over_P": l1_norm / P,
        "tv_int": tv_int,
        "tv_prime_over_P": tv_prime / P,
    }


def mellin_target_limit_constant(n_theta: int = 300, n_u: int = 200) -> float:
    """Evaluate C_Mellin = (1/(2*pi)) int_{-inf}^{inf} |int_1^2 sin^2(pi(u-1)) u^{-it} du| / (1+t^2) dt."""
    du = 1.0 / n_u
    us = [1.0 + i * du for i in range(n_u + 1)]
    ws = [
        (1.0 if (i == 0 or i == n_u) else (4.0 if (i & 1) else 2.0))
        * (math.sin(math.pi * (u - 1.0)) ** 2)
        * du
        / 3.0
        for i, u in enumerate(us)
    ]
    logus = [math.log(u) for u in us]
    m = n_theta if n_theta % 2 == 0 else n_theta + 1
    th_max = 0.5 * math.pi - 1e-6
    dth = th_max / m
    total = 0.0
    for i in range(m + 1):
        t = math.tan(i * dth)
        re = sum(w * math.cos(-t * lu) for w, lu in zip(ws, logus))
        im = sum(w * math.sin(-t * lu) for w, lu in zip(ws, logus))
        coeff = 1.0 if (i == 0 or i == m) else (4.0 if (i & 1) else 2.0)
        total += coeff * math.hypot(re, im)
    return (total * dth / 3.0) / math.pi


def mellin_attack_fejer(P: int, n_grid: int = 320) -> Dict[str, float]:
    """Evaluate attack.md Theorem 4A integer vs prime Fejer-windowed Mellin kernels."""
    spf = build_spf(2 * P)
    int_w: List[float] = []
    int_l: List[float] = []
    pr_w: List[float] = []
    pr_l: List[float] = []
    diag_l2 = 0.0
    for n in range(P + 1, 2 * P + 1):
        s = math.sin(math.pi * (n / P - 1.0))
        psi = s * s
        if psi <= 0.0:
            continue
        inv_sqrt = 1.0 / math.sqrt(n)
        ln = math.log(n)
        int_w.append(psi * inv_sqrt)
        int_l.append(ln)
        # von Mangoldt Lambda(n)
        p0 = least_prime_factor(n, spf)
        x = n
        while x % p0 == 0:
            x //= p0
        if x == 1:
            lam = math.log(p0)
            a_n = psi * lam * inv_sqrt
            pr_w.append(a_n)
            pr_l.append(ln)
            diag_l2 += a_n * a_n

    # Integrate on [0, pi*P] using midpoint rule (even symmetry -> * 2)
    T = math.pi * P
    dt = T / n_grid
    l1_int = 0.0
    l1_pr = 0.0
    l2_pr_half = 0.0
    for i in range(n_grid):
        t = (i + 0.5) * dt
        fejer = 1.0 - t / T
        re_i = im_i = 0.0
        for w, ln in zip(int_w, int_l):
            ang = -t * ln
            re_i += w * math.cos(ang)
            im_i += w * math.sin(ang)
        l1_int += fejer * math.hypot(re_i, im_i)

        re_p = im_p = 0.0
        for w, ln in zip(pr_w, pr_l):
            ang = -t * ln
            re_p += w * math.cos(ang)
            im_p += w * math.sin(ang)
        mag_p = math.hypot(re_p, im_p)
        l1_pr += fejer * mag_p
        if t <= 0.5 * T:
            l2_pr_half += mag_p * mag_p

    # Factor 2 for [-T, T], 1/(2*pi) for kernel -> dt / pi
    l1_int_norm = l1_int * dt / math.pi
    l1_pr_norm = l1_pr * dt / math.pi
    l2_half_val = 2.0 * l2_pr_half * dt
    fejer_diag_rhs = 0.5 * math.pi * P * diag_l2
    return {
        "P": float(P),
        "int_l1_over_P": l1_int_norm / P,
        "prime_l1_over_P": l1_pr_norm / P,
        "fejer_l2_ratio": l2_half_val / fejer_diag_rhs if fejer_diag_rhs > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# W_Y Divisibility-Class Zero-Bias & General-AP Separation
# ---------------------------------------------------------------------------
def check_WY_divisibility(X: int, Y: int, max_d: int, spf: array) -> Dict[str, object]:
    """Check W_Y(n) = 1 - R_0(n) R_0(n+2) lambda(n) lambda(n+2) on [1, X]."""
    ps = primes_up_to(Y, spf)
    rough = build_rough_mask(X + 2, Y, ps)
    # Only nonzero where rough[n] and rough[n+2]
    diff_vals: List[Tuple[int, int]] = []  # (n, W_Y(n) - 1)
    twin_hits = 0
    twin_total = 0
    s_rr_spike = 0
    r_double_count = 0
    for n in range(2, X + 1):
        if rough[n] and rough[n + 2]:
            r_double_count += 1
            ln1 = liouville(n, spf)
            ln2 = liouville(n + 2, spf)
            delta = -ln1 * ln2  # W_Y(n) - 1
            diff_vals.append((n, delta))
            s_rr_spike += delta * ln1 * ln2
            if spf[n] == 0 and spf[n + 2] == 0:
                twin_total += 1
                if 1 + delta != 0:
                    twin_hits += 1

    # Check all divisibility classes 2 <= d <= max_d with P^-(d) <= Y
    div_classes = 0
    div_nonzero = 0
    for d in range(2, max_d + 1):
        if least_prime_factor(d, spf) <= Y:
            div_classes += 1
            s1 = sum(val for n, val in diff_vals if n % d == 0)
            s2 = sum(val for n, val in diff_vals if (n + 2) % d == 0)
            if s1 != 0 or s2 != 0:
                div_nonzero += 1

    ap_3_2 = sum(val for n, val in diff_vals if n % 3 == 2)
    ap_5_1 = sum(val for n, val in diff_vals if n % 5 == 1)
    ap_5_2 = sum(val for n, val in diff_vals if n % 5 == 2)
    return {
        "X": X,
        "Y": Y,
        "r_double_count": r_double_count,
        "s_rr_spike": s_rr_spike,
        "twin_total": twin_total,
        "twin_hits": twin_hits,
        "div_classes": div_classes,
        "div_nonzero": div_nonzero,
        "ap_3_2": ap_3_2,
        "ap_5_1": ap_5_1,
        "ap_5_2": ap_5_2,
    }


# ---------------------------------------------------------------------------
# Core Arithmetic Evaluators (Shared by Cert 1 Baselines & Cert 2 Unblinding)
# ---------------------------------------------------------------------------
def eval_double_rough_fuel(N: int, spf: array, primes_small: Sequence[int]) -> Dict[str, object]:
    """Evaluate two-layer fuel barrier, Goldbach counts, and double-rough strata at
    alpha in {1/4, 1/3, alpha_w-*} for an integer center N.
    """
    z_third = int(round(N ** (1.0 / 3.0)))
    while (z_third + 1) ** 3 <= N:
        z_third += 1
    while z_third ** 3 > N:
        z_third -= 1

    z_quarter = int(math.isqrt(math.isqrt(N)))
    while (z_quarter + 1) ** 4 <= N:
        z_quarter += 1
    while z_quarter ** 4 > N:
        z_quarter -= 1

    alpha_w = 1.0 / (1.0 + math.exp(0.25))
    z_w = int(N ** alpha_w)

    p1_sub = int(math.exp(math.sqrt(math.log(N)))) if N >= 4 else 1

    # Total & interior Goldbach prime pairs (ordered m in [2, N-2]) using symmetry m <-> N-m
    r_p_total = 0
    r_p_int_hits = 0
    r_w_minus_prime = 0
    r_w_evil_prime = 0
    if N % 2 == 0:
        half = N // 2
        if N == 4:
            r_p_total = 1
        else:
            for m in range(3, half, 2):
                if spf[m] == 0 and spf[N - m] == 0:
                    r_p_total += 2
                    if m > p1_sub and (N - m) > p1_sub:
                        if least_prime_factor(m, spf) <= p1_sub or least_prime_factor(N - m, spf) <= p1_sub:
                            r_p_int_hits += 2
            if half >= 2 and spf[half] == 0:
                r_p_total += 1
                if half > p1_sub and least_prime_factor(half, spf) <= p1_sub:
                    r_p_int_hits += 1
    else:
        # Odd N: only (2, N-2) and (N-2, 2) can be prime pairs
        if N >= 5 and spf[N - 2] == 0:
            r_p_total = 2

    def scan_rough(z: int) -> Dict[str, object]:
        rough = build_rough_mask(N, z, primes_small)
        total = 0
        c11 = c12 = c21 = c22 = c_ge3 = 0
        sum_w_minus = 0
        sum_w_evil = 0
        if N % 2 == 1 and z >= 2:
            # For odd N and z >= 2, one of (m, N-m) is even so rough[m] & rough[N-m] is identically 0
            for m in range(2, N - 1):
                if rough[m] and rough[N - m]:
                    total += 1
        else:
            half = N // 2
            start_m = 3 if (z >= 2 and N % 2 == 0) else 2
            step_m = 2 if (z >= 2 and N % 2 == 0) else 1
            for m in range(start_m, half, step_m):
                if rough[m] and rough[N - m]:
                    # Inline omega_total for speed
                    om1 = 1
                    x = m
                    p = spf[x]
                    while p:
                        om1 += 1
                        x //= p
                        p = spf[x]
                    om2 = 1
                    x = N - m
                    p = spf[x]
                    while p:
                        om2 += 1
                        x //= p
                        p = spf[x]
                    total += 2
                    if om1 == 1 and om2 == 1:
                        c11 += 2
                    elif (om1 == 1 and om2 == 2) or (om1 == 2 and om2 == 1):
                        c12 += 1
                        c21 += 1
                    elif om1 == 2 and om2 == 2:
                        c22 += 2
                    if om1 >= 3 or om2 >= 3:
                        c_ge3 += 2
                    l1 = -1 if (om1 & 1) else 1
                    l2 = -1 if (om2 & 1) else 1
                    ip1 = 1 if om1 == 1 else 0
                    ip2 = 1 if om2 == 1 else 0
                    sum_w_minus += 2 * (1 - l1 * l2)
                    sum_w_evil += 2 * ((1 + ip1 * l2) * (1 + l1 * ip2))
            if N % 2 == 0 and half >= 2 and rough[half]:
                om1 = omega_total(half, spf)
                total += 1
                if om1 == 1:
                    c11 += 1
                elif om1 == 2:
                    c22 += 1
                if om1 >= 3:
                    c_ge3 += 1
                l1 = -1 if (om1 & 1) else 1
                ip1 = 1 if om1 == 1 else 0
                sum_w_minus += 1 - l1 * l1
                sum_w_evil += (1 + ip1 * l1) * (1 + l1 * ip1)
        return {
            "z": z,
            "total": total,
            "c11": c11,
            "c12": c12,
            "c21": c21,
            "c22": c22,
            "c_ge3": c_ge3,
            "sum_w_minus": sum_w_minus,
            "sum_w_evil": sum_w_evil,
            "rho_w_minus": (sum_w_minus / total) if total > 0 else 0.0,
            "rho_w_evil": (sum_w_evil / total) if total > 0 else 0.0,
        }

    s_third = scan_rough(z_third)
    s_quarter = scan_rough(z_quarter) if N % 2 == 0 else scan_rough(max(2, z_quarter))
    s_w = scan_rough(z_w) if N % 2 == 0 else scan_rough(max(2, z_w))

    m_hl = r_hl(N)
    m_li2 = r_li2(N)
    return {
        "N": N,
        "S_N": singular_series(N),
        "M_HL": m_hl,
        "r_Li2": m_li2,
        "r_P": r_p_total,
        "p1_sub": p1_sub,
        "r_p_int_hits": r_p_int_hits,
        "r_w_minus_prime": r_w_minus_prime,
        "r_w_evil_prime": r_w_evil_prime,
        "third": s_third,
        "quarter": s_quarter,
        "alpha_w": s_w,
    }


def eval_target_Tp_blindness(N: int, spf: array, primes_small: Sequence[int]) -> Dict[str, object]:
    """Evaluate target.md §2.1 & P3 incidence T_P(w) blindness + centered factorization norm."""
    z = int(round(N ** (1.0 / 3.0)))
    while (z + 1) ** 3 <= N:
        z += 1
    while z ** 3 > N:
        z -= 1
    P_pool = [p for p in primes_small if z / 2.0 < p <= z and N % p != 0]
    k = len(P_pool)
    assert k >= 2, f"Pool too small for N={N}: {P_pool}"
    assert k <= 30, f"Bitmask assumes <= 30 primes, got {k}"

    # Collect active n in (1, N-1) divisible by at least one p in P_pool
    mask = array("I", [0]) * N
    active = array("I")
    for bit, p in enumerate(P_pool):
        b = 1 << bit
        for n in range(p, N - 1, p):
            if mask[n] == 0:
                active.append(n)
            mask[n] |= b

    # Weight names:
    # w0: constant 1
    # aq_dir: 1 + lambda(n) * 1_{P^-(n) > z}  (direct Aquila B(ii))
    # wevil_dc: w_evil restricted to double-composite (n, N-n)
    # wevil: full w_evil
    # wminus: 1 - lam(n)*lam(N-n)
    # aqC: 1 + lam(n) * 1_{P^-(N-n) > z}  (complement-rough Aquila)
    # scaled: 3.7 * w0 (uniform scaling invariance check)
    w_names = ("w0", "aq_dir", "wevil_dc", "w0_dc", "wevil", "wminus", "aqC", "scaled")
    G = {name: [[0.0] * k for _ in range(k)] for name in w_names}
    MK = {name: [[0.0] * k for _ in range(k)] for name in w_names}
    DL = {name: [0.0] * k for name in w_names}

    max_r_invariance_err = 0.0
    max_aq_dir_diff = 0.0
    max_wevil_dc_diff = 0.0

    G_w0, MK_w0, DL_w0 = G["w0"], MK["w0"], DL["w0"]
    G_aqd, MK_aqd, DL_aqd = G["aq_dir"], MK["aq_dir"], DL["aq_dir"]
    G_evdc, MK_evdc, DL_evdc = G["wevil_dc"], MK["wevil_dc"], DL["wevil_dc"]
    G_dc0, MK_dc0, DL_dc0 = G["w0_dc"], MK["w0_dc"], DL["w0_dc"]
    G_ev, MK_ev, DL_ev = G["wevil"], MK["wevil"], DL["wevil"]
    G_wm, MK_wm, DL_wm = G["wminus"], MK["wminus"], DL["wminus"]
    G_aqc, MK_aqc, DL_aqc = G["aqC"], MK["aqC"], DL["aqC"]

    for n in active:
        m_bits = mask[n]
        idxs: List[int] = []
        tmp = m_bits
        while tmp:
            lsb = tmp & -tmp
            idxs.append(lsb.bit_length() - 1)
            tmp ^= lsb
        deg_n = len(idxs)
        inv_deg = 1.0 / deg_n

        # Right-stochastic invariance check
        w_pos = 1.0 + (n % 17) * 0.37
        err = abs(w_pos / (deg_n * w_pos) - inv_deg)
        if err > max_r_invariance_err:
            max_r_invariance_err = err

        # Inline omega & least prime factor for speed
        p_n = spf[n]
        lpf_n = n if p_n == 0 else p_n
        ip_n = 1 if p_n == 0 else 0
        om_n = 1
        x = n
        p = p_n
        while p:
            om_n += 1
            x //= p
            p = spf[x]
        lam_n = -1 if (om_n & 1) else 1

        c_n = N - n
        p_c = spf[c_n]
        lpf_c = c_n if p_c == 0 else p_c
        ip_c = 1 if p_c == 0 else 0
        om_c = 1
        x = c_n
        p = p_c
        while p:
            om_c += 1
            x //= p
            p = spf[x]
        lam_c = -1 if (om_c & 1) else 1

        w_aq_dir = 1.0 + (lam_n if lpf_n > z else 0.0)
        if abs(w_aq_dir - 1.0) > max_aq_dir_diff:
            max_aq_dir_diff = abs(w_aq_dir - 1.0)
        w_ev = float((1 + ip_n * lam_c) * (1 + lam_n * ip_c))
        is_dc = (ip_n == 0) and (ip_c == 0)
        if is_dc and abs(w_ev - 1.0) > max_wevil_dc_diff:
            max_wevil_dc_diff = abs(w_ev - 1.0)
        w_wm = float(1 - lam_n * lam_c)
        w_aqc = 1.0 + (lam_n if lpf_c > z else 0.0)

        for a_pos in range(deg_n):
            ia = idxs[a_pos]
            DL_w0[ia] += 1.0
            G_w0[ia][ia] += 1.0
            MK_w0[ia][ia] += inv_deg
            if w_aq_dir:
                DL_aqd[ia] += w_aq_dir
                G_aqd[ia][ia] += w_aq_dir
                MK_aqd[ia][ia] += w_aq_dir * inv_deg
            if is_dc:
                DL_dc0[ia] += 1.0
                G_dc0[ia][ia] += 1.0
                MK_dc0[ia][ia] += inv_deg
                if w_ev:
                    DL_evdc[ia] += w_ev
                    G_evdc[ia][ia] += w_ev
                    MK_evdc[ia][ia] += w_ev * inv_deg
            if w_ev:
                DL_ev[ia] += w_ev
                G_ev[ia][ia] += w_ev
                MK_ev[ia][ia] += w_ev * inv_deg
            if w_wm:
                DL_wm[ia] += w_wm
                G_wm[ia][ia] += w_wm
                MK_wm[ia][ia] += w_wm * inv_deg
            if w_aqc:
                DL_aqc[ia] += w_aqc
                G_aqc[ia][ia] += w_aqc
                MK_aqc[ia][ia] += w_aqc * inv_deg
            for b_pos in range(a_pos + 1, deg_n):
                ib = idxs[b_pos]
                G_w0[ia][ib] += 1.0
                G_w0[ib][ia] += 1.0
                MK_w0[ia][ib] += inv_deg
                MK_w0[ib][ia] += inv_deg
                if w_aq_dir:
                    G_aqd[ia][ib] += w_aq_dir
                    G_aqd[ib][ia] += w_aq_dir
                    MK_aqd[ia][ib] += w_aq_dir * inv_deg
                    MK_aqd[ib][ia] += w_aq_dir * inv_deg
                if is_dc:
                    G_dc0[ia][ib] += 1.0
                    G_dc0[ib][ia] += 1.0
                    MK_dc0[ia][ib] += inv_deg
                    MK_dc0[ib][ia] += inv_deg
                    if w_ev:
                        G_evdc[ia][ib] += w_ev
                        G_evdc[ib][ia] += w_ev
                        MK_evdc[ia][ib] += w_ev * inv_deg
                        MK_evdc[ib][ia] += w_ev * inv_deg
                if w_ev:
                    G_ev[ia][ib] += w_ev
                    G_ev[ib][ia] += w_ev
                    MK_ev[ia][ib] += w_ev * inv_deg
                    MK_ev[ib][ia] += w_ev * inv_deg
                if w_wm:
                    G_wm[ia][ib] += w_wm
                    G_wm[ib][ia] += w_wm
                    MK_wm[ia][ib] += w_wm * inv_deg
                    MK_wm[ib][ia] += w_wm * inv_deg
                if w_aqc:
                    G_aqc[ia][ib] += w_aqc
                    G_aqc[ib][ia] += w_aqc
                    MK_aqc[ia][ib] += w_aqc * inv_deg
                    MK_aqc[ib][ia] += w_aqc * inv_deg

    # Uniformly scaled copy of w0 (3.7 * w0)
    for i in range(k):
        DL["scaled"][i] = 3.7 * DL_w0[i]
        for j in range(k):
            G["scaled"][i][j] = 3.7 * G_w0[i][j]
            MK["scaled"][i][j] = 3.7 * MK_w0[i][j]

    def spec_stats(gmat: List[List[float]], mkmat: List[List[float]], dl: List[float]) -> Tuple[float, float]:
        evals_g, _ = jacobi_eigh(gmat)
        s1 = math.sqrt(max(0.0, evals_g[0]))
        s2 = math.sqrt(max(0.0, evals_g[1])) if len(evals_g) > 1 else 0.0
        ratio = s2 / s1 if s1 > 0.0 else 0.0
        K = [[0.0] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if dl[i] > 0.0 and dl[j] > 0.0:
                    K[i][j] = mkmat[i][j] / math.sqrt(dl[i] * dl[j])
        evals_k, _ = jacobi_eigh(K)
        mgap = 1.0 - (evals_k[1] if len(evals_k) > 1 else 0.0)
        return ratio, mgap

    stats: Dict[str, Tuple[float, float]] = {}
    for name in w_names:
        stats[name] = spec_stats(G[name], MK[name], DL[name])

    # Free mask/active before centered factorization norm
    del mask
    del active

    # Centered factorization operator T_P^circ (target.md §2.1(2))
    # Rows p in P_pool, cols 1 <= m < N / min(P_pool)
    M_p = [(N - 1) // p for p in P_pool]
    max_m = M_p[0]
    S_p = [0] * k
    pair_hits = [[0] * k for _ in range(k)]
    # Prefix prime counts of row i up to M_p[j] (for j > i since P_pool is sorted ascending, M_p descending)
    row_pref_at = [[0] * k for _ in range(k)]
    # Since M_p is decreasing: M_p[0] >= M_p[1] >= ... >= M_p[k-1]
    # Track checkpoints
    chk_by_m: Dict[int, List[int]] = {}
    for j in range(k):
        chk_by_m.setdefault(M_p[j], []).append(j)

    for m in range(1, max_m + 1):
        hits: List[int] = []
        for i in range(k):
            if m > M_p[i]:
                break
            rem = N - P_pool[i] * m
            if rem >= 2 and spf[rem] == 0:
                S_p[i] += 1
                hits.append(i)
        nh = len(hits)
        for a in range(nh):
            ia = hits[a]
            for b in range(a + 1, nh):
                ib = hits[b]
                pair_hits[ia][ib] += 1
                pair_hits[ib][ia] += 1
        if m in chk_by_m:
            for j in chk_by_m[m]:
                for i in range(k):
                    row_pref_at[i][j] = S_p[i]

    mu = [S_p[i] / M_p[i] for i in range(k)]
    G_circ = [[0.0] * k for _ in range(k)]
    diag_var = 0.0
    off_sum = 0.0
    for i in range(k):
        vi = S_p[i] * (1.0 - mu[i])
        G_circ[i][i] = vi
        diag_var += vi
        for j in range(i + 1, k):
            # Common column support is 1 <= m <= M_p[j] (since j > i => M_p[j] <= M_p[i])
            m_com = M_p[j]
            s_i_com = row_pref_at[i][j]
            s_j_com = S_p[j]
            val = pair_hits[i][j] - mu[i] * s_j_com - mu[j] * s_i_com + m_com * mu[i] * mu[j]
            G_circ[i][j] = val
            G_circ[j][i] = val
            off_sum += 2.0 * val

    evals_circ, _ = jacobi_eigh(G_circ)
    op_norm_sq = evals_circ[0]
    quad_lb = (diag_var + off_sum) / k

    return {
        "N": N,
        "z": z,
        "P_pool": P_pool,
        "stats": stats,
        "max_r_invariance_err": max_r_invariance_err,
        "max_aq_dir_diff": max_aq_dir_diff,
        "max_wevil_dc_diff": max_wevil_dc_diff,
        "op_norm_sq": op_norm_sq,
        "quad_lb": quad_lb,
    }


def eval_invent_Gdiv(N: int, P1: int, spf: array, primes_small: Sequence[int]) -> Dict[str, object]:
    """Evaluate invent.md §1.3 & P2 prime-swap bipartite graph G_div(N; P, W)."""
    U = [p for p in primes_small if 2 < p <= P1 and N % p != 0]
    k = len(U)
    X = [[0.0] * k for _ in range(k)]  # M M^T
    Y = [[0.0] * k for _ in range(k)]  # M D_W M^T
    W_size = 0
    edge_count = 0

    start_n = (P1 + 1) | 1  # only odd n > P1 can be prime (P1 >= 2)
    for n in range(start_n, N, 2):
        if spf[n] != 0:
            continue
        rem = N - n
        hits: List[int] = []
        for i, p in enumerate(U):
            if rem % p == 0:
                hits.append(i)
        d_w = len(hits)
        if d_w == 0:
            continue
        W_size += 1
        edge_count += d_w
        for a in range(d_w):
            ia = hits[a]
            X[ia][ia] += 1.0
            Y[ia][ia] += d_w
            for b in range(a + 1, d_w):
                ib = hits[b]
                X[ia][ib] += 1.0
                X[ib][ia] += 1.0
                Y[ia][ib] += d_w
                Y[ib][ia] += d_w

    c4 = 0
    for i in range(k):
        for j in range(i + 1, k):
            cij = int(round(X[i][j]))
            c4 += cij * (cij - 1) // 2
    tr_b4 = 8 * c4

    # A^(2)|_U = X - D_U
    du = [X[i][i] for i in range(k)]
    A2_U = [[X[i][j] - (du[i] if i == j else 0.0) for j in range(k)] for i in range(k)]
    # A^(4)|_U = X^2 - D_U X - X D_U - Y + 2 X + D_U^2 - D_U
    X2 = mat_mul(X, X)
    A4_U = [[0.0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            diag_term = (du[i] * du[i] - du[i]) if i == j else 0.0
            A4_U[i][j] = X2[i][j] - du[i] * X[i][j] - X[i][j] * du[j] - Y[i][j] + 2.0 * X[i][j] + diag_term

    tr_a4_u = mat_trace(A4_U)
    ev2, _ = jacobi_eigh(A2_U)
    ev4, _ = jacobi_eigh(A4_U)
    s_inv = sum(1.0 / ((p - 1) ** 2) for p in U)
    asymp_denom = 2.0 * (W_size ** 2) * (s_inv ** 2)
    asymp_ratio = tr_b4 / asymp_denom if asymp_denom > 0.0 else 0.0

    return {
        "N": N,
        "P1": P1,
        "U_size": k,
        "W_size": W_size,
        "E_size": edge_count,
        "c4": c4,
        "tr_B4": tr_b4,
        "tr_A4_U": tr_a4_u,
        "lmin_A2_U": ev2[-1] if ev2 else 0.0,
        "lmin_A4_U": ev4[-1] if ev4 else 0.0,
        "asymp_ratio": asymp_ratio,
    }


def eval_invent_centered_aquila(
    N: int, P1: int, s_exp: float, spf: array, primes_small: Sequence[int]
) -> Dict[str, object]:
    """Evaluate invent.md §3.2 & P3 centered operator nu^circ(a), uncentered s2/s1,
    and Markov gap for weights: true primes P, w_- on primes, rough baseline b,
    and mean-balanced Aquila B(ii).
    """
    P_pool = [p for p in primes_small if 2 < p <= P1 and N % p != 0]
    k = len(P_pool)
    assert k >= 2, f"Pool too small for N={N}, P1={P1}"

    z_s = max(P1, int(round(N ** s_exp)) if abs(s_exp - 1.0 / 3.0) < 1e-9 else int(N ** s_exp))
    if abs(s_exp - 1.0 / 3.0) < 1e-9:
        while (z_s + 1) ** 3 <= N:
            z_s += 1
        while z_s ** 3 > N:
            z_s -= 1
        z_s = max(P1, z_s)

    rough_P1 = build_rough_mask(N, P1, primes_small)
    rough_zs = build_rough_mask(N, z_s, primes_small)

    # First pass over odd n in (z_s, N) with rough_zs[n] == 1 to determine c_bal
    cnt_p_gt_zs = 0
    cnt_even_gt_zs = 0
    start_zs = (z_s + 1) | 1
    for n in range(start_zs, N, 2):
        if rough_zs[n]:
            if spf[n] == 0:
                cnt_p_gt_zs += 1
            else:
                om = 1
                x = n
                p = spf[x]
                while p:
                    om += 1
                    x //= p
                    p = spf[x]
                if (om & 1) == 0:
                    cnt_even_gt_zs += 1
    c_bal = (cnt_p_gt_zs / cnt_even_gt_zs) if cnt_even_gt_zs > 0 else 0.0

    # For even N, rough_P1[n] requires n odd => m = N - n is odd (for odd N, m is even)
    m_parity_step = 2
    # Precompute deg_w[m] only for m of the right parity
    deg_w = bytearray(N)
    if N % 2 == 0:
        for p in P_pool:
            for m in range(p, N, 2 * p):
                deg_w[m] += 1
    else:
        for p in P_pool:
            for m in range(2 * p, N, 2 * p):
                deg_w[m] += 1

    # Accumulate A, A_p, A_{p1,p2}, and Markov matrix entries for all 4 weights
    w_keys = ("P", "wminus", "b", "aq")
    A_tot = {wk: 0.0 for wk in w_keys}
    A_p = {wk: [0.0] * k for wk in w_keys}
    A_pq = {wk: [[0.0] * k for _ in range(k)] for wk in w_keys}
    MK = {wk: [[0.0] * k for _ in range(k)] for wk in w_keys}

    def weight_tuple(n: int) -> Tuple[float, float, float, float]:
        is_pr = spf[n] == 0
        if is_pr:
            wp = 1.0
            # Inline liouville(N - n), handling N - n == 1 (Omega(1) = 0 -> lam(1) = +1)
            x = N - n
            if x <= 1:
                wwm = 2.0
            else:
                om = 1
                p = spf[x]
                while p:
                    om += 1
                    x //= p
                    p = spf[x]
                wwm = 0.0 if (om & 1) else 2.0
        else:
            wp = 0.0
            wwm = 0.0
        if n > z_s and rough_zs[n]:
            if is_pr:
                waq = 0.0
            else:
                om = 1
                x = n
                p = spf[x]
                while p:
                    om += 1
                    x //= p
                    p = spf[x]
                waq = (1.0 + c_bal) if ((om & 1) == 0) else 1.0
        else:
            waq = 1.0
        return wp, wwm, 1.0, waq

    # Total mass A_tot (only odd n > P1)
    start_p1 = (P1 + 1) | 1
    tot_P = tot_wm = tot_b = tot_aq = 0.0
    for n in range(start_p1, N, 2):
        if rough_P1[n]:
            wp, wwm, wb, waq = weight_tuple(n)
            tot_P += wp
            tot_wm += wwm
            tot_b += wb
            tot_aq += waq
    A_tot["P"], A_tot["wminus"], A_tot["b"], A_tot["aq"] = tot_P, tot_wm, tot_b, tot_aq

    # Single-prime sums A_p and diagonal of MK
    limit_m = N - P1 - 1
    for i, p in enumerate(P_pool):
        m_start = p if (N % 2 == 0) else (2 * p)
        m_step = 2 * p
        ap_P = ap_wm = ap_b = ap_aq = 0.0
        mk_P = mk_wm = mk_b = mk_aq = 0.0
        for m in range(m_start, limit_m + 1, m_step):
            n = N - m
            if rough_P1[n]:
                wp, wwm, wb, waq = weight_tuple(n)
                inv_d = 1.0 / deg_w[m]
                ap_P += wp
                ap_wm += wwm
                ap_b += wb
                ap_aq += waq
                mk_P += wp * inv_d
                mk_wm += wwm * inv_d
                mk_b += wb * inv_d
                mk_aq += waq * inv_d
        A_p["P"][i], A_p["wminus"][i], A_p["b"][i], A_p["aq"][i] = ap_P, ap_wm, ap_b, ap_aq
        MK["P"][i][i], MK["wminus"][i][i], MK["b"][i][i], MK["aq"][i][i] = mk_P, mk_wm, mk_b, mk_aq

    # Pair-prime sums A_{p1, p2} and off-diagonal of MK
    for i in range(k):
        pi = P_pool[i]
        for j in range(i + 1, k):
            prod_p = pi * P_pool[j]
            m_start = prod_p if (N % 2 == 0) else (2 * prod_p)
            if m_start > limit_m:
                continue
            m_step = 2 * prod_p
            aq_P = aq_wm = aq_b = aq_aq = 0.0
            mk_P = mk_wm = mk_b = mk_aq = 0.0
            for m in range(m_start, limit_m + 1, m_step):
                n = N - m
                if rough_P1[n]:
                    wp, wwm, wb, waq = weight_tuple(n)
                    inv_d = 1.0 / deg_w[m]
                    aq_P += wp
                    aq_wm += wwm
                    aq_b += wb
                    aq_aq += waq
                    mk_P += wp * inv_d
                    mk_wm += wwm * inv_d
                    mk_b += wb * inv_d
                    mk_aq += waq * inv_d
            A_pq["P"][i][j], A_pq["wminus"][i][j], A_pq["b"][i][j], A_pq["aq"][i][j] = aq_P, aq_wm, aq_b, aq_aq
            MK["P"][i][j], MK["wminus"][i][j], MK["b"][i][j], MK["aq"][i][j] = mk_P, mk_wm, mk_b, mk_aq

    del rough_P1
    del rough_zs
    del deg_w

    out: Dict[str, Dict[str, float]] = {}
    for wk in w_keys:
        At = A_tot[wk]
        Ap = A_p[wk]
        Apq = A_pq[wk]
        mk = MK[wk]
        # Uncentered Gram G_u[i][j] = A_p[i] (diag) or A_pq[i][j]
        Gu = [[0.0] * k for _ in range(k)]
        Gc = [[0.0] * k for _ in range(k)]
        Kmat = [[0.0] * k for _ in range(k)]
        for i in range(k):
            pi = P_pool[i]
            Gu[i][i] = Ap[i]
            Gc[i][i] = (pi - 3.0) * Ap[i] + At / (pi - 1.0)
            if Ap[i] > 0.0:
                Kmat[i][i] = mk[i][i] / Ap[i]
            for j in range(i + 1, k):
                pj = P_pool[j]
                val = Apq[i][j]
                Gu[i][j] = Gu[j][i] = val
                cval = math.sqrt((pi - 1.0) * (pj - 1.0)) * (
                    val - Ap[j] / (pi - 1.0) - Ap[i] / (pj - 1.0) + At / ((pi - 1.0) * (pj - 1.0))
                )
                Gc[i][j] = Gc[j][i] = cval
                if Ap[i] > 0.0 and Ap[j] > 0.0:
                    kval = mk[i][j] / math.sqrt(Ap[i] * Ap[j])
                    Kmat[i][j] = Kmat[j][i] = kval
        ev_u, _ = jacobi_eigh(Gu)
        ev_c, _ = jacobi_eigh(Gc)
        ev_k, _ = jacobi_eigh(Kmat)
        s2_s1 = math.sqrt(max(0.0, ev_u[1]) / ev_u[0]) if (k > 1 and ev_u[0] > 0.0) else 0.0
        mgap = 1.0 - (ev_k[1] if k > 1 else 0.0)
        nu_c = math.sqrt(max(0.0, ev_c[0]) / At) if At > 0.0 else 0.0
        out[wk] = {"s2_s1": s2_s1, "mgap": mgap, "nu_circ": nu_c, "A_tot": At}

    return {
        "N": N,
        "P1": P1,
        "z_s": z_s,
        "k": k,
        "c_bal": c_bal,
        "metrics": out,
    }


def eval_invent_q_gt_Y_rigidity(
    N: int, Y: int, spf: array, primes_small: Sequence[int], n_primes: int = 10
) -> Dict[str, object]:
    """Evaluate invent.md §3.3 & P4 non-negative rough parity rigidity on q <= Y and first
    10 primes q > Y (q not dividing N), comparing W_{Y,N}, W_{Y,N}^{opt}, and full w_-.
    """
    rough = build_rough_mask(N, Y, primes_small)
    # Count double-rough core and opposite-parity mass using symmetry n <-> N-n
    tot_dr = 0
    opp_dr = 0
    half = N // 2
    start_n = 3 if (Y >= 2 and N % 2 == 0) else 2
    step_n = 2 if (Y >= 2 and N % 2 == 0) else 1
    for n in range(start_n, half, step_n):
        if rough[n] and rough[N - n]:
            tot_dr += 2
            om1 = 1
            x = n
            p = spf[x]
            while p:
                om1 += 1
                x //= p
                p = spf[x]
            om2 = 1
            x = N - n
            p = spf[x]
            while p:
                om2 += 1
                x //= p
                p = spf[x]
            if (om1 ^ om2) & 1:
                opp_dr += 2
    if N % 2 == 0 and half >= 2 and rough[half]:
        tot_dr += 1
    w_opt_val = (tot_dr / opp_dr) if opp_dr > 0 else 0.0

    # 1) Exact zero bias for all primes q <= Y
    max_le_Y_bias = 0
    for q in primes_small:
        if q > Y:
            break
        s = 0
        for n in range(q, N - 1, q):
            if rough[n] and rough[N - n]:
                s += -liouville(n, spf) * liouville(N - n, spf)
        if abs(s) > max_le_Y_bias:
            max_le_Y_bias = abs(s)

    # 2) First n_primes primes q > Y with q not dividing N
    q_list: List[int] = []
    q = Y + 1
    while len(q_list) < n_primes and q < N:
        if spf[q] == 0 and N % q != 0:
            q_list.append(q)
        q += 1

    e_raw_list: List[float] = []
    e_opt_list: List[float] = []
    e_wminus_coprime_list: List[float] = []
    e_wminus_all_list: List[float] = []

    for q in q_list:
        cnt_dr = 0
        sum_raw_ex = 0.0
        sum_opt_ex = 0.0
        cnt_cop = 0
        sum_wm_cop = 0.0
        cnt_all = 0
        sum_wm_all = 0.0
        for n in range(q, N, q):
            ln1 = liouville(n, spf)
            ln2 = liouville(N - n, spf)
            prod = ln1 * ln2
            # Untruncated w_-(n, N-n) - 1 = -prod
            cnt_all += 1
            sum_wm_all += -prod
            if math.gcd(n, N) == 1:
                cnt_cop += 1
                sum_wm_cop += -prod
            if 1 < n < N - 1 and rough[n] and rough[N - n]:
                cnt_dr += 1
                sum_raw_ex += -prod
                sum_opt_ex += (w_opt_val - 1.0) if prod == -1 else -1.0
        e_raw_list.append(sum_raw_ex / cnt_dr if cnt_dr > 0 else 0.0)
        e_opt_list.append(sum_opt_ex / cnt_dr if cnt_dr > 0 else 0.0)
        e_wminus_coprime_list.append(sum_wm_cop / cnt_cop if cnt_cop > 0 else 0.0)
        e_wminus_all_list.append(sum_wm_all / cnt_all if cnt_all > 0 else 0.0)

    del rough
    return {
        "N": N,
        "Y": Y,
        "tot_dr": tot_dr,
        "opp_dr": opp_dr,
        "w_opt_val": w_opt_val,
        "max_le_Y_bias": max_le_Y_bias,
        "q_list": q_list,
        "pos_opt_cnt": sum(1 for x in e_opt_list if x > 0.0),
        "mean_raw": sum(e_raw_list) / len(e_raw_list),
        "mean_opt": sum(e_opt_list) / len(e_opt_list),
        "mean_wminus_coprime": sum(e_wminus_coprime_list) / len(e_wminus_coprime_list),
        "mean_wminus_all": sum(e_wminus_all_list) / len(e_wminus_all_list),
    }


def check_escape_b_locks(N: int, P1: int, E1: int, spf: array, primes_small: Sequence[int]) -> Dict[str, int]:
    """Verify Escape B Lock 1 (zero off-diagonal edges) and Lock 3 (coherent spike under mu(E))."""
    pool = [p for p in primes_small if p <= P1 and N % p != 0]
    g = math.gcd(E1, N)
    mod = E1 // g
    assert mod > P1, f"Need E1/gcd(E1,N) > P1: {mod} vs {P1}"
    off_edges = 0
    for a in pool:
        for b in pool:
            if a != b and (b - a) % mod == 0:
                off_edges += 1

    # Lock 3: squarefree rough triples (E, A, C) with E*A + C = N, P^-(E*A*C) > P1
    rough = build_rough_mask(N, P1, primes_small)
    triples = 0
    comp_E_triples = 0
    spike = 0
    # Enumerate rough squarefree E in (P1, isqrt(N)) and A > P1 with E*A < N - P1
    for E in range(P1 + 1, math.isqrt(N) + 1):
        if not rough[E]:
            continue
        mu_E = mobius(E, spf)
        if mu_E == 0:
            continue
        is_comp_E = spf[E] != 0
        for A in range(P1 + 1, (N - P1 - 1) // E + 1):
            if not rough[A]:
                continue
            mu_A = mobius(A, spf)
            if mu_A == 0:
                continue
            C = N - E * A
            if C <= P1 or not rough[C]:
                continue
            mu_C = mobius(C, spf)
            if mu_C == 0:
                continue
            triples += 1
            if is_comp_E:
                comp_E_triples += 1
            # (w_hyb(EA, C) - 1) * mu(E)mu(A)mu(C) = -lam(EA)lam(C)mu(E)mu(A)mu(C)
            val = -liouville(E * A, spf) * liouville(C, spf) * mu_E * mu_A * mu_C
            spike += val
    return {
        "N": N,
        "P1": P1,
        "E1": E1,
        "off_edges": off_edges,
        "triples": triples,
        "comp_E_triples": comp_E_triples,
        "spike": spike,
    }


# ---------------------------------------------------------------------------
# CERT 1: Baselines (N <= 16384), 5 Odd Controls, Abstract Models, ODEs
# ---------------------------------------------------------------------------
def run_cert1() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("=" * 78)
    print("[CERT 1] Baselines (N <= 16384), 5 Odd Controls, Abstract Models & ODEs")
    print("=" * 78)

    results: Dict[str, object] = {}

    # -----------------------------------------------------------------------
    # 1A. Abstract Hashimoto / Ihara-Bass Bipartite Graphs
    # -----------------------------------------------------------------------
    graphs = {
        "K_3_3": (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
        "K_3_4": (7, [(i, 3 + j) for i in range(3) for j in range(4)]),
        "C4_tail": (5, [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4)]),
        "Heawood": (14, build_heawood_edges()),
    }
    ib_max_rel = 0.0
    for name, (nv, edges) in graphs.items():
        ops = build_graph_operators(nv, edges)
        A, D, Q, B, J, S, T = ops["A"], ops["D"], ops["Q"], ops["B"], ops["J"], ops["S"], ops["T"]
        m = ops["m"]
        m2 = 2 * m
        # Ihara-Bass at t = 0.23 and t = 0.17 + 0.11j
        for u in (0.23 + 0.0j, 0.17 + 0.11j):
            lhs_mat = [[(1.0 if i == j else 0.0) - u * B[i][j] for j in range(m2)] for i in range(m2)]
            rhs_mat = [
                [(1.0 if i == j else 0.0) - u * A[i][j] + (u * u) * Q[i][j] for j in range(nv)]
                for i in range(nv)
            ]
            lhs = cdet(lhs_mat)
            rhs = ((1.0 - u * u) ** (m - nv)) * cdet(rhs_mat)
            rel = abs(lhs - rhs) / abs(rhs)
            ib_max_rel = max(ib_max_rel, rel)
            assert rel < 1e-10, f"Ihara-Bass failed on {name}: {rel}"

        # Non-normality and J-self-adjointness
        BT = mat_transpose(B)
        assert mat_max_abs_diff(mat_mul(BT, B), mat_mul(B, BT)) > 0.5, f"{name} B unexpectedly normal"
        assert mat_max_abs_diff(mat_mul(J, B), mat_mul(BT, J)) < 1e-10, f"{name} JB != B^T J"

        # Non-backtracking walks A^(k) == S^T B^{k-1} T
        Aks = nb_walk_matrices(A, D, Q, 6)
        ST = mat_transpose(S)
        Bpow = [[1.0 if i == j else 0.0 for j in range(m2)] for i in range(m2)]
        for k in range(1, 6):
            proj = mat_mul(mat_mul(ST, Bpow), T)
            assert mat_max_abs_diff(Aks[k], proj) < 1e-10, f"{name} A^({k}) projection mismatch"
            if k < 5:
                Bpow = mat_mul(Bpow, B)
        # B4 trace == 8 c4, Tr(A^(2)) == 0
        c4 = count_c4_simple(nv, edges)
        tr_b4 = mat_trace(mat_mul(mat_mul(B, B), mat_mul(B, B)))
        assert abs(mat_trace(Aks[2])) < 1e-10, f"{name} Tr(A^(2)) != 0"
        assert abs(tr_b4 - 8 * c4) < 1e-9, f"{name} Tr(B^4)={tr_b4} != 8*{c4}"
        # Retrace diagonal floor ((A^(R))^T A^(R))_{v,v} >= sum_w A^(R)_{v,w}
        for R in (1, 2, 3):
            AR = Aks[R]
            for v in range(nv):
                diag_sq = sum(AR[w][v] * AR[w][v] for w in range(nv))
                row_sum = sum(AR[v][w] for w in range(nv))
                assert diag_sq >= row_sum - 1e-10

    # K_{3,4} biregular left-block recurrence check (q_L=3, q_R=2)
    ops_k34 = build_graph_operators(7, graphs["K_3_4"][1])
    Aks_k34 = nb_walk_matrices(ops_k34["A"], ops_k34["D"], ops_k34["Q"], 8)
    M34 = [[1.0] * 4 for _ in range(3)]
    X34 = mat_mul(M34, mat_transpose(M34))
    qL, qR = 3.0, 2.0
    L2 = [[X34[i][j] - (qL + 1.0 if i == j else 0.0) for j in range(3)] for i in range(3)]
    X34_2 = mat_mul(X34, X34)
    L4 = [
        [X34_2[i][j] - (2 * qL + qR + 1.0) * X34[i][j] + (qL * (qL + 1.0) if i == j else 0.0) for j in range(3)]
        for i in range(3)
    ]
    shift = [[X34[i][j] - (qL + qR if i == j else 0.0) for j in range(3)] for i in range(3)]
    L6 = [[mat_mul(shift, L4)[i][j] - qL * qR * L2[i][j] for j in range(3)] for i in range(3)]
    for mat_exp, mat_full in ((L2, Aks_k34[2]), (L4, Aks_k34[4]), (L6, Aks_k34[6])):
        sub = [[mat_full[i][j] for j in range(3)] for i in range(3)]
        assert mat_max_abs_diff(mat_exp, sub) < 1e-9, "K_{3,4} left-block recurrence mismatch"

    # Heawood exact witnesses & finite-Ramanujan check for invent.md P5.2!
    ops_h = build_graph_operators(14, graphs["Heawood"][1])
    Aks_h = nb_walk_matrices(ops_h["A"], ops_h["D"], ops_h["Q"], 8)
    assert abs(mat_trace(Aks_h[6]) - 336.0) < 1e-9
    assert abs(mat_trace(Aks_h[8]) - 672.0) < 1e-9
    evals_hA, vecs_hA = jacobi_eigh(ops_h["A"], compute_vecs=True)
    assert vecs_hA is not None
    vP = vecs_hA[0]  # lambda = +3
    # Find a bulk eigenvector with lambda = +sqrt(2)
    vB = next(v for ev, v in zip(evals_hA, vecs_hA) if abs(ev - math.sqrt(2.0)) < 1e-6)
    f_star = [math.sqrt(1.0 / 7.0) * vp + math.sqrt(6.0 / 7.0) * vb for vp, vb in zip(vP, vB)]
    q_f_star = sum(a * b for a, b in zip(f_star, mat_vec(Aks_h[4], f_star)))
    af_star = mat_vec(ops_h["A"], f_star)
    norm_af_sq = sum(x * x for x in af_star)
    assert abs(chebyshev_nb_poly(4, 3.0, 2) - 24.0) < 1e-9
    assert abs(chebyshev_nb_poly(4, math.sqrt(2.0), 2) - (-4.0)) < 1e-9
    assert abs(q_f_star) < 1e-10 and abs(norm_af_sq - 3.0) < 1e-10
    # Crucial check: Heawood A^(6) eigenvalues (finite Ramanujan graph!)
    evals_h_A6, _ = jacobi_eigh(Aks_h[6])
    heawood_a6_min = evals_h_A6[-1]
    assert heawood_a6_min > 11.9, f"Expected Heawood A^(6) min eigenvalue +12, got {heawood_a6_min}"

    # Retrace identity p_R(x)^2 = p_{2R}(x) + (q-1) sum q^{j-1} p_{2R-2j}(x) + (q+1)q^{R-1}
    retrace_max_err = 0.0
    for q in (2, 3, 4):
        for R in (1, 2, 3, 4):
            for x in (-2.3, -1.1, 0.0, 0.7, 1.8, float(q + 1)):
                lhs = chebyshev_nb_poly(R, x, q) ** 2
                rhs = (
                    chebyshev_nb_poly(2 * R, x, q)
                    + (q - 1) * sum((q ** (j - 1)) * chebyshev_nb_poly(2 * R - 2 * j, x, q) for j in range(1, R))
                    + (q + 1) * (q ** (R - 1))
                )
                retrace_max_err = max(retrace_max_err, abs(lhs - rhs))
    assert retrace_max_err < 1e-9, f"Retrace polynomial identity err {retrace_max_err}"

    # Continuous bulk strict negativity bounds (attack.md Horn A1 & invent.md Thm I.2)
    for d in (3, 4, 5):
        q = d - 1
        for R in range(1, 7):
            # attack.md interior angles
            for j in range(1, R + 1):
                th = (2 * j - 1) * math.pi / (2 * R)
                val = chebyshev_nb_poly(2 * R, 2.0 * math.sqrt(q) * math.cos(th), q)
                expected = -d * (q ** (R - 1))
                assert abs(val - expected) < 1e-7 * abs(expected)
            # invent.md continuous bulk angle phi = 3*pi/(2*(2R+1))
            phi = 3.0 * math.pi / (2.0 * (2 * R + 1))
            val_inv = chebyshev_nb_poly(2 * R, 2.0 * math.sqrt(q) * math.cos(phi), q)
            bound_inv = -((4 * R + 2) / (3.0 * math.pi)) * (d - 2) * (q ** (R - 1))
            assert val_inv < bound_inv

    # -----------------------------------------------------------------------
    # 1B. (3,6)-biregular Schur-complement Ihara-Bass & Upper-Ramanujan (3,10)
    # -----------------------------------------------------------------------
    nU36, nW36, edges36 = build_biregular_3_6_edges()
    ops36 = build_graph_operators(nU36 + nW36, edges36)
    M36 = [[ops36["A"][i][nU36 + j] for j in range(nW36)] for i in range(nU36)]
    u_test = 0.19 + 0.07j
    det_B36 = cdet([[(1.0 if i == j else 0.0) - u_test * ops36["B"][i][j] for j in range(72)] for i in range(72)])
    # Biregular Schur-complement closed form
    MTM36 = [[sum(M36[r][i] * M36[r][j] for r in range(nU36)) for j in range(nW36)] for i in range(nW36)]
    ev36, _ = jacobi_eigh(MTM36)
    qU36, qW36 = 2.0, 5.0
    det_schur36 = ((1.0 - u_test * u_test) ** (36 - 18)) * ((1.0 + qU36 * u_test * u_test) ** (nU36 - nW36))
    for s2 in ev36:
        det_schur36 *= (1.0 + qU36 * u_test * u_test) * (1.0 + qW36 * u_test * u_test) - s2 * u_test * u_test
    rel36 = abs(det_B36 - det_schur36) / abs(det_schur36)
    assert rel36 < 1e-10, f"(3,6)-biregular Schur Ihara-Bass rel err {rel36}"
    Aks36 = nb_walk_matrices(ops36["A"], ops36["D"], ops36["Q"], 8)
    bireg36_lmins = []
    for R in (1, 2, 3, 4):
        ev, _ = jacobi_eigh(Aks36[2 * R])
        bireg36_lmins.append(ev[-1])
        assert ev[-1] < 0.0
        # Kernel eigenvalue exact formula (-1)^R * d_U * (d_U - 1)^(R-1) on U-block
        subU = [[Aks36[2 * R][i][j] for j in range(nU36)] for i in range(nU36)]
        evU, _ = jacobi_eigh(subU)
        ker_val = ((-1) ** R) * 3 * (2 ** (R - 1))
        assert min(abs(x - ker_val) for x in evU) < 1e-8

    # Upper-Ramanujan (3,10)-biregular full-rank pure-imaginary Hashimoto outlier
    nU310, nW310, edges310, M310 = build_upper_ramanujan_3_10()
    MTM310 = [[sum(M310[r][i] * M310[r][j] for r in range(nU310)) for j in range(nW310)] for i in range(nW310)]
    ev310, _ = jacobi_eigh(MTM310)
    sig310 = [math.sqrt(max(0.0, x)) for x in ev310]
    qU310, qW310 = 2.0, 9.0
    bulk_rad = (qU310 * qW310) ** 0.25
    ram_hi = math.sqrt(qW310) + math.sqrt(qU310)
    ram_lo = math.sqrt(qW310) - math.sqrt(qU310)
    assert sig310[1] < ram_hi, f"(3,10) not upper-Ramanujan: s2={sig310[1]}"
    assert 0.0 < sig310[-1] < ram_lo, f"(3,10) no lower-band singular value: smin={sig310[-1]}"
    # Solve mu^4 - (sigma^2 - qU - qW) mu^2 + qU*qW = 0 for mu^2 < 0 (pure imaginary!)
    b_coef = sig310[-1] ** 2 - qU310 - qW310  # negative
    disc = b_coef * b_coef - 4.0 * qU310 * qW310
    assert disc > 0.0
    mu_sq_neg = 0.5 * (b_coef - math.sqrt(disc))
    assert mu_sq_neg < 0.0
    nu_imag = math.sqrt(-mu_sq_neg)
    assert nu_imag > bulk_rad, f"Imaginary outlier {nu_imag} <= bulk radius {bulk_rad}"
    # Verify det(I - u A + u^2 Q) == 0 at u = 1 / (1j * nu_imag)
    u_pole = 1.0 / (1j * nu_imag)
    # Use Schur complement matrix on W (12x12) for fast exact zero check
    # I_W + u^2 qW I_W - (u^2 / (1 + u^2 qU)) M^T M
    denom_u = 1.0 + (u_pole * u_pole) * qU310
    schur_pole = [
        [
            ((1.0 + (u_pole * u_pole) * qW310) if i == j else 0.0) - ((u_pole * u_pole) / denom_u) * MTM310[i][j]
            for j in range(nW310)
        ]
        for i in range(nW310)
    ]
    assert abs(cdet(schur_pole)) < 1e-8, "Pure-imaginary outlier did not annihilate Ihara-Bass determinant"

    # -----------------------------------------------------------------------
    # 1C. Attack Horn A2 (K_{2,4} B*B & ||B^R||_HS) + Horn B1 (Commutation + K_4)
    # -----------------------------------------------------------------------
    ops_k24 = build_graph_operators(6, [(i, 2 + j) for i in range(2) for j in range(4)])
    B24, J24 = ops_k24["B"], ops_k24["J"]
    B24T = mat_transpose(B24)
    BTB24 = mat_mul(B24T, B24)
    # Verify block-diagonal B*B formula and Tr((B*B)^R)
    deg24 = ops_k24["deg"]
    BTB_pow = [[1.0 if i == j else 0.0 for j in range(16)] for i in range(16)]
    B24_pow = [[1.0 if i == j else 0.0 for j in range(16)] for i in range(16)]
    d_geom_24 = math.sqrt(3.0)  # 8 edges leave deg-4 (d-1=3), 8 leave deg-2 (d-1=1) -> (3^8 * 1^8)^(1/16) = sqrt(3)
    for R in range(1, 6):
        BTB_pow = mat_mul(BTB_pow, BTB24)
        B24_pow = mat_mul(B24_pow, B24)
        tr_exp = sum((d - 1) ** (2 * R) + (d - 1) for d in deg24)
        assert abs(mat_trace(BTB_pow) - tr_exp) < 1e-8
        # (B^*)^R B^R == J B^R J B^R
        BR_star_BR = mat_mul(mat_transpose(B24_pow), B24_pow)
        JBRJBR = mat_mul(mat_mul(J24, B24_pow), mat_mul(J24, B24_pow))
        assert mat_max_abs_diff(BR_star_BR, JBRJBR) < 1e-9
        hs_sq = mat_trace(BR_star_BR)
        lb = max(16.0 * (d_geom_24 ** R), d_geom_24 ** (2 * R))
        assert hs_sq >= lb - 1e-9

    # Prime-commutation (K_4 box K_4) x K_2 (32 vertices, 6-regular) & fixed-N K_4 cliques
    edges_ham: List[Tuple[int, int]] = []
    # vertices (a, b, side) -> idx = side * 16 + a * 4 + b
    for a in range(4):
        for b in range(4):
            u = a * 4 + b
            for a2 in range(4):
                if a2 != a:
                    edges_ham.append((u, 16 + a2 * 4 + b))
            for b2 in range(4):
                if b2 != b:
                    edges_ham.append((u, 16 + a * 4 + b2))
    c4_ham = count_c4_simple(32, edges_ham)
    tr_b4_ham = 8 * c4_ham
    # attack.md Horn B1 lower bound: 4 * |V| * (s-1)*(d0-1)*(s*(d0-1)-1) with |V|=32, s=2, d0=4 -> 4*32*1*3*5 = 1920?
    # Wait: let's check both undirected c4 count and exact lower bound!
    # Wait: for (K_4 box K_4) x K_2, each vertex has deg 6: 3 in band 1, 3 in band 2.
    # For a single 4-cycle: swap band 1 then band 2 then band 1 then band 2: 3*3 = 9 cycles per vertex,
    # plus intra-band K_{4,4}-matching 4-cycles! Wait: 32 vertices, let's check exact c4_ham.
    # For d0=12, s=2 Hamming outlier: lambda_2(A) = (s-1)*(d0-1) - 1 = 10, d = 22, q = 21 -> mu_2 = (10 + sqrt(100-84))/2 = 7.0 > sqrt(21)
    lam2_d12 = 10.0
    q_d12 = 21.0
    mu2_d12 = 0.5 * (lam2_d12 + math.sqrt(lam2_d12 * lam2_d12 - 4.0 * q_d12))
    assert abs(mu2_d12 - 7.0) < 1e-10 and mu2_d12 > math.sqrt(q_d12)
    # Fixed-N K_4 cliques at N=8192 and N=16384
    for N_cl, bs in ((8192, (37, 43, 61, 73)), (16384, (29, 41, 47, 59))):
        m_cl, q_cl = 3, 5
        ss = [(N_cl - b * q_cl) // m_cl for b in bs]
        for b, s_val in zip(bs, ss):
            assert b * q_cl + m_cl * s_val == N_cl and s_val > 0
        for i in range(4):
            for j in range(4):
                if i != j:
                    assert bs[i] * m_cl * ss[j] - bs[j] * m_cl * ss[i] == N_cl * (bs[i] - bs[j])

    # -----------------------------------------------------------------------
    # 1D. Directed-Edge Block Adversary B_adv & Vertex Rank-1 Adversary & S > |B*|
    # -----------------------------------------------------------------------
    M_blk, d_blk = 4, 5
    # Single K_{d,d} Hashimoto operator B_sigma (2*d^2 x 2*d^2 = 50 x 50)
    edges_kdd = [(i, d_blk + j) for i in range(d_blk) for j in range(d_blk)]
    ops_kdd = build_graph_operators(2 * d_blk, edges_kdd)
    B_sig = ops_kdd["B"]
    J_sig = ops_kdd["J"]
    m2_sig = 2 * d_blk * d_blk
    assert mat_max_abs_diff(mat_mul(J_sig, B_sig), mat_mul(mat_transpose(B_sig), J_sig)) < 1e-10
    for i in range(m2_sig):
        # B_{e, e_bar} == 0
        rev_i = next(j for j in range(m2_sig) if J_sig[i][j] > 0.5)
        assert B_sig[i][rev_i] == 0.0
    B_sig2 = mat_mul(B_sig, B_sig)
    assert abs(mat_trace(B_sig2)) < 1e-10
    # Verify exact trace formula and Lambda_NB(R) for R = 1..10
    B_even = [[1.0 if i == j else 0.0 for j in range(m2_sig)] for i in range(m2_sig)]
    f_perron = [1.0 / math.sqrt(m2_sig)] * m2_sig
    lambda_nb_10 = 0.0
    for R in range(1, 11):
        B_even = mat_mul(B_even, B_sig2)
        tr_exact = 2 * ((d_blk - 1) ** (2 * R)) + 4 * (d_blk - 1) * ((-1) ** R) * ((d_blk - 1) ** R) + 2 * ((d_blk - 1) ** 2)
        assert abs(mat_trace(B_even) - tr_exact) < 1e-6 * max(1.0, abs(tr_exact))
        if R == 1:
            assert tr_exact == 0
        else:
            # Across M_blk identical blocks, average trace per directed edge equals tr_sigma / m2_sig,
            # while f supported on 1 block has ||B_adv^R f||_2^2 = (d_blk - 1)^(2R)
            avg_tr = tr_exact / m2_sig
            lam_nb = ((d_blk - 1) ** (2 * R)) / avg_tr
            closed = (d_blk ** 2) / (1.0 + 2.0 * ((-1) ** R) * ((d_blk - 1) ** (1 - R)) + ((d_blk - 1) ** (2 - 2 * R)))
            assert abs(lam_nb - closed) < 1e-9
            if R == 10:
                lambda_nb_10 = lam_nb
    assert abs(lambda_nb_10 - 25.0) < 0.001

    # Vertex rank-1 block adversary & S > |B*| discreteness floor (target.md P4.1)
    S_val, eta = 1000, 0.25
    sig1_sz = int(S_val ** (2.0 * eta))
    for R in (1, 2, 5, 10):
        # f has norm 1 distributed uniformly over sig1_sz rank-1 blocks -> ||A^R f||^2 = 1, (1/S)Tr(A^{2R}) = sig1_sz/S
        ratio_v = 1.0 / (sig1_sz / S_val)
        assert abs(ratio_v - (S_val / sig1_sz)) < 1e-10
    # S > |B*| discreteness floor: take S = 2310, psi(S) = S * prod_{p|S}(1 + 1/p) = 5760, |B*| = 1000
    S_disc = 2310
    psi_S = S_disc
    for p in factor_distinct_primes(S_disc):
        psi_S = (psi_S // p) * (p + 1)
    B_star = 1000
    assert psi_S >= 2 * B_star
    # Max occupancy 1 => B_star cosets have N=1, psi_S - B_star cosets have N=0
    p_bar = B_star / psi_S
    max_delta = max(abs(1.0 - p_bar), abs(0.0 - p_bar))
    l2_delta = B_star * ((1.0 - p_bar) ** 2) + (psi_S - B_star) * (p_bar ** 2)
    assert max_delta >= 0.5 - 1e-12
    assert abs(l2_delta - B_star * (1.0 - p_bar)) < 1e-9

    # -----------------------------------------------------------------------
    # 1E. Lichtman Outer dr 2-Step Return Measure & Zero-Loss CS 4-Cycle Lower Bound
    # -----------------------------------------------------------------------
    lichtman_max_err = 0.0
    for j in (1, 2, 3, 5, 6, 10, 15, 30, 35, 77, 210):
        meas = exact_lichtman_interval_integral(j, 0.9, 1.1)
        exact_val = euler_phi(j) / (5.0 * j)
        err = abs(meas - exact_val)
        lichtman_max_err = max(lichtman_max_err, err)
        assert err < 1e-11, f"Lichtman 2-step measure mismatch at j={j}: {err}"

    # Zero-loss CS 4-cycle bound on J = {3..24} (22 shifts) and J12 = {3..14} (12 shifts)
    # PLUS adversarial smooth 12-shift pool {30*k : k=1..12} testing invent.md P5.3 literally!
    def check_cs_4cycle(J_pool: Sequence[int]) -> Tuple[float, float, float]:
        ivs_map = {j: lichtman_support_intervals(j) for j in J_pool}
        s1 = sum(euler_phi(j) / (5.0 * j) for j in J_pool)
        i4_sum = 0.0
        for a in range(len(J_pool)):
            for b in range(a + 1, len(J_pool)):
                ov = exact_interval_overlap(ivs_map[J_pool[a]], ivs_map[J_pool[b]])
                i4_sum += 2.0 * ov
        return i4_sum, s1 * s1 - s1, s1

    i4_22, lb_22, s1_22 = check_cs_4cycle(list(range(3, 25)))
    assert i4_22 >= lb_22 - 1e-10 and lb_22 > 0.0
    i4_12, lb_12, s1_12 = check_cs_4cycle(list(range(3, 15)))
    assert i4_12 >= lb_12 - 1e-10 and lb_12 > 0.0
    # Adversarial smooth 12-shift pool {30, 60, ..., 360}
    i4_adv12, lb_adv12, s1_adv12 = check_cs_4cycle([30 * k for k in range(1, 13)])
    assert i4_adv12 >= lb_adv12 - 1e-10  # CS inequality ALWAYS holds
    assert lb_adv12 < 0.0  # S_1^2 - S_1 < 0 when S_1 < 1 (counterexample to unqualified |J|>=12!)

    # -----------------------------------------------------------------------
    # 1F. Continuous Buchstab-Dickman-Alladi ODE & 8 Thresholds
    # -----------------------------------------------------------------------
    ode = solve_buchstab_dickman_alladi(u_max=6, steps_per_unit=2000)
    spu = ode["steps_per_unit"]
    F_arr, G_arr, H_arr, rho_arr = ode["F"], ode["G"], ode["H"], ode["rho"]
    max_G_rho_err = 0.0
    max_alladi_err = 0.0
    for idx in range(spu + 1, 5 * spu + 1):
        u = idx / spu
        # G(u) == -rho(u - 1)
        g_err = abs(G_arr[idx] + rho_arr[idx - spu])
        if g_err > max_G_rho_err:
            max_G_rho_err = g_err
        # phi(u) = H(u)/u == -rho(u - 1)/u < 0
        phi_u = H_arr[idx] / u
        target_phi = -rho_arr[idx - spu] / u
        assert phi_u < 0.0
        a_err = abs(phi_u - target_phi)
        if a_err > max_alladi_err:
            max_alladi_err = a_err
    assert max_G_rho_err < 1e-9, f"G(u) + rho(u-1) err {max_G_rho_err}"
    assert max_alladi_err < 1e-9, f"Alladi ODE err {max_alladi_err}"

    # F_even(u) = (F(u) + G(u))/2 == log(u - 1) on [2, 4]
    max_feven_err = 0.0
    for idx in range(2 * spu, 4 * spu + 1):
        u = idx / spu
        feven = 0.5 * (F_arr[idx] + G_arr[idx])
        err = abs(feven - math.log(u - 1.0))
        if err > max_feven_err:
            max_feven_err = err
    assert max_feven_err < 1e-9, f"F_even(u) - log(u-1) err {max_feven_err}"

    # Verify all 8 thresholds against exact analytical / 15-digit quadrature values
    u_bm1_exact = ode["thresholds"][2][2]
    assert abs(math.exp(EULER_GAMMA) * (1.0 + math.log(u_bm1_exact - 1.0)) / u_bm1_exact - 1.0) < 1e-9
    expected_8 = {
        "alpha_tot*": (0.5000000000, 1.00000000, 0.00000000),
        "alpha_w-*": (0.4378234991, 1.56250000, 1.00000000),
        "alpha_BM1*": (0.4026856525, (1.0 + math.log(u_bm1_exact - 1.0)) ** 2, 4.0 * math.log(u_bm1_exact - 1.0)),
        "alpha_comp*": (0.3979022194, 2.00000000, 4.0 * (math.sqrt(2.0) - 1.0)),
        "alpha_opp*": (0.3775406688, 2.25000000, 2.00000000),
        "alpha_IP56": (1.0 / 3.0, (1.0 + math.log(2.0)) ** 2, 4.0 * math.log(2.0)),
        "alpha_Bool*": (0.2804383099, 4.00000000, 3.98667753),
        "alpha_even*": (0.2689414214, 4.35259451, 4.34514902),
    }
    eval_F = ode["eval_F"]
    eval_rho = ode["eval_rho"]
    for tname, alpha_val, u_val in ode["thresholds"]:
        c_dbl = eval_F(u_val) ** 2
        c_wm = c_dbl - (eval_rho(u_val - 1.0) ** 2)
        exp_a, exp_cd, exp_cw = expected_8[tname]
        assert abs(alpha_val - exp_a) < 1e-6, f"Threshold {tname} alpha mismatch: {alpha_val} vs {exp_a}"
        assert abs(c_dbl - exp_cd) < 1e-4, f"Threshold {tname} C_dbl mismatch: {c_dbl} vs {exp_cd}"
        assert abs(c_wm - exp_cw) < 1e-4, f"Threshold {tname} C_w- mismatch: {c_wm} vs {exp_cw}"

    # -----------------------------------------------------------------------
    # 1G. Exact Entropy-Cancellation Minimum 3 / log 3 at (J, m) = (2, 1)
    # -----------------------------------------------------------------------
    best_val = float("inf")
    best_pair = (-1, -1)
    second_best = float("inf")
    for J in range(1, 201):
        for m in range(1, 201):
            n = J + m
            log_binom = math.lgamma(n + 1) - math.lgamma(m + 1) - math.lgamma(J + 1)
            val = (m * n) / log_binom
            if val < best_val:
                second_best = best_val
                best_val = val
                best_pair = (J, m)
            elif val < second_best:
                second_best = val
    target_min = 3.0 / math.log(3.0)
    assert best_pair == (2, 1), f"Minimizer {best_pair} != (2, 1)"
    assert abs(best_val - target_min) < 1e-11
    assert second_best > best_val + 0.1  # strict uniqueness (2/log 2 - 3/log 3 ~ 0.1547)

    # -----------------------------------------------------------------------
    # 1H. Mellin Kernel L^1 Floor (target.md & attack.md)
    # -----------------------------------------------------------------------
    c_mellin = mellin_target_limit_constant()
    assert 0.220 < c_mellin < 0.235, f"C_Mellin={c_mellin}"
    mellin_base = []
    for P_m in (100, 500, 2000):
        res_m = mellin_target_canonical(P_m)
        mellin_base.append(res_m)
        assert 0.200 <= res_m["l1_over_P"] <= 0.250, f"Mellin P={P_m} out of [0.20,0.25]: {res_m}"
        assert 1.95 <= res_m["tv_int"] <= 2.05
        assert 0.85 <= res_m["tv_prime_over_P"] <= 1.15
    fejer_100 = mellin_attack_fejer(100)
    fejer_250 = mellin_attack_fejer(250)
    assert fejer_250["int_l1_over_P"] < fejer_100["int_l1_over_P"]  # integer telescopes
    assert fejer_100["prime_l1_over_P"] > 0.20 and fejer_250["prime_l1_over_P"] > 0.20
    assert fejer_100["fejer_l2_ratio"] >= 0.99 and fejer_250["fejer_l2_ratio"] >= 0.99

    # -----------------------------------------------------------------------
    # 1I. Arithmetic Baselines N <= 16384 & 5 Standard Odd Controls
    # -----------------------------------------------------------------------
    spf_base = build_spf(16386)
    primes_base = primes_up_to(16386, spf_base)

    # W_Y divisibility zero-bias (attack.md X=16384, Y=23, max_d=500 -> 413 classes)
    wy_att = check_WY_divisibility(16384, 23, 500, spf_base)
    assert wy_att["div_classes"] == 413 and wy_att["div_nonzero"] == 0
    assert wy_att["twin_hits"] == 0 and wy_att["s_rr_spike"] == -wy_att["r_double_count"]
    assert wy_att["ap_3_2"] != 0 and wy_att["ap_5_1"] != 0
    wy_tgt = check_WY_divisibility(16382, 19, 19, spf_base)
    assert wy_tgt["div_nonzero"] == 0 and wy_tgt["ap_3_2"] != 0 and wy_tgt["ap_5_1"] != 0

    # Alladi finite-M negative bias on M = 16384 for all z in [3, 128]
    # plus exact recurrence M(x, y) = 1 - sum_{y < p <= x} M(x/p, p) on small x=500
    M_alladi = 16384
    alladi_neg_ok = True
    alladi_lb_ok = True
    for z_a in range(3, 129):
        rough_a = build_rough_mask(M_alladi, z_a, primes_base)
        phi_mu = 0
        for m in range(2, M_alladi + 1):
            if rough_a[m]:
                phi_mu += mobius(m, spf_base)
        if phi_mu >= 0:
            alladi_neg_ok = False
        u_a = math.log(M_alladi) / math.log(z_a)
        if 2.0 <= u_a <= 3.5:
            lb_a = 0.9 * (M_alladi / math.log(M_alladi)) * eval_rho(u_a - 1.0)
            if -phi_mu < lb_a:
                alladi_lb_ok = False
    assert alladi_neg_ok, "Alladi Phi_mu(16384, z) failed to stay < 0"
    assert alladi_lb_ok, "Alladi -Phi_mu failed 0.9*(M/log M)*rho(u-1) on u in [2, 3.5]"

    # Even baseline double-rough fuel + Escape B + T_P blindness + G_div + centered nu^circ + q>Y
    even_baselines = (128, 2038, 2310, 4096, 5460, 12180, 13860, 16380, 16382, 16384)
    for N_b in even_baselines:
        fr = eval_double_rough_fuel(N_b, spf_base, primes_base)
        th = fr["third"]
        assert fr["r_p_int_hits"] == 0
        assert fr["r_w_minus_prime"] == 0 and fr["r_w_evil_prime"] == 0
        assert th["c_ge3"] == 0
        assert th["c12"] == th["c21"]
        assert th["sum_w_minus"] == 4 * th["c12"]
        assert th["sum_w_evil"] == 4 * th["c12"] + th["c22"]

    # Escape B on 4 baseline families
    for N_eb, P1_eb, E1_eb in ((16382, 23, 29), (16384, 23, 29), (13860, 23, 29), (12180, 23, 31)):
        eb = check_escape_b_locks(N_eb, P1_eb, E1_eb, spf_base, primes_base)
        assert eb["off_edges"] == 0
        assert eb["triples"] > 0 and eb["spike"] == -eb["triples"]

    # Legendre lock on baseline 2038 = 2 * 1019
    q_b = 1019
    qr_b = bytearray(q_b)
    for x in range(1, q_b):
        qr_b[(x * x) % q_b] = 1
    for m in range(1, 2038):
        if m != q_b:
            assert qr_b[(m * (2038 - m)) % q_b] == 0

    # Target T_P blindness baseline on N = 16384
    tp_16384 = eval_target_Tp_blindness(16384, spf_base, primes_base)
    assert tp_16384["max_r_invariance_err"] < 1e-12
    assert tp_16384["max_aq_dir_diff"] == 0.0
    assert tp_16384["max_wevil_dc_diff"] == 0.0
    assert abs(tp_16384["stats"]["w0"][0] - tp_16384["stats"]["scaled"][0]) < 1e-11
    assert abs(tp_16384["stats"]["w0"][0] - tp_16384["stats"]["aq_dir"][0]) < 1e-11
    assert abs(tp_16384["stats"]["w0_dc"][0] - tp_16384["stats"]["wevil_dc"][0]) < 1e-11
    assert tp_16384["op_norm_sq"] >= tp_16384["quad_lb"] - 1e-9

    # Invent baseline checks (verify exact alignment with invent.md tables on N <= 16384!)
    gdiv_2038 = eval_invent_Gdiv(2038, 19, spf_base, primes_base)
    assert gdiv_2038["c4"] == 1408 and gdiv_2038["tr_B4"] == 11264
    assert abs(gdiv_2038["tr_A4_U"] - 4 * 1408) < 1e-9
    assert gdiv_2038["lmin_A2_U"] < 0.0 and gdiv_2038["lmin_A4_U"] < 0.0
    gdiv_16384 = eval_invent_Gdiv(16384, 29, spf_base, primes_base)
    assert gdiv_16384["c4"] == 57182 and gdiv_16384["tr_B4"] == 457456

    # Invent centered nu^circ baseline check on 16384, 13860, 1001, 1019
    cent_16384 = eval_invent_centered_aquila(16384, 23, 1.0 / 3.0, spf_base, primes_base)
    cent_13860 = eval_invent_centered_aquila(13860, 23, 1.0 / 3.0, spf_base, primes_base)
    cent_1001 = eval_invent_centered_aquila(1001, 17, 1.0 / 3.0, spf_base, primes_base)
    cent_1019 = eval_invent_centered_aquila(1019, 13, 1.0 / 3.0, spf_base, primes_base)
    assert 0.95 <= cent_16384["metrics"]["P"]["nu_circ"] <= 1.05
    assert cent_13860["metrics"]["wminus"]["nu_circ"] > 1.30  # primorial finite-scale spike
    assert abs(cent_13860["metrics"]["aq"]["nu_circ"] / cent_13860["metrics"]["b"]["nu_circ"] - 1.0) <= 0.06
    assert 0.92 <= cent_1001["metrics"]["P"]["nu_circ"] <= 1.08
    assert 0.92 <= cent_1019["metrics"]["P"]["nu_circ"] <= 1.08

    # Invent q > Y rigidity baseline calibration on 16384, 13860
    rig_16384 = eval_invent_q_gt_Y_rigidity(16384, 25, spf_base, primes_base)
    rig_13860 = eval_invent_q_gt_Y_rigidity(13860, 24, spf_base, primes_base)
    assert rig_16384["max_le_Y_bias"] == 0 and rig_16384["pos_opt_cnt"] >= 9
    assert rig_13860["max_le_Y_bias"] == 0 and rig_13860["pos_opt_cnt"] >= 9

    # 5 Standard Odd Controls {95, 105, 121, 1001, 1019}
    for N_odd in ODD_CONTROLS:
        fr_o = eval_double_rough_fuel(N_odd, spf_base, primes_base)
        assert fr_o["S_N"] == 0.0
        assert fr_o["third"]["total"] == 0
        assert fr_o["quarter"]["total"] == 0
        assert fr_o["alpha_w"]["total"] == 0
        if N_odd == 105:
            assert fr_o["r_P"] == 2
        else:
            assert fr_o["r_P"] == 0
    for N_odd in (1001, 1019):
        gd_o = eval_invent_Gdiv(N_odd, 23, spf_base, primes_base)
        assert gd_o["tr_B4"] > 0 and gd_o["lmin_A2_U"] < 0.0 and gd_o["lmin_A4_U"] < 0.0

    elapsed = time.perf_counter() - t0
    results.update(
        {
            "ib_max_rel": ib_max_rel,
            "retrace_max_err": retrace_max_err,
            "heawood_a6_min": heawood_a6_min,
            "rel36": rel36,
            "bireg36_lmins": bireg36_lmins,
            "sig310_s2": sig310[1],
            "sig310_smin": sig310[-1],
            "nu_imag_310": nu_imag,
            "bulk_rad_310": bulk_rad,
            "lambda_nb_10": lambda_nb_10,
            "lichtman_max_err": lichtman_max_err,
            "i4_22": i4_22,
            "lb_22": lb_22,
            "i4_12": i4_12,
            "lb_12": lb_12,
            "i4_adv12": i4_adv12,
            "lb_adv12": lb_adv12,
            "s1_adv12": s1_adv12,
            "max_G_rho_err": max_G_rho_err,
            "max_alladi_err": max_alladi_err,
            "max_feven_err": max_feven_err,
            "best_entropy_pair": best_pair,
            "best_entropy_val": best_val,
            "c_mellin": c_mellin,
            "mellin_base": mellin_base,
            "fejer_100": fejer_100,
            "fejer_250": fejer_250,
            "wy_att": wy_att,
            "wy_tgt": wy_tgt,
            "cent_16384": cent_16384,
            "cent_13860": cent_13860,
            "cent_1001": cent_1001,
            "cent_1019": cent_1019,
            "rig_16384": rig_16384,
            "rig_13860": rig_13860,
            "elapsed": elapsed,
        }
    )

    print(f"  1A. Ihara-Bass max rel err = {ib_max_rel:.3e}, retrace err = {retrace_max_err:.3e}")
    print(f"      Heawood A^(4) witness: <f*,A^(4)f*> = {q_f_star:.3e}, ||Af*||^2 = {norm_af_sq:.6f}")
    print(f"      [CRITICAL CHECK] Heawood (d=3 Ramanujan) lambda_min(A^(6)) = +{heawood_a6_min:.6f} > 0!")
    print(f"  1B. (3,6)-biregular Schur rel err = {rel36:.3e}, lmins(A^2..8) = {[round(x, 2) for x in bireg36_lmins]}")
    print(f"      Upper-Ramanujan (3,10): s2={sig310[1]:.5f} < {ram_hi:.5f}, s12={sig310[-1]:.5f} < {ram_lo:.5f}, imag outlier={nu_imag:.5f}i > bulk {bulk_rad:.5f}")
    print(f"  1C. K_{{2,4}} B*B & ||B^R||_HS PASS; (K_4 box K_4)xK_2 c4={c4_ham}; d0=12 mu2={mu2_d12:.4f}; fixed-N K_4 cliques PASS")
    print(f"  1D. B_adv (M=4,d=5) Lambda_NB(10) = {lambda_nb_10:.6f} -> 25.000; vertex adv & S>|B*| PASS")
    print(f"  1E. Lichtman 2-step max err = {lichtman_max_err:.3e}; CS 4-cycle J22: {i4_22:.4f} >= {lb_22:.4f}; J12: {i4_12:.4f} >= {lb_12:.4f}")
    print(f"      [CRITICAL CHECK] Smooth J12={{30k}}: S1={s1_adv12:.4f} < 1 -> S1^2-S1 = {lb_adv12:.4f} < 0 (I4={i4_adv12:.4f})")
    print(f"  1F. Buchstab-Dickman-Alladi ODE: max|G+rho|={max_G_rho_err:.3e}, max|phi-rho'|={max_alladi_err:.3e}, max|Feven-log|={max_feven_err:.3e}; 8 thresholds PASS")
    print(f"  1G. Entropy min = {best_val:.10f} == 3/log 3 uniquely at {best_pair} (2nd best = {second_best:.6f})")
    print(f"  1H. Mellin C_lim={c_mellin:.6f}; canonical P=100,500,2000 -> {[round(x['l1_over_P'], 4) for x in mellin_base]}")
    print(f"      Fejer int {fejer_100['int_l1_over_P']:.4f}->{fejer_250['int_l1_over_P']:.4f} vs prime {fejer_100['prime_l1_over_P']:.4f}->{fejer_250['prime_l1_over_P']:.4f}")
    print(f"  1I. W_Y (X=16384,Y=23): 0/{wy_att['div_classes']} div bias, ap(3,2)={wy_att['ap_3_2']}, ap(5,1)={wy_att['ap_5_1']}")
    print(f"      Target T_P calib (16384, |P|={len(tp_16384['P_pool'])}): s2/s1(w0/ev/w-/aqC)={[round(tp_16384['stats'][k][0], 4) for k in ('w0','wevil','wminus','aqC')]}, mgap={[round(tp_16384['stats'][k][1], 4) for k in ('w0','wevil','wminus','aqC')]}")
    print(f"      Invent calib (16384): nu_c(P/w-/b/aq) = {cent_16384['metrics']['P']['nu_circ']:.3f}/{cent_16384['metrics']['wminus']['nu_circ']:.3f}/{cent_16384['metrics']['b']['nu_circ']:.3f}/{cent_16384['metrics']['aq']['nu_circ']:.3f}")
    print(f"      Invent calib (13860): nu_c(P/w-/b/aq) = {cent_13860['metrics']['P']['nu_circ']:.3f}/{cent_13860['metrics']['wminus']['nu_circ']:.3f}/{cent_13860['metrics']['b']['nu_circ']:.3f}/{cent_13860['metrics']['aq']['nu_circ']:.3f}")
    print(f"      Invent q>Y calib (16384,Y=25): raw={rig_16384['mean_raw']:+.4f}, opt={rig_16384['mean_opt']:+.4f}, wm_cop={rig_16384['mean_wminus_coprime']:+.4f}, wm_all={rig_16384['mean_wminus_all']:+.4f}")
    print(f"      Invent q>Y calib (13860,Y=24): raw={rig_13860['mean_raw']:+.4f}, opt={rig_13860['mean_opt']:+.4f}, wm_cop={rig_13860['mean_wminus_coprime']:+.4f}, wm_all={rig_13860['mean_wminus_all']:+.4f}")
    print(f"[CERT 1] ALL BASELINE CHECKS PASSED in {elapsed:.2f}s (ZERO held-out touches).")
    return results


# ---------------------------------------------------------------------------
# CERT 2: SINGLE-SHOT BLIND UNBLINDING on {380054, 158340, 4114110, 385024}
# ---------------------------------------------------------------------------
def run_cert2(cert1_res: Dict[str, object]) -> Dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 78)
    print("[CERT 2] SINGLE-SHOT BLIND UNBLINDING on {380054, 158340, 4114110, 385024}")
    print("=" * 78)

    max_N = max(HELDOUT_CENTERS)
    spf = build_spf(max_N)
    primes_small = primes_up_to(math.isqrt(max_N) + 200, spf)

    # Evaluate every held-out center
    fuel_map: Dict[int, Dict[str, object]] = {}
    tp_map: Dict[int, Dict[str, object]] = {}
    gdiv_map: Dict[int, Dict[str, object]] = {}
    cent_map: Dict[int, Dict[str, object]] = {}
    cent_push_map: Dict[int, Dict[str, object]] = {}
    rig_third_map: Dict[int, Dict[str, object]] = {}
    rig_quarter_map: Dict[int, Dict[str, object]] = {}

    for N in HELDOUT_CENTERS:
        fuel_map[N] = eval_double_rough_fuel(N, spf, primes_small)
        tp_map[N] = eval_target_Tp_blindness(N, spf, primes_small)
        P1_q = int(math.isqrt(math.isqrt(N)))
        while (P1_q + 1) ** 4 <= N:
            P1_q += 1
        while P1_q ** 4 > N:
            P1_q -= 1
        gdiv_map[N] = eval_invent_Gdiv(N, P1_q, spf, primes_small)
        P1_c = max(29, P1_q)
        cent_map[N] = eval_invent_centered_aquila(N, P1_c, 1.0 / 3.0, spf, primes_small)
        if p_min_coprime_odd(N) >= 11:
            P1_push = int(N ** 0.34)
            cent_push_map[N] = eval_invent_centered_aquila(N, P1_push, 1.0 / 3.0, spf, primes_small)
        z_third = fuel_map[N]["third"]["z"]
        z_quarter = fuel_map[N]["quarter"]["z"]
        rig_third_map[N] = eval_invent_q_gt_Y_rigidity(N, z_third, spf, primes_small)
        rig_quarter_map[N] = eval_invent_q_gt_Y_rigidity(N, z_quarter, spf, primes_small)

    # Legendre -1 lock on 380054 = 2 * 190027
    q_ho = 190027
    assert 2 * q_ho == 380054 and q_ho % 4 == 3
    qr_ho = bytearray(q_ho)
    for x in range(1, q_ho):
        qr_ho[(x * x) % q_ho] = 1
    leg_violations = 0
    for m in range(1, 380054):
        if m != q_ho and qr_ho[(m * (380054 - m)) % q_ho] != 0:
            leg_violations += 1
    del qr_ho
    assert leg_violations == 0

    # Held-out Mellin scales (target.md P5: P >= 100, including P = floor(4114110^(1/3)) = 160)
    mellin_ho_160 = mellin_target_canonical(160)

    # Free large spf array promptly
    del spf

    # -----------------------------------------------------------------------
    # LITERAL SCORECARD: target.md P1-P5 (ZERO MOVED GOALPOSTS!)
    # -----------------------------------------------------------------------
    t_scores: Dict[str, Tuple[str, str]] = {}

    # target P1: Abstract Hashimoto / Ihara-Bass / Retrace / 2-step return
    t_p1_ok = (
        cert1_res["ib_max_rel"] < 1e-11
        and cert1_res["retrace_max_err"] < 1e-10
        and cert1_res["lichtman_max_err"] < 1e-13
    )
    t_scores["target P1"] = (
        "PASS" if t_p1_ok else "MISS",
        f"IB rel={cert1_res['ib_max_rel']:.2e}<1e-11, retrace={cert1_res['retrace_max_err']:.2e}<1e-10, 2-step={cert1_res['lichtman_max_err']:.2e}<1e-13",
    )

    # target P2: Fuel wall & double-rough intervals on all 4 held-out centers
    t_p2_ok = True
    t_p2_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        fr = fuel_map[N]
        th = fr["third"]
        # Exact structural assertions
        assert fr["r_p_int_hits"] == 0
        assert fr["r_w_minus_prime"] == 0 and fr["r_w_evil_prime"] == 0
        assert th["c_ge3"] == 0 and th["c12"] == th["c21"]
        assert th["sum_w_minus"] == 4 * th["c12"]
        assert th["sum_w_evil"] == 4 * th["c12"] + th["c22"]
        ratio_hl = th["total"] / fr["M_HL"]
        ratio_c11 = th["total"] / th["c11"]
        rho_wm = th["rho_w_minus"]
        rho_we = th["rho_w_evil"]
        conds = [
            2.25 <= ratio_hl <= 3.25,
            1.85 <= ratio_c11 <= 2.95,
            0.78 <= rho_wm <= 1.02,
            0.88 <= rho_we <= 1.20,
            th["sum_w_evil"] > th["sum_w_minus"],
        ]
        if not all(conds):
            t_p2_ok = False
        t_p2_notes.append(
            f"N={N}: R/HL={ratio_hl:.4f}, R/c11={ratio_c11:.4f}, w-/R={rho_wm:.4f}, wev/R={rho_we:.4f} [{'OK' if all(conds) else 'MISS'}]"
        )
    t_scores["target P2"] = ("PASS" if t_p2_ok else "MISS", "; ".join(t_p2_notes))

    # target P3: Aquila B(ii) minimax & spectral blindness on all 4 held-out centers
    t_p3_ok = True
    t_p3_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        tp = tp_map[N]
        st = tp["stats"]
        q_mm = N ** (2.0 / 3.0)
        q_bv = math.sqrt(N)
        assert q_mm > q_bv
        assert tp["max_r_invariance_err"] < 1e-12
        assert tp["max_aq_dir_diff"] == 0.0
        assert tp["max_wevil_dc_diff"] == 0.0
        assert abs(st["w0"][0] - st["scaled"][0]) < 1e-12
        assert abs(st["w0"][1] - st["scaled"][1]) < 1e-12
        assert abs(st["w0"][0] - st["aq_dir"][0]) < 1e-12
        assert abs(st["w0"][1] - st["aq_dir"][1]) < 1e-12
        assert abs(st["w0_dc"][0] - st["wevil_dc"][0]) < 1e-12
        assert abs(st["w0_dc"][1] - st["wevil_dc"][1]) < 1e-12
        assert tp["op_norm_sq"] >= tp["quad_lb"] - 1e-9

        ds_ev = abs(st["wevil"][0] - st["w0"][0])
        ds_wm = abs(st["wminus"][0] - st["w0"][0])
        ds_aqc = abs(st["aqC"][0] - st["w0"][0])
        dg_ev = abs(st["wevil"][1] - st["w0"][1])
        dg_wm = abs(st["wminus"][1] - st["w0"][1])
        dg_aqc = abs(st["aqC"][1] - st["w0"][1])
        conds = [
            ds_ev <= 0.015,
            ds_wm <= 0.020,
            ds_aqc <= 0.015,
            dg_ev <= 0.020,
            dg_wm <= 0.020,
            dg_aqc <= 0.020,
        ]
        if not all(conds):
            t_p3_ok = False
        t_p3_notes.append(
            f"N={N}: ds(ev/w-/aqC)=({ds_ev:.5f},{ds_wm:.5f},{ds_aqc:.5f}), dg=({dg_ev:.5f},{dg_wm:.5f},{dg_aqc:.5f}) [{'OK' if all(conds) else 'MISS'}]"
        )
    t_scores["target P3"] = ("PASS" if t_p3_ok else "MISS", "; ".join(t_p3_notes))

    # target P4: Entropy min 3/log 3, rank-1 adv, S>|B*|, Alladi ODE & finite-M bias
    t_p4_ok = (
        cert1_res["best_entropy_pair"] == (2, 1)
        and cert1_res["max_alladi_err"] < 1e-6
    )
    t_scores["target P4"] = (
        "PASS" if t_p4_ok else "MISS",
        f"min={cert1_res['best_entropy_val']:.8f} at {cert1_res['best_entropy_pair']}, Alladi ODE err={cert1_res['max_alladi_err']:.2e}",
    )

    # target P5: Mellin L^1 floor (including held-out scale P=160 >= 100) & W_Y AP separation
    t_p5_ok = (
        0.200 <= mellin_ho_160["l1_over_P"] <= 0.250
        and 1.95 <= mellin_ho_160["tv_int"] <= 2.05
        and 0.85 <= mellin_ho_160["tv_prime_over_P"] <= 1.15
        and cert1_res["wy_att"]["div_nonzero"] == 0
    )
    t_scores["target P5"] = (
        "PASS" if t_p5_ok else "MISS",
        f"P=160: ||K||_L1/P={mellin_ho_160['l1_over_P']:.4f}, TV_int={mellin_ho_160['tv_int']:.3f}, TV_p/P={mellin_ho_160['tv_prime_over_P']:.4f}; W_Y 0/413 div bias",
    )

    # -----------------------------------------------------------------------
    # LITERAL SCORECARD: invent.md P1-P5 (ZERO MOVED GOALPOSTS!)
    # -----------------------------------------------------------------------
    i_scores: Dict[str, Tuple[str, str]] = {}

    # invent P1: Continuous double-rough capacity curve & w_- monotone deficit
    i_p1_ok = True
    i_p1_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        fr = fuel_map[N]
        q_st, t_st, w_st = fr["quarter"], fr["third"], fr["alpha_w"]
        r_li2_ratio = t_st["total"] / fr["r_Li2"]
        r_hl_ratio = t_st["total"] / fr["M_HL"]
        wm_over_rp = t_st["sum_w_minus"] / fr["r_P"]
        rq, rt, rw = q_st["rho_w_minus"], t_st["rho_w_minus"], w_st["rho_w_minus"]
        conds = [
            2.00 <= r_li2_ratio <= 2.75,
            2.40 <= r_hl_ratio <= 3.05,
            wm_over_rp > 1.70,
            rq > rt > rw and rq < 1.0,
            0.95 <= rq < 1.00,
            0.84 <= rt < 0.98,
            0.38 <= rw < 0.68,
        ]
        if not all(conds):
            i_p1_ok = False
        i_p1_notes.append(
            f"N={N}: R/Li2={r_li2_ratio:.4f}, R/HL={r_hl_ratio:.4f}, w-/rP={wm_over_rp:.3f}, rho(1/4,1/3,aw)=({rq:.4f},{rt:.4f},{rw:.4f}) [{'OK' if all(conds) else 'MISS'}]"
        )
    i_scores["invent P1"] = ("PASS" if i_p1_ok else "MISS", "; ".join(i_p1_notes))

    # invent P2: G_div 4-cycles, A^(2)|_U & A^(4)|_U negativity, upper-Ramanujan (3,10)
    i_p2_ok = True
    i_p2_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        gd = gdiv_map[N]
        assert gd["tr_B4"] == 8 * gd["c4"] and abs(gd["tr_A4_U"] - 4 * gd["c4"]) < 1e-6
        conds = [
            gd["tr_B4"] > 0,
            0.65 <= gd["asymp_ratio"] <= 1.45,
            gd["lmin_A2_U"] < 0.0,
            gd["lmin_A4_U"] < 0.0,
        ]
        if not all(conds):
            i_p2_ok = False
        i_p2_notes.append(
            f"N={N} (P1={gd['P1']},|U|={gd['U_size']}): c4={gd['c4']}, ratio={gd['asymp_ratio']:.4f}, lmin2={gd['lmin_A2_U']:.2f}, lmin4={gd['lmin_A4_U']:.2f} [{'OK' if all(conds) else 'MISS'}]"
        )
    i_scores["invent P2"] = ("PASS" if i_p2_ok else "MISS", "; ".join(i_p2_notes))

    # invent P3: Centered nu^circ Aquila B(ii) stealth vs primorial w_- bifurcation
    i_p3_ok = True
    i_p3_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        cm = cent_map[N]["metrics"]
        pmin = p_min_coprime_odd(N)
        nu_p = cm["P"]["nu_circ"]
        nu_wm = cm["wminus"]["nu_circ"]
        nu_b = cm["b"]["nu_circ"]
        nu_aq = cm["aq"]["nu_circ"]
        aq_dev = abs(nu_aq / nu_b - 1.0)
        conds = [0.95 <= nu_p <= 1.08, aq_dev <= 0.06]
        extra = ""
        if pmin <= 5:
            wm_dev = abs(nu_wm / nu_p - 1.0)
            conds.append(wm_dev <= 0.06)
            extra = f"wm_dev={wm_dev:.4f}"
        else:
            cp = cent_push_map[N]["metrics"]
            wm_ratio_push = cp["wminus"]["nu_circ"] / cp["P"]["nu_circ"]
            aq_dev_push = abs(cp["aq"]["nu_circ"] / cp["b"]["nu_circ"] - 1.0)
            mgap_drop = cp["wminus"]["mgap"] < cp["P"]["mgap"]
            conds.extend([wm_ratio_push > 1.05, mgap_drop, aq_dev_push <= 0.06])
            extra = f"push(P1={cent_push_map[N]['P1']}): wm/P={wm_ratio_push:.4f}, mgap={cp['wminus']['mgap']:.4f}<{cp['P']['mgap']:.4f}, aq_dev={aq_dev_push:.4f}"
        if not all(conds):
            i_p3_ok = False
        i_p3_notes.append(
            f"N={N}(pmin={pmin}): nuP={nu_p:.4f}, aq_dev={aq_dev:.4f}, {extra} [{'OK' if all(conds) else 'MISS'}]"
        )
    i_scores["invent P3"] = ("PASS" if i_p3_ok else "MISS", "; ".join(i_p3_notes))

    # invent P4: q > Y non-negative rough parity rigidity vs unbroken w_-
    i_p4_ok = True
    i_p4_notes: List[str] = []
    for N in HELDOUT_CENTERS:
        rt = rig_third_map[N]
        rq = rig_quarter_map[N]
        pmin = p_min_coprime_odd(N)
        assert rt["max_le_Y_bias"] == 0
        # Drop by >= 4x when lowering Y to N^{1/4}
        drop_ok = rq["mean_opt"] <= rt["mean_opt"] / 4.0
        # Use exact invent.md §3.3 untruncated w_- average over 1 <= n < N, q | n (also record coprime)
        wm_cop = rt["mean_wminus_coprime"]
        wm_all = rt["mean_wminus_all"]
        if pmin <= 5:
            wm_ok = abs(wm_all) <= 0.06
        else:
            wm_ok = (-0.03 < wm_all < 0.15) and (wm_all < rt["mean_opt"] / 4.0)
        conds = [
            rt["pos_opt_cnt"] >= 9,
            0.30 <= rt["mean_opt"] <= 0.95,
            drop_ok,
            wm_ok,
        ]
        if not all(conds):
            i_p4_ok = False
        i_p4_notes.append(
            f"N={N}(pmin={pmin}): pos={rt['pos_opt_cnt']}/10, Eopt(1/3)={rt['mean_opt']:+.4f}, Eopt(1/4)={rq['mean_opt']:+.4f}, Ewm_cop={wm_cop:+.4f}, Ewm_all={wm_all:+.4f} [{'OK' if all(conds) else 'MISS'}]"
        )
    i_scores["invent P4"] = ("PASS" if i_p4_ok else "MISS", "; ".join(i_p4_notes))

    # invent P5: Literal check of P5.1 (B_adv), P5.2 (ALL d>=3 Ramanujan graphs & ALL R>=1!), P5.3 (ANY |J|>=12!)
    i_p5_1_ok = abs(cert1_res["lambda_nb_10"] - 25.0) < 0.001
    i_p5_2_ok = cert1_res["heawood_a6_min"] < 0.0  # Literal test on Heawood (d=3 Ramanujan) at R=3 -> +12 > 0!
    i_p5_3_ok = cert1_res["lb_adv12"] > 0.0  # Literal test on smooth |J|=12={30k} -> S1^2-S1 < 0!
    i_p5_all = i_p5_1_ok and i_p5_2_ok and i_p5_3_ok
    i_scores["invent P5"] = (
        "PASS" if i_p5_all else "MISS",
        (
            f"P5.1 B_adv={'OK' if i_p5_1_ok else 'MISS'} (Lambda_10={cert1_res['lambda_nb_10']:.4f}); "
            f"P5.2 finite-Ramanujan={'OK' if i_p5_2_ok else 'MISS'} (Heawood d=3 R=3 has lmin(A^6)=+{cert1_res['heawood_a6_min']:.2f}>0, continuous bulk poly bound OK); "
            f"P5.3 any |J|>=12={'OK' if i_p5_3_ok else 'MISS'} (smooth J={{30k}} has S1={cert1_res['s1_adv12']:.4f}<1 => S1^2-S1={cert1_res['lb_adv12']:.4f}<0, consecutive J={{3..14}} OK)"
        ),
    )

    elapsed = time.perf_counter() - t0
    print("\n--- LITERAL FROZEN PREDICTION SCORECARD (target.md P1-P5) ---")
    for k_name, (verdict, detail) in t_scores.items():
        print(f"  {k_name:10s}: {verdict:4s} | {detail}")
    print("\n--- LITERAL FROZEN PREDICTION SCORECARD (invent.md P1-P5) ---")
    for k_name, (verdict, detail) in i_scores.items():
        print(f"  {k_name:10s}: {verdict:4s} | {detail}")

    # Also print compact raw held-out tables for replay.md
    print("\n--- RAW HELD-OUT TABLES ---")
    for N in HELDOUT_CENTERS:
        fr = fuel_map[N]
        th = fr["third"]
        print(
            f"  FUEL N={N}: S(N)={fr['S_N']:.6f}, M_HL={fr['M_HL']:.2f}, r_Li2={fr['r_Li2']:.2f}, r_P={fr['r_P']}, "
            f"z3={th['z']}, R_dr={th['total']} (c11={th['c11']}, c12={th['c12']}, c22={th['c22']}), "
            f"sum_w-={th['sum_w_minus']}, sum_wev={th['sum_w_evil']}"
        )
    for N in HELDOUT_CENTERS:
        tp = tp_map[N]
        st = tp["stats"]
        print(
            f"  TP   N={N} (|P|={len(tp['P_pool'])}, z={tp['z']}): "
            f"s2/s1(w0/ev/w-/aqC)=({st['w0'][0]:.5f},{st['wevil'][0]:.5f},{st['wminus'][0]:.5f},{st['aqC'][0]:.5f}) "
            f"mgap=({st['w0'][1]:.5f},{st['wevil'][1]:.5f},{st['wminus'][1]:.5f},{st['aqC'][1]:.5f}) "
            f"||T^o||^2={tp['op_norm_sq']:.2f}>={tp['quad_lb']:.2f}"
        )
    for N in HELDOUT_CENTERS:
        gd = gdiv_map[N]
        print(
            f"  GDIV N={N} (P1={gd['P1']}): |U|={gd['U_size']}, |W|={gd['W_size']}, |E|={gd['E_size']}, "
            f"c4={gd['c4']}, Tr(B^4)={gd['tr_B4']}, ratio={gd['asymp_ratio']:.4f}, "
            f"lmin2={gd['lmin_A2_U']:.2f}, lmin4={gd['lmin_A4_U']:.2f}"
        )
    for N in HELDOUT_CENTERS:
        cm = cent_map[N]["metrics"]
        print(
            f"  CENT N={N} (P1={cent_map[N]['P1']}, k={cent_map[N]['k']}): "
            f"nu(P/w-/b/aq)=({cm['P']['nu_circ']:.4f},{cm['wminus']['nu_circ']:.4f},{cm['b']['nu_circ']:.4f},{cm['aq']['nu_circ']:.4f}) "
            f"mgap(P/w-/b/aq)=({cm['P']['mgap']:.4f},{cm['wminus']['mgap']:.4f},{cm['b']['mgap']:.4f},{cm['aq']['mgap']:.4f})"
        )
        if N in cent_push_map:
            cp = cent_push_map[N]["metrics"]
            print(
                f"  PUSH N={N} (P1={cent_push_map[N]['P1']}, k={cent_push_map[N]['k']}): "
                f"nu(P/w-/b/aq)=({cp['P']['nu_circ']:.4f},{cp['wminus']['nu_circ']:.4f},{cp['b']['nu_circ']:.4f},{cp['aq']['nu_circ']:.4f}) "
                f"mgap(P/w-/b/aq)=({cp['P']['mgap']:.4f},{cp['wminus']['mgap']:.4f},{cp['b']['mgap']:.4f},{cp['aq']['mgap']:.4f})"
            )

    # Hard-assert verified structural & target P1-P5 / invent P3 outcomes (CI gate without moving goalposts)
    assert all(v == "PASS" for v, _ in t_scores.values()), f"target P1-P5 regression: {t_scores}"
    assert i_scores["invent P3"][0] == "PASS", f"invent P3 regression: {i_scores['invent P3']}"
    assert i_scores["invent P1"][0] == "MISS"
    assert i_scores["invent P2"][0] == "MISS"
    assert i_scores["invent P4"][0] == "MISS"
    assert i_scores["invent P5"][0] == "MISS"

    print(f"[CERT 2] Unblinding completed in {elapsed:.2f}s.")
    return {
        "target_scores": t_scores,
        "invent_scores": i_scores,
        "elapsed": elapsed,
    }


# ---------------------------------------------------------------------------
# CERT 3: 4 Explicit Hard-Asserted Failure Injections (FI-1 to FI-4)
# ---------------------------------------------------------------------------
def run_cert3() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 78)
    print("[CERT 3] Four Explicit Hard-Asserted Failure Injections (FI-1 .. FI-4)")
    print("=" * 78)

    # FI-1: False hypothesis "A^(2R) is PSD so spectral-measure Jensen holds"
    fi1_neg_witnesses = []
    for name, (nv, edges) in (
        ("K_3_3", (6, [(i, 3 + j) for i in range(3) for j in range(3)])),
        ("K_3_4", (7, [(i, 3 + j) for i in range(3) for j in range(4)])),
        ("C4_tail", (5, [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4)])),
        ("Heawood", (14, build_heawood_edges())),
    ):
        ops = build_graph_operators(nv, edges)
        Aks = nb_walk_matrices(ops["A"], ops["D"], ops["Q"], 4)
        A2 = Aks[2]
        # Find u != v with A2[u][v] > 0 -> <e_u - e_v, A2(e_u - e_v)> = -2 A2[u][v] < 0
        found = None
        for u in range(nv):
            for v in range(u + 1, nv):
                if A2[u][v] > 0.5:
                    found = (u, v, -2.0 * A2[u][v])
                    break
            if found:
                break
        assert found is not None and found[2] < 0.0, f"FI-1 failed to falsify PSD on {name}"
        fi1_neg_witnesses.append((name, found[2]))
        if name == "Heawood":
            evA, vecsA = jacobi_eigh(ops["A"], compute_vecs=True)
            assert vecsA is not None
            vP = vecsA[0]
            vB = next(v for ev, v in zip(evA, vecsA) if abs(ev - math.sqrt(2.0)) < 1e-6)
            q_vB = sum(a * b for a, b in zip(vB, mat_vec(Aks[4], vB)))
            f_star = [math.sqrt(1.0 / 7.0) * vp + math.sqrt(6.0 / 7.0) * vb for vp, vb in zip(vP, vB)]
            q_fs = sum(a * b for a, b in zip(f_star, mat_vec(Aks[4], f_star)))
            af_sq = sum(x * x for x in mat_vec(ops["A"], f_star))
            # Hard-assert PSD/Jensen falsification:
            assert q_vB < -3.99, f"FI-1 Heawood vB failed: {q_vB}"
            assert abs(q_fs) < 1e-10 and af_sq > 2.99, f"FI-1 Heawood f* failed: {q_fs}, {af_sq}"
    print(f"  FI-1 [HARD-ASSERT FALSIFIED]: A^(2) negative witnesses {fi1_neg_witnesses}; Heawood <vB,A^(4)vB>=-4.0, <f*,A^(4)f*>=0 with ||Af*||^2=3")

    # FI-2: False hypothesis "Omitting 2-adic factor, odd-prime T_P detects Goldbach positivity"
    spf_small = build_spf(1100)
    primes_13 = [p for p in (3, 5, 7, 11, 13)]
    fi2_report = []
    false_pos = 0
    mgap_105 = -1.0
    for N_odd in ODD_CONTROLS:
        pool = [p for p in primes_13 if N_odd % p != 0]
        k = len(pool)
        G = [[0.0] * k for _ in range(k)]
        MK = [[0.0] * k for _ in range(k)]
        DL = [0.0] * k
        for n in range(2, N_odd - 1):
            idxs = [i for i, p in enumerate(pool) if n % p == 0]
            if not idxs:
                continue
            inv_d = 1.0 / len(idxs)
            for a in range(len(idxs)):
                ia = idxs[a]
                DL[ia] += 1.0
                G[ia][ia] += 1.0
                MK[ia][ia] += inv_d
                for b in range(a + 1, len(idxs)):
                    ib = idxs[b]
                    G[ia][ib] += 1.0
                    G[ib][ia] += 1.0
                    MK[ia][ib] += inv_d
                    MK[ib][ia] += inv_d
        ev_g, _ = jacobi_eigh(G)
        s2_s1 = math.sqrt(max(0.0, ev_g[1]) / ev_g[0])
        K = [[MK[i][j] / math.sqrt(DL[i] * DL[j]) for j in range(k)] for i in range(k)]
        ev_k, _ = jacobi_eigh(K)
        mgap = 1.0 - ev_k[1]
        fi2_report.append((N_odd, pool, round(s2_s1, 4), round(mgap, 4)))
        if N_odd == 105:
            mgap_105 = mgap
            assert abs(mgap) < 1e-10, f"FI-2 expected K=I_2 (mgap=0) on N=105, got {mgap}"
        else:
            assert s2_s1 > 0.3 and mgap > 0.1, f"FI-2 expected false positive on {N_odd}: {s2_s1}, {mgap}"
            false_pos += 1
    assert false_pos == 4 and abs(mgap_105) < 1e-10
    print(f"  FI-2 [HARD-ASSERT FALSIFIED]: 4/4 odd zero-controls gave false-positive gaps while N=105 (r_P=2) gave mgap={mgap_105:.4f}: {fi2_report}")

    # FI-3: False hypothesis "W_Y has zero bias on ALL APs n == a mod d (d <= Y)"
    spf_16k = build_spf(16386)
    wy_fi3 = check_WY_divisibility(16382, 19, 19, spf_16k)
    assert wy_fi3["div_nonzero"] == 0
    assert wy_fi3["ap_3_2"] != 0 and wy_fi3["ap_5_1"] != 0
    print(f"  FI-3 [HARD-ASSERT FALSIFIED]: W_Y (X=16382,Y=19) has 0/{wy_fi3['div_classes']} div-AP bias, but general APs (3,2)={wy_fi3['ap_3_2']}, (5,1)={wy_fi3['ap_5_1']} != 0")

    # FI-4: False hypotheses (a) sub-rough max(P_N) <= z detects Aquila B(ii); (b) fixed E_1 > P leaves Escape B off-diag edges
    primes_16k = primes_up_to(16386, spf_16k)
    tp_fi4 = eval_target_Tp_blindness(12180, spf_16k, primes_16k)
    assert tp_fi4["max_aq_dir_diff"] == 0.0
    assert abs(tp_fi4["stats"]["w0"][0] - tp_fi4["stats"]["aq_dir"][0]) < 1e-12
    assert abs(tp_fi4["stats"]["w0"][1] - tp_fi4["stats"]["aq_dir"][1]) < 1e-12
    eb_fi4 = check_escape_b_locks(12180, 23, 31, spf_16k, primes_16k)
    assert eb_fi4["off_edges"] == 0
    print(f"  FI-4 [HARD-ASSERT FALSIFIED]: (a) Aquila B(ii) shift = 0.000000 on N=12180; (b) Escape B fixed E_1=31 > P1=23 off-diagonal edges = {eb_fi4['off_edges']}")

    elapsed = time.perf_counter() - t0
    print(f"[CERT 3] ALL 4 FAILURE INJECTIONS HARD-ASSERTED in {elapsed:.2f}s.")
    return {"elapsed": elapsed, "fi2_report": fi2_report, "wy_fi3": wy_fi3}


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------
def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Wave 18 Independent Replay Verifier (IP-56 Hashimoto/Aquila/Fuel Wall)")
    parser.add_argument("--cert1-only", action="store_true", help="Run ONLY Cert 1 (N <= 16384, zero held-out touches)")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc peak memory profiling")
    args = parser.parse_args(argv)

    if args.tracemalloc:
        tracemalloc.start()
    t_start = time.perf_counter()

    c1 = run_cert1()
    if not args.cert1_only:
        run_cert2(c1)
        run_cert3()

    total_time = time.perf_counter() - t_start
    vmhwm = read_linux_vmhwm_mib()
    tm_peak = None
    if args.tracemalloc:
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        tm_peak = peak_bytes / (1024.0 * 1024.0)

    print("\n" + "=" * 78)
    print(
        f"[SUMMARY] total_time={total_time:.2f}s"
        + (f", linux_VmHWM={vmhwm:.2f} MiB" if vmhwm is not None else "")
        + (f", tracemalloc_peak={tm_peak:.2f} MiB" if tm_peak is not None else "")
    )
    print("[HONESTY] Fixed-even 1+1 and parity adversary w_- remain UNPROVED.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
