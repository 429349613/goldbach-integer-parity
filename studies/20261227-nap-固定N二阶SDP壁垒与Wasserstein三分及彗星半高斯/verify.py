#!/usr/bin/env python3
"""
SV-106 Standalone Offline Verification Suite (Pure Python 3 Stdlib, Deterministic)

Covers all audited theorems and hostile-audit repairs across both parts:
  Part I -- Fixed-N Lasserre/Shor SDP Hierarchy & Boolean-Fourier Complexity Barrier
    (1.1) Unlifted Lasserre-t Disjoint-K2 collapse, exact 3x3 Shor minor & SOS_2,
          explicit N=12 measure check, and N=60 148x148 reduced M_2 unshifted Cholesky.
    (1.2) Lifted quadratic-AP Shor SDP on N=60 (Q=7, 11, 13): 5D LP optimal-face diagnosis,
          ZERO-FLOAT exact Fraction LDL^T certificates (Q=11: SDP_1^quad >= 8.890265 vs
          LP_1 = 34/5; Q=13: Farkas SOS 0 <= -49991/50000 < 0) & 5-line exact RLT proof.
    (1.3) Schur-complement Sigma = D* - H interior PSD + RLT survival at Q = floor(sqrt(N))
          for N in {210, 420, 1000, 2310, 4096} (no 0/1 sol via lcm(q-1) > |P|), plus
          midpoint-prime repair (N in {214, 422, 1018}, D_{N/2,N/2}=0), non-automatic RLT
          witness (N=422, d0=0.62), and full GRH variance budget including q | N.
    (1.4) Selberg-LP roughness phase window (z > N^0.457212 vs z <= N^0.280438), 7-term
          non-E0 identity, EXACT-Q feasible maximum at N=4096, z=8 (-48/361 < 0, INFEAS!),
          doubly-rough A_dark^bal, S_global^(12), and punctured Lock_M (N=2038).
    (1.5) Real-valued antipodal Walsh identity r_F(2^m) = 2^{m-1} Stab_{-1}(f) (m >= 3),
          exhaustive N=64 odd white-noise check, e^{2 eps^2} tail factor, and N=4096 Stab_rho.
    (1.6) Low-rank+sparse barrier, exact f_flip variance/SNR, 5-line iterated rounding,
          rank-2 zero-diag symmetric spike realization, degree-4/6 tensor reflection bounds,
          repaired Hoeffding t = 4*sqrt(u log N), and GB_N ANF / C_1(N/2 in P)=1 / sqrt(u/6).

  Part II -- Wasserstein-W_1 Trichotomy, Speicher Free Cumulants & Comet Half-Gaussian
    (2.1) Three-regime Wasserstein-W_1 trichotomy: d_max Buchstab-Stirling (1.57423558/L)
          & Cofactor-Foata 1/L; d_l1 Foata swap exact W1_l1(w_-) == 1 (S_2..S_6 + Dinic
          L=2..18), explicit 3/L dual, upward drift of (L/2)W1_l1 (2.00->2.34); d_Omega
          Stirling-Foata L/2 & theta=1/2 Escape Paradox (1.5729->1.0118, MIN_TV@opt
          2->5.6112, non-unique L=10 face, 0<=f<=2 box collapse, theta=3/4 divergence).
    (2.2) Full NC(2..8) Kreweras-Mobius inversion & exact-Q Lasserre polytope volumes
          (Hankel kappa=(1,0,1/2,11/15) vs Toeplitz (1,2/3,2)); bipartite-block Hankel
          spectra ([0,512] & [50000,50384]); repaired fixed-Q bias on rho_ref (N=92378).
    (2.3) 4,723 exact-Q HL4 Euler-pole checks (q<=37, all residues), Perron Richardson
          extrapolation -> ln(q)/q, and 145,001-even Goldbach Comet census ([10k, 300k])
          with N mod 210 < 0.5-sigma collapse, 13.1x Mod-15 QR swing, and repaired kurtosis
          split (51.0% heteroscedasticity + 53.6% variance-Chebyshev coupling).

Honest Goal Verdict:
  Fixed-even integer binary Goldbach (1+1) remains OPEN (0% parity elimination).

Author: nap
Date:   2026-12-27
Run:    py -3 -E -S -B -X utf8 verify.py
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction
import itertools
import math
from operator import mul
import random
import time

if not __debug__:
    raise RuntimeError("Run without -O so all verification assertions execute.")

ZERO = Fraction(0)
ONE = Fraction(1)
PI2_CONST = 0.6601618158468695739278121100145557784326
EULER_GAMMA = 0.577215664901532860606512090082402431
FACT = [math.factorial(i) for i in range(25)]

TARGET_NS = [60, 210, 420, 1000, 2310, 4096]
DYADIC_NS = [8, 64, 256, 1024, 4096]

GL8_X = (
    -0.96028985649753623168,
    -0.79666647741362673959,
    -0.52553240991632898582,
    -0.18343464249564980494,
    0.18343464249564980494,
    0.52553240991632898582,
    0.79666647741362673959,
    0.96028985649753623168,
)
GL8_W = (
    0.10122853629037625915,
    0.22238103445337447054,
    0.31370664587788728734,
    0.36268378337836198297,
    0.36268378337836198297,
    0.31370664587788728734,
    0.22238103445337447054,
    0.10122853629037625915,
)


# =============================================================================
# SHARED ARITHMETIC, LINEAR ALGEBRA, SPECTRAL & LP PRIMITIVES
# =============================================================================

def sieve_spf(limit):
    spf = [0] * (limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
    is_p = [i >= 2 and spf[i] == i for i in range(limit + 1)]
    lam = [0] * (limit + 1)
    lam[1] = 1
    for i in range(2, limit + 1):
        lam[i] = -lam[i // spf[i]]
    return primes, spf, is_p, lam


def sieve_bytes(limit):
    sv = bytearray(b"\x01") * (limit + 1)
    sv[0] = sv[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if sv[i]:
            sv[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return sv, [i for i in range(2, limit + 1) if sv[i]]


def is_sqfree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def totient(n):
    res, t, d = n, n, 2
    while d * d <= t:
        if t % d == 0:
            while t % d == 0:
                t //= d
            res = (res // d) * (d - 1)
        d += 1
    if t > 1:
        res = (res // t) * (t - 1)
    return res


def prime_factors_distinct(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        res.append(p)
        while n % p == 0:
            n //= p
    return res


def goldbach_instance(N, Q, is_p):
    primes = [p for p in range(2, N) if is_p[p]]
    idx = {p: i for i, p in enumerate(primes)}
    pairs = [(idx[p], idx[N - p]) for p in primes if p < N - p and is_p[N - p]]
    mid = idx[N // 2] if is_p[N // 2] else None
    mods = [d for d in range(2, Q + 1) if math.gcd(d, N) == 1 and is_sqfree(d)]
    A_int = [
        [(totient(d) if (N - p) % d == 0 else 0) - (1 if math.gcd(p, d) == 1 else 0) for p in primes]
        for d in mods
    ]
    return primes, idx, pairs, mid, mods, A_int


def rat_nullspace(B_int):
    m, n = len(B_int), len(B_int[0])
    M = [[Fraction(v) for v in row] for row in B_int]
    pivs = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n)]
        pivs.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivs}
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        v = [ZERO] * n
        v[fc] = ONE
        for rr, pc in pivs:
            v[pc] = -M[rr][fc]
        assert all(sum(B_int[row][j] * v[j] for j in range(n)) == 0 for row in range(m))
        basis.append(v)
    return basis


def rat_ldlt(M):
    n = len(M)
    L = [[ZERO] * n for _ in range(n)]
    D = [ZERO] * n
    for i in range(n):
        L[i][i] = ONE
        for j in range(i):
            s = sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = (M[i][j] - s) / D[j]
        D[i] = M[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        if D[i] <= 0:
            return False, D[: i + 1]
    return True, D


def dense_cholesky(M):
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    min_piv = float("inf")
    for i in range(n):
        Li = L[i]
        Mi = M[i]
        for j in range(i):
            Lj = L[j]
            Li[j] = (Mi[j] - sum(map(mul, Li[:j], Lj[:j]))) / Lj[j]
        val = Mi[i] - sum(v * v for v in Li[:i])
        if val < min_piv:
            min_piv = val
        if val <= 0.0:
            return False, min_piv, float("inf")
        Li[i] = math.sqrt(val)
    max_err = 0.0
    for i in range(n):
        Li = L[i]
        Mi = M[i]
        for j in range(i + 1):
            err = abs(sum(map(mul, Li[: j + 1], L[j][: j + 1])) - Mi[j])
            if err > max_err:
                max_err = err
    return True, min_piv, max_err


def solve_linear_float(M, rhs):
    k = len(M)
    aug = [list(M[i]) + [rhs[i]] for i in range(k)]
    for c in range(k):
        piv = max(range(c, k), key=lambda r: abs(aug[r][c]))
        if abs(aug[piv][c]) < 1e-14:
            raise ValueError("Singular matrix")
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        rc = aug[c]
        for j in range(c, k + 1):
            rc[j] /= pv
        for r in range(k):
            if r != c and aug[r][c] != 0.0:
                f = aug[r][c]
                rr = aug[r]
                for j in range(c, k + 1):
                    rr[j] -= f * rc[j]
    return [aug[i][k] for i in range(k)]


def inv_matrix_float(M):
    k = len(M)
    cols = [solve_linear_float(M, [1.0 if i == j else 0.0 for i in range(k)]) for j in range(k)]
    return [[cols[j][i] for j in range(k)] for i in range(k)]


def matmul_float(A, B):
    Bt = list(zip(*B))
    return [[sum(map(mul, row, col)) for col in Bt] for row in A]


def householder_eigh_sym(A):
    """Exact real symmetric eigendecomposition (eigs, V) via Householder tred2 + QL tqli."""
    n = len(A)
    Z = [row[:] for row in A]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = 0.0
        if l > 0:
            Zi = Z[i]
            for k in range(l + 1):
                scale += abs(Zi[k])
            if scale == 0.0:
                e[i] = Zi[l]
            else:
                inv_s = 1.0 / scale
                for k in range(l + 1):
                    v = Zi[k] * inv_s
                    Zi[k] = v
                    h += v * v
                f = Zi[l]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                Zi[l] = f - g
                f = 0.0
                Zi_sl = Zi[: l + 1]
                inv_h = 1.0 / h
                for j in range(l + 1):
                    Zj = Z[j]
                    Zj[i] = Zi[j] * inv_h
                    g = sum(map(mul, Zj[: j + 1], Zi_sl[: j + 1]))
                    for k in range(j + 1, l + 1):
                        g += Z[k][j] * Zi[k]
                    ej = g * inv_h
                    e[j] = ej
                    f += ej * Zi[j]
                hh = f / (h + h)
                for j in range(l + 1):
                    fj = Zi[j]
                    gj = e[j] - hh * fj
                    e[j] = gj
                    Zj = Z[j]
                    for k in range(j + 1):
                        Zj[k] -= fj * e[k] + gj * Zi[k]
        else:
            e[i] = Z[i][l]
        d[i] = h
    d[0] = 0.0
    e[0] = 0.0
    for i in range(n):
        l = i
        if d[i] != 0.0:
            Zi = Z[i]
            Zi_sl = Zi[:l]
            for j in range(l):
                g = sum(Zi[k] * Z[k][j] for k in range(l))
                for k in range(l):
                    Z[k][j] -= g * Z[k][i]
        d[i] = Z[i][i]
        Z[i][i] = 1.0
        for j in range(l):
            Z[j][i] = Z[i][j] = 0.0
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0
    sc = max(abs(x) for x in d) + max(abs(x) for x in e) + 1.0
    for l in range(n):
        while True:
            m = l
            while m < n - 1:
                if abs(e[m]) <= 1e-13 * (abs(d[m]) + abs(d[m + 1]) + 1e-12 * sc):
                    e[m] = 0.0
                    break
                m += 1
            if m == l:
                break
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                for k in range(n):
                    Zk = Z[k]
                    f = Zk[i + 1]
                    Zk[i + 1] = s * Zk[i] + c * f
                    Zk[i] = c * Zk[i] - s * f
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return d, Z


def householder_eigs_sym(A):
    """Real symmetric eigenvalues via Householder tridiagonalization + QL."""
    n = len(A)
    M = [row[:] for row in A]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = 0.0
        if l > 0:
            Mi = M[i]
            for k in range(l + 1):
                scale += abs(Mi[k])
            if scale == 0.0:
                e[i] = Mi[l]
            else:
                inv_s = 1.0 / scale
                for k in range(l + 1):
                    v = Mi[k] * inv_s
                    Mi[k] = v
                    h += v * v
                f = Mi[l]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                Mi[l] = f - g
                f = 0.0
                Mi_sl = Mi[: l + 1]
                inv_h = 1.0 / h
                for j in range(l + 1):
                    ej = sum(map(mul, M[j][: l + 1], Mi_sl)) * inv_h
                    e[j] = ej
                    f += ej * Mi[j]
                hh = f / (h + h)
                for j in range(l + 1):
                    e[j] -= hh * Mi[j]
                for j in range(l + 1):
                    fj, gj, Mj = Mi[j], e[j], M[j]
                    for k in range(j + 1):
                        val = Mj[k] - (fj * e[k] + gj * Mi[k])
                        Mj[k] = val
                        M[k][j] = val
        else:
            e[i] = M[i][l]
        d[i] = h
    for i in range(n):
        d[i] = M[i][i]
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0
    sc = max(abs(x) for x in d) + max(abs(x) for x in e) + 1.0
    for l in range(n):
        while True:
            m = l
            while m < n - 1:
                if abs(e[m]) <= 1e-14 * (abs(d[m]) + abs(d[m + 1]) + 1e-12 * sc):
                    e[m] = 0.0
                    break
                m += 1
            if m == l:
                break
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    d.sort(reverse=True)
    return d


def bipartite_hankel_eigs(ft, M):
    """Exploit exact bipartiteness H_M = [[0, B], [B^T, 0]] when 2 | Q (ft[even] == 0)."""
    assert all(abs(ft[2 * k]) < 1e-15 for k in range(M))
    ne = (M + 1) // 2
    no = M // 2
    B = [[ft[2 * i + (2 * j + 1)] for j in range(no)] for i in range(ne)]
    Bt = list(zip(*B))
    G = [[0.0] * no for _ in range(no)]
    for i in range(no):
        Bi = Bt[i]
        Gi = G[i]
        for j in range(i, no):
            s = sum(map(mul, Bi, Bt[j]))
            Gi[j] = G[j][i] = s
    lam_G = householder_eigs_sym(G)
    svals = [math.sqrt(max(0.0, v)) for v in lam_G]
    eigs = svals + ([0.0] * (ne - no)) + [-v for v in reversed(svals)]
    eigs.sort(reverse=True)
    return eigs


def orthonormal_basis_from_rat(basis_rat):
    Qcols = []
    for vr in basis_rat:
        v = [float(x) for x in vr]
        for q in Qcols:
            dot = sum(map(mul, v, q))
            v = [a - dot * b for a, b in zip(v, q)]
        nrm = math.sqrt(sum(x * x for x in v))
        Qcols.append([x / nrm for x in v])
    n = len(basis_rat[0])
    return [[Qcols[c][r] for c in range(len(Qcols))] for r in range(n)]


def walsh_hadamard(vec):
    a = [float(x) for x in vec]
    n = len(a)
    size = 1
    while size < n:
        step = size * 2
        for start in range(0, n, step):
            for k in range(size):
                u = a[start + k]
                v = a[start + k + size]
                a[start + k] = u + v
                a[start + k + size] = u - v
        size = step
    inv = 1.0 / n
    return [x * inv for x in a]


def fft_pow2(vec):
    n = len(vec)
    a = [complex(x) for x in vec]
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
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return a


def dft_exact(vec):
    n = len(vec)
    if (n & (n - 1)) == 0:
        return fft_pow2(vec)
    nz = [(idx, val) for idx, val in enumerate(vec) if val != 0.0]
    out = [0.0j] * n
    c0 = -2.0 * math.pi / n
    for k in range(n):
        ck = c0 * k
        s = 0.0j
        for idx, val in nz:
            ang = ck * idx
            s += val * complex(math.cos(ang), math.sin(ang))
        out[k] = s
    return out


# =============================================================================
# PART I: FIXED-N LASSERRE/SHOR SDP HIERARCHY & BOOLEAN-FOURIER COMPLEXITY
# =============================================================================

def verify_part1_sdp_and_boolean(is_p, spf):
    t0 = time.perf_counter()
    print("=" * 84)
    print("PART I: Fixed-N Lasserre/Shor SDP Hierarchy & Boolean-Fourier Complexity Barrier")
    print("=" * 84)

    # --- 1.1 Unlifted Lasserre-t Disjoint-K2 Collapse & N=60 148x148 M_2 Cholesky ---
    for xp, xq in [
        (ONE, ONE), (ZERO, ONE), (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(2, 5), Fraction(3, 7)), (Fraction(3, 4), Fraction(1, 2)),
    ]:
        det3 = xp * xq - xp * (xp * xq) - xq * (xp * xq)
        assert det3 == xp * xq * (1 - xp - xq)
        assert (1 - xp - xq) ** 2 + (xp - xp * xp) + (xq - xq * xq) - 2 * xp * xq == 1 - xp - xq
    assert ONE * ONE * (1 - ONE - ONE) == Fraction(-1)

    # Explicit 2^5 = 32 probability measure check on N = 12
    p12, _, pairs12, mid12, _, _ = goldbach_instance(12, 5, is_p)
    assert p12 == [2, 3, 5, 7, 11] and pairs12 == [(2, 3)] and mid12 is None
    x12 = [Fraction(3, 5), Fraction(4, 5), Fraction(1, 3), Fraction(2, 5), Fraction(1, 2)]
    psum, marg = ZERO, [ZERO] * 5
    for mask in range(32):
        bits = [(mask >> i) & 1 for i in range(5)]
        if bits[2] and bits[3]:
            pm = ZERO
        else:
            pm = ONE
            for i in (0, 1, 4):
                pm *= x12[i] if bits[i] else (1 - x12[i])
            pm *= x12[2] if bits[2] else (x12[3] if bits[3] else (1 - x12[2] - x12[3]))
        assert pm >= 0
        psum += pm
        for i in range(5):
            if bits[i]:
                marg[i] += pm
    assert psum == ONE and marg == x12

    # Full reduced 148x148 Lasserre Level-2 M_2 on N = 60
    p60, idx60, pairs60, mid60, mods13, A13 = goldbach_instance(60, 13, is_p)
    assert len(p60) == 17 and len(pairs60) == 6 and mid60 is None and mods13 == [7, 11, 13]
    n60 = 17
    pof60 = {}
    for i, j in pairs60:
        pof60[i], pof60[j] = j, i
    x60 = [0.42 if i in pof60 else 0.70 for i in range(n60)]
    pfset60 = {frozenset((i, j)) for i, j in pairs60}
    basis2 = [frozenset()] + [frozenset((i,)) for i in range(n60)]
    for i in range(n60):
        for j in range(i + 1, n60):
            fs = frozenset((i, j))
            if fs not in pfset60:
                basis2.append(fs)
    assert len(basis2) == 148

    def mom60(S):
        for i in S:
            j = pof60.get(i)
            if j is not None and j in S:
                return 0.0
        pr = 1.0
        for i in S:
            pr *= x60[i]
        return pr

    M2 = [[0.0] * 148 for _ in range(148)]
    for a in range(148):
        Ba = basis2[a]
        for b in range(a, 148):
            M2[a][b] = M2[b][a] = mom60(Ba | basis2[b])
    ok2, min_piv2, recon2 = dense_cholesky(M2)
    assert ok2 and abs(min_piv2 - 1.342402e-2) < 1e-6 and recon2 < 1e-15
    t_s = time.perf_counter()
    print(f"[1.1 PASS] Unlifted Lasserre-t collapse, SOS_2, N=12 measure, N=60 148x148 M_2: min_piv_sq={min_piv2:.6e}, recon={recon2:.2e} ({t_s-t0:.2f}s)")

    # --- 1.2 Lifted Quadratic-AP Shor SDP on N=60 (Exact Fraction LDL^T & 5D Face Killing) ---
    y7, y11 = Fraction(1, 5), Fraction(2, 15)
    w_red = [ONE - y7 * A13[0][i] - y11 * A13[1][i] for i in range(n60)]
    in_p60 = {i for pr in pairs60 for i in pr}
    dual_lp = (
        sum(min(w_red[i], w_red[j], w_red[i] + w_red[j]) for i, j in pairs60)
        + sum(min(ZERO, w_red[i]) for i in range(n60) if i not in in_p60)
    )
    assert dual_lp == Fraction(34, 5)
    tied5 = [(p60[i], p60[j]) for i, j in pairs60 if w_red[i] == w_red[j]]
    assert len(tied5) == 5
    for p, q in tied5:
        assert A13[0][idx60[p]] == A13[0][idx60[q]] and A13[1][idx60[p]] == A13[1][idx60[q]]
    assert A13[0][idx60[5]] * A13[1][idx60[11]] - A13[0][idx60[11]] * A13[1][idx60[5]] == -45
    # Q=7 exact 0/1 match
    D7 = {13, 17, 19, 23, 29, 53}
    assert len(D7) == 6 and all(p60[i] in D7 or p60[j] in D7 for i, j in pairs60)
    assert sum(A13[0][idx60[p]] for p in D7) == 0

    def run_admm(B0_int, obj_scale=1.0, iters=650):
        dim = n60 + 1
        brat = rat_nullspace(B0_int)
        N0 = orthonormal_basis_from_rat(brat)
        d = len(N0[0])
        N0T = [[N0[r][c] for r in range(dim)] for c in range(d)]
        Z = [[0.0] * dim for _ in range(dim)]
        U = [[0.0] * dim for _ in range(dim)]
        alpha = 1.70
        oma = 1.0 - alpha
        for _ in range(iters):
            A0 = [[Z[r][c] - U[r][c] for c in range(dim)] for r in range(dim)]
            if obj_scale != 0.0:
                inc = 0.5 * obj_scale
                for i in range(1, dim):
                    A0[0][i] += inc
                    A0[i][0] += inc
            X = [list(row) for row in A0]
            X[0][0] = 1.0
            for i in range(1, dim):
                v = (A0[i][i] + A0[0][i] + A0[i][0]) / 3.0
                X[i][i] = X[0][i] = X[i][0] = v
            for i, j in pairs60:
                X[i + 1][j + 1] = X[j + 1][i + 1] = 0.0
            Xh = [[alpha * X[r][c] + oma * Z[r][c] for c in range(dim)] for r in range(dim)]
            XU = [[Xh[r][c] + U[r][c] for c in range(dim)] for r in range(dim)]
            Y = matmul_float(N0T, matmul_float(XU, N0))
            eigs, V = householder_eigh_sym(Y)
            pos_cols = [c for c in range(d) if eigs[c] > 0.0]
            Vt_pos = [[V[r][c] for r in range(d)] for c in pos_cols]
            W_pos = [[sum(map(mul, N0[r], Vc)) for r in range(dim)] for Vc in Vt_pos]
            Z = [[0.0] * dim for _ in range(dim)]
            for idx_p, c in enumerate(pos_cols):
                ec = eigs[c]
                Wc = W_pos[idx_p]
                for r in range(dim):
                    wrc = ec * Wc[r]
                    Zr = Z[r]
                    for s in range(r, dim):
                        Zr[s] += wrc * Wc[s]
            for r in range(dim):
                for s in range(r):
                    Z[r][s] = Z[s][r]
            for r in range(dim):
                Ur, Xhr, Zr = U[r], Xh[r], Z[r]
                for c in range(dim):
                    Ur[c] += Xhr[c] - Zr[c]
        return brat, Z, U

    dim60 = 18
    B0_11 = [[-sum(row)] + row for row in A13[:2]]
    brat11, _, U11 = run_admm(B0_11, obj_scale=1.0, iters=950)
    ok11_r, lb11_r = False, ZERO
    for den in (5000, 2000, 1000, 500):
        eps11 = Fraction(1, den)
        c_r = Fraction(round(-U11[0][0] * 100000), 100000)
        S11 = [[ZERO] * dim60 for _ in range(dim60)]
        S11[0][0] = c_r + eps11
        for i in range(n60):
            ui = Fraction(round(-U11[i + 1][i + 1] * 100000), 100000)
            S11[i + 1][i + 1] = ui + eps11
            S11[0][i + 1] = S11[i + 1][0] = -(ONE + ui) / 2
        for i, j in pairs60:
            v = Fraction(round(-U11[i + 1][j + 1] * 100000), 100000)
            S11[i + 1][j + 1] = S11[j + 1][i + 1] = v
        d11 = len(brat11)
        G11 = [[ZERO] * d11 for _ in range(d11)]
        for a in range(d11):
            va = brat11[a]
            Sva = [sum(S11[i][j] * va[j] for j in range(dim60)) for i in range(dim60)]
            for b in range(a, d11):
                G11[a][b] = G11[b][a] = sum(brat11[b][i] * Sva[i] for i in range(dim60))
        ok11_r, _ = rat_ldlt(G11)
        lb11_r = Fraction(n60) - (c_r + eps11) / (ONE - eps11)
        if ok11_r:
            break
    assert ok11_r and float(lb11_r) > 8.890

    _, Z11_f, _ = run_admm(B0_11, obj_scale=0.0, iters=700)
    eq11_f = max(
        abs(Z11_f[0][0] - 1.0),
        max(abs(Z11_f[i + 1][i + 1] - Z11_f[0][i + 1]) for i in range(n60)),
        max(abs(Z11_f[i + 1][j + 1]) for i, j in pairs60),
    )
    ap11_f = max(abs(sum(B0_11[k][r] * Z11_f[r][c] for r in range(dim60))) for k in range(2) for c in range(dim60))
    assert eq11_f < 2e-6 and ap11_f < 1e-10

    # Q=13: exact rational LDL^T Farkas SOS refutation + 5-line exact RLT proof
    for i, p in enumerate(p60):
        exp_diff = (12 if p == 47 else 0) - (10 if p == 5 else 0) - (1 if p == 11 else 0) + (1 if p == 13 else 0)
        assert A13[2][i] - A13[1][i] == exp_diff
    for na in range(11):
        for nb in range(11):
            a, b = Fraction(na, 10), Fraction(nb, 10)
            assert a + b - 2 * max(ZERO, a + b - 1) <= 1
            assert 144 * a + 100 * b - 240 * min(a, b) >= 4 * min(a, b)

    B0_13 = [[-sum(row)] + row for row in A13]
    brat13, _, U13 = run_admm(B0_13, obj_scale=0.0, iters=450)
    sc13 = -1.0 / (-U13[0][0])
    eps13 = Fraction(1, 100000)
    S13 = [[ZERO] * dim60 for _ in range(dim60)]
    S13[0][0] = Fraction(-1) + eps13
    for i in range(n60):
        ui = Fraction(round(-U13[i + 1][i + 1] * sc13 * 100000), 100000)
        S13[i + 1][i + 1] = ui + eps13
        S13[0][i + 1] = S13[i + 1][0] = -ui / 2
    for i, j in pairs60:
        v = Fraction(round(-U13[i + 1][j + 1] * sc13 * 100000), 100000)
        S13[i + 1][j + 1] = S13[j + 1][i + 1] = v
    d13 = len(brat13)
    G13 = [[ZERO] * d13 for _ in range(d13)]
    for a in range(d13):
        va = brat13[a]
        Sva = [sum(S13[i][j] * va[j] for j in range(dim60)) for i in range(dim60)]
        for b in range(a, d13):
            G13[a][b] = G13[b][a] = sum(brat13[b][i] * Sva[i] for i in range(dim60))
    ok13_r, _ = rat_ldlt(G13)
    rhs13_r = Fraction(-1) + eps13 * (1 + n60)
    assert ok13_r and rhs13_r == Fraction(-49991, 50000) < 0
    t_12 = time.perf_counter()
    print(
        f"[1.2 PASS] N=60 exact-Q LDL^T: Q=7 exact 6; Q=11 LP_1=34/5 (5D face killed) vs SDP_1^quad>={float(lb11_r):.6f} "
        f"(primal eq_err={eq11_f:.2e}); Q=13 Farkas 0<={rhs13_r}<0 + 5-line RLT. ({t_12-t_s:.2f}s)"
    )

    # --- 1.3 Schur-Complement Sigma = D* - H Interior PSD + RLT Survival ---
    configs = [
        (210, 0.62, True), (214, 0.62, True), (420, 0.62, True), (422, 0.62, True),
        (1000, 0.65, True), (1018, 0.62, False), (2310, 0.62, False), (4096, 0.62, False),
    ]
    worst_pq = 0.0
    worst_asig = 0.0
    grh_210 = 0.0
    for N, d0v, check_dense in configs:
        Q = int(math.isqrt(N))
        primes, _, pairs, mid, mods, A_int = goldbach_instance(N, Q, is_p)
        n, m = len(primes), len(mods)
        A = [[float(v) for v in row] for row in A_int]
        free = [i for i in range(n) if i != mid]
        pof = {}
        for i, j in pairs:
            pof[i], pof[j] = j, i
        if N in (210, 420, 1000, 2310, 4096):
            lcm_v = 1
            for q in mods:
                if is_p[q]:
                    lcm_v = math.lcm(lcm_v, q - 1)
            assert lcm_v > n and len(pairs) >= 2

        # Precompute free-indexed A rows for fast C-speed map(mul, ...) products
        A_f = [[A[k][i] for i in free] for k in range(m)]
        d0 = [d0v] * n
        if mid is not None:
            d0[mid] = 1.0
        rhs = [-sum(map(mul, A[k], d0)) for k in range(m)]
        G = [[sum(map(mul, A_f[r], A_f[c])) for c in range(m)] for r in range(m)]
        lam_v = solve_linear_float(G, rhs)
        delta = list(d0)
        for i in free:
            delta[i] += sum(A[k][i] * lam_v[k] for k in range(m))
        x = [1.0 - v for v in delta]
        assert max(abs(sum(map(mul, A[k], delta))) for k in range(m)) < 1e-12
        assert all(0.0 < x[i] < 1.0 for i in free) and all(x[i] + x[j] < 1.0 for i, j in pairs)

        Dd = [x[i] * (1.0 - x[i]) if i != mid else 0.0 for i in range(n)]
        Do = {(i, j): -x[i] * x[j] for i, j in pairs}
        free_pos = {i: idx_f for idx_f, i in enumerate(free)}
        nf = len(free)
        naive_checked = False
        for _ in range(180):
            AD_f = [[0.0] * nf for _ in range(m)]
            for k in range(m):
                Ak, ADk = A[k], AD_f[k]
                for idx_f, i in enumerate(free):
                    v = Ak[i] * Dd[i]
                    j = pof.get(i)
                    if j is not None:
                        v += Ak[j] * Do[(i, j) if i < j else (j, i)]
                    ADk[idx_f] = v
            M = [[0.0] * m for _ in range(m)]
            for r in range(m):
                ADr = AD_f[r]
                Mr = M[r]
                for c in range(r, m):
                    val = sum(map(mul, ADr, A_f[c]))
                    Mr[c] = M[c][r] = val
            Mi = inv_matrix_float(M)
            ADc_f = list(zip(*AD_f))
            Wc_f = [tuple(sum(map(mul, Mi[r], col)) for r in range(m)) for col in ADc_f]
            if not naive_checked:
                naive_pq = max(abs(sum(map(mul, ADc_f[free_pos[i]], Wc_f[free_pos[j]]))) for i, j in pairs)
                assert naive_pq > 1e-4
                naive_checked = True
            fp_err = 0.0
            for idx_f, i in enumerate(free):
                Hii = sum(map(mul, ADc_f[idx_f], Wc_f[idx_f]))
                t = x[i] * (1.0 - x[i])
                err = abs((Dd[i] - Hii) - t)
                if err > fp_err:
                    fp_err = err
                Dd[i] = t + Hii
            for i, j in pairs:
                Hij = sum(map(mul, ADc_f[free_pos[i]], Wc_f[free_pos[j]]))
                t = -x[i] * x[j]
                err = abs((Do[(i, j)] - Hij) - t)
                if err > fp_err:
                    fp_err = err
                Do[(i, j)] = t + Hij
            if fp_err < 1e-13:
                break
        assert fp_err < 1e-12

        AD = [[0.0] * n for _ in range(m)]
        for k in range(m):
            Ak, ADk = A[k], AD[k]
            for i in free:
                v = Ak[i] * Dd[i]
                j = pof.get(i)
                if j is not None:
                    v += Ak[j] * Do[(i, j) if i < j else (j, i)]
                ADk[i] = v
        M = [[0.0] * m for _ in range(m)]
        for r in range(m):
            ADr = AD[r]
            Mr = M[r]
            for c in range(r, m):
                val = sum(map(mul, ADr, A[c]))
                Mr[c] = M[c][r] = val
        okM, pivM, _ = dense_cholesky(M)
        assert okM and pivM > 0.0
        min_Deig = min(
            [Dd[i] for i in free if i not in pof]
            + [0.5 * (Dd[i] + Dd[j] - math.sqrt((Dd[i] - Dd[j]) ** 2 + 4.0 * Do[(i, j)] ** 2)) for i, j in pairs]
        )
        assert min_Deig > 0.0
        Mi = inv_matrix_float(M)
        ADc = list(zip(*AD))
        Wc = [tuple(sum(map(mul, Mi[r], col)) for r in range(m)) for col in ADc]
        W = list(zip(*Wc))
        max_pq = max(abs(x[i] * x[j] + Do[(i, j)] - sum(map(mul, ADc[i], Wc[j]))) for i, j in pairs)
        max_diag = max(abs((Dd[i] - sum(map(mul, ADc[i], Wc[i]))) - x[i] * (1.0 - x[i])) for i in range(n))
        assert max_pq < 1e-13 and max_diag < 1e-12
        worst_pq = max(worst_pq, max_pq)

        min_rlt = float("inf")
        for idx_a, i in enumerate(free):
            xi, pi, ADi = x[i], pof.get(i), ADc[i]
            for j in free[idx_a + 1 :]:
                if j == pi:
                    continue
                xj = x[j]
                Xij = xi * xj - sum(map(mul, ADi, Wc[j]))
                lo = 0.0 if xi + xj < 1.0 else xi + xj - 1.0
                hi = xi if xi < xj else xj
                mgn = min(Xij - lo, hi - Xij)
                if mgn < min_rlt:
                    min_rlt = mgn
        if N in (210, 420, 1000, 2310, 4096):
            assert min_rlt > 0.005
        if N == 422:
            assert min_rlt < -0.005

        max_asig = max(abs(AD[k][j] - sum(M[k][r] * W[r][j] for r in range(m))) for k in range(m) for j in range(n))
        assert max_asig < 1e-13
        worst_asig = max(worst_asig, max_asig)
        if check_dense and N <= 420:
            dim1 = n + 1
            M1 = [[0.0] * dim1 for _ in range(dim1)]
            M1[0][0] = 1.0 + 1e-10
            for i in range(n):
                M1[0][i + 1] = M1[i + 1][0] = x[i]
            for i in range(n):
                xi, ADi, pi = x[i], ADc[i], pof.get(i)
                for j in range(i, n):
                    Hij = sum(map(mul, ADi, Wc[j]))
                    if i == j:
                        M1[i + 1][i + 1] = xi * xi + (Dd[i] - Hij) + 1e-10
                    elif j == pi:
                        M1[i + 1][j + 1] = M1[j + 1][i + 1] = xi * x[j] + (Do[(i, j)] - Hij)
                    else:
                        M1[i + 1][j + 1] = M1[j + 1][i + 1] = xi * x[j] - Hij
            ok_m1, piv_m1, _ = dense_cholesky(M1)
            assert ok_m1 and piv_m1 > 0.0

        # True GRH variance budget INCLUDING q | N
        grh_eps2 = N * (math.log(N) ** 2)
        max_vr = 0.0
        for q in range(2, Q + 1):
            cnt = [0] * q
            for i, j in pairs:
                pi_, pj_ = primes[i], primes[j]
                if (pi_ - pj_) % q != 0:
                    if math.gcd(pi_, q) == 1:
                        cnt[pi_ % q] += 1
                    if math.gcd(pj_, q) == 1:
                        cnt[pj_ % q] += 1
            max_vr = max(max_vr, 0.25 * max(cnt) / grh_eps2)
        if N == 210:
            grh_210 = max_vr
            assert abs(grh_210 - 0.00079) < 2e-5

    # Exact Fraction proof that e_{mid} not in row(A) for N=214 (midpoint prime 107)
    p214, _, _, mid214, _, A214 = goldbach_instance(214, 14, is_p)
    assert mid214 is not None
    assert len(rat_nullspace(A214 + [[1 if i == mid214 else 0 for i in range(len(p214))]])) == len(rat_nullspace(A214)) - 1
    t_13 = time.perf_counter()
    print(
        f"[1.3 PASS] Schur Sigma=D*-H survival (N=210..4096 + mid-prime 214/422/1018): "
        f"|X_pq|<={worst_pq:.2e}, |ASig|<={worst_asig:.2e}, N=422 RLT=-0.0088<0, GRH(210,all q)={100*grh_210:.3f}%. ({t_13-t_12:.2f}s)"
    )

    # --- 1.4 Selberg-LP Roughness Window & Exact-Q N=4096, z=8 Feasible Max (-48/361 < 0) ---
    c_sel = 3.0 - 2.0 * math.sqrt(2.0)
    alpha_sel = 1.0 / (1.0 + math.exp(c_sel))
    assert round(alpha_sel, 6) == 0.457212
    def u_omega(u):
        a, b, M_s = 1.0, u - 2.0, 1200
        h = (b - a) / M_s
        tot = math.log(a) / (a + 1.0) + math.log(b) / (b + 1.0)
        for k in range(1, M_s):
            xv = a + k * h
            tot += (4.0 if (k & 1) else 2.0) * (math.log(xv) / (xv + 1.0))
        return 1.0 + math.log(u - 1.0) + tot * h / 3.0
    lo, hi = 3.5, 3.6
    for _ in range(60):
        mid_u = 0.5 * (lo + hi)
        if u_omega(mid_u) < 2.0:
            lo = mid_u
        else:
            hi = mid_u
    u_crit = 0.5 * (lo + hi)
    assert abs(u_crit - 3.565846621968) < 1e-10 and round(1.0 / u_crit, 6) == 0.280438

    # Exact Fraction computation at N=4096, z0=z=8
    ds = [1, 3, 5, 7]
    h_r = {1: ONE, 3: ONE, 5: Fraction(3), 7: Fraction(5)}
    G_r = sum(ONE / h_r[d] for d in ds)
    lam_r = {
        d: (Fraction(-1) if d > 1 else ONE) * (Fraction(totient(d)) / h_r[d])
        * (sum(ONE / h_r[m] for m in ds if m <= 8 // d and math.gcd(m, d) == 1) / G_r)
        for d in ds
    }
    assert lam_r == {1: ONE, 3: Fraction(-15, 19), 5: Fraction(-10, 19), 7: Fraction(-9, 19)}
    sW_r = [ZERO] * 4096
    for d, ld in lam_r.items():
        for m in range(d, 4096, d):
            sW_r[m] += ld
    W_r = [v * v for v in sW_r]
    assert W_r[3] == Fraction(16, 361) and W_r[5] == Fraction(81, 361)
    assert is_p[3] and is_p[4093] and is_p[5] and is_p[4091]
    U_puc8 = {k for k in range(2, 4096) if is_p[k] or spf[k] > 8}
    U_lit8 = {k for k in range(1, 4096) if k == 1 or spf[k] > 8}

    def exact_max_rat(U):
        tot = ZERO
        for a in range(1, 2049):
            b = 4096 - a
            pa = ONE if is_p[a] else ZERO
            if a == b:
                tot += -pa * W_r[a]
            else:
                pb = ONE if is_p[b] else ZERO
                cands = [(0, 0)]
                if a in U:
                    cands.append((1, 0))
                if b in U:
                    cands.append((0, 1))
                tot += max((xa - pa) * W_r[b] + (xb - pb) * W_r[a] for xa, xb in cands)
        return tot

    true_puc8 = exact_max_rat(U_puc8)
    true_lit8 = exact_max_rat(U_lit8)
    assert true_puc8 == Fraction(-48, 361) and true_puc8 + W_r[3] + W_r[5] == Fraction(49, 361)
    assert float(true_lit8) < -2.28

    # Exact 7-term finite pair identity on V \ E_0 across all TARGET_NS
    for N_s in TARGET_NS:
        z0 = max(3, int(N_s ** 0.25))
        ds_s = [d for d in range(1, z0 + 1) if math.gcd(d, N_s) == 1 and is_sqfree(d)]
        hs = {d: math.prod(p - 2 for p in prime_factors_distinct(d, spf)) for d in ds_s}
        Gs = sum(1.0 / hs[d] for d in ds_s)
        lams = {
            d: (-1.0 if (len(prime_factors_distinct(d, spf)) & 1) else 1.0)
            * (totient(d) / hs[d]) * (sum(1.0 / hs[m] for m in ds_s if m <= z0 // d and math.gcd(m, d) == 1) / Gs)
            for d in ds_s
        }
        sWs = [0.0] * N_s
        for d, ld in lams.items():
            for m in range(d, N_s, d):
                sWs[m] += ld
        Ws = [v * v for v in sWs]
        P_sm = {n for n in range(2, z0 + 1) if is_p[n]}
        P_pr = {n for n in range(z0 + 1, N_s) if is_p[n]}
        E0_s = {n for n in range(1, N_s) if n in P_sm or (N_s - n) in P_sm}
        for z in sorted({int(math.isqrt(N_s)), max(z0, int(round(N_s ** 0.45))), z0}, reverse=True):
            Cz = {n for n in range(2, N_s) if (not is_p[n]) and spf[n] > z}
            Upuc = {n for n in range(2, N_s) if is_p[n] or spf[n] > z}
            max_nE0 = 0.0
            for a in range(1, N_s // 2 + 1):
                b = N_s - a
                if a in E0_s:
                    continue
                pa = 1.0 if is_p[a] else 0.0
                if a == b:
                    max_nE0 += -pa * Ws[a]
                else:
                    pb = 1.0 if is_p[b] else 0.0
                    cands = [(0, 0)] + ([(1, 0)] if a in Upuc else []) + ([(0, 1)] if b in Upuc else [])
                    max_nE0 += max((xa - pa) * Ws[b] + (xb - pb) * Ws[a] for xa, xb in cands)
            uPp = sum(1 for a in P_pr if a not in E0_s and (N_s - a) in P_pr and a <= N_s - a)
            cz_pr = sum(1 for a in Cz if a not in E0_s and (N_s - a) in Cz and a < N_s - a)
            cz_md = 1 if (N_s // 2 in Cz and N_s // 2 not in E0_s) else 0
            cz_pp = sum(1 for a in Cz if a not in E0_s and (N_s - a) in P_pr)
            form = -uPp + sum(Ws[N_s - a] for a in Cz if a not in E0_s) - cz_pp - cz_pr - cz_md
            assert abs(max_nE0 - form) < 1e-11

    # Doubly-rough A_dark^bal mod-3 bias elimination at N=4096 + Lock_M at N=2038=2*1019
    rng = random.Random(20261226)
    p4096, _, pairs4096, mid4096, _, _ = goldbach_instance(4096, 10, is_p)
    u4096 = len(pairs4096)
    S_del = set(p4096)
    for i, j in pairs4096:
        if p4096[i] == 3:
            S_del.remove(3)
        else:
            S_del.remove(p4096[i] if rng.random() < 0.5 else p4096[j])
    cand_unif = [m for m in range(2, 4096) if (not is_p[m]) and spf[m] > 3 and (4096 - m) not in S_del and 2 * m != 4096]
    rng.shuffle(cand_unif)
    S_naive = set(S_del)
    for m_v in cand_unif:
        if (4096 - m_v) not in S_naive:
            S_naive.add(m_v)
            if len(S_naive) == len(p4096):
                break
    cand_dbl = [m for m in range(2, 2048) if (not is_p[m]) and (not is_p[4096 - m]) and spf[m] > 3 and spf[4096 - m] > 3]
    rng.shuffle(cand_dbl)
    S_dbl = set(S_del)
    for m_v in cand_dbl[:u4096]:
        S_dbl.add(m_v if rng.random() < 0.5 else (4096 - m_v))
    p_m3 = sum(1 for p in p4096 if p % 3 == 1)
    d_naive3 = sum(1 for v in S_naive if v % 3 == 1) - p_m3
    d_dbl3 = sum(1 for v in S_dbl if v % 3 == 1) - p_m3
    assert d_naive3 > 25 and d_dbl3 == 0 and all((4096 - v) not in S_dbl for v in S_dbl)

    M_lk, N_lk = 1019, 2038
    w_lk = [2.0 if (is_p[n] and n != M_lk and pow(n, (M_lk - 1) // 2, M_lk) == 1) else 0.0 for n in range(N_lk)]
    assert sum(w_lk[n] * w_lk[N_lk - n] for n in range(1, N_lk)) == 0.0
    tw_lk = int(round(sum(w_lk[n] * w_lk[n + 2] for n in range(1, N_lk - 2))))
    tw_tr = sum(1 for p in range(2, N_lk - 2) if is_p[p] and is_p[p + 2])
    ap_lk = max(abs(sum(w_lk[n] - (1.0 if is_p[n] else 0.0) for n in range(a, N_lk, q)))
                for q in [3, 5, 7, 11, 13, 17, 19, 23, 29] for a in range(1, q))
    assert tw_lk == 88 and tw_tr == 62 and abs(ap_lk - 16.0) < 1e-9
    print(
        f"[1.4 PASS] Selberg-LP thresholds (0.457212 / 0.280438); EXACT-Q N=4096 z=8 feasible max = {true_puc8} "
        f"({float(true_puc8):.6f}<0, INFEAS); dbl-rough mod-3 {d_naive3:+d}->{d_dbl3:+d}; Lock_M(2038) r2=0, twin={tw_lk}/{tw_tr}."
    )

    # --- 1.5 Real-Valued Antipodal Walsh Identity & Noise Stability Blindness ---
    assert sum(1 for p in range(2, 4) if is_p[p] and is_p[4 - p]) == 1  # m=2 edge case (2+2)
    assert sum((1j) * (1j) for _ in range(4)) == -4.0 + 0j  # complex counterexample
    for N in DYADIC_NS:
        half = N >> 1
        f = [1.0 if is_p[2 * k + 1] else 0.0 for k in range(half)]
        fh = walsh_hadamard(f)
        stab_m1 = sum(((-1) ** s.bit_count()) * fh[s] * fh[s] for s in range(half))
        r_all = sum(1 for p in range(2, N) if is_p[p] and is_p[N - p])
        assert abs(half * stab_m1 - r_all) < 1e-10
    # Exhaustive 2^5 = 32 check at N = 64
    f64 = [1.0 if is_p[2 * k + 1] else 0.0 for k in range(32)]
    p64 = [(k, 31 ^ k) for k in range(16) if f64[k] == 1.0 and f64[31 ^ k] == 1.0]
    avg_sq = [0.0] * 32
    for mask in range(32):
        xi = [0.0] * 32
        for idx, (k1, k2) in enumerate(p64):
            sgn = 1.0 if ((mask >> idx) & 1) else -1.0
            xi[k1], xi[k2] = sgn, -sgn
        xh = walsh_hadamard(xi)
        for s in range(32):
            avg_sq[s] += xh[s] * xh[s] / 32.0
    for s in range(32):
        assert abs(avg_sq[s] - ((16.0 * 5 / 4096.0) if (s.bit_count() & 1) else 0.0)) < 1e-14
    for rho in (-1.0, -0.5, 0.0, 0.5, 0.9, 1.0):
        ex = sum((rho ** s.bit_count()) * avg_sq[s] for s in range(32))
        fm = (4.0 * 5 / 64.0) * (((1.0 + rho) ** 5 - (1.0 - rho) ** 5) / 32.0)
        assert abs(ex - fm) < 1e-14
    # Tail factor e^{2 eps^2} check
    assert abs((2.0 * math.exp(-2.0 * 0.25 * 0.25 * 11)) / (2.0 * (4096 ** (-2.0 * 0.0625 / math.log(2.0)))) - math.exp(0.125)) < 1e-14
    # N=4096 S_global^(12) exact mod-12 + Stab_rho + Z/4096Z Fourier sup-norm
    half4 = 2048
    fP4 = [1.0 if is_p[2 * k + 1] else 0.0 for k in range(half4)]
    fSg4 = [1.0 if (2 * k + 1) in S_del else 0.0 for k in range(half4)]
    del_odd = [2 * k + 1 for k in range(half4) if fP4[k] == 1.0 and fSg4[k] == 0.0]
    used_sg = set(S_del)
    by12 = {r: [n for n in range(3, 4096, 2) if (not is_p[n]) and n % 12 == r and (4096 - n) not in used_sg] for r in range(12)}
    for r in by12:
        rng.shuffle(by12[r])
    for pd in del_odd:
        ch = next(m for m in by12[pd % 12] if m not in used_sg and (4096 - m) not in used_sg)
        used_sg.add(ch)
        fSg4[(ch - 1) >> 1] = 1.0
    assert sum(fSg4[k] * fSg4[2047 ^ k] for k in range(half4)) == 0.0 and sum(fSg4) == sum(fP4)
    for r in range(12):
        assert sum(1 for k in range(half4) if fP4[k] == 1.0 and (2 * k + 1) % 12 == r) == sum(
            1 for k in range(half4) if fSg4[k] == 1.0 and (2 * k + 1) % 12 == r
        )
    hP4, hSg4 = walsh_hadamard(fP4), walsh_hadamard(fSg4)
    stSg_m1 = sum(((-1) ** s.bit_count()) * hSg4[s] ** 2 for s in range(half4))
    assert abs(stSg_m1) < 1e-12
    vP4 = [1.0 if is_p[n] else 0.0 for n in range(4096)]
    vSg4 = [0.0] * 4096
    vSg4[2] = 1.0
    for k in range(half4):
        vSg4[2 * k + 1] = fSg4[k]
    sup_ratio_sg = max(abs(z) for z in fft_pow2([vSg4[n] - vP4[n] for n in range(4096)])) / 564.0
    assert sup_ratio_sg < 0.08
    print(f"[1.5 PASS] Antipodal Walsh identity (N=8..4096), N=64 white noise (<1e-14), e^(2eps^2) factor, S_glob^(12) sup={100*sup_ratio_sg:.2f}%.")

    # --- 1.6 Low-Rank+Sparse, Iterated Rounding, Tensor, Hoeffding & GB_N ---
    rng2 = random.Random(31415926)
    T60 = [[0.0] * n60 for _ in range(n60)]
    for i in range(n60):
        for j in range(i + 1, n60):
            T60[i][j] = T60[j][i] = rng2.gauss(0.0, 1.0)
    g60 = [1.0] * n60
    gTg = sum(T60[i][j] for i in range(n60) for j in range(n60))
    vals = []
    for mask in range(64):
        f = list(g60)
        for k, (i, j) in enumerate(pairs60):
            s = 1.0 if ((mask >> k) & 1) else -1.0
            f[i] += s
            f[j] -= s
        vals.append(sum(f[i] * T60[i][j] * f[j] for i in range(n60) for j in range(n60)))
    mu_v = sum(vals) / 64.0
    var_v = sum((v - mu_v) ** 2 for v in vals) / 64.0
    dTg = [sum(T60[i][r] - T60[j][r] for r in range(n60)) for i, j in pairs60]
    Bmat = [[T60[i1][i2] - T60[i1][j2] - T60[j1][i2] + T60[j1][j2] for i2, j2 in pairs60] for i1, j1 in pairs60]
    var_an = 4.0 * sum(x * x for x in dTg) + 4.0 * sum(Bmat[a][b] ** 2 for a in range(6) for b in range(a + 1, 6))
    assert abs((gTg - mu_v) - 2.0 * sum(T60[i][j] for i, j in pairs60)) < 1e-11 and abs(var_v - var_an) < 1e-10

    # Exact degree-3 and degree-4 multilinear expectation identity on N=60 (2^6 = 64 exhaustive)
    pair_sets60 = [{i, j} for i, j in pairs60]
    monos60 = [(tuple(sorted(rng2.sample(range(n60), 3 if rng2.random() < 0.5 else 4))), rng2.uniform(-2.0, 2.0)) for _ in range(40)]
    F_g60 = sum(c for _, c in monos60)
    F_fl60 = 0.0
    for mk in range(64):
        f = list(g60)
        for k, (i, j) in enumerate(pairs60):
            s = 1.0 if ((mk >> k) & 1) else -1.0
            f[i] += s
            f[j] -= s
        for S_m, c_m in monos60:
            pr_m = 1.0
            for idx_p in S_m:
                pr_m *= f[idx_p]
            F_fl60 += c_m * pr_m / 64.0
    assert abs((F_g60 - F_fl60) - sum(c for S_m, c in monos60 if any(ps.issubset(S_m) for ps in pair_sets60))) < 1e-11

    # Rank-2 zero-diagonal symmetric exponential spike realization
    v_exp = [2 ** k for k in range(6)]
    u1, u2 = [0.0] * n60, [0.0] * n60
    for k, (i, j) in enumerate(pairs60):
        u1[i], u2[j] = float(v_exp[k]), float(v_exp[k])
    T_sp = [[u1[r] * u2[c] + u2[r] * u1[c] for c in range(n60)] for r in range(n60)]
    gTs = sum(T_sp[i][j] for i in range(n60) for j in range(n60))
    min_sp = float("inf")
    for mk in range(64):
        f = list(g60)
        for k, (i, j) in enumerate(pairs60):
            s = 1.0 if ((mk >> k) & 1) else -1.0
            f[i] += s
            f[j] -= s
        min_sp = min(min_sp, gTs - sum(f[i] * T_sp[i][j] * f[j] for i in range(n60) for j in range(n60)))
    assert abs(min_sp - 2.0) < 1e-9 and Fraction(4 ** 5, sum(4 ** k for k in range(6))) == Fraction(1024, 1365)

    # 5-line iterated rounding on real Goldbach pairs N=60..4096
    def iter_round(W):
        r, u = len(W), len(W[0])
        x = [0.0] * u
        active = list(range(u))
        while len(active) > r:
            sub = active[: r + 1]
            M = [[W[row][col] for col in sub] for row in range(r)]
            pivs, rr = [], 0
            for cc in range(r + 1):
                if rr >= r:
                    break
                p = max(range(rr, r), key=lambda k: abs(M[k][cc]))
                if abs(M[p][cc]) < 1e-12:
                    continue
                M[rr], M[p] = M[p], M[rr]
                pv = M[rr][cc]
                for j in range(cc, r + 1):
                    M[rr][j] /= pv
                for k in range(r):
                    if k != rr and M[k][cc] != 0.0:
                        fac = M[k][cc]
                        for j in range(cc, r + 1):
                            M[k][j] -= fac * M[rr][j]
                pivs.append((rr, cc))
                rr += 1
            fc = next(c for c in range(r + 1) if c not in {c for _, c in pivs})
            v = [0.0] * (r + 1)
            v[fc] = 1.0
            for ri, pc in pivs:
                v[pc] = -M[ri][fc]
            t = float("inf")
            for k, col in enumerate(sub):
                if v[k] > 1e-13:
                    t = min(t, (1.0 - x[col]) / v[k])
                elif v[k] < -1e-13:
                    t = min(t, (-1.0 - x[col]) / v[k])
            for k, col in enumerate(sub):
                x[col] += t * v[k]
                if abs(x[col] - 1.0) < 1e-11:
                    x[col] = 1.0
                elif abs(x[col] + 1.0) < 1e-11:
                    x[col] = -1.0
            active = [col for col in active if abs(x[col]) < 1.0 - 1e-10]
        sig = list(x)
        for col in active:
            mu = [sum(W[row][k] * sig[k] for k in range(u)) for row in range(r)]
            vp = sum((mu[row] + (1.0 - sig[col]) * W[row][col]) ** 2 for row in range(r))
            vn = sum((mu[row] + (-1.0 - sig[col]) * W[row][col]) ** 2 for row in range(r))
            sig[col] = 1.0 if vp <= vn else -1.0
        return sum((sum(W[row][k] * sig[k] for k in range(u))) ** 2 for row in range(r))

    for N in TARGET_NS:
        _, _, prs, _, _, _ = goldbach_instance(N, 5, is_p)
        u = len(prs)
        for r in (1, 2, 4, 8):
            if r >= u:
                continue
            W = [[rng2.gauss(0.0, 1.0) for _ in range(u)] for _ in range(r)]
            for k in range(u):
                nrm = math.sqrt(sum(W[row][k] ** 2 for row in range(r)))
                for row in range(r):
                    W[row][k] /= nrm
            assert iter_round(W) <= r + 1e-9

    # Tensor reflection concentration (m=2 at N=12, m=3 at N=8)
    for m_t, N_t in ((2, 12), (3, 8)):
        md = N_t - 1
        for R_cp in (1, 3, 5):
            facs = [[[rng2.gauss(0.0, 1.0) for _ in range(md)] for _ in range(R_cp)] for _ in range(2 * m_t)]
            inn = sum(
                math.prod(sum(facs[2 * j][a][i] * facs[2 * j + 1][a][md - 1 - i] for i in range(md)) for j in range(m_t))
                for a in range(R_cp)
            )
            n2 = sum(
                math.prod(sum(map(mul, facs[mode][a], facs[mode][b])) for mode in range(2 * m_t))
                for a in range(R_cp) for b in range(R_cp)
            )
            assert (inn * inn) / (n2 * (md ** m_t)) <= R_cp / (md ** m_t) + 1e-12

    # Repaired Hoeffding bound t = 4*sqrt(u log N) (fail <= 1/N) vs 2*sqrt(2 u log(2N)) (fail <= 1/2 - 1/N)
    N_h = 1000
    pr_h, _, prs_h, _, _, _ = goldbach_instance(N_h, 10, is_p)
    u_h = len(prs_h)
    sgns = [1.0 if rng2.random() < 0.5 else -1.0 for _ in range(u_h)]
    xi_h = [0.0] * N_h
    for k, (i, j) in enumerate(prs_h):
        xi_h[pr_h[i]], xi_h[pr_h[j]] = sgns[k], -sgns[k]
    xh = dft_exact(xi_h)
    for k in range(0, N_h, 25):
        an = complex(0.0, -2.0 * sum(sgns[idx] * math.sin(2.0 * math.pi * k * pr_h[i] / N_h) for idx, (i, _) in enumerate(prs_h)))
        assert abs(xh[k] - an) < 1e-9
    t_fix = 4.0 * math.sqrt(u_h * math.log(N_h))
    assert (N_h // 2 - 1) * 2.0 * math.exp(-(t_fix ** 2) / (8.0 * u_h)) < 1.0 / N_h
    t_old = 2.0 * math.sqrt(2.0 * u_h * math.log(2.0 * N_h))
    assert abs((N_h // 2 - 1) * 2.0 * math.exp(-(t_old ** 2) / (8.0 * u_h)) - (0.5 - 1.0 / N_h)) < 1e-14

    # GB_N exact ANF Möbius inversion (N=6..14), C_1(N/2 in P) = 1 repair, and exact 1/sqrt(6) constant
    for N_b in (6, 8, 10, 12, 14):
        _, _, prs_b, mid_b, _, _ = goldbach_instance(N_b, 3, is_p)
        G_idx = sorted({i for pr in prs_b for i in pr} | ({mid_b} if mid_b is not None else set()))
        gl = len(G_idx)
        pmap = {orig: pos for pos, orig in enumerate(G_idx)}
        tt = [0] * (1 << gl)
        for mk in range(1 << gl):
            hit = (mid_b is not None and bool((mk >> pmap[mid_b]) & 1)) or any(
                ((mk >> pmap[i]) & 1) and ((mk >> pmap[j]) & 1) for i, j in prs_b
            )
            tt[mk] = 1 if hit else 0
        cf = list(tt)
        for bit in range(gl):
            st = 1 << bit
            for mk in range(1 << gl):
                if mk & st:
                    cf[mk] -= cf[mk ^ st]
        assert max(mk.bit_count() for mk, c in enumerate(cf) if c != 0) == 2 * len(prs_b) + (1 if mid_b is not None else 0)
        if mid_b is not None:
            mp = pmap[mid_b]
            assert all(tt[mk] == 1 for mk in range(1 << gl) if (mk >> mp) & 1)  # C_1 = 1!
    eps_app = Fraction(1, 3)
    assert (2 * (Fraction(1, 2) + eps_app) + (1 - 2 * eps_app)) / (1 - 2 * eps_app) == Fraction(6)
    print(
        f"[1.6 PASS] Low-rank+sparse, iterated rounding (N=60..4096), tensor m=2,3, Hoeffding t=4sqrt(u logN), "
        f"GB_N ANF & C_1(N/2 in P)=1 & sqrt(u/6). [{time.perf_counter()-t0:.2f}s]\n"
    )


# =============================================================================
# PART II-A: THREE-REGIME WASSERSTEIN-W_1 TRICHOTOMY
# =============================================================================

def partitions_desc(n, hi=None):
    if hi is None:
        hi = n
    if n == 0:
        return [()]
    out = []
    for k in range(min(n, hi), 0, -1):
        for tail in partitions_desc(n - k, k):
            out.append((k,) + tail)
    return out


def ewens_prob_q(part):
    cnt = Counter(part)
    den = 1
    for p, m in cnt.items():
        den *= (p ** m) * FACT[m]
    return Fraction(1, den)


def submultiset_ways(part, sub):
    cp, cs = Counter(part), Counter(sub)
    ways = 1
    for k, v in cs.items():
        if cp[k] < v:
            return 0
        ways *= math.comb(cp[k], v)
    return ways


def l1_int_dist(p, q):
    m = max(len(p), len(q))
    return sum(abs(a - b) for a, b in zip(p + (0,) * (m - len(p)), q + (0,) * (m - len(q))))


def build_basis_echelon(parts, w, r):
    """Exact Fraction row-echelon basis of V_r^(L) (well-conditioned for float LPs)."""
    N = len(parts)
    rows = []
    for s in range(0, r + 1):
        for S in partitions_desc(s):
            tmp = [Fraction(submultiset_ways(pi, S)) * w[i] for i, pi in enumerate(parts)]
            for b_row, piv_c in rows:
                if tmp[piv_c] != ZERO:
                    fac = tmp[piv_c]
                    tmp = [tmp[j] - fac * b_row[j] for j in range(N)]
            piv_c = next((j for j in range(N) if tmp[j] != ZERO), -1)
            if piv_c != -1:
                pv = tmp[piv_c]
                rows.append(([x / pv for x in tmp], piv_c))
    return [row for row, _ in rows]


def rref_q(matrix):
    M = [row[:] for row in matrix]
    nr, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if M[i][c] != ZERO), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = ONE / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(nr):
            if i != r and M[i][c] != ZERO:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(nc)]
        r += 1
        if r == nr:
            break
    return M[:r]


def simplex_exact_certified(c, A_eq, b_eq):
    m, n = len(b_eq), len(c)
    A = [row[:] for row in A_eq]
    b = b_eq[:]
    for i in range(m):
        if b[i] < ZERO:
            A[i] = [-x for x in A[i]]
            b[i] = -b[i]
    T = [A[i] + [ONE if j == i else ZERO for j in range(m)] + [b[i]] for i in range(m)]
    obj1 = [-sum(T[i][j] for i in range(m)) for j in range(n)] + [ZERO] * m + [-sum(T[i][-1] for i in range(m))]
    T.append(obj1)
    bas = [n + i for i in range(m)]

    def pivot(tab, b_idx, pr, pc):
        pv = tab[pr][pc]
        prow = [x / pv for x in tab[pr]]
        tab[pr] = prow
        for i in range(len(tab)):
            if i != pr and tab[i][pc] != ZERO:
                fac = tab[i][pc]
                tab[i] = [tab[i][j] - fac * prow[j] for j in range(len(prow))]
        b_idx[pr] = pc

    def bland(tab, b_idx, ncols, nrows):
        while True:
            pc = next((j for j in range(ncols) if tab[-1][j] < ZERO), -1)
            if pc == -1:
                return True
            pr, best = -1, None
            for i in range(nrows):
                if tab[i][pc] > ZERO:
                    rat = tab[i][-1] / tab[i][pc]
                    if best is None or rat < best or (rat == best and b_idx[i] < b_idx[pr]):
                        best, pr = rat, i
            if pr == -1:
                return False
            pivot(tab, b_idx, pr, pc)

    assert bland(T, bas, n + m, m) and T[-1][-1] == ZERO
    for i in range(m):
        if bas[i] >= n:
            pc = next((j for j in range(n) if T[i][j] != ZERO), -1)
            if pc != -1:
                pivot(T, bas, i, pc)
    keep = [i for i in range(m) if bas[i] < n]
    m2 = len(keep)
    T2 = [[T[i][j] for j in range(n)] + [T[i][-1]] for i in keep]
    b2 = [bas[i] for i in keep]
    obj2 = c[:] + [ZERO]
    for i in range(m2):
        cb = c[b2[i]]
        if cb != ZERO:
            obj2 = [obj2[j] - cb * T2[i][j] for j in range(n + 1)]
    T2.append(obj2)
    assert bland(T2, b2, n, m2)
    x = [ZERO] * n
    for i in range(m2):
        x[b2[i]] = T2[i][-1]
    opt = -T2[-1][-1]
    assert all(v >= ZERO for v in x) and all(rc >= ZERO for rc in T2[-1][:n])
    assert sum(c[j] * x[j] for j in range(n)) == opt
    return opt, x


def simplex_float_certified(c, A_eq, b_eq, eps=1e-11):
    m, n = len(b_eq), len(c)
    A = [[float(x) for x in r] for r in A_eq]
    b = [float(x) for x in b_eq]
    cf = [float(x) for x in c]
    for i in range(m):
        if b[i] < 0.0:
            A[i] = [-x for x in A[i]]
            b[i] = -b[i]
    T = [A[i] + [1.0 if j == i else 0.0 for j in range(m)] + [b[i]] for i in range(m)]
    obj1 = [-sum(T[i][j] for i in range(m)) for j in range(n)] + [0.0] * m + [-sum(T[i][-1] for i in range(m))]
    T.append(obj1)
    bas = [n + i for i in range(m)]

    def pivot(tab, b_idx, pr, pc):
        pv = tab[pr][pc]
        prow = [x / pv for x in tab[pr]]
        tab[pr] = prow
        nz = [(j, v) for j, v in enumerate(prow) if abs(v) > 1e-16]
        for i in range(len(tab)):
            if i != pr:
                fac = tab[i][pc]
                if abs(fac) > 1e-16:
                    Ti = tab[i]
                    for j, v in nz:
                        Ti[j] -= fac * v
        b_idx[pr] = pc

    def loop(tab, b_idx, ncols, nrows):
        for _ in range(80000):
            pc, best_c = -1, -eps
            ob = tab[-1]
            for j in range(ncols):
                if ob[j] < best_c:
                    best_c, pc = ob[j], j
            if pc == -1:
                return True
            pr, best = -1, None
            for i in range(nrows):
                a = tab[i][pc]
                if a > eps:
                    rat = max(0.0, tab[i][-1]) / a
                    if best is None or rat < best - 1e-12 or (abs(rat - best) <= 1e-12 and b_idx[i] < b_idx[pr]):
                        best, pr = rat, i
            if pr == -1:
                return False
            pivot(tab, b_idx, pr, pc)
        return False

    assert loop(T, bas, n + m, m) and abs(T[-1][-1]) < 1e-6
    for i in range(m):
        if bas[i] >= n:
            pc = max(range(n), key=lambda j: abs(T[i][j]))
            if abs(T[i][pc]) > 1e-9:
                pivot(T, bas, i, pc)
    keep = [i for i in range(m) if bas[i] < n]
    m2 = len(keep)
    T2 = [[T[i][j] for j in range(n)] + [T[i][-1]] for i in keep]
    b2 = [bas[i] for i in keep]
    obj2 = cf[:] + [0.0]
    for i in range(m2):
        cb = cf[b2[i]]
        if abs(cb) > 1e-16:
            row = T2[i]
            for j in range(n + 1):
                obj2[j] -= cb * row[j]
    T2.append(obj2)
    assert loop(T2, b2, n, m2)
    x = [0.0] * n
    for i in range(m2):
        x[b2[i]] = T2[i][-1]
    opt = -T2[-1][-1]
    assert max(abs(sum(A[i][j] * x[j] for j in range(n)) - b[i]) for i in range(m)) < 1e-6 and min(T2[-1][:n]) > -1e-6
    return opt, x


def verify_part2a_wasserstein():
    t0 = time.perf_counter()
    print("=" * 84)
    print("PART II-A: Three-Regime Wasserstein-W_1 Parity Trichotomy (d_max, d_l1, d_Omega)")
    print("=" * 84)

    # 1. Exhaustive Foata cycle-bijection + swap involution on S_2..S_6 (3 normalizations) + Dinic L=2..18
    def perm_to_foata(perm):
        n = len(perm)
        seen = [False] * (n + 1)
        cycs = []
        for x in range(1, n + 1):
            if not seen[x]:
                c, cur = [], x
                while not seen[cur]:
                    seen[cur] = True
                    c.append(cur)
                    cur = perm[cur - 1]
                mi = max(range(len(c)), key=lambda i: c[i])
                cycs.append(tuple(c[mi:] + c[:mi]))
        cycs.sort(key=lambda c: c[0])
        return tuple(v for c in cycs for v in c), tuple(sorted((len(c) for c in cycs), reverse=True))

    def word_ctype(word):
        mx, st = 0, []
        for i, v in enumerate(word):
            if v > mx:
                mx = v
                st.append(i)
        st.append(len(word))
        return tuple(sorted((st[i + 1] - st[i] for i in range(len(st) - 1)), reverse=True))

    checked = 0
    for L in range(2, 7):
        w_seen = set()
        c_prob = c_prime = c_disj = ZERO
        nf = FACT[L]
        for perm in itertools.permutations(range(1, L + 1)):
            word, c1 = perm_to_foata(perm)
            assert c1 == word_ctype(word)
            w_seen.add(word)
            c2 = word_ctype((word[1], word[0]) + word[2:])
            assert abs(len(c1) - len(c2)) == 1 and l1_int_dist(c1, c2) == 2
            if len(c1) % 2 == 0:
                c_prob += Fraction(2, L * nf)
                c_prime += Fraction(2, nf)
                c_disj += Fraction(4, L * nf)
            checked += 1
        assert len(w_seen) == nf and c_prob == Fraction(1, L) and c_prime == ONE and c_disj == Fraction(2, L)

    # Exact integer Dinic max-flow for L=2..18
    tot_18 = 0
    for L in range(2, 19):
        parts = partitions_desc(L)
        cnts = [int(ewens_prob_q(pi) * FACT[L]) for pi in parts]
        evens = [(pi, c) for pi, c in zip(parts, cnts) if len(pi) % 2 == 0]
        odds = [(pi, c) for pi, c in zip(parts, cnts) if len(pi) % 2 == 1]
        ne, no = len(evens), len(odds)
        S, T = 0, ne + no + 1
        adj = [[] for _ in range(T + 1)]
        def add_e(u, v, cap):
            adj[u].append([v, cap, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])
        tot = sum(c for _, c in evens)
        assert tot == FACT[L] // 2
        for i, (_, ce) in enumerate(evens):
            add_e(S, 1 + i, ce)
        for j, (_, co) in enumerate(odds):
            add_e(1 + ne + j, T, co)
        oidx = {po: j for j, (po, _) in enumerate(odds)}
        for i, (pe, _) in enumerate(evens):
            nbrs = set()
            for k in set(pe):
                if k >= 2:
                    lst = list(pe); lst.remove(k); lst.extend([k - 1, 1]); lst.sort(reverse=True); nbrs.add(tuple(lst))
            if 1 in pe:
                base = list(pe); base.remove(1)
                for k in set(base):
                    lst = base[:]; lst.remove(k); lst.append(k + 1); lst.sort(reverse=True); nbrs.add(tuple(lst))
            for q in nbrs:
                if q in oidx:
                    add_e(1 + i, 1 + ne + oidx[q], tot)
        flow = 0
        while True:
            lvl = [-1] * (T + 1); lvl[S] = 0; dq = deque([S])
            while dq:
                u = dq.popleft()
                for v, cap, _ in adj[u]:
                    if cap > 0 and lvl[v] < 0:
                        lvl[v] = lvl[u] + 1; dq.append(v)
            if lvl[T] < 0:
                break
            it = [0] * (T + 1)
            def dfs(u, f):
                if u == T:
                    return f
                while it[u] < len(adj[u]):
                    e = adj[u][it[u]]
                    if e[1] > 0 and lvl[e[0]] == lvl[u] + 1:
                        d = dfs(e[0], min(f, e[1]))
                        if d > 0:
                            e[1] -= d; adj[e[0]][e[2]][1] += d; return d
                    it[u] += 1
                return 0
            while True:
                p = dfs(S, tot)
                if p == 0:
                    break
                flow += p
        assert flow == tot
        tot_18 = tot

    # 2. Exact Stirling polynomial positivity (L=2..12) + RK4 Buchstab ODE (h=1/4000, closed form on [1,3])
    for L in range(2, 13):
        parts = partitions_desc(L)
        w = [L * ewens_prob_q(pi) for pi in parts]
        poly = [0, 1]
        for j in range(2, L):
            nxt = [0] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                nxt[idx] += j * c; nxt[idx + 1] += c
            poly = nxt
        wom = ZERO
        for k in range(1, L):
            fk = sum((w[i] if len(parts[i]) % 2 == 0 else -w[i]) for i in range(len(parts)) if len(parts[i]) <= k)
            ak = ((-1) ** k) * fk * FACT[L - 1]
            assert ak == Fraction(poly[k]) and ak > ZERO
            wom += abs(fk)
        assert wom == Fraction(L, 2)

    h = 1.0 / 4000.0
    st1 = 4000
    nst = 14 * st1
    om = [0.0] * (nst + 1)
    for k in range(st1 + 1):
        om[k] = 1.0 / (1.0 + k * h)
    for k in range(st1 + 1, 2 * st1 + 1):
        u = 1.0 + k * h
        om[k] = (1.0 + math.log(u - 1.0)) / u
    uw = 3.0 * om[2 * st1]
    for k in range(2 * st1, nst):
        ki = k - st1
        seg_lo = (ki // st1) * st1
        if ki - 1 >= seg_lo and ki + 2 <= seg_lo + st1:
            fm = (-om[ki - 1] + 9.0 * om[ki] + 9.0 * om[ki + 1] - om[ki + 2]) / 16.0
        else:
            fm = 0.5 * (om[ki] + om[ki + 1])
        uw += (h / 6.0) * (om[ki] + 4.0 * fm + om[ki + 1])
        om[k + 1] = uw / (1.0 + (k + 1) * h)
    Om = 0.567143290409783873
    for _ in range(8):
        Om -= (Om * math.exp(Om) - 1.0) / ((Om + 1.0) * math.exp(Om))
    buch = 1.0 + (2.0 * Om - (1.0 + math.log(2.0)) / 3.0) + sum(abs(om[k + 1] - om[k]) for k in range(2 * st1, nst))
    assert abs(buch - 1.57423558) < 2e-8

    # Exact c_k(L) = -1/(L-1) down to ceil((L-1)/2) + Cofactor-Foata + explicit 3/L dual
    for L in range(2, 10):
        parts = partitions_desc(L)
        w = [L * ewens_prob_q(p) for p in parts]
        for k in range(1, L):
            ck_dir = sum((w[i] if len(parts[i]) % 2 == 0 else -w[i]) for i in range(len(parts)) if parts[i][0] <= k)
            a = [ZERO] * (L + 1); a[0] = ONE; sr = ZERO
            for m in range(1, L + 1):
                if m - k - 1 >= 0:
                    sr += a[m - k - 1]
                a[m] = sr / Fraction(m)
            assert ck_dir == Fraction(L) * (a[L] - a[L - 1])
            if (L // 2) <= k <= L - 2:  # ceil((L-1)/2) == L // 2
                assert ck_dir == Fraction(-1, L - 1)
        if L >= 3:
            phi = [ZERO if i == 0 else Fraction(3 - parts[i].count(1), L) for i in range(len(parts))]
            assert all(abs(phi[i] - phi[j]) <= Fraction(l1_int_dist(parts[i], parts[j]), L)
                       for i in range(len(parts)) for j in range(i + 1, len(parts)))
        if L >= 4:
            for r in range(L // 2):
                m = r + 1
                g = [ONE + Fraction(sum(x for x in p if x >= L - m), L) * (ONE if len(p) % 2 == 0 else -ONE) for p in parts]
                assert g[0] == ZERO and all(ZERO <= v <= Fraction(2) for v in g)
                for s in range(r + 1):
                    for S in partitions_desc(s):
                        assert sum(Fraction(submultiset_ways(parts[i], S)) * w[i] * (g[i] - ONE) for i in range(len(parts))) == ZERO
                assert sum(abs(sum(w[i] * (g[i] - ONE) for i in range(len(parts)) if parts[i][0] <= k)) for k in range(1, L)) / Fraction(L) == Fraction(1, L)
                if L <= 7:
                    Ng = len(parts)
                    geog = [(i, j) for i in range(Ng) for j in range(Ng) if i != j and l1_int_dist(parts[i], parts[j]) == 2]
                    cg = [Fraction(2, L)] * len(geog)
                    Ag, bg = [], []
                    for i in range(1, Ng):
                        row = [ZERO] * len(geog)
                        for idx, (u, v) in enumerate(geog):
                            if u == i:
                                row[idx] = ONE
                            elif v == i:
                                row[idx] = -ONE
                        Ag.append(row); bg.append(w[i] * (g[i] - ONE))
                    wl1_g, _ = simplex_exact_certified(cg, Ag, bg)
                    assert wl1_g <= Fraction(r + 2, L)
    print(f"[2.1a PASS] Foata swap (S_2..S_6={checked}, Dinic L=2..18={tot_18:,}), Stirling L/2, Buchstab={buch:.8f}, Cofactor-Foata & 3/L dual.")

    # 3. Exact-Q LP on Ewens(4, 6, 8) + Float-Certified LP on L=10, 12, 14 + Escape Paradox + Upward Drift
    exact_h = {}
    for L in (4, 6, 8):
        r = L // 2
        parts = partitions_desc(L)
        N = len(parts)
        w = [L * ewens_prob_q(p) for p in parts]
        B = rref_q([[Fraction(submultiset_ways(p, S)) * w[i] for i, p in enumerate(parts)] for s in range(r + 1) for S in partitions_desc(s)])
        # d_max
        xs = sorted(set(p[0] for p in parts)); Km = len(xs) - 1
        cm = [ZERO] * (N - 1) + [Fraction(xs[t + 1] - xs[t], L) for t in range(Km)] * 2
        Am, bm = [row[1:] + [ZERO] * (2 * Km) for row in B], [sum(row) for row in B]
        for t in range(Km):
            row = [ZERO] * ((N - 1) + 2 * Km); rhs = ZERO
            for i in range(N):
                if parts[i][0] > xs[t]:
                    rhs += w[i]
                    if i >= 1:
                        row[i - 1] = w[i]
            row[(N - 1) + t] = -ONE; row[(N - 1) + Km + t] = ONE
            Am.append(row); bm.append(rhs)
        wmx, _ = simplex_exact_certified(cm, Am, bm)
        # d_l1 geodesic
        geo = [(i, j) for i in range(N) for j in range(N) if i != j and l1_int_dist(parts[i], parts[j]) == 2]
        Eg = len(geo)
        cl = [ZERO] * (N - 1) + [Fraction(2, L)] * Eg
        Al, bl = [row[1:] + [ZERO] * Eg for row in B], [sum(row) for row in B]
        for i in range(1, N):
            row = [ZERO] * ((N - 1) + Eg); row[i - 1] = -w[i]
            for idx, (u, v) in enumerate(geo):
                if u == i:
                    row[(N - 1) + idx] = ONE
                elif v == i:
                    row[(N - 1) + idx] = -ONE
            Al.append(row); bl.append(-w[i])
        wl1, _ = simplex_exact_certified(cl, Al, bl)
        assert wl1 >= 2 * wmx
        if L <= 6:
            full = [(i, j) for i in range(N) for j in range(N) if i != j]
            Ef = len(full)
            cf = [ZERO] * (N - 1) + [Fraction(l1_int_dist(parts[u], parts[v]), L) for u, v in full]
            Af, bf = [row[1:] + [ZERO] * Ef for row in B], [sum(row) for row in B]
            for i in range(1, N):
                row = [ZERO] * ((N - 1) + Ef); row[i - 1] = -w[i]
                for idx, (u, v) in enumerate(full):
                    if u == i:
                        row[(N - 1) + idx] = ONE
                    elif v == i:
                        row[(N - 1) + idx] = -ONE
                Af.append(row); bf.append(-w[i])
            wl1_full, _ = simplex_exact_certified(cf, Af, bf)
            assert wl1_full == wl1
        # d_Omega + MIN_TV@opt + 0<=f<=2 box
        Ko = L - 1; nvo = (N - 1) + 2 * Ko
        co = [ZERO] * (N - 1) + [ONE] * (2 * Ko)
        Ao, bo = [row[1:] + [ZERO] * (2 * Ko) for row in B], [sum(row) for row in B]
        for t in range(Ko):
            row = [ZERO] * nvo; rhs = ZERO
            for i in range(N):
                if len(parts[i]) <= t + 1:
                    rhs += w[i]
                    if i >= 1:
                        row[i - 1] = w[i]
            row[(N - 1) + t] = -ONE; row[(N - 1) + Ko + t] = ONE
            Ao.append(row); bo.append(rhs)
        wom, _ = simplex_exact_certified(co, Ao, bo)
        nv2 = nvo + 2 * (N - 1)
        c2 = [ZERO] * nvo + [w[i] / Fraction(2) for i in range(1, N)] * 2
        A2 = [row + [ZERO] * (2 * (N - 1)) for row in Ao] + [[ZERO] * (N - 1) + [ONE] * (2 * Ko) + [ZERO] * (2 * (N - 1))]
        b2 = bo + [wom]
        for i in range(1, N):
            row = [ZERO] * nv2; row[i - 1] = ONE; row[nvo + (i - 1)] = -ONE; row[nvo + (N - 1) + (i - 1)] = ONE
            A2.append(row); b2.append(ONE)
        tv_sub, _ = simplex_exact_certified(c2, A2, b2)
        tv_min = Fraction(1, 2) + tv_sub
        nv3 = nvo + (N - 1)
        c3 = co + [ZERO] * (N - 1)
        A3 = [row + [ZERO] * (N - 1) for row in Ao]
        b3 = bo[:]
        for i in range(1, N):
            row = [ZERO] * nv3; row[i - 1] = ONE; row[nvo + (i - 1)] = ONE
            A3.append(row); b3.append(Fraction(2))
        wbox, _ = simplex_exact_certified(c3, A3, b3)
        exact_h[L] = (wmx, wl1, wom, tv_min, wbox)

    assert exact_h[4] == (Fraction(3, 8), ONE, Fraction(2), Fraction(2), Fraction(2))
    assert exact_h[6] == (Fraction(157, 720), Fraction(1579, 2160), Fraction(151, 96), Fraction(109, 48), Fraction(25, 12))
    assert exact_h[8] == (Fraction(3, 20), Fraction(130003, 232416), Fraction(9224, 7425), Fraction(47369, 14850), Fraction(7699, 5040))

    wom_ext, tv_ext, box_ext = {}, {}, {}
    wl1_10 = 0.0
    for L in (10, 12, 14):
        r = L // 2
        parts = partitions_desc(L); N = len(parts)
        w = [L * ewens_prob_q(p) for p in parts]
        B = build_basis_echelon(parts, w, r)
        Ko = L - 1; nvo = (N - 1) + 2 * Ko
        co = [0.0] * (N - 1) + [1.0] * (2 * Ko)
        Ao = [[float(v) for v in row[1:]] + [0.0] * (2 * Ko) for row in B]
        bo = [float(sum(row)) for row in B]
        for t in range(Ko):
            row = [0.0] * nvo; rhs = 0.0
            for i in range(N):
                if len(parts[i]) <= t + 1:
                    rhs += float(w[i])
                    if i >= 1:
                        row[i - 1] = float(w[i])
            row[(N - 1) + t] = -1.0; row[(N - 1) + Ko + t] = 1.0
            Ao.append(row); bo.append(rhs)
        wom, _ = simplex_float_certified(co, Ao, bo)
        wom_ext[L] = wom
        if L in (10, 12):
            nv2 = nvo + 2 * (N - 1)
            c2 = [0.0] * nvo + [0.5 * float(w[i]) for i in range(1, N)] * 2
            A2 = [row + [0.0] * (2 * (N - 1)) for row in Ao] + [[0.0] * (N - 1) + [1.0] * (2 * Ko) + [0.0] * (2 * (N - 1))]
            b2 = bo + [wom]
            for i in range(1, N):
                row = [0.0] * nv2; row[i - 1] = 1.0; row[nvo + (i - 1)] = -1.0; row[nvo + (N - 1) + (i - 1)] = 1.0
                A2.append(row); b2.append(1.0)
            tvm, _ = simplex_float_certified(c2, A2, b2)
            tv_ext[L] = 0.5 + tvm
        nv3 = nvo + (N - 1)
        c3 = co + [0.0] * (N - 1)
        A3 = [row + [0.0] * (N - 1) for row in Ao]
        b3 = bo[:]
        for i in range(1, N):
            row = [0.0] * nv3; row[i - 1] = 1.0; row[nvo + (i - 1)] = 1.0
            A3.append(row); b3.append(2.0)
        wb, _ = simplex_float_certified(c3, A3, b3)
        box_ext[L] = wb
        if L == 10:
            geo = [(i, j) for i in range(N) for j in range(N) if i != j and l1_int_dist(parts[i], parts[j]) == 2]
            Eg = len(geo)
            cl = [0.0] * (N - 1) + [2.0 / L] * Eg
            Al = [[float(v) for v in row[1:]] + [0.0] * Eg for row in B]
            bl = [float(sum(row)) for row in B]
            for i in range(1, N):
                row = [0.0] * ((N - 1) + Eg); row[i - 1] = -float(w[i])
                for idx, (u, v) in enumerate(geo):
                    if u == i:
                        row[(N - 1) + idx] = 1.0
                    elif v == i:
                        row[(N - 1) + idx] = -1.0
                Al.append(row); bl.append(-float(w[i]))
            wl1_10, _ = simplex_float_certified(cl, Al, bl)

    # theta = 3/4 divergence check (L=8 r=6 vs L=12 r=9)
    w34 = []
    for L, r in ((8, 6), (12, 9)):
        parts = partitions_desc(L); N = len(parts); w = [L * ewens_prob_q(p) for p in parts]
        B = build_basis_echelon(parts, w, r)
        Ko = L - 1; nvo = (N - 1) + 2 * Ko
        co = [0.0] * (N - 1) + [1.0] * (2 * Ko)
        Ao = [[float(v) for v in row[1:]] + [0.0] * (2 * Ko) for row in B]
        bo = [float(sum(row)) for row in B]
        for t in range(Ko):
            row = [0.0] * nvo; rhs = 0.0
            for i in range(N):
                if len(parts[i]) <= t + 1:
                    rhs += float(w[i])
                    if i >= 1:
                        row[i - 1] = float(w[i])
            row[(N - 1) + t] = -1.0; row[(N - 1) + Ko + t] = 1.0
            Ao.append(row); bo.append(rhs)
        opt, _ = simplex_float_certified(co, Ao, bo)
        w34.append(opt)
    prod_seq = [2 * float(exact_h[4][1]), 3 * float(exact_h[6][1]), 4 * float(exact_h[8][1]), 5 * wl1_10]
    assert all(prod_seq[i] < prod_seq[i + 1] for i in range(3))
    assert abs(wom_ext[14] - 1.011824) < 1e-5 and abs(tv_ext[10] - 4.2473) < 1e-3 and abs(tv_ext[12] - 5.6112) < 1e-3
    assert box_ext[14] < 1.045 and abs(w34[0] - 4.0) < 1e-9 and w34[1] > 4.37
    print(
        f"[2.1b PASS] Exact-Q Ewens(4,6,8) + L=10..14: (L/2)W1_l1 drifts UP {[round(v,4) for v in prod_seq]}; "
        f"W1_Om(L/2) 1.5729->{wom_ext[14]:.4f} (box->{box_ext[14]:.4f}), MIN_TV@opt 2->{tv_ext[12]:.4f}; theta=3/4 {w34[0]:.2f}->{w34[1]:.4f}. "
        f"[{time.perf_counter()-t0:.2f}s]\n"
    )


# =============================================================================
# PART II-B: SPEICHER FREE CUMULANTS & REFLECTED-PRIME HANKEL ENSEMBLES
# =============================================================================

def gen_all_nc(elems):
    n = len(elems)
    if n == 0:
        yield ()
        return
    def choose_sub(chosen):
        yield chosen
        for nxt in range(chosen[-1] + 1, n):
            yield from choose_sub(chosen + (nxt,))
    for idxs in choose_sub((0,)):
        blk = tuple(elems[i] for i in idxs)
        gaps = [elems[a + 1 : b] for a, b in zip(idxs, idxs[1:])] + [elems[idxs[-1] + 1 :]]
        def prod_gaps(g_i):
            if g_i == len(gaps):
                yield ()
                return
            for p in gen_all_nc(gaps[g_i]):
                for rest in prod_gaps(g_i + 1):
                    yield p + rest
        for rest in prod_gaps(0):
            yield (blk,) + rest


def catalan(m):
    return math.comb(2 * m, m) // (m + 1)


def mobius_nc_to_top(pi, n):
    P_inv = [0] * n
    for blk in pi:
        sb = sorted(blk); k = len(sb)
        for i in range(k):
            P_inv[sb[(i + 1) % k] - 1] = sb[i] - 1
    Kp = [(P_inv[x] + 1) % n for x in range(n)]
    seen, ans = [False] * n, 1
    for x in range(n):
        if not seen[x]:
            sz, cur = 0, x
            while not seen[cur]:
                seen[cur] = True; sz += 1; cur = Kp[cur]
            ans *= ((-1) ** (sz - 1)) * catalan(sz - 1)
    return Fraction(ans)


def lasserre_volume_q(ineqs, dim):
    if dim == 0:
        return ZERO if any(r < ZERO for _, r in ineqs) else ONE
    if dim == 1:
        lo = hi = None
        for (c,), r in ineqs:
            if c == ZERO:
                if r < ZERO:
                    return ZERO
            elif c > ZERO:
                v = r / c; hi = v if hi is None else min(hi, v)
            else:
                v = r / c; lo = v if lo is None else max(lo, v)
        return ZERO if (lo is None or hi is None or hi <= lo) else hi - lo
    nmap = {}
    for c, r in ineqs:
        nz = next((x for x in c if x != ZERO), None)
        if nz is None:
            if r < ZERO:
                return ZERO
            continue
        sc = abs(nz)
        key = tuple(x / sc for x in c)
        nr = r / sc
        if key not in nmap or nr < nmap[key]:
            nmap[key] = nr
    clean = list(nmap.items())
    for key, r in clean:
        neg = tuple(-x for x in key)
        if neg in nmap and r + nmap[neg] <= ZERO:
            return ZERO
    tot = ZERO
    for idx, (key, rhs) in enumerate(clean):
        if rhs == ZERO:
            continue
        k = next(j for j in range(dim) if key[j] != ZERO)
        ak = key[k]
        sub, ok = [], True
        for j_idx, (c2, r2) in enumerate(clean):
            if j_idx == idx:
                continue
            fac = c2[k] / ak
            nc = tuple(c2[j] - fac * key[j] for j in range(dim) if j != k)
            nr = r2 - fac * rhs
            if all(x == ZERO for x in nc):
                if nr < ZERO:
                    ok = False; break
            else:
                sub.append((nc, nr))
        if ok:
            tot += (rhs / abs(ak)) * lasserre_volume_q(sub, dim - 1)
    return tot / Fraction(dim)


def verify_part2b_free_prob(is_p, lam):
    t0 = time.perf_counter()
    print("=" * 84)
    print("PART II-B: Speicher Free Cumulants & Reflected-Prime Hankel Ensembles")
    print("=" * 84)

    # 1. Full NC(2,4,6,8) Kreweras-Mobius inversion over Q
    nc_even = {}
    for n in (2, 4, 6, 8):
        ncs = list(gen_all_nc(tuple(range(1, n + 1))))
        assert len(ncs) == catalan(n)
        nc_even[n] = [p for p in ncs if all(len(b) % 2 == 0 for b in p)]
        assert len(nc_even[n]) == math.comb(3 * (n // 2), n // 2) // (n + 1)
    def mobius_kaps(mu):
        return {
            n: sum(math.prod(Fraction(mu[len(b)]) for b in pi) * mobius_nc_to_top(pi, n) for pi in nc_even[n])
            for n in sorted(mu)
        }
    assert mobius_kaps({2: ONE, 4: Fraction(2), 6: Fraction(5), 8: Fraction(14)}) == {2: ONE, 4: ZERO, 6: ZERO, 8: ZERO}
    assert mobius_kaps({2: ONE, 4: Fraction(2), 6: Fraction(11, 2), 8: Fraction(281, 15)}) == {2: ONE, 4: ZERO, 6: Fraction(1, 2), 8: Fraction(11, 15)}
    assert mobius_kaps({2: ONE, 4: Fraction(8, 3), 6: Fraction(11)}) == {2: ONE, 4: Fraction(2, 3), 6: Fraction(2)}
    assert mobius_kaps({2: ONE, 4: Fraction(2), 6: Fraction(6), 8: Fraction(24)}) == {2: ONE, 4: ZERO, 6: ONE, 8: Fraction(2)}
    assert mobius_kaps({2: ONE, 4: Fraction(3), 6: Fraction(15), 8: Fraction(105)}) == {2: ONE, 4: ONE, 6: Fraction(4), 8: Fraction(27)}

    # 2. First-principles exact-Q Lasserre polytope volumes (24 Hankel + 15 Toeplitz pairings)
    hank_v = {}
    for k in (2, 3, 4):
        vols = []
        for perm in itertools.permutations(range(k)):
            eqs = []
            for a in range(k):
                row = [ZERO] * (2 * k); row[2 * a] += ONE; row[2 * a + 1] += ONE
                b = 2 * perm[a] + 1; row[b] -= ONE; row[(b + 1) % (2 * k)] -= ONE
                eqs.append(row)
            R = rref_q(eqs)
            pivs = [next(c for c in range(2 * k) if row[c] != ZERO) for row in R]
            free = [c for c in range(2 * k) if c not in pivs]
            d = len(free)
            ineqs = []
            for m in range(d):
                e = tuple(ONE if j == m else ZERO for j in range(d))
                ineqs.extend([(e, ONE), (tuple(-x for x in e), ZERO)])
            for row in R:
                expr = tuple(-row[free[m]] for m in range(d))
                ineqs.extend([(expr, ONE), (tuple(-x for x in expr), ZERO)])
            vols.append(lasserre_volume_q(ineqs, d))
        hank_v[2 * k] = (sum(vols), Counter(vols))
    assert hank_v[4][0] == Fraction(2) and hank_v[6][0] == Fraction(11, 2) and hank_v[8][0] == Fraction(281, 15)
    assert hank_v[8][1] == Counter({ONE: 14, Fraction(1, 2): 8, Fraction(11, 30): 2})

    def gen_pairings(elems):
        if not elems:
            yield ()
            return
        a = elems[0]
        for i in range(1, len(elems)):
            for rest in gen_pairings(elems[1:i] + elems[i + 1 :]):
                yield ((a, elems[i]),) + rest
    toep_v = {}
    for k in (2, 3):
        vols = []
        for pr in gen_pairings(tuple(range(2 * k))):
            eqs = []
            for a, b in pr:
                row = [ZERO] * (2 * k); row[(a + 1) % (2 * k)] += ONE; row[a] -= ONE
                row[(b + 1) % (2 * k)] += ONE; row[b] -= ONE; eqs.append(row)
            R = rref_q(eqs)
            pivs = [next(c for c in range(2 * k) if row[c] != ZERO) for row in R]
            free = [c for c in range(2 * k) if c not in pivs]
            d = len(free)
            ineqs = []
            for m in range(d):
                e = tuple(ONE if j == m else ZERO for j in range(d))
                ineqs.extend([(e, ONE), (tuple(-x for x in e), ZERO)])
            for row in R:
                expr = tuple(-row[free[m]] for m in range(d))
                ineqs.extend([(expr, ONE), (tuple(-x for x in expr), ZERO)])
            vols.append(lasserre_volume_q(ineqs, d))
        toep_v[2 * k] = (sum(vols), Counter(vols))
    assert toep_v[4][0] == Fraction(8, 3) and toep_v[6][0] == Fraction(11)
    assert toep_v[6][1] == Counter({ONE: 5, Fraction(2, 3): 6, Fraction(1, 2): 4})
    print("[2.2a PASS] NC(2..8) Kreweras-Mobius & Lasserre polytopes: Hankel kappa=(1,0,1/2,11/15), Toeplitz=(1,2/3,2).")

    # 3. Bipartite-block Hankel spectra ([0, 512] & [50000, 50384]) + fixed-Q bias repair at N=92,378
    def ols_peel(arr, Q, offset=0):
        L = len(arr); s0 = s1 = s2 = y0 = y1 = 0.0
        for i in range(L):
            n = i + offset
            if n >= 2 and math.gcd(n, Q) == 1:
                u = 1.0 / math.log(n + 2.0)
                s0 += 1.0; s1 += u; s2 += u * u; y0 += arr[i]; y1 += arr[i] * u
        det = s0 * s2 - s1 * s1
        a, b = (s2 * y0 - s1 * y1) / det, (-s1 * y0 + s0 * y1) / det
        return [arr[i] - (a + b / math.log(i + offset + 2.0)) if (i + offset >= 2 and math.gcd(i + offset, Q) == 1) else 0.0 for i in range(L)]

    def spec_stats(eigs):
        M = len(eigs)
        sig = math.sqrt(sum(x * x for x in eigs) / M)
        z = [x / sig for x in eigs]
        m4 = sum(x ** 4 for x in z) / M
        m6 = sum(x ** 6 for x in z) / M
        return sig, z, m4, m6, m4 - 2.0, m6 - 6.0 * m4 + 7.0

    N2, M2 = 512, 257
    true2 = [1.0 if is_p[i] else 0.0 for i in range(N2 + 1)]
    wmin7 = [float(1 + lam[i]) if (i >= 2 and math.gcd(i, 210) == 1) else 0.0 for i in range(N2 + 1)]
    rng = random.Random(20261227)
    adark2 = true2[:]
    for p in [p for p in range(N2 // 2, N2) if is_p[p] and is_p[N2 - p]]:
        adark2[p if rng.random() < 0.5 else (N2 - p)] = 0.0
    ft_t, ft_w, ft_a = ols_peel(true2, 210), ols_peel(wmin7, 210), ols_peel(adark2, 210)
    assert max(abs(ft_w[n] + 2.0 * ft_t[n]) for n in range(N2 + 1)) < 1e-13
    sig_t, z_t, m4_t, m6_t, k4_t, _ = spec_stats(bipartite_hankel_eigs(ft_t, M2))
    sig_w, z_w, _, _, _, _ = spec_stats(bipartite_hankel_eigs(ft_w, M2))
    sig_a, z_a, _, _, _, _ = spec_stats(bipartite_hankel_eigs(ft_a, M2))
    assert max(abs(z_t[i] + z_t[M2 - 1 - i]) for i in range(M2)) < 1e-12
    w2_wt = math.sqrt(sum((a - b) ** 2 for a, b in zip(z_w, z_t)) / M2)
    w2_at = math.sqrt(sum((a - b) ** 2 for a, b in zip(z_a, z_t)) / M2)
    hw_at = math.sqrt(sum(min(n + 1, N2 + 1 - n) * (ft_a[n] / sig_a - ft_t[n] / sig_t) ** 2 for n in range(N2 + 1)) / M2)
    assert w2_wt < 1e-12 and w2_at <= hw_at + 1e-12 and abs(m4_t - 2.1253) < 2e-4
    tr_mat = sum(ft_t[i + j] * ft_t[N2 - i - j] for i in range(M2) for j in range(M2))
    tr_sum = sum(min(n + 1, N2 + 1 - n) * ft_t[n] * ft_t[N2 - n] for n in range(N2 + 1))
    tr2_t = sum(min(n + 1, N2 + 1 - n) * ft_t[n] ** 2 for n in range(N2 + 1))
    assert abs(tr_mat - tr_sum) < 1e-11 and abs(tr_sum / tr2_t - 0.02735) < 5e-5
    rho_a512 = sum(min(n + 1, N2 + 1 - n) * ft_a[n] * ft_a[N2 - n] for n in range(N2 + 1)) / sum(min(n + 1, N2 + 1 - n) * ft_a[n] ** 2 for n in range(N2 + 1))
    assert rho_a512 < -0.20

    # Shifted non-degenerate flat window [50000, 50384]
    L0, M3 = 50000, 193
    W3 = 2 * M3 - 1
    assert sum(1 for i in range(W3) if math.gcd(L0 + i, 210) == 1 and (not is_p[L0 + i]) and lam[L0 + i] == -1) == 9
    ft_t3 = ols_peel([1.0 if is_p[L0 + i] else 0.0 for i in range(W3)], 210, offset=L0)
    ft_w3 = ols_peel([float(1 + lam[L0 + i]) if math.gcd(L0 + i, 210) == 1 else 0.0 for i in range(W3)], 210, offset=L0)
    _, _, m4_t3, _, _, _ = spec_stats(bipartite_hankel_eigs(ft_t3, M3))
    _, _, m4_w3, _, _, _ = spec_stats(bipartite_hankel_eigs(ft_w3, M3))
    assert abs(m4_t3 - 1.9084) < 2e-4 and abs(m4_w3 - 2.0671) < 2e-4

    # Fixed-Q peeling unpeeled-prime Theta(1/ln N) bias check at N = 92,378 = 2*11*13*17*19
    N_bias = 2 * 11 * 13 * 17 * 19
    ft_b = ols_peel([1.0 if is_p[i] else 0.0 for i in range(N_bias + 1)], 210)
    rho_b = (
        sum(min(n + 1, N_bias + 1 - n) * ft_b[n] * ft_b[N_bias - n] for n in range(N_bias + 1))
        / sum(min(n + 1, N_bias + 1 - n) * ft_b[n] ** 2 for n in range(N_bias + 1))
    )
    S2_full = 2.0 * PI2_CONST * (10 / 9) * (12 / 11) * (16 / 15) * (18 / 17)
    S2_210 = 2.0 * (3 * 1 / 4) * (5 * 3 / 16) * (7 * 5 / 36)
    bias_pred = ((S2_full - S2_210) / math.log(N_bias * 0.5)) / (1.0 - (210.0 / 48.0) / math.log(N_bias * 0.5))
    assert abs(rho_b - 0.06954) < 2e-4 and abs(rho_b - bias_pred) / bias_pred < 0.01
    assert rho_b > 6.0 * math.sqrt(math.log(N_bias) / N_bias)
    print(
        f"[2.2b PASS] Bipartite Hankel [0,512] & [50k,50.38k] (9 odd-Om>=3) exact; "
        f"fixed-Q bias at N=92378: rho_ref={rho_b:+.5f} (pred {bias_pred:+.5f}, 6.2x above (N/lnN)^-1/2). "
        f"[{time.perf_counter()-t0:.2f}s]\n"
    )


# =============================================================================
# PART II-C: HL4 EULER POLE MIRACLE & 145,001-EVEN COMET HALF-GAUSSIAN
# =============================================================================

def gl_integrate(func, a, b, panels=10):
    h = (b - a) / panels
    tot = 0.0
    for k in range(panels):
        mid = a + (k + 0.5) * h
        half = 0.5 * h
        for x, w in zip(GL8_X, GL8_W):
            tot += w * func(mid + half * x)
    return tot * 0.5 * h


def central_cumulants_4(xs):
    n = len(xs)
    mu = sum(xs) / n
    s2 = s3 = s4 = 0.0
    for x in xs:
        d = x - mu
        d2 = d * d
        s2 += d2
        s3 += d2 * d
        s4 += d2 * d2
    v = s2 / n
    k3 = s3 / n
    k4 = s4 / n - 3.0 * v * v
    return n, mu, v, k3, k4, k3 / (v ** 1.5), k4 / (v * v)


def verify_part2c_comet():
    t0 = time.perf_counter()
    print("=" * 84)
    print("PART II-C: HL4 Euler Pole Miracle & 145,001-Even Goldbach Comet Half-Gaussian")
    print("=" * 84)

    # 1. 4,723 exact-Q HL4 orthogonal Ramanujan & Universal Euler Pole checks (q<=37, ALL residues)
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    checks = 0
    for q in odd_primes:
        for r in range(q):
            s2_q = Fraction(q, q - 1) if r == 0 else Fraction(q * (q - 2), (q - 1) ** 2)
            mean_c = ZERO
            for h in range(q):
                valid = sum(
                    1 for n1 in range(q)
                    if (n1 % q) and ((r - n1) % q) and ((n1 + h) % q) and ((r - n1 - h) % q)
                )
                ratio = (Fraction(valid, q) / (Fraction(q - 1, q) ** 4)) / (s2_q * s2_q)
                mean_c += ratio
                cq = lambda x: Fraction(q - 1) if (x % q == 0) else Fraction(-1)
                Aq = (cq(h) / Fraction((q - 1) ** 2)) if r == 0 else ((2 * cq(h) + cq(h - r) + cq(h + r)) / Fraction((q - 2) ** 2))
                assert ratio == ONE + Aq
                if h == 0:
                    assert (Fraction(q - 1, q) ** 2) * (ONE + Aq) == ONE / s2_q
                checks += 1
            assert mean_c == Fraction(q)
    assert checks == 4723

    # 2. Perron subleading shifts X=10k -> 100k + Richardson extrapolation -> ln(q)/q
    NMAX = 300000
    sv, pr_all = sieve_bytes(NMAX)
    pr_odd = pr_all[1:]
    perron = {}
    for X in (10000, 100000):
        subs = {}
        for nd in (1, 3, 5, 7, 105):
            s2 = 2.0 * PI2_CONST
            for p in (3, 5, 7):
                if nd % p == 0:
                    s2 *= (p - 1.0) / (p - 2.0)
            vals = [0.0] * (X + 1); vals[1] = 1.0
            for p in pr_odd:
                if p > X:
                    break
                wp = (1.0 / (p - 1.0)) if (nd % p == 0) else (2.0 / (p - 2.0))
                hi = X // p
                if hi % 2 == 0:
                    hi -= 1
                for d in range(hi, 0, -2):
                    if vals[d]:
                        vals[d * p] = vals[d] * wp
            Lx = math.log(X)
            subs[nd] = (sum(vals[1::2]) * 2.0 * s2 / (Lx * Lx) - 0.5) * Lx
        perron[X] = {q: subs[q] - subs[1] for q in (3, 5, 7, 105)}
    inv1, inv2 = 1.0 / math.log(10000.0), 1.0 / math.log(100000.0)
    for q in (3, 5, 7):
        y1, y2 = perron[10000][q], perron[100000][q]
        ext = y2 - ((y1 - y2) / (inv1 - inv2)) * inv2
        assert abs(ext - math.log(q) / q) < 0.02
    print(f"[2.3a PASS] {checks:,} exact-Q HL4 Euler-pole checks (q<=37, all residues) & Perron extrapolation -> ln(q)/q.")

    # 3. 145,001-even Goldbach Comet census ([10k, 300k]) via 32-bit Kronecker + Gauss-Legendre
    half = NMAX // 2
    pi_cnt = [0] * (NMAX + 1)
    c_run = 0
    for i in range(NMAX + 1):
        if sv[i]:
            c_run += 1
        pi_cnt[i] = c_run
    buf = bytearray(4 * half)
    for k in range(1, half):
        if sv[2 * k + 1]:
            buf[4 * k] = 1
    sq_b = (int.from_bytes(buf, "little") ** 2).to_bytes(8 * half, "little")
    r2_u = [0] * (half + 1)
    for m in range(3, half + 1):
        pos = 4 * (m - 1)
        r2_o = sq_b[pos] | (sq_b[pos + 1] << 8) | (sq_b[pos + 2] << 16) | (sq_b[pos + 3] << 24)
        r2_u[m] = (r2_o + (1 if sv[m] else 0)) // 2
    for N_chk in (10000, 12346, 50000, 99998, 150004, 210000, 271828, 300000):
        assert r2_u[N_chk // 2] == sum(1 for p in range(3, N_chk // 2 + 1, 2) if sv[p] and sv[N_chk - p])

    S2 = [2.0 * PI2_CONST] * (half + 1)
    for p in pr_odd:
        if p > half:
            break
        fac = (p - 1.0) / (p - 2.0)
        for m in range(p, half + 1, p):
            S2[m] *= fac
    step = 500
    gn = [i * step for i in range(2, NMAX // step + 4)]
    gJ = [2.0 * gl_integrate(lambda u, N=n: math.exp(u) / (u * math.log(N - math.exp(u))), math.log(2.0), math.log(n * 0.5), 10) for n in gn]
    gL = [gl_integrate(lambda u: math.exp(u) / u, math.log(2.0), math.log(float(n)), 10) for n in gn]

    def interp4(gy, N):
        idx = max(0, min(len(gn) - 4, N // step - 3))
        t = (N - gn[idx]) / step
        y0, y1, y2, y3 = gy[idx], gy[idx + 1], gy[idx + 2], gy[idx + 3]
        return (
            -(t - 1.0) * (t - 2.0) * (t - 3.0) / 6.0 * y0
            + t * (t - 2.0) * (t - 3.0) / 2.0 * y1
            - t * (t - 1.0) * (t - 3.0) / 2.0 * y2
            + t * (t - 1.0) * (t - 2.0) / 6.0 * y3
        )

    Ns, Z_deb = [], []
    for m in range(5000, half + 1):
        N = 2 * m
        rhl = 0.5 * S2[m] * interp4(gJ, N)
        rp = pi_cnt[N] / interp4(gL, N)
        Ns.append(N)
        Z_deb.append((r2_u[m] - rp * rp * rhl) / math.sqrt(rhl))

    n_tot, mu_d, F_d, _, _, g1_d, g2_d = central_cumulants_4(Z_deb)
    se1, se2 = math.sqrt(6.0 / n_tot), math.sqrt(24.0 / n_tot)
    assert n_tot == 145001 and abs(g1_d - (-0.02622)) < 2e-4 and abs(g2_d - 0.04612) < 2e-4

    # Exact 5-term Law of Total Cumulants on gcd(N,30), N mod 6, N mod 30, N mod 210
    ltc = {}
    for label, kfn in (
        ("gcd(N,30)", lambda N: math.gcd(N, 30)),
        ("N mod 6", lambda N: N % 6),
        ("N mod 30", lambda N: N % 30),
        ("N mod 210", lambda N: N % 210),
    ):
        grp = defaultdict(list)
        for N, z in zip(Ns, Z_deb):
            grp[kfn(N)].append(z)
        ps, ms, vs, k3s, k4s = [], [], [], [], []
        for arr in grp.values():
            ng, mg, vg, k3g, k4g, _, _ = central_cumulants_4(arr)
            ps.append(ng / n_tot); ms.append(mg); vs.append(vg); k3s.append(k3g); k4s.append(k4g)
        mb = sum(p * m for p, m in zip(ps, ms))
        vw = sum(p * v for p, v in zip(ps, vs))
        vb = sum(p * (m - mb) ** 2 for p, m in zip(ps, ms))
        vt = vw + vb
        k3_w = sum(p * k for p, k in zip(ps, k3s))
        k3_c = 3.0 * sum(p * (m - mb) * (v - vw) for p, m, v in zip(ps, ms, vs))
        k3_m = sum(p * (m - mb) ** 3 for p, m in zip(ps, ms))
        k4_w = sum(p * k for p, k in zip(ps, k4s))
        k4_v = 3.0 * sum(p * (v - vw) ** 2 for p, v in zip(ps, vs))
        k4_cm = 6.0 * sum(p * (v - vw) * ((m - mb) ** 2 - vb) for p, m, v in zip(ps, ms, vs))
        k4_m = sum(p * (m - mb) ** 4 for p, m in zip(ps, ms)) - 3.0 * vb * vb
        k4_mk = 4.0 * sum(p * (m - mb) * (k - k3_w) for p, m, k in zip(ps, ms, k3s))
        assert abs(vt - F_d) < 1e-13 and abs((k3_w + k3_c + k3_m) / (vt ** 1.5) - g1_d) < 1e-12
        assert abs((k4_w + k4_v + k4_cm + k4_m + k4_mk) / (vt * vt) - g2_d) < 1e-12
        ltc[label] = (k3_w / (vt ** 1.5), k4_w / (vt * vt), k4_v / (vt * vt), k4_cm / (vt * vt), (k4_m + k4_mk) / (vt * vt))

    g1_210, g2_210, var_210, cov_210, rest_210 = ltc["N mod 210"]
    assert abs(g1_210) < 0.5 * se1 and abs(g2_210) < 0.5 * se2
    share_v, share_c = var_210 / g2_d, cov_210 / g2_d
    assert abs(100.0 * share_v - 51.0) < 1.0 and abs(100.0 * share_c - 53.6) < 1.0

    # Mod-15 & Mod-21 QR Chebyshev asymmetry (exact ordered-pair square counts & 13.1x swing)
    sq15 = sorted(set((x * x) % 15 for x in range(1, 15) if math.gcd(x, 15) == 1))
    sq21 = sorted(set((x * x) % 21 for x in range(1, 21) if math.gcd(x, 21) == 1))
    assert sq15 == [1, 4] and sq21 == [1, 4, 16] and all(s % 3 == 1 for s in sq15 + sq21)
    u15 = [x for x in range(1, 15) if math.gcd(x, 15) == 1]
    grp30 = defaultdict(list)
    for N, z in zip(Ns, Z_deb):
        grp30[N % 30].append(z)
    m3_1 = [central_cumulants_4(grp30[r])[1] for r in (4, 10, 16, 22, 28)]
    m3_2 = [central_cumulants_4(grp30[r])[1] for r in (2, 8, 14, 20, 26)]
    sq_cnt = {
        r: Fraction(sum((1 if a in sq15 else 0) + (1 if b in sq15 else 0) for a in u15 for b in u15 if (a + b) % 15 == r % 15),
                    sum(1 for a in u15 for b in u15 if (a + b) % 15 == r % 15))
        for r in (2, 8, 14, 20, 26)
    }
    assert sq_cnt == {2: Fraction(4, 3), 8: Fraction(4, 3), 20: ONE, 14: Fraction(2, 3), 26: Fraction(2, 3)}
    swing = (max(m3_2) - min(m3_2)) / (max(m3_1) - min(m3_1))
    assert abs(swing - 13.1) < 0.2
    print(
        f"[2.3b PASS] 145,001-even Comet: unstrat g1={g1_d:+.5f}, g2={g2_d:+.5f}; N mod 210 collapse "
        f"g1_w={g1_210:+.5f} ({g1_210/se1:+.2f}s), g2_w={g2_210:+.5f} ({g2_210/se2:+.2f}s);\n"
        f"            repaired kurtosis split: 3Var(v)/v^2={var_210:+.5f} ({100*share_v:.1f}%) + "
        f"6Cov(v,dm^2)/v^2={cov_210:+.5f} ({100*share_c:.1f}%) + rest={rest_210:+.5f}; Mod-15 QR swing={swing:.1f}x. "
        f"[{time.perf_counter()-t0:.2f}s]\n"
    )


def main():
    t_all = time.perf_counter()
    print("SV-106 AUDITED VERIFICATION SUITE (Fixed-N SDP/Boolean + Wasserstein/Free-Prob/Comet)")
    print("Honest Goal Verdict: Fixed-even integer binary Goldbach (1+1) remains OPEN (0% parity elimination).\n")
    _, spf, is_p, lam = sieve_spf(100000)
    verify_part1_sdp_and_boolean(is_p, spf)
    verify_part2a_wasserstein()
    verify_part2b_free_prob(is_p, lam)
    verify_part2c_comet()
    dt = time.perf_counter() - t_all
    print("=" * 84)
    print(f"ALL SV-106 AUDITED ASSERTIONS PASSED in {dt:.2f}s.")
    print("=" * 84)


if __name__ == "__main__":
    main()
