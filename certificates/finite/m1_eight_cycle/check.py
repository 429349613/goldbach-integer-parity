#!/usr/bin/env python3
"""
Independent cross-platform pure-stdlib Python 3 verification certificate for:
  - M1: Vaughan Eight-Cycle Schatten Trace (U = V = floor(N^{9/40}), k* = 4)
  - M2: Tail-Smoothed Heath-Brown K = 2 Fourth-Moment Companion

Portability guarantees:
  - Python 3 standard library only (math, fractions, cmath, time, sys).
  - Zero external packages, zero OS-specific modules, cross-platform Windows/Linux.
  - Runs cleanly under: python3 -E -S -B -X utf8
"""

from array import array
import cmath
import gc
import math
import sys
import time
from fractions import Fraction

C2_TWIN = 0.6601618158468696
W0_SMOOTH = 1.0
W1_SMOOTH = -47.0 / 60.0
W2_SMOOTH = 7478.0 / 3600.0 - (math.pi * math.pi) / 6.0


# =============================================================================
# Core Arithmetic & Linear Algebra Primitives (Pure Stdlib)
# =============================================================================

def build_sieves(nmax):
    """Linear sieve for mu, liouville lam, phi, is_prime, and von Mangoldt."""
    mu = [0] * (nmax + 1)
    lam = [0] * (nmax + 1)
    phi = [0] * (nmax + 1)
    spf = [0] * (nmax + 1)
    is_prime = bytearray(nmax + 1)
    primes = []
    mu[1] = 1
    lam[1] = 1
    phi[1] = 1
    spf[1] = 1
    for i in range(2, nmax + 1):
        if spf[i] == 0:
            spf[i] = i
            is_prime[i] = 1
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            phi[i] = i - 1
        for p in primes:
            ip = i * p
            if ip > nmax:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            if i % p == 0:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                break
            else:
                mu[ip] = -mu[i]
                phi[ip] = phi[i] * (p - 1)
    von_mangoldt = array("d", [0.0]) * (nmax + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= nmax:
            von_mangoldt[pk] = lp
            pk *= p
    del spf, primes
    return mu, lam, phi, is_prime, von_mangoldt


def factor_prime_powers(n):
    """Return list of (p, e) for n >= 1."""
    res = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if x > 1:
        res.append((x, 1))
    return res


def singular_series(n):
    """Binary Goldbach singular series S(N)."""
    if n % 2 != 0:
        return 0.0
    val = 2.0 * C2_TWIN
    for p, _ in factor_prime_powers(n):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def ramanujan_sum(q, m, mu):
    """Exact integer Ramanujan sum c_q(m) = sum_{d | gcd(q, m)} d * mu(q/d)."""
    g = math.gcd(q, m)
    total = 0
    d = 1
    while d * d <= g:
        if g % d == 0:
            total += d * mu[q // d]
            d2 = g // d
            if d2 != d:
                total += d2 * mu[q // d2]
        d += 1
    return total


def compute_a_U(U, nmax, mu):
    """Exact integer array a_U(m) = sum_{d | m, d <= U} mu(d) for 0 <= m <= nmax."""
    a = [0] * (nmax + 1)
    lim = min(U, nmax)
    for d in range(1, lim + 1):
        md = mu[d]
        if md:
            for m in range(d, nmax + 1, d):
                a[m] += md
    return a


def compute_b_U(U, nmax, mu, von_mangoldt):
    """Vaughan b_U = mu_{<=U} * Lambda_{<=U} up to min(nmax, U*U)."""
    b = [0.0] * (nmax + 1)
    lim = min(U, nmax)
    for d in range(1, lim + 1):
        md = mu[d]
        if not md:
            continue
        emax = min(U, nmax // d)
        for e in range(2, emax + 1):
            le = von_mangoldt[e]
            if le:
                b[d * e] += md * le
    return b


def W_full(t):
    if 0.0 < t < 1.0:
        u = t * (1.0 - t)
        return 30.0 * u * u
    return 0.0


def F_full(t):
    if t <= 0.0:
        return 0.0
    if t >= 1.0:
        return 1.0
    return t * t * t * (10.0 - 15.0 * t + 6.0 * t * t)


def legendre(a, p):
    r = a % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def smallest_prim_root(p):
    phi = p - 1
    fac = [q for q, _ in factor_prime_powers(phi)]
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in fac):
            return g
    raise ValueError(f"No primitive root for {p}")


def build_dlog_prime(p):
    g = smallest_prim_root(p)
    dlog = [0] * p
    x = 1
    for e in range(p - 1):
        dlog[x] = e
        x = (x * g) % p
    return g, dlog


def next_prime(x, is_prime):
    n = x + 1
    while n < len(is_prime) and not is_prime[n]:
        n += 1
    if n >= len(is_prime):
        raise ValueError("Sieve bound too small for next_prime")
    return n


# =============================================================================
# Fast Sparse + Low-Rank Matrix & Non-Backtracking 8-Cycle Engine
# =============================================================================

def sym_tr_sq(A):
    """Exact ||A^2||_F^2 = tr(A^4) for symmetric A without allocating A^2."""
    n = len(A)
    sp = math.sumprod
    diag_sum = 0.0
    off_sum = 0.0
    for i in range(n):
        ai = A[i]
        d = sp(ai, ai)
        diag_sum += d * d
        for j in range(i + 1, n):
            v = sp(ai, A[j])
            off_sum += v * v
    return diag_sum + 2.0 * off_sum


def sym_matmul(A, B):
    """Return symmetric matrix A @ B^T using C-speed math.sumprod (half work)."""
    n = len(A)
    sp = math.sumprod
    C = [[0.0] * n for _ in range(n)]
    for i in range(n):
        ai = A[i]
        ci = C[i]
        for j in range(i, n):
            v = sp(ai, B[j])
            ci[j] = v
            C[j][i] = v
    return C


def sparse_sq(rows, n):
    """For symmetric sparse matrix A (rows[i] = [(j, val)]), return dense symmetric A^2 (half work)."""
    G = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gi = G[i]
        for k, aik in rows[i]:
            for j, akj in rows[k]:
                if j >= i:
                    gi[j] += aik * akj
    for i in range(n):
        gi = G[i]
        for j in range(i + 1, n):
            G[j][i] = gi[j]
    return G


def sparse_mat_times_dense(rows, X):
    """Compute A @ X for sparse A (n x n) and dense X (n x m)."""
    n = len(rows)
    m = len(X[0]) if n else 0
    Y = [[0.0] * m for _ in range(n)]
    for i in range(n):
        yi = Y[i]
        for k, aik in rows[i]:
            xk = X[k]
            for j in range(m):
                yi[j] += aik * xk[j]
    return Y


def dense_times_sparse_sym(X, rows):
    """Compute X @ A for dense X (n x n) and symmetric sparse A."""
    n = len(rows)
    Y = [[0.0] * n for _ in range(n)]
    for i in range(n):
        xi = X[i]
        yi = Y[i]
        for k in range(n):
            xik = xi[k]
            if xik:
                for j, akj in rows[k]:
                    yi[j] += xik * akj
    return Y


def power_iter_sig1_sparse(rows, n, Q=None, iters=50):
    """Largest singular value of symmetric A (or P A P if Q provided)."""
    if n == 0:
        return 0.0
    sp = math.sumprod
    # Deterministic non-trivial start vector
    v = [math.sin(1.234567 * (i + 1)) + 0.5 * math.cos(0.713 * (i + 1)) for i in range(n)]
    if Q:
        for q in Q:
            d = sp(q, v)
            v = [a - d * b for a, b in zip(v, q)]
    nm = math.sqrt(sp(v, v))
    if nm < 1e-15:
        return 0.0
    v = [a / nm for a in v]
    for _ in range(iters):
        # y = A v
        y = [0.0] * n
        for i in range(n):
            s = 0.0
            for j, aij in rows[i]:
                s += aij * v[j]
            y[i] = s
        if Q:
            for q in Q:
                d = sp(q, y)
                y = [a - d * b for a, b in zip(y, q)]
        # Apply A again to work on A^2 (positive semidefinite, avoids +-eigenvalue oscillation)
        z = [0.0] * n
        for i in range(n):
            s = 0.0
            for j, aij in rows[i]:
                s += aij * y[j]
            z[i] = s
        if Q:
            for q in Q:
                d = sp(q, z)
                z = [a - d * b for a, b in zip(z, q)]
        nm = math.sqrt(sp(z, z))
        if nm < 1e-30:
            return 0.0
        v = [a / nm for a in z]
    # Rayleigh quotient of A^2
    y = [0.0] * n
    for i in range(n):
        s = 0.0
        for j, aij in rows[i]:
            s += aij * v[j]
        y[i] = s
    if Q:
        for q in Q:
            d = sp(q, y)
            y = [a - d * b for a, b in zip(y, q)]
    return math.sqrt(max(0.0, sp(y, y)))


def sparse_tr8_nb8_sig1(rows, n, need_nb8=True):
    """Exact tr_8(A), optional NB_8(A), and sigma_1(A) for symmetric sparse matrix A."""
    if n == 0:
        return 0.0, 0.0, 0.0
    sp = math.sumprod
    # G = A^2 (exact symmetric)
    G = sparse_sq(rows, n)
    sig1 = power_iter_sig1_sparse(rows, n, iters=45)
    if not need_nb8:
        tr8 = sym_tr_sq(G)
        del G
        return tr8, None, sig1

    # tr_8(A) = ||G^2||_F^2 = tr(G^4)
    G2 = sym_matmul(G, G)
    tr8 = sum(sp(row, row) for row in G2)

    # S_k(s) = sum_r A_{rs}^{2k}
    S1 = [G[s][s] for s in range(n)]
    S2 = [0.0] * n
    S3 = [0.0] * n
    S4 = [0.0] * n
    rows3 = [[] for _ in range(n)]
    for i in range(n):
        r3 = rows3[i]
        s2 = s3 = s4 = 0.0
        for j, v in rows[i]:
            v2 = v * v
            v3 = v2 * v
            v4 = v2 * v2
            r3.append((j, v3))
            s2 += v4
            s3 += v4 * v2
            s4 += v4 * v4
        S2[i] = s2
        S3[i] = s3
        S4[i] = s4

    # H = G - diag(G); exact algebraic identity H^2 = G^2 - G D - D G + D^2 saves an O(n^3) matmul!
    H = [row[:] for row in G]
    H2 = [[0.0] * n for _ in range(n)]
    tr_H4 = 0.0
    for i in range(n):
        H[i][i] = 0.0
        di = S1[i]
        gi = G[i]
        g2i = G2[i]
        h2i = H2[i]
        dval = g2i[i] - gi[i] * (2.0 * di) + di * di
        h2i[i] = dval
        tr_H4 += dval * dval
        for j in range(i + 1, n):
            v = g2i[j] - gi[j] * (di + S1[j])
            h2i[j] = v
            H2[j][i] = v
            tr_H4 += 2.0 * v * v
    del G, G2

    # Symmetric T = A diag(S1) A^T - A3 A^T - A A3^T + diag(A A3^T) (upper triangle only)
    tr_TH2 = 0.0
    tr_T2 = 0.0
    for i in range(n):
        ti = {}
        for k, aik in rows[i]:
            sk = S1[k]
            aik_sk = aik * sk
            aik3 = aik * aik * aik
            for j, akj in rows[k]:
                if j >= i:
                    ti[j] = ti.get(j, 0.0) + aik_sk * akj - aik3 * akj - aik * (akj * akj * akj)
        tii = ti.get(i, 0.0) + S2[i]
        h2i = H2[i]
        tr_TH2 += tii * h2i[i]
        tr_T2 += tii * tii
        for j, v in ti.items():
            if j > i:
                tr_TH2 += 2.0 * v * h2i[j]
                tr_T2 += 2.0 * v * v
    del H2

    # tr(U H): use cyclic trace with W1 = A H (sparse * dense)
    AH = sparse_mat_times_dense(rows, H)
    tr_UH = 0.0
    for s in range(n):
        ahs = AH[s]
        c1 = S1[s] * S1[s] - S2[s]
        c2 = -2.0 * S1[s]
        acc = 0.0
        for i, v in rows[s]:
            v2 = v * v
            v3 = v2 * v
            v5 = v3 * v2
            acc += (c1 * v + c2 * v3 + 2.0 * v5) * ahs[i]
        tr_UH += acc
    del AH

    # Term 4: sparse A3 @ A3^T dotted with symmetric zero-diagonal H (j > i only, x2)
    for i in range(n):
        hi = H[i]
        row_acc = {}
        for k, a3ik in rows3[i]:
            for j, a3kj in rows3[k]:
                if j > i:
                    row_acc[j] = row_acc.get(j, 0.0) + a3ik * a3kj
        for j, val in row_acc.items():
            tr_UH += 2.0 * val * hi[j]
    del H, rows3

    E1234 = 0.0
    for s in range(n):
        s1, s2, s3, s4 = S1[s], S2[s], S3[s], S4[s]
        E1234 += s1 ** 4 - 4.0 * s2 * s1 * s1 + 4.0 * s3 * s1 + 2.0 * s2 * s2 - 3.0 * s4

    nb8 = tr_H4 - 4.0 * tr_TH2 + 4.0 * tr_UH + 2.0 * tr_T2 - 3.0 * E1234
    return tr8, nb8, sig1


def dense_nb8_general(A):
    """Exact O(m^2 n + m^3) NB_8(A) for general (possibly rectangular) dense A."""
    m = len(A)
    n = len(A[0]) if m else 0
    if m > n:
        # Transpose so m <= n
        AT = [[A[i][j] for i in range(m)] for j in range(n)]
        return dense_nb8_general(AT)
    sp = math.sumprod
    G = sym_matmul(A, A)
    H = [row[:] for row in G]
    for i in range(m):
        H[i][i] = 0.0
    H2 = sym_matmul(H, H)
    tr_H4 = sum(sp(row, row) for row in H2)

    S1 = [0.0] * n
    S2 = [0.0] * n
    S3 = [0.0] * n
    S4 = [0.0] * n
    A3 = [[0.0] * n for _ in range(m)]
    A5 = [[0.0] * n for _ in range(m)]
    for i in range(m):
        ai = A[i]
        a3i = A3[i]
        a5i = A5[i]
        for j in range(n):
            v = ai[j]
            v2 = v * v
            v3 = v2 * v
            v4 = v2 * v2
            v5 = v4 * v
            a3i[j] = v3
            a5i[j] = v5
            S1[j] += v2
            S2[j] += v4
            S3[j] += v4 * v2
            S4[j] += v4 * v4

    AD = [[A[i][j] * S1[j] for j in range(n)] for i in range(m)]
    ADA = sym_matmul(AD, A)
    A3A = [[sp(A3[i], A[j]) for j in range(m)] for i in range(m)]
    T = [[ADA[i][j] - A3A[i][j] - A3A[j][i] for j in range(m)] for i in range(m)]
    for i in range(m):
        T[i][i] += A3A[i][i]

    tr_TH2 = sum(sp(T[i], H2[i]) for i in range(m))
    tr_T2 = sum(sp(T[i], T[i]) for i in range(m))

    # W1 = A^T H (n x m)
    W1 = [[sum(A[k][s] * H[k][i] for k in range(m)) for i in range(m)] for s in range(n)]
    tr_UH = 0.0
    for s in range(n):
        c1 = S1[s] * S1[s] - S2[s]
        c2 = -2.0 * S1[s]
        w1s = W1[s]
        for i in range(m):
            tr_UH += (c1 * A[i][s] + c2 * A3[i][s] + 2.0 * A5[i][s]) * w1s[i]
    A3A3 = sym_matmul(A3, A3)
    tr_UH += sum(sp(A3A3[i], H[i]) for i in range(m))

    E1234 = sum(
        S1[s] ** 4 - 4.0 * S2[s] * S1[s] ** 2 + 4.0 * S3[s] * S1[s] + 2.0 * S2[s] ** 2 - 3.0 * S4[s]
        for s in range(n)
    )
    return tr_H4 - 4.0 * tr_TH2 + 4.0 * tr_UH + 2.0 * tr_T2 - 3.0 * E1234


def apply_P_both(M, Q):
    """Return exact symmetric P M P = M - Q^T(V - SQ) - V^T Q using half-triangle symmetry."""
    n = len(M)
    r = len(Q)
    if r == 0:
        return [row[:] for row in M]
    sp = math.sumprod
    V = [[sp(Q[k], M[j]) for j in range(n)] for k in range(r)]
    S = [[sp(Q[a], V[b]) for b in range(r)] for a in range(r)]
    W = [[V[k][j] - sum(S[k][b] * Q[b][j] for b in range(r)) for j in range(n)] for k in range(r)]
    B = [[0.0] * n for _ in range(n)]
    if r == 1:
        q0, v0, w0 = Q[0], V[0], W[0]
        for i in range(n):
            mi = M[i]
            bi = B[i]
            qi0, vi0 = q0[i], v0[i]
            for j in range(i, n):
                v = mi[j] - qi0 * w0[j] - vi0 * q0[j]
                bi[j] = v
                B[j][i] = v
        return B
    if r == 2:
        q0, q1 = Q[0], Q[1]
        v0, v1 = V[0], V[1]
        w0, w1 = W[0], W[1]
        for i in range(n):
            mi = M[i]
            bi = B[i]
            qi0, qi1 = q0[i], q1[i]
            vi0, vi1 = v0[i], v1[i]
            for j in range(i, n):
                v = mi[j] - (qi0 * w0[j] + qi1 * w1[j]) - (vi0 * q0[j] + vi1 * q1[j])
                bi[j] = v
                B[j][i] = v
        return B
    Qt = [[Q[k][i] for k in range(r)] for i in range(n)]
    Vt = [[V[k][i] for k in range(r)] for i in range(n)]
    Wt = [[W[k][i] for k in range(r)] for i in range(n)]
    for i in range(n):
        mi = M[i]
        bi = B[i]
        qi = Qt[i]
        vi = Vt[i]
        for j in range(i, n):
            v = mi[j] - sp(qi, Wt[j]) - sp(vi, Qt[j])
            bi[j] = v
            B[j][i] = v
    return B


def build_A_perp_and_G_perp(rows, n, Q, need_Ap=True):
    """
    For symmetric sparse A and orthonormal Q (r x n), return:
      Ap = P A P (dense symmetric, or None if need_Ap=False)
      Gp = Ap^2 = P (A^2 - (A Q^T)(A Q^T)^T) P (exact symmetric)
    """
    r = len(Q)
    sp = math.sumprod
    U = [[0.0] * r for _ in range(n)]
    for i in range(n):
        ui = U[i]
        for j, aij in rows[i]:
            for k in range(r):
                ui[k] += aij * Q[k][j]

    Ap = None
    if need_Ap:
        C = [[sum(Q[a][i] * U[i][b] for i in range(n)) for b in range(r)] for a in range(r)]
        CQ = [[sum(C[a][b] * Q[b][j] for b in range(r)) for j in range(n)] for a in range(r)]
        Ap = [[0.0] * n for _ in range(n)]
        if r == 2:
            q0, q1 = Q[0], Q[1]
            u0 = [U[i][0] for i in range(n)]
            u1 = [U[i][1] for i in range(n)]
            y0 = [u0[j] - CQ[0][j] for j in range(n)]
            y1 = [u1[j] - CQ[1][j] for j in range(n)]
            for i in range(n):
                api = Ap[i]
                ui0, ui1 = u0[i], u1[i]
                qi0, qi1 = q0[i], q1[i]
                for j in range(i, n):
                    v = -(ui0 * q0[j] + ui1 * q1[j]) - (qi0 * y0[j] + qi1 * y1[j])
                    api[j] = v
                    Ap[j][i] = v
                for j, aij in rows[i]:
                    api[j] += aij
        else:
            Qt = [[Q[k][i] for k in range(r)] for i in range(n)]
            Yt = [[U[j][k] - CQ[k][j] for k in range(r)] for j in range(n)]
            for i in range(n):
                api = Ap[i]
                ui = U[i]
                qi = Qt[i]
                for j in range(i, n):
                    v = -sp(ui, Qt[j]) - sp(qi, Yt[j])
                    api[j] = v
                    Ap[j][i] = v
                for j, aij in rows[i]:
                    api[j] += aij

    G_raw = sparse_sq(rows, n)
    if r == 1:
        u0 = [U[i][0] for i in range(n)]
        for i in range(n):
            gi = G_raw[i]
            ui0 = u0[i]
            for j in range(i, n):
                v = gi[j] - ui0 * u0[j]
                gi[j] = v
                G_raw[j][i] = v
    elif r == 2:
        u0 = [U[i][0] for i in range(n)]
        u1 = [U[i][1] for i in range(n)]
        for i in range(n):
            gi = G_raw[i]
            ui0, ui1 = u0[i], u1[i]
            for j in range(i, n):
                v = gi[j] - (ui0 * u0[j] + ui1 * u1[j])
                gi[j] = v
                G_raw[j][i] = v
    else:
        for i in range(n):
            gi = G_raw[i]
            ui = U[i]
            for j in range(i, n):
                v = gi[j] - sp(ui, U[j])
                gi[j] = v
                G_raw[j][i] = v
    Gp = apply_P_both(G_raw, Q)
    del G_raw
    return Ap, Gp


def proj_tr8_sig1_and_opt_nb8(rows, n, Q, need_nb8=False, need_sig1=True):
    """Exact tr_8(Ap), optional sig1(Ap), and optionally exact NB_8(Ap) via fast low-RAM sparse+low-rank algebra."""
    sp = math.sumprod
    Ap, Gp = build_A_perp_and_G_perp(rows, n, Q, need_Ap=need_nb8)
    sig1 = power_iter_sig1_sparse(rows, n, Q=Q, iters=50) if need_sig1 else None
    if not need_nb8:
        tr8 = sym_tr_sq(Gp)
        del Gp
        return tr8, None, sig1

    G2 = sym_matmul(Gp, Gp)
    tr8 = sum(sp(row, row) for row in G2)

    S1 = [Gp[s][s] for s in range(n)]
    H = [row[:] for row in Gp]
    H2 = [[0.0] * n for _ in range(n)]
    for i in range(n):
        H[i][i] = 0.0
        di = S1[i]
        gi = Gp[i]
        g2i = G2[i]
        h2i = H2[i]
        for j in range(n):
            h2i[j] = g2i[j] - gi[j] * (di + S1[j])
        h2i[i] += di * di
    del Gp, G2
    tr_H4 = sum(sp(row, row) for row in H2)
    S2 = [0.0] * n
    S3 = [0.0] * n
    S4 = [0.0] * n
    A3 = [[0.0] * n for _ in range(n)]
    for i in range(n):
        ai = Ap[i]
        a3i = A3[i]
        s2 = s3 = s4 = 0.0
        for j in range(n):
            v = ai[j]
            v2 = v * v
            v4 = v2 * v2
            a3i[j] = v2 * v
            s2 += v4
            s3 += v4 * v2
            s4 += v4 * v4
        S2[i] = s2
        S3[i] = s3
        S4[i] = s4

    r = len(Q)
    if r == 2:
        q0, q1 = Q[0], Q[1]
        A3P = [
            [a - d0 * b0 - d1 * b1 for a, b0, b1 in zip(row, q0, q1)]
            for row in A3
            for d0, d1 in ((sp(row, q0), sp(row, q1)),)
        ]
        A3A = dense_times_sparse_sym(A3P, rows)
        del A3P
        A3A = [
            [a - d0 * b0 - d1 * b1 for a, b0, b1 in zip(row, q0, q1)]
            for row in A3A
            for d0, d1 in ((sp(row, q0), sp(row, q1)),)
        ]
    else:
        A3P = [row[:] for row in A3]
        for k in range(r):
            qk = Q[k]
            for i in range(n):
                d = sp(A3P[i], qk)
                A3P[i] = [a - d * b for a, b in zip(A3P[i], qk)]
        A3A = dense_times_sparse_sym(A3P, rows)
        del A3P
        for k in range(r):
            qk = Q[k]
            for i in range(n):
                d = sp(A3A[i], qk)
                A3A[i] = [a - d * b for a, b in zip(A3A[i], qk)]

    # Compute tr(T H2) and tr(T^2) directly from symmetric T = AD @ Ap^T - A3A - A3A^T + diag(A3A) without extra ADA matrix
    AD = [[Ap[i][j] * S1[j] for j in range(n)] for i in range(n)]
    tr_TH2 = 0.0
    tr_T2 = 0.0
    for i in range(n):
        adi = AD[i]
        a3ai = A3A[i]
        h2i = H2[i]
        tii = sp(adi, Ap[i]) - a3ai[i]
        tr_TH2 += tii * h2i[i]
        tr_T2 += tii * tii
        for j in range(i + 1, n):
            tij = sp(adi, Ap[j]) - a3ai[j] - A3A[j][i]
            tr_TH2 += 2.0 * tij * h2i[j]
            tr_T2 += 2.0 * tij * tij
    del AD, A3A, H2

    QH = [[sp(Q[k], H[j]) for j in range(n)] for k in range(r)]
    if r == 2:
        q0, q1 = Q[0], Q[1]
        qh0, qh1 = QH[0], QH[1]
        PH = [[h - q0[i] * a0 - q1[i] * a1 for h, a0, a1 in zip(H[i], qh0, qh1)] for i in range(n)]
    else:
        PH = [row[:] for row in H]
        for k in range(r):
            qk = Q[k]
            qhk = QH[k]
            for i in range(n):
                qki = qk[i]
                PH[i] = [h - qki * a for h, a in zip(PH[i], qhk)]
    W1 = sparse_mat_times_dense(rows, PH)
    del PH, QH
    for k in range(r):
        qk = Q[k]
        qwk = [sum(qk[i] * W1[i][j] for i in range(n)) for j in range(n)]
        for i in range(n):
            qki = qk[i]
            W1[i] = [w - qki * a for w, a in zip(W1[i], qwk)]

    tr_UH = 0.0
    for s in range(n):
        c1 = S1[s] * S1[s] - S2[s]
        c2 = -2.0 * S1[s]
        w1s = W1[s]
        aps = Ap[s]
        a3s = A3[s]
        for i in range(n):
            v = aps[i]
            v3 = a3s[i]
            tr_UH += (c1 * v + c2 * v3 + 2.0 * v3 * v * v) * w1s[i]
    del W1, Ap

    # tr(A3 A3^T H) = 2 * sum_{i < j} <A3[i], A3[j]> * H[i][j] (since H has zero diagonal!) — zero A3A3 allocation
    for i in range(n):
        a3i = A3[i]
        hi = H[i]
        acc = 0.0
        for j in range(i + 1, n):
            acc += sp(a3i, A3[j]) * hi[j]
        tr_UH += 2.0 * acc
    del A3, H

    E1234 = sum(
        S1[s] ** 4 - 4.0 * S2[s] * S1[s] ** 2 + 4.0 * S3[s] * S1[s] + 2.0 * S2[s] ** 2 - 3.0 * S4[s]
        for s in range(n)
    )
    nb8 = tr_H4 - 4.0 * tr_TH2 + 4.0 * tr_UH + 2.0 * tr_T2 - 3.0 * E1234
    return tr8, nb8, sig1


def gram_schmidt_cap(vecs, cap):
    sp = math.sumprod
    Q = []
    for v in vecs:
        if len(Q) >= cap:
            break
        u = list(v)
        for q in Q:
            d = sp(u, q)
            u = [a - d * b for a, b in zip(u, q)]
        nm = math.sqrt(sp(u, u))
        if nm > 1e-10:
            Q.append([a / nm for a in u])
    return Q


def build_P_perp_basis(N, M, R):
    """
    Build orthonormal basis Q (rows) spanning {D_chi u_0} over:
      - all quadratic chars chi (mod q), q | N (bitmask generator order),
      - then low-conductor complex chars mod p | N (p <= 12),
    capped at rank <= floor(|R|/4).
    """
    n = len(R)
    cap = n // 4
    u0 = [(N / r) * (F_full(2.0 * M * r / N) - F_full(1.0 * M * r / N)) for r in R]
    fac = factor_prime_powers(N)
    gens = []
    odd_primes = []
    for p, e in fac:
        if p == 2:
            if e >= 2:
                gens.append([1 if (r & 3) == 1 else -1 for r in R])
            if e >= 3:
                gens.append([1 if (r & 7) in (1, 7) else -1 for r in R])
        else:
            odd_primes.append(p)
            gens.append([legendre(r, p) for r in R])

    vecs = []
    for mask in range(1 << len(gens)):
        if len(vecs) >= cap + 8:
            break
        ch = [1] * n
        for bit, gvec in enumerate(gens):
            if mask & (1 << bit):
                ch = [c * gv for c, gv in zip(ch, gvec)]
        vecs.append([c * u for c, u in zip(ch, u0)])

    # Add low-conductor complex characters mod p <= 12 if still below cap
    for p in odd_primes:
        if p <= 12 and p >= 5:
            _, dlog = build_dlog_prime(p)
            for k in range(1, (p - 1) // 2):
                vecs.append([math.cos(2.0 * math.pi * k * dlog[r % p] / (p - 1)) * u for r, u in zip(R, u0)])
                vecs.append([math.sin(2.0 * math.pi * k * dlog[r % p] / (p - 1)) * u for r, u in zip(R, u0)])
    return gram_schmidt_cap(vecs, cap), u0


def build_symmetric_block_geometry(N, M):
    """
    Precompute active coprime vertex set R and all edge tuples (i, j, m1, m2, W_val)
    for symmetric block m1, m2 in (M, 2M], r1, r2 >= 1, (r1, N) = (r2, N) = 1.
    O(M * |R| + |tuples|) via exact product bucketing x = m * r.
    """
    R_cand = [r for r in range(1, N // M + 1) if r * M < N and math.gcd(r, N) == 1]
    by_x = {}
    for m in range(M + 1, 2 * M + 1):
        for r in R_cand:
            x = m * r
            if x >= N:
                break
            by_x.setdefault(x, []).append((r, m))
    raw_tuples = []
    active = set()
    for x, lst1 in by_x.items():
        lst2 = by_x.get(N - x)
        if not lst2:
            continue
        wval = W_full(x / N)
        if wval == 0.0:
            continue
        for r1, m1 in lst1:
            for r2, m2 in lst2:
                raw_tuples.append((r1, r2, m1, m2, wval))
                active.add(r1)
                active.add(r2)
    R = sorted(active)
    idx = {r: i for i, r in enumerate(R)}
    tuples = [(idx[r1], idx[r2], m1, m2, wval) for (r1, r2, m1, m2, wval) in raw_tuples]
    return R, tuples


def tuples_to_sparse_A(n, tuples, w):
    """Build symmetric sparse A rows[i] = [(j, val)] from precomputed tuples and weight w."""
    adj = [dict() for _ in range(n)]
    for i, j, m1, m2, wval in tuples:
        v = w[m1] * w[m2] * wval
        if v != 0.0:
            adj[i][j] = adj[i].get(j, 0.0) + v
    rows = [sorted((j, v) for j, v in d.items() if abs(v) > 0.0) for d in adj]
    return rows


def project_box_zeromean_l2(x, radius):
    """Exact projection onto [-1, 1]^M cap {sum = 0} followed by L2 cap <= radius."""
    # Find tau s.t. sum clip(x_i - tau, -1, 1) == 0 via bisection
    lo = min(x) - 1.0
    hi = max(x) + 1.0
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        s = 0.0
        for xi in x:
            v = xi - mid
            if v > 1.0:
                v = 1.0
            elif v < -1.0:
                v = -1.0
            s += v
        if s > 0.0:
            lo = mid
        else:
            hi = mid
    tau = 0.5 * (lo + hi)
    w = [max(-1.0, min(1.0, xi - tau)) for xi in x]
    nm = math.sqrt(math.sumprod(w, w))
    if nm > radius and nm > 1e-15:
        sc = radius / nm
        w = [a * sc for a in w]
    return w


def optimize_w_free(N, M, n, tuples, Q, au_vec, iters=25):
    """
    Deterministic 25-iteration projected gradient ascent maximizing tr(A_perp(w)^4)
    over zero-mean w in [-1, 1]^M with ||w||_2 <= ||a_U||_2.
    """
    sp = math.sumprod
    # au_vec indexed on m in M+1..2M (length M)
    radius = math.sqrt(sp(au_vec, au_vec))
    # Deterministic initialization: projected alternating/shifted a_U perturbation
    init = [au_vec[k] + 0.15 * math.cos(0.37 * (k + 1)) for k in range(M)]
    w_loc = project_box_zeromean_l2(init, radius)

    # Pre-group fixed sparsity structure ONCE across all 25 iterations (zero dicts inside loop!)
    edge_dict = [dict() for _ in range(n)]
    for i, j, m1, m2, wval in tuples:
        edge_dict[i].setdefault(j, []).append((m1 - M - 1, m2 - M - 1, wval))
    edge_struct = [sorted(d.items()) for d in edge_dict]
    del edge_dict
    edge_set = [(i, j) for i in range(n) for j, _ in edge_struct[i] if i <= j]
    r = len(Q)
    Qt = [[Q[k][i] for k in range(r)] for i in range(n)]

    def build_rows_fast(w_l):
        rows = [[] for _ in range(n)]
        for i in range(n):
            ri = rows[i]
            for j, lst in edge_struct[i]:
                s = 0.0
                for a, b, wv in lst:
                    s += w_l[a] * w_l[b] * wv
                if s != 0.0:
                    ri.append((j, s))
        return rows

    def eval_obj_fast(w_l):
        """Exact tr((P A P)^4) = ||M0||_F^2 - 2||V||_F^2 + ||S||_F^2 reusing M0, U, V, S."""
        rows = build_rows_fast(w_l)
        U = [[0.0] * r for _ in range(n)]
        for i in range(n):
            ui = U[i]
            for j, aij in rows[i]:
                qj = Qt[j]
                for k in range(r):
                    ui[k] += aij * qj[k]
        M0 = sparse_sq(rows, n)
        if r == 2:
            u0 = [U[i][0] for i in range(n)]
            u1 = [U[i][1] for i in range(n)]
            for i in range(n):
                mi = M0[i]
                ui0, ui1 = u0[i], u1[i]
                for j in range(i, n):
                    v = mi[j] - (ui0 * u0[j] + ui1 * u1[j])
                    mi[j] = v
                    M0[j][i] = v
        else:
            for i in range(n):
                mi = M0[i]
                ui = U[i]
                for j in range(i, n):
                    v = mi[j] - sp(ui, U[j])
                    mi[j] = v
                    M0[j][i] = v
        frob2_M0 = sum(sp(row, row) for row in M0)
        V = [[sp(M0[i], Q[k]) for i in range(n)] for k in range(r)]
        frob2_V = sum(sp(vk, vk) for vk in V)
        S = [[sp(Q[a], V[b]) for b in range(r)] for a in range(r)]
        frob2_S = sum(sp(row, row) for row in S)
        obj = frob2_M0 - 2.0 * frob2_V + frob2_S
        return obj, (rows, M0, U, V, S)

    def eval_grad(w_l, state):
        """
        Exact identity with ZERO Ap and ZERO Gp dense matrix construction:
          Gp = M0 - Q^T W - V^T Q  ==>  A_perp^3 = Gp A - (Gp U) Q
             = M0 A - Q^T (W A) - V^T U^T - (Gp U) Q.
        """
        rows, M0, U, V, S = state
        W = [[V[k][j] - sum(S[k][b] * Q[b][j] for b in range(r)) for j in range(n)] for k in range(r)]
        # WA[k][j] = (W @ A)[k][j] = sum_{(t, a_jt) in rows[j]} W[k][t] * a_jt (sparse!)
        WA = [[0.0] * n for _ in range(r)]
        for j in range(n):
            rj = rows[j]
            for k in range(r):
                wk = W[k]
                s_val = 0.0
                for t, ajt in rj:
                    s_val += wk[t] * ajt
                WA[k][j] = s_val
        # GU[i][k] = (Gp @ U)[i][k] = (M0 U - Q^T (W U) - V^T (Q U))[i][k]
        U_cols = [[U[j][k] for j in range(n)] for k in range(r)]
        WU = [[sp(W[a], U_cols[b]) for b in range(r)] for a in range(r)]
        QU = [[sp(Q[a], U_cols[b]) for b in range(r)] for a in range(r)]
        GU = [[0.0] * r for _ in range(n)]
        for i in range(n):
            mi = M0[i]
            gui = GU[i]
            for b in range(r):
                v = sp(mi, U_cols[b])
                for a in range(r):
                    v -= Q[a][i] * WU[a][b] + V[a][i] * QU[a][b]
                gui[b] = v

        ap3_edge = {}
        if r == 2:
            q0, q1 = Q[0], Q[1]
            v0, v1 = V[0], V[1]
            wa0, wa1 = WA[0], WA[1]
            u0, u1 = U_cols[0], U_cols[1]
            for i, j in edge_set:
                mi = M0[i]
                val = 0.0
                for t, ajt in rows[j]:
                    val += mi[t] * ajt
                gui = GU[i]
                val -= (q0[i] * wa0[j] + q1[i] * wa1[j]) + (v0[i] * u0[j] + v1[i] * u1[j]) + (gui[0] * q0[j] + gui[1] * q1[j])
                ap3_edge[(i, j)] = val
                ap3_edge[(j, i)] = val
        else:
            WAt = [[WA[k][j] for k in range(r)] for j in range(n)]
            Vt = [[V[k][i] for k in range(r)] for i in range(n)]
            for i, j in edge_set:
                mi = M0[i]
                val = 0.0
                for t, ajt in rows[j]:
                    val += mi[t] * ajt
                val -= sp(Qt[i], WAt[j]) + sp(Vt[i], U[j]) + sp(GU[i], Qt[j])
                ap3_edge[(i, j)] = val
                ap3_edge[(j, i)] = val

        grad = [0.0] * M
        for i, j, m1, m2, wval in tuples:
            grad[m1 - M - 1] += 8.0 * w_l[m2 - M - 1] * wval * ap3_edge[(i, j)]
        return grad

    best_w = w_loc[:]
    obj, cur_state = eval_obj_fast(w_loc)
    grad = eval_grad(w_loc, cur_state)
    best_obj = obj
    step = 0.5

    for _ in range(iters):
        gnorm = math.sqrt(sp(grad, grad))
        if gnorm < 1e-18:
            break
        scale = radius / gnorm
        accepted = False
        cur_step = step
        for _ in range(3):
            cand = project_box_zeromean_l2([w_loc[k] + cur_step * scale * grad[k] for k in range(M)], radius)
            c_obj, c_state = eval_obj_fast(cand)
            if c_obj > obj:
                w_loc, obj, cur_state = cand, c_obj, c_state
                grad = eval_grad(w_loc, cur_state)
                step = min(0.6, cur_step * 1.15)
                accepted = True
                if obj > best_obj:
                    best_obj = obj
                    best_w = w_loc[:]
                break
            cur_step *= 0.35
        if not accepted:
            break

    w_full = [0.0] * (2 * M + 1)
    for k in range(M):
        w_full[M + 1 + k] = best_w[k]
    return w_full


def build_w_cx(N, M, mu):
    """High-conductor complex adversary w_cx(m) = cos(arg chi_hi(m)) * mu(m)^2."""
    w = [0.0] * (2 * M + 1)
    if N & (N - 1) == 0:
        # Pure power of 2: N = 2^k, even primitive char of order 2^{k-2} on <5>
        order = N // 4
        dlog = {}
        x = 1
        for e in range(order):
            dlog[x] = e
            dlog[N - x] = e
            x = (x * 5) % N
        for m in range(1, 2 * M + 1):
            if mu[m] and (m & 1):
                w[m] = math.cos(2.0 * math.pi * dlog[m % N] / order)
    elif N == 60060:
        # Product char chi_11 * chi_13 mod 143 using smallest primitive roots 2 mod 11, 2 mod 13
        _, dl11 = build_dlog_prime(11)
        _, dl13 = build_dlog_prime(13)
        for m in range(1, 2 * M + 1):
            if mu[m] and (m % 11) and (m % 13):
                ang = 2.0 * math.pi * (dl11[m % 11] / 10.0 + dl13[m % 13] / 12.0)
                w[m] = math.cos(ang)
    else:
        # N = 2p with p odd prime
        p = N // 2
        _, dlp = build_dlog_prime(p)
        for m in range(1, 2 * M + 1):
            if mu[m] and (m % p):
                w[m] = math.cos(2.0 * math.pi * dlp[m % p] / (p - 1))
    return w


# =============================================================================
# M2 Tail-Smoothed Heath-Brown K = 2 Engine
# =============================================================================

def m2_profile(name, x):
    """Profile P(x) on [1, 2] with P(1)=1, P(2)=0 (x = d/z)."""
    if x <= 1.0:
        return 1.0
    if x >= 2.0:
        return 0.0
    t = 2.0 - x  # t in (0, 1)
    if name == "P_star":
        return 1.0 - math.log(x) / math.log(2.0)
    if name == "P_lin":
        return t
    if name == "P_H3":
        return t * t * (3.0 - 2.0 * t)
    if name == "P_H5":
        return t * t * t * (10.0 - 15.0 * t + 6.0 * t * t)
    if name == "P_H7":
        return t ** 4 * (35.0 - 84.0 * t + 70.0 * t * t - 20.0 * t ** 3)
    raise ValueError(f"Unknown profile {name}")


def compute_m2_head(N, z, mu, log_arr, h_arr):
    """Precompute shared 1 <= d <= z prefix (g_head, L1_head, u_head) once per (N, z) in compact array('d')."""
    g_h = array("d", [0.0]) * (N + 1)
    L1_h = array("d", [0.0]) * (N + 1)
    u_h = array("d", [0.0]) * (N + 1)
    lim = min(z, N)
    for d in range(1, lim + 1):
        md = mu[d]
        if not md:
            continue
        q = 1
        for m in range(d, N + 1, d):
            g_h[m] += md
            L1_h[m] += md * log_arr[q]
            u_h[m] += md * h_arr[q]
            q += 1
    return g_h, L1_h, u_h


def compute_m2_arrays(N, z, prof_name, mu, log_arr, h_arr, head=None):
    """
    Compute b_z, g_P = b_z * 1, L1 = b_z * log, L2 = b_z * b_z * 1 * log directly
    (independently of Lambda, to verify Lambda = 2 L1 - L2).
    """
    lim = min(2 * z - 1, N)
    b = array("d", [0.0]) * (lim + 1)
    for d in range(1, lim + 1):
        md = mu[d]
        if md:
            b[d] = md * m2_profile(prof_name, d / z)

    if head is not None:
        g_P = array("d", head[0])
        L1 = array("d", head[1])
        u = array("d", head[2])
        start_d = min(z, N) + 1
    else:
        g_P = array("d", [0.0]) * (N + 1)
        L1 = array("d", [0.0]) * (N + 1)
        u = array("d", [0.0]) * (N + 1)
        start_d = 1

    for d in range(start_d, lim + 1):
        bd = b[d]
        if bd == 0.0:
            continue
        q = 1
        for m in range(d, N + 1, d):
            g_P[m] += bd
            L1[m] += bd * log_arr[q]
            u[m] += bd * h_arr[q]
            q += 1

    L2 = array("d", [0.0]) * (N + 1)
    for d in range(1, lim + 1):
        bd = b[d]
        if bd == 0.0:
            continue
        q = 1
        for m in range(d, N + 1, d):
            L2[m] += bd * u[q]
            q += 1

    del u
    return b, g_P, L1, L2


def compute_M11_m2(N, z, b, mu):
    """Exact finite Ramanujan main term M_{11}^{M2}(N; z, W_smooth)."""
    lim = min(2 * z - 1, N)
    total = 0.0
    for q in range(1, lim + 1):
        cq = ramanujan_sum(q, N, mu)
        if cq == 0:
            continue
        Aq = 0.0
        Bq = 0.0
        kmax = lim // q
        for k in range(1, kmax + 1):
            d = q * k
            bd = b[d]
            if bd != 0.0:
                bk = bd / k
                Bq += bk
                Aq += bk * math.log(N / d)
        total += (cq / (q * q)) * (W0_SMOOTH * Aq * Aq + 2.0 * W1_SMOOTH * Aq * Bq + W2_SMOOTH * Bq * Bq)
    return N * total


# =============================================================================
# PART 1: Exact Rational, Integer & Algebraic Certificates (1A - 1F)
# =============================================================================

def run_part1(mu, lam, phi, is_prime, von_mangoldt):
    print("=" * 78)
    print("PART 1: EXACT RATIONAL, INTEGER & ALGEBRAIC CERTIFICATES (1A - 1F)")
    print("=" * 78)

    # --- 1A: Exact finite Ramanujan expansion of a_U + b_U on (U, 2U] ---
    for U in (1, 2, 5, 8, 12, 20, 40):
        aU = compute_a_U(U, 200, mu)
        assert aU[1] == 1
        for m in range(2, min(U, 200) + 1):
            assert aU[m] == 0
        for m in range(U + 1, min(2 * U, 200) + 1):
            assert aU[m] == -mu[m]

        a_hat = {}
        for q in range(1, U + 1):
            if mu[q] == 0:
                a_hat[q] = Fraction(0)
                continue
            cX = Fraction(0)
            for k in range(1, U // q + 1):
                if mu[k] and math.gcd(k, q) == 1:
                    cX += Fraction(mu[k], k)
            a_hat[q] = Fraction(mu[q], q) * cX

        for m in range(1, 201):
            rhs = Fraction(0)
            for q in range(1, U + 1):
                if a_hat[q]:
                    rhs += a_hat[q] * ramanujan_sum(q, m, mu)
            assert rhs == Fraction(aU[m]), f"1A mismatch U={U} m={m}: {rhs} vs {aU[m]}"

        # Exact b_U(m) = -mu(m) log m - Lambda(m) on (U, 2U] (both prime-log coeff and float)
        bU = compute_b_U(U, 2 * U, mu, von_mangoldt)
        max_b_err = 0.0
        for m in range(U + 1, 2 * U + 1):
            # Exact integer check for coefficient of log(p) for every prime p | m
            fac = factor_prime_powers(m)
            for p, e in fac:
                # Coeff of log p in b_U(m) = sum_{d | m, d <= U, m/d = p^j <= U} mu(d)
                lhs_c = 0
                pk = p
                while pk <= U and pk <= m:
                    if m % pk == 0:
                        d = m // pk
                        if d <= U:
                            lhs_c += mu[d]
                    pk *= p
                rhs_c = -mu[m] * e - (1 if len(fac) == 1 else 0)
                assert lhs_c == rhs_c, f"1A b_U exact coeff fail U={U} m={m} p={p}"
            target = -mu[m] * math.log(m) - von_mangoldt[m]
            err = abs(bU[m] - target)
            if err > max_b_err:
                max_b_err = err
        assert max_b_err < 1e-13
    print("[PASS 1A] Exact Fraction Ramanujan expansion (U<=40, m<=200, err=0) & exact b_U on (U,2U]")

    # --- 1B: Exact 3-state Boolean Mobius inversion identity in Fraction ---
    tested_1b = 0
    for N in (30, 42, 210, 2038):
        for U in range(1, 13):
            primes_U = [p for p in range(2, U + 1) if is_prime[p]]
            p_good = [p for p in primes_U if N % p == 0]
            p_bad = [p for p in primes_U if N % p != 0]
            sqf_U = [d for d in range(1, U + 1) if mu[d] != 0]

            # Build C_U(N; T1, T2) in exact Fraction
            def C_U_exact(T1, T2):
                s = Fraction(0)
                for d1 in sqf_U:
                    if math.gcd(d1, T2) != 1:
                        continue
                    for d2 in sqf_U:
                        if math.gcd(d2, T1) != 1:
                            continue
                        g = math.gcd(d1, d2)
                        if N % g == 0:
                            s += Fraction(mu[d1] * mu[d2] * g, d1 * d2)
                return s

            # Enumerate all 3^{|p_bad|} coprime pairs (T1, T2) | P_bad
            lhs = Fraction(0)
            max_abs_C = Fraction(0)
            k_bad = len(p_bad)
            for code in range(3 ** k_bad):
                tmp = code
                T1 = T2 = 1
                w12 = 0
                for p in p_bad:
                    st = tmp % 3
                    tmp //= 3
                    if st == 1:
                        T1 *= p
                        w12 += 1
                    elif st == 2:
                        T2 *= p
                        w12 += 1
                cval = C_U_exact(T1, T2)
                if abs(cval) > max_abs_C:
                    max_abs_C = abs(cval)
                sign = -1 if ((k_bad - w12) & 1) else 1
                lhs += sign * cval

            # Also verify Ramanujan form of C_U(N; 1, 1) matches (d1, d2) form
            c11_direct = C_U_exact(1, 1)
            c11_ram = Fraction(0)
            for q in sqf_U:
                cX = sum(Fraction(mu[k], k) for k in range(1, U // q + 1) if mu[k] and math.gcd(k, q) == 1)
                c11_ram += Fraction(1, q * q) * cX * cX * ramanujan_sum(q, N, mu)
            assert c11_direct == c11_ram

            # RHS K(1, 1) over divisors of P_good
            divs_good = [1]
            for p in p_good:
                divs_good += [d * p for d in divs_good]
            rhs = Fraction(0)
            for q in divs_good:
                if q > U:
                    continue
                inner = Fraction(0)
                for k in divs_good:
                    if k <= U // q and math.gcd(k, q) == 1:
                        inner += Fraction(mu[k], k)
                rhs += Fraction(phi[q], q * q) * inner * inner

            assert lhs == rhs, f"1B mismatch N={N} U={U}: {lhs} != {rhs}"
            assert rhs >= Fraction(1, U * U)
            assert max_abs_C >= rhs / (3 ** k_bad)
            tested_1b += 1
    print(f"[PASS 1B] Exact Fraction 3-state Boolean Mobius inversion ({tested_1b} cases, N in {{30,42,210,2038}}, U=1..12)")

    # --- 1C: Exact rational 11-class degenerate-walk exponents + BC18 exponent ---
    classes = []
    for e in range(1, 5):
        for v1 in range(1, 5):
            for v2 in range(1, 5):
                if v1 + v2 <= e + 1 and e <= v1 * v2:
                    classes.append((v1, v2, e))
    assert len(classes) == 11, f"Expected 11 classes, got {len(classes)}"

    a_lo = Fraction(9, 40)
    a_hi = Fraction(31, 40)
    sparse_corners = [(a_lo, a_lo), (a_lo, a_hi), (a_hi, a_lo), (Fraction(1, 2), Fraction(1, 2))]
    dense_corners = [(a_lo, a_hi), (a_hi, a_lo), (a_hi, a_hi), (Fraction(1, 2), Fraction(1, 2))]

    worst_sparse = Fraction(-100)
    worst_dense_uncond = Fraction(-100)
    worst_dense_sqrt = Fraction(-100)
    for v1, v2, e in classes:
        if e == v1 + v2 - 1:  # tree
            vals_sp = [1 - (5 - v2) * a1 - (5 - v1) * a2 for a1, a2 in sparse_corners]
            m_sp = max(vals_sp)
            assert m_sp == 1 - (9 - e) * a_lo
        else:  # double C_4: (2, 2, 4)
            assert (v1, v2, e) == (2, 2, 4)
            m_sp = max(1 - 3 * (a1 + a2) for a1, a2 in sparse_corners)
            assert m_sp == Fraction(-7, 20)
            m_sp_heur = max(-2 * (a1 + a2) for a1, a2 in sparse_corners)
            assert m_sp_heur == Fraction(-9, 10)
        if m_sp > worst_sparse:
            worst_sparse = m_sp

        m_du = max((v1 + v2 - 8) + (4 - v1) * a1 + (4 - v2) * a2 for a1, a2 in dense_corners)
        m_ds = max((v1 + v2 - 4) - v1 * a1 - v2 * a2 for a1, a2 in dense_corners)
        if m_du > worst_dense_uncond:
            worst_dense_uncond = m_du
        if m_ds > worst_dense_sqrt:
            worst_dense_sqrt = m_ds

    assert worst_sparse == Fraction(-1, 8)
    assert worst_dense_uncond == Fraction(-27, 40)
    assert worst_dense_sqrt == Fraction(-27, 40)
    # Moment order failure k = 1, 2, 3 vs k* = 4
    k_exps = {k: 1 - (k + 1) * a_lo for k in (1, 2, 3, 4)}
    assert k_exps[1] == Fraction(11, 20) and k_exps[2] == Fraction(13, 40)
    assert k_exps[3] == Fraction(1, 10) and k_exps[4] == Fraction(-1, 8)
    # Bettin-Chandee (2018) M2 exponent
    bc_term1 = Fraction(1, 2) + Fraction(7, 20) + Fraction(1, 8)
    bc_term2 = Fraction(1, 2) + Fraction(3, 8) + Fraction(1, 16)
    assert bc_term1 == Fraction(39, 40) and bc_term2 == Fraction(15, 16) and max(bc_term1, bc_term2) == Fraction(39, 40)
    print("[PASS 1C] Exact rational 11-class exponents (sparse=-1/8, dense=-27/40, k=1..3 fail, BC18=39/40)")

    # --- 1D: Exact q | N unitary conjugation, midpoint zero-hit, gcd(r1,r2)>1, w_evil zero-change ---
    unitary_cases = [
        (2038, 22, 1019, "real"),
        (2038, 22, 1019, "complex"),
        (2310, 24, 5, "complex"),
        (2310, 24, 11, "real"),
        (4096, 32, 8, "real"),
        (4096, 32, 16, "complex"),
        (16382, 63, 8191, "real"),
        (16382, 63, 8191, "complex"),
    ]
    max_unitary_err = 0.0
    for N, M, q, kind in unitary_cases:
        assert N % q == 0
        # Build chi (mod q)
        if q == 8 and kind == "real":
            # chi_{-8}
            tbl = {1: 1.0, 3: 1.0, 5: -1.0, 7: -1.0}
            chi = lambda x, t=tbl: t.get(x % 8, 0.0) + 0j
        elif q == 16 and kind == "complex":
            # order-4 character on <5> mod 16: 5^0=1, 5^1=5, 5^2=9, 5^3=13; chi(-1)=1
            d16 = {1: 0, 15: 0, 5: 1, 11: 1, 9: 2, 7: 2, 13: 3, 3: 3}
            chi = lambda x, d=d16: (cmath.exp(2j * math.pi * d[x % 16] / 4.0) if (x & 1) else 0j)
        elif kind == "real":
            chi = lambda x, p=q: complex(legendre(x, p), 0.0)
        else:
            _, dl = build_dlog_prime(q)
            chi = lambda x, p=q, d=dl: (cmath.exp(2j * math.pi * d[x % p] / (p - 1)) if x % p else 0j)

        chi_m1 = chi(q - 1)
        R, tuples = build_symmetric_block_geometry(N, M)
        n = len(R)
        # Check gcd(r1, r2) > 1 => A = 0 and zero midpoint hits
        for i, j, m1, m2, _ in tuples:
            assert math.gcd(R[i], R[j]) == 1
            assert 2 * m1 * R[i] != N

        # Arbitrary real weights alpha = mu^2, gamma = 1 + 0.3 * (m % 3)
        alpha = [float(mu[m] * mu[m]) for m in range(2 * M + 1)]
        gamma = [1.0 + 0.3 * (m % 3) for m in range(2 * M + 1)]

        A_tw = {}
        A_cop = {}
        for i, j, m1, m2, wval in tuples:
            c1 = chi(m1)
            c2 = chi(m2).conjugate()
            v_tw = (c1 * alpha[m1]) * (c2 * gamma[m2]) * wval
            if v_tw != 0j:
                A_tw[(i, j)] = A_tw.get((i, j), 0j) + v_tw
            if math.gcd(m1, q) == 1 and math.gcd(m2, q) == 1:
                v_cp = alpha[m1] * gamma[m2] * wval
                if v_cp != 0.0:
                    A_cop[(i, j)] = A_cop.get((i, j), 0.0) + v_cp

        assert len(A_cop) > 0
        all_keys = set(A_tw.keys()) | set(A_cop.keys())
        for (i, j) in all_keys:
            lhs = A_tw.get((i, j), 0j)
            rhs = chi_m1 * chi(R[i]).conjugate() * A_cop.get((i, j), 0.0) * chi(R[j])
            err = abs(lhs - rhs)
            if err > max_unitary_err:
                max_unitary_err = err
    assert max_unitary_err < 1e-12

    # Exact w_evil zero-change on G_W(Lambda_II, Lambda_II) across standard centers
    max_wevil_err = 0.0
    for N in (2038, 2310, 4096, 16382):
        U = int(N ** (9.0 / 40.0))
        aU = compute_a_U(U, N, mu)
        L_II = [0.0] * (N + 1)
        for m in range(U + 1, N // (U + 1) + 1):
            am = aU[m]
            if not am:
                continue
            for r in range(U + 1, N // m + 1):
                lr = von_mangoldt[r]
                if lr:
                    L_II[m * r] -= am * lr
        g_plain = 0.0
        g_evil = 0.0
        for x in range(1, N):
            v1 = L_II[x]
            v2 = L_II[N - x]
            if v1 != 0.0 and v2 != 0.0:
                t = W_full(x / N) * v1 * v2
                g_plain += t
                px = 1 if is_prime[x] else 0
                py = 1 if is_prime[N - x] else 0
                w_ev = 1 + px * lam[N - x] + lam[x] * py + px * py
                assert w_ev == 1
                g_evil += t * w_ev
        err = abs(g_evil - g_plain)
        if err > max_wevil_err:
            max_wevil_err = err
    assert max_wevil_err < 1e-10
    print(f"[PASS 1D] Exact q|N unitary conjugation (max err={max_unitary_err:.2e}), midpoint/gcd=0, w_evil diff={max_wevil_err:.2e}")

    # --- 1E: Exact Delta_8=0 Theorem 1C Liouville invariance + exact O(n^3) NB_8 vs brute force ---
    # 1E(i): Explicit palindromic-involution S3 cycle at N=4096, M=20, c=32
    r_cyc = [55, 57, 49, 47]
    s_cyc = [71, 73, 81, 79]
    a_cyc = [28, 32, 36, 24, 34, 32, 30, 40]
    b_cyc = [36, 32, 28, 40, 30, 32, 34, 24]
    verts = [r_cyc[0], s_cyc[0], r_cyc[1], s_cyc[1], r_cyc[2], s_cyc[2], r_cyc[3], s_cyc[3]]
    assert len(set(verts)) == 8
    assert all(math.gcd(v, 4096) == 1 for v in verts)
    p_cyc = [a_cyc[k] if k % 2 == 0 else b_cyc[k] for k in range(8)]
    q_cyc = [b_cyc[k] if k % 2 == 0 else a_cyc[k] for k in range(8)]
    for k in range(8):
        assert p_cyc[k] * verts[k] + q_cyc[k] * verts[(k + 1) % 8] == 4096
    P_prod = math.prod(p_cyc)
    Q_prod = math.prod(q_cyc)
    assert P_prod - Q_prod == 0
    for k in range(8):
        num_k = 0
        for t in range(8):
            term = 1
            for i in range(t):
                term *= q_cyc[(k + i) % 8]
            for i in range(t + 1, 8):
                term *= p_cyc[(k + i) % 8]
            num_k += (-term if (t & 1) else term)
        assert num_k == 0
    assert math.prod(lam[x] for x in a_cyc) * math.prod(lam[x] for x in b_cyc) == 1

    # 1E(ii): Exact labeled 8-walk enumeration on N=2038, M=22, U=5 (a_U nonzero edges)
    N_enum, M_enum, U_enum = 2038, 22, 5
    aU_e = compute_a_U(U_enum, 2 * M_enum, mu)
    R_e, tups_e = build_symmetric_block_geometry(N_enum, M_enum)
    n_e = len(R_e)
    # Build labeled adjacency list with nonzero a_U edges
    ladj = [[] for _ in range(n_e)]
    for i, j, m1, m2, wval in tups_e:
        if aU_e[m1] and aU_e[m2]:
            ladj[i].append((j, m1, m2, wval))
    sum_d0_aU = 0.0
    sum_d0_aUlam = 0.0
    sum_dn0_aU = 0.0
    sum_dn0_aUlam = 0.0
    cnt_d0 = 0
    cnt_dn0 = 0
    # Enumerate all closed 8-walks: r1 - s1 - r2 - s2 - r3 - s3 - r4 - s4 - r1
    # Use 2-step / 4-step indexing to stay super fast (<0.1s)
    # Actually count walks in ladj first; on N=2038, M=22, a_U!=0 has tiny degree!
    for r1 in range(n_e):
        if not ladj[r1]:
            continue
        for s1, a1, b1, w1 in ladj[r1]:
            for r2, b2, a2, w2 in ladj[s1]:
                for s2, a3, b3, w3 in ladj[r2]:
                    for r3, b4, a4, w4 in ladj[s2]:
                        for s3, a5, b5, w5 in ladj[r3]:
                            for r4, b6, a6, w6 in ladj[s3]:
                                for s4, a7, b7, w7 in ladj[r4]:
                                    for r5, b8, a8, w8 in ladj[s4]:
                                        if r5 != r1:
                                            continue
                                        P8 = a1 * b2 * a3 * b4 * a5 * b6 * a7 * b8
                                        Q8 = b1 * a2 * b3 * a4 * b5 * a6 * b7 * a8
                                        d8 = P8 - Q8
                                        # Verify Cramer compatibility on first vertex
                                        ps = (a1, b2, a3, b4, a5, b6, a7, b8)
                                        qs = (b1, a2, b3, a4, b5, a6, b7, a8)
                                        prod_w = (
                                            aU_e[a1] * aU_e[b1] * aU_e[a2] * aU_e[b2]
                                            * aU_e[a3] * aU_e[b3] * aU_e[a4] * aU_e[b4]
                                            * aU_e[a5] * aU_e[b5] * aU_e[a6] * aU_e[b6]
                                            * aU_e[a7] * aU_e[b7] * aU_e[a8] * aU_e[b8]
                                            * w1 * w2 * w3 * w4 * w5 * w6 * w7 * w8
                                        )
                                        lprod = (
                                            lam[a1] * lam[b1] * lam[a2] * lam[b2]
                                            * lam[a3] * lam[b3] * lam[a4] * lam[b4]
                                            * lam[a5] * lam[b5] * lam[a6] * lam[b6]
                                            * lam[a7] * lam[b7] * lam[a8] * lam[b8]
                                        )
                                        if d8 == 0:
                                            assert lprod == 1
                                            cnt_d0 += 1
                                            sum_d0_aU += prod_w
                                            sum_d0_aUlam += prod_w * lprod
                                        else:
                                            cnt_dn0 += 1
                                            sum_dn0_aU += prod_w
                                            sum_dn0_aUlam += prod_w * lprod
    assert cnt_d0 > 0 and cnt_dn0 > 0
    assert abs(sum_d0_aU - sum_d0_aUlam) == 0.0
    # Cross-check sum_d0 + sum_dn0 against matrix tr_8(A(a_U))
    rows_e = tuples_to_sparse_A(n_e, tups_e, [float(x) for x in aU_e])
    tr8_mat_e, _, _ = sparse_tr8_nb8_sig1(rows_e, n_e)
    rel_tr8_e = abs((sum_d0_aU + sum_dn0_aU) - tr8_mat_e) / tr8_mat_e
    assert rel_tr8_e < 1e-12

    # 1E(iii): Exact O(n^3) NB_8(A) inclusion-exclusion vs brute-force 8-walk enumeration
    # Deterministic signed 4x5 matrix (34,560 NB walks)
    A_test = [
        [math.sin(3.1 * i + 1.7 * j + 0.5) for j in range(5)]
        for i in range(4)
    ]
    bf_nb8 = 0.0
    for r1 in range(4):
        for s1 in range(5):
            v1 = A_test[r1][s1]
            for r2 in range(4):
                if r2 == r1:
                    continue
                v2 = v1 * A_test[r2][s1]
                for s2 in range(5):
                    if s2 == s1:
                        continue
                    v3 = v2 * A_test[r2][s2]
                    for r3 in range(4):
                        if r3 == r2:
                            continue
                        v4 = v3 * A_test[r3][s2]
                        for s3 in range(5):
                            if s3 == s2:
                                continue
                            v5 = v4 * A_test[r3][s3]
                            for r4 in range(4):
                                if r4 == r3 or r4 == r1:
                                    continue
                                v6 = v5 * A_test[r4][s3]
                                for s4 in range(5):
                                    if s4 == s3 or s4 == s1:
                                        continue
                                    bf_nb8 += v6 * A_test[r4][s4] * A_test[r1][s4]
    nb8_fast_test = dense_nb8_general(A_test)
    err_nb8_bf = abs(nb8_fast_test - bf_nb8)
    assert err_nb8_bf < 1e-11
    # Also cross-check our fast proj_tr8_sig1_and_opt_nb8 against dense_nb8_general on N=2038
    Q_e, _ = build_P_perp_basis(N_enum, M_enum, R_e)
    Ap_e, _ = build_A_perp_and_G_perp(rows_e, n_e, Q_e)
    _, nb8_fast_p, _ = proj_tr8_sig1_and_opt_nb8(rows_e, n_e, Q_e, need_nb8=True)
    nb8_ref_p = dense_nb8_general(Ap_e)
    err_nb8_proj = abs(nb8_fast_p - nb8_ref_p) / max(1.0, abs(nb8_ref_p))
    assert err_nb8_proj < 1e-11
    print(f"[PASS 1E] Exact Delta_8=0 Thm 1C diff=0.00e+00 (d0={cnt_d0}, dn0={cnt_dn0}, tr8 rel={rel_tr8_e:.2e}); NB_8 vs BF err={err_nb8_bf:.2e}, fast-perp rel={err_nb8_proj:.2e}")

    # --- 1F: Exact M2 dual-cutoff identity, Bertrand z=241 counterexample, Hermite-C^k energy ---
    # Exact Fraction check on N = 2038 at z = 45 (u0=46) and z_half = 31 (u0=33)
    for N_m2, z_m2, expected_u0 in ((2038, 45, 46), (2038, 31, 33)):
        u0 = z_m2 + 1
        while mu[u0] == 0:
            u0 += 1
        assert u0 == expected_u0
        # Exact Fraction b(d) with quintic P_2(2 - d/z)
        lim = 2 * z_m2 - 1
        b_fr = [Fraction(0)] * (lim + 1)
        for d in range(1, lim + 1):
            if mu[d]:
                if d <= z_m2:
                    b_fr[d] = Fraction(mu[d])
                else:
                    t = Fraction(2 * z_m2 - d, z_m2)
                    b_fr[d] = Fraction(mu[d]) * (10 * t ** 3 - 15 * t ** 4 + 6 * t ** 5)
        # e = delta_1 - 1 * b up to 2*u0^2
        cap_x = 2 * u0 * u0
        e_fr = [Fraction(0)] * (cap_x + 1)
        e_fr[1] = Fraction(1)
        for d in range(1, lim + 1):
            bd = b_fr[d]
            if bd:
                for m in range(d, cap_x + 1, d):
                    e_fr[m] -= bd
        for m in range(1, u0):
            assert e_fr[m] == 0
        assert e_fr[u0] != 0
        # Check (e * e) vanishes up to u0^2 - 1 and equals e(u0)^2 at u0^2
        ee_u0sq = sum(e_fr[d] * e_fr[u0 * u0 // d] for d in range(1, u0 * u0 + 1) if (u0 * u0) % d == 0)
        assert ee_u0sq == e_fr[u0] * e_fr[u0] and ee_u0sq > 0
        # Check (e * e * Lambda) vanishes identically on [1, N_m2] since 2*u0^2 > N_m2
        assert 2 * u0 * u0 > N_m2

    # Bertrand counterexample z = 241 => u0 = 246 = z + 5
    for x in (242, 243, 244, 245):
        assert mu[x] == 0
    assert mu[246] == -1

    # Exact rational Hermite-C^k energy formula E_Sel(P_k) for k = 0..6
    prev_val = Fraction(0)
    energies = []
    for k in range(7):
        ck = (2 * k + 1) * math.comb(2 * k, k)
        # Exact polynomial integral int_0^1 (2 - t) * (ck * t^k * (1 - t)^k)^2 dt
        # Expand (1 - t)^(2k) = sum_{j=0}^{2k} (-1)^j comb(2k, j) t^j
        poly_int = Fraction(0)
        for j in range(2 * k + 1):
            coeff = (-1 if (j & 1) else 1) * math.comb(2 * k, j)
            p = 2 * k + j
            poly_int += coeff * (Fraction(2, p + 1) - Fraction(1, p + 2))
        exact_int = Fraction(ck * ck) * poly_int
        closed_form = Fraction(3, 2) * Fraction(ck * ck, (4 * k + 1) * math.comb(4 * k, 2 * k))
        assert exact_int == closed_form, f"1F Hermite mismatch k={k}: {exact_int} vs {closed_form}"
        if k == 0:
            assert exact_int == Fraction(3, 2)
            assert float(exact_int) > 1.0 / math.log(2.0)
        else:
            ratio_closed = Fraction(2 * (2 * k + 1) ** 2 * (2 * k - 1), k * (4 * k - 1) * (4 * k + 1))
            assert exact_int / prev_val == ratio_closed and exact_int > prev_val
        prev_val = exact_int
        energies.append(exact_int)
    assert energies[1] == Fraction(9, 5) and energies[2] == Fraction(15, 7) and energies[3] == Fraction(350, 143)
    print(f"[PASS 1F] Exact M2 dual-cutoff Fraction check, z=241=>u0=246, Hermite E_Sel(P_0..P_6)={[str(e) for e in energies[:4]]}...")


# =============================================================================
# PART 2: Unblinding Frozen Predictions (P1 - P5) + Held-Out + Odd Controls
# =============================================================================

def run_part2(mu, lam, phi, is_prime, von_mangoldt, log_arr, h_arr):
    print("\n" + "=" * 78)
    print("PART 2: UNBLINDING FROZEN PREDICTIONS (P1 - P5) + HELD-OUT + ODD CONTROLS")
    print("=" * 78)

    held_out = [32768, 60060, 70046, 80018]
    odd_controls = [95, 105, 121, 1001, 1019]
    scorecard = []

    def record(tag, cond, detail):
        status = "PASS" if cond else "MISS"
        scorecard.append((tag, status, detail))
        print(f"  [{status}] {tag}: {detail}")

    # --- 2A: Target-level Vaughan, Coprime Geometry, Ramanujan Match & Odd Controls ---
    print("\n--- 2A. Held-Out Vaughan Identity, Coprime Geometry, Ramanujan Match & Odd Controls ---")
    for N in held_out + odd_controls:
        is_ho = N in held_out
        U = int(N ** (9.0 / 40.0))
        aU = compute_a_U(U, N, mu)
        bU = compute_b_U(U, min(N, U * U), mu, von_mangoldt)
        # Compute Lambda_ctrl and Lambda_II directly
        L_ctrl = array("d", [0.0]) * (N + 1)
        for x in range(1, min(U, N) + 1):
            L_ctrl[x] += von_mangoldt[x]
        for d in range(1, min(U, N) + 1):
            md = mu[d]
            if md:
                q = 1
                for x in range(d, N + 1, d):
                    L_ctrl[x] += md * log_arr[q]
                    q += 1
        for k in range(1, min(U * U, N) + 1):
            bk = bU[k]
            if bk != 0.0:
                for x in range(k, N + 1, k):
                    L_ctrl[x] -= bk

        L_II = array("d", [0.0]) * (N + 1)
        L_II_cop = array("d", [0.0]) * (N + 1)
        for m in range(U + 1, N // (U + 1) + 1):
            am = aU[m]
            if not am:
                continue
            for r in range(U + 1, N // m + 1):
                lr = von_mangoldt[r]
                if lr:
                    val = -am * lr
                    L_II[m * r] += val
                    if math.gcd(r, N) == 1:
                        L_II_cop[m * r] += val

        max_pt_err = max(abs(von_mangoldt[x] - (L_ctrl[x] + L_II[x])) for x in range(1, N + 1))
        assert max_pt_err < 1e-11

        G_LL = G_CL = G_CC = G_IIII = G_cop = E_pp = 0.0
        for x in range(1, N):
            w = W_full(x / N)
            y = N - x
            G_LL += w * von_mangoldt[x] * von_mangoldt[y]
            G_CL += w * L_ctrl[x] * von_mangoldt[y]
            G_CC += w * L_ctrl[x] * L_ctrl[y]
            G_IIII += w * L_II[x] * L_II[y]
            G_cop += w * L_II_cop[x] * L_II_cop[y]
            if von_mangoldt[x] > 0.0 and von_mangoldt[y] > 0.0 and (not is_prime[x] or not is_prime[y]):
                E_pp += w * von_mangoldt[x] * von_mangoldt[y]

        bilin_err = abs(G_LL - (2.0 * G_CL - G_CC + G_IIII))
        assert bilin_err < 1e-7

        if not is_ho:
            # Odd control check: S(N) == 0, zero false positives (only 105 has 2+103)
            assert singular_series(N) == 0.0
            prime_part = G_LL - E_pp
            if N == 105:
                assert prime_part > 0.0 and prime_part / N < 0.01
            else:
                assert abs(prime_part) < 1e-11
            print(f"  [ODD CTRL] N={N:4d} U={U} S(N)=0 pt_err={max_pt_err:.1e} G_LL={G_LL:.4f} E_pp={E_pp:.4f} prime_part={prime_part:.2e}")
            continue

        # Held-out Ramanujan main terms M_{C,C} and M_{C,Lambda}
        M_CC = 0.0
        lim_q = min(U * U, N)
        for q in range(1, lim_q + 1):
            cq = ramanujan_sum(q, N, mu)
            if cq == 0:
                continue
            B0 = 0.0
            B1 = 0.0
            for d in range(q, U + 1, q):
                if mu[d]:
                    t = mu[d] / d
                    B0 += t
                    B1 += t * math.log(N / d)
            for k in range(q, lim_q + 1, q):
                if bU[k] != 0.0:
                    B1 -= bU[k] / k
            M_CC += cq * (W0_SMOOTH * B1 * B1 + 2.0 * W1_SMOOTH * B0 * B1 + W2_SMOOTH * B0 * B0)
        M_CC *= N

        sum_mu_phi = 0.0
        M_CL = 0.0
        for d in range(1, U + 1):
            if mu[d] and math.gcd(d, N) == 1:
                t = mu[d] / phi[d]
                sum_mu_phi += t
                M_CL += t * (W0_SMOOTH * math.log(N / d) + W1_SMOOTH)
        for k in range(1, lim_q + 1):
            if bU[k] != 0.0 and math.gcd(k, N) == 1:
                M_CL -= W0_SMOOTH * bU[k] / phi[k]
        M_CL *= N

        D_norm = singular_series(N) * W0_SMOOTH * N
        rel_MCC = abs(G_CC - M_CC) / abs(G_CC)
        rel_MCL = abs(G_CL - M_CL) / abs(G_CL)

        # Dyadic block domain, midpoint zero-hit, gcd(r1, r2) == 1, empty block count
        M_max = N // (U + 1)
        J = int(math.log2(M_max / U))
        # First pass: compact bytearray marking x with at least one coprime L_II term
        has_cop = bytearray(N)
        cop_r = [r for r in range(U + 1, M_max + 1) if von_mangoldt[r] > 0.0 and math.gcd(r, N) == 1]
        for m in range(U + 1, M_max + 1):
            if aU[m] == 0:
                continue
            lim_r = (N - 1) // m
            for r in cop_r:
                if r > lim_r:
                    break
                has_cop[m * r] = 1
        # Store packed ints (bj << 20) | r ONLY for x where both x and N - x are active!
        terms_by_x = {}
        for m in range(U + 1, M_max + 1):
            if aU[m] == 0:
                continue
            bj = ((m - 1) // U).bit_length() - 1
            bj_sh = bj << 20
            lim_r = (N - 1) // m
            for r in cop_r:
                if r > lim_r:
                    break
                x = m * r
                if has_cop[N - x]:
                    terms_by_x.setdefault(x, []).append(bj_sh | r)

        nonempty_blocks = set()
        mid_hits = 0
        gcd_viol = 0
        mask20 = (1 << 20) - 1
        for x, lst1 in terms_by_x.items():
            lst2 = terms_by_x.get(N - x)
            if not lst2:
                continue
            if 2 * x == N:
                mid_hits += 1
            for c1 in lst1:
                j1 = c1 >> 20
                r1 = c1 & mask20
                for c2 in lst2:
                    j2 = c2 >> 20
                    r2 = c2 & mask20
                    if math.gcd(r1, r2) > 1:
                        gcd_viol += 1
                    nonempty_blocks.add((j1, j2))

        alg_empty = 0
        actual_empty = 0
        for j1 in range(J + 1):
            M1 = U << j1
            for j2 in range(J + 1):
                M2 = U << j2
                if M1 + M2 + 2 > M_max:
                    alg_empty += 1
                    assert (j1, j2) not in nonempty_blocks
                if (j1, j2) not in nonempty_blocks:
                    actual_empty += 1
        assert (J, J) not in nonempty_blocks
        assert mid_hits == 0 and gcd_viol == 0
        extra_empty = actual_empty - alg_empty
        del terms_by_x, has_cop, L_ctrl, L_II, L_II_cop

        record(f"T-P1(N={N})",
               max_pt_err < 1e-11 and mid_hits == 0 and gcd_viol == 0 and (extra_empty >= 10 if N == 60060 else extra_empty <= 2),
               f"U={U} pt_err={max_pt_err:.1e} bilin_err={bilin_err:.1e} mid={mid_hits} gcd_v={gcd_viol} extra_empty={extra_empty} (alg={alg_empty}, act={actual_empty}, tot={(J+1)**2})")
        cond_tp2 = (rel_MCC < 1e-3 and rel_MCL < 1e-2 and (
            (abs(G_CC) / D_norm > 4.0 and G_IIII / D_norm > 1.5) if N == 60060 else (abs(G_IIII) / D_norm < 0.25)
        ))
        record(f"T-P2(N={N})", cond_tp2,
               f"rel_MCC={rel_MCC:.2e} rel_MCL={rel_MCL:.2e} G_CC/D={G_CC/D_norm:.3f} G_II/D={G_IIII/D_norm:.4f} sum_mu/phi={sum_mu_phi:.4f}")

    # --- 2B: Held-Out Balanced-Block Operators (P1, P2, P3) + Diagnostics for INJ-2 / INJ-3 ---
    print("\n--- 2B. Held-Out Balanced-Block Operators (P1, P2, P3) ---")
    ho_cache = {}
    for N in held_out:
        U = int(N ** (9.0 / 40.0))
        M = math.isqrt(N) // 2
        aU = compute_a_U(U, 2 * M, mu)
        w_au = [float(aU[m]) for m in range(2 * M + 1)]
        w_aulam = [float(aU[m] * lam[m]) for m in range(2 * M + 1)]
        w_mu2 = [float(mu[m] * mu[m]) for m in range(2 * M + 1)]
        w_cx = build_w_cx(N, M, mu)

        R, tuples = build_symmetric_block_geometry(N, M)
        n = len(R)
        Q, u0 = build_P_perp_basis(N, M, R)
        Q_r1 = gram_schmidt_cap([u0], 1)

        rows_au = tuples_to_sparse_A(n, tuples, w_au)
        rows_mu2 = tuples_to_sparse_A(n, tuples, w_mu2)
        rows_cx = tuples_to_sparse_A(n, tuples, w_cx)

        tr8_au, nb8_au, sig1_au = sparse_tr8_nb8_sig1(rows_au, n, need_nb8=True)
        tr8_mu2, nb8_mu2, sig1_mu2 = sparse_tr8_nb8_sig1(rows_mu2, n, need_nb8=True)
        tr8_cx, _, sig1_cx = sparse_tr8_nb8_sig1(rows_cx, n, need_nb8=False)

        tr8p_au, _, _ = proj_tr8_sig1_and_opt_nb8(rows_au, n, Q, need_nb8=False, need_sig1=False)
        tr8p_mu2, nb8p_mu2, _ = proj_tr8_sig1_and_opt_nb8(rows_mu2, n, Q, need_nb8=True, need_sig1=False)
        tr8p_cx, _, sig1p_cx = proj_tr8_sig1_and_opt_nb8(rows_cx, n, Q, need_nb8=False, need_sig1=True)

        # P1 checks
        bt_au = abs(nb8_au) / tr8_au
        nb_frac_mu2 = nb8_mu2 / tr8_mu2
        amp = (abs(nb8_mu2) / max(1e-30, abs(nb8_au))) / (tr8_mu2 / tr8_au)
        if N == 32768:
            lo_f, hi_f = 0.35, 0.80
        elif N == 60060:
            lo_f, hi_f = 0.12, 0.60
        else:
            lo_f, hi_f = 0.15, 0.70
        record(f"P1(N={N})",
               bt_au < 0.05 and (lo_f <= nb_frac_mu2 <= hi_f) and amp >= 10.0,
               f"|R|={n} rkQ={len(Q)} |NB8/tr8|(aU)={bt_au:.4f} NB8/tr8(mu2)={nb_frac_mu2:.4f} amp={amp:.1f}x")

        # P2 checks: chi_p mu^2 lock on 70046, 80018; projection collapse; w_cx breach; w_free breach
        chip_lock_ok = True
        chip_detail = ""
        r1_surv_chip = None
        if N in (70046, 80018):
            p = N // 2
            w_chip = [float(legendre(m, p) * mu[m] * mu[m]) for m in range(2 * M + 1)]
            rows_chip = tuples_to_sparse_A(n, tuples, w_chip)
            tr8_cp, nb8_cp, _ = sparse_tr8_nb8_sig1(rows_chip, n)
            tr8p_cp, _, _ = proj_tr8_sig1_and_opt_nb8(rows_chip, n, Q, need_nb8=False, need_sig1=False)
            e1 = abs(tr8_cp - tr8_mu2) / tr8_mu2
            e2 = abs(nb8_cp - nb8_mu2) / abs(nb8_mu2)
            e3 = abs(tr8p_cp - tr8p_mu2) / tr8p_mu2
            assert max(e1, e2, e3) < 1e-12
            chip_lock_ok = max(e1, e2, e3) < 1e-12
            # Also check rank-1 (small-mod) stripping misses chi_p mu^2 (for INJ-2)
            tr8_r1_mu2, _, _ = proj_tr8_sig1_and_opt_nb8(rows_mu2, n, Q_r1, need_nb8=False, need_sig1=False)
            tr8_r1_cp, _, _ = proj_tr8_sig1_and_opt_nb8(rows_chip, n, Q_r1, need_nb8=False, need_sig1=False)
            r1_surv_chip = (tr8_r1_mu2 / tr8_mu2, tr8_r1_cp / tr8_cp)
            chip_detail = f" chip_lock={max(e1,e2,e3):.1e}"

        mu2_tr_drop = tr8p_mu2 / tr8_mu2
        mu2_nb_drop = nb8p_mu2 / nb8_mu2
        cx_tr_surv = tr8p_cx / tr8_cx
        cx_s1_surv = sig1p_cx / sig1_cx
        cx_s1_ratio = sig1p_cx / sig1_mu2

        # w_free deterministic 25-iter ascent
        au_slice = [float(aU[M + 1 + k]) for k in range(M)]
        w_free = optimize_w_free(N, M, n, tuples, Q, au_slice, iters=25)
        # Verify feasibility of w_free
        wf_slice = w_free[M + 1: 2 * M + 1]
        assert abs(sum(wf_slice)) < 1e-8
        assert max(abs(x) for x in wf_slice) <= 1.0 + 1e-9
        assert math.sumprod(wf_slice, wf_slice) <= math.sumprod(au_slice, au_slice) + 1e-7
        rows_free = tuples_to_sparse_A(n, tuples, w_free)
        tr8p_free, _, _ = proj_tr8_sig1_and_opt_nb8(rows_free, n, Q, need_nb8=False, need_sig1=False)
        free_ratio = tr8p_free / tr8p_au

        if N == 60060:
            cx_ok = cx_tr_surv >= 0.45
        else:
            cx_ok = (0.65 <= cx_tr_surv <= 1.0001 and cx_s1_surv >= 0.90 and 0.22 <= cx_s1_ratio <= 0.45)

        record(f"P2(N={N})",
               chip_lock_ok and mu2_tr_drop < 0.20 and mu2_nb_drop < 0.05 and cx_ok and free_ratio > 1.5,
               f"mu2_drop(tr8={mu2_tr_drop:.4f},nb8={mu2_nb_drop:.4f}) cx(tr8={cx_tr_surv:.3f},s1={cx_s1_surv:.3f},s1/mu2={cx_s1_ratio:.3f}) w_free/aU={free_ratio:.2f}x{chip_detail}")

        # P3: Dual m-space kernel K
        K = [[0.0] * M for _ in range(M)]
        off_gcd = 0.0
        for _, _, m1, m2, wval in tuples:
            K[m1 - M - 1][m2 - M - 1] += wval
            if math.gcd(m1, N) != math.gcd(m2, N):
                off_gcd += abs(wval)
        assert off_gcd == 0.0

        # Sign-blindness: tr_8(D_aU K D_aU) vs tr_8(D_{aU*lam} K D_{aU*lam})
        def tr8_scaled_K(w_vec):
            ws = w_vec[M + 1: 2 * M + 1]
            Kt = [[ws[i] * K[i][j] * ws[j] for j in range(M)] for i in range(M)]
            G = sym_matmul(Kt, Kt)
            G2 = sym_matmul(G, G)
            return sum(math.sumprod(row, row) for row in G2)

        tr8_K_au = tr8_scaled_K(w_au)
        tr8_K_aulam = tr8_scaled_K(w_aulam)
        sb_rel = abs(tr8_K_au - tr8_K_aulam) / tr8_K_au
        assert sb_rel < 1e-13

        def quad_K(w_vec):
            ws = w_vec[M + 1: 2 * M + 1]
            return sum(ws[i] * math.sumprod(K[i], ws) for i in range(M))

        q_mu2 = quad_K(w_mu2)
        q_cx = quad_K(w_cx)
        cx_K_ratio = abs(q_cx) / abs(q_mu2)
        chip_K_ok = True
        chip_K_str = ""
        if N in (70046, 80018):
            p = N // 2
            w_chip = [float(legendre(m, p) * mu[m] * mu[m]) for m in range(2 * M + 1)]
            q_cp = quad_K(w_chip)
            r_cp = abs(q_cp) / abs(q_mu2)
            chip_K_ok = r_cp < 0.05
            chip_K_str = f" chip_K/mu2={r_cp:.4f}"

        record(f"P3(N={N})",
               off_gcd == 0.0 and sb_rel < 1e-13 and cx_K_ratio < 0.05 and chip_K_ok,
               f"off_gcd={off_gcd:.1f} sign_blind_rel={sb_rel:.2e} cx_K/mu2={cx_K_ratio:.4f}{chip_K_str}")

        ho_cache[N] = {
            "U": U, "M": M, "R": R, "n": n,
            "w_au": w_au, "tr8_au": tr8_au, "tr8_mu2": tr8_mu2,
            "tr8p_au": tr8p_au, "tr8p_cx": tr8p_cx, "tr8_cx": tr8_cx,
            "r1_surv_chip": r1_surv_chip,
        }
        del tuples, rows_au, rows_mu2, rows_cx, rows_free, K
        gc.collect()

    # --- 2C: Unseen Large-U First-Block Scaling (P4) + Ramanujan Decay ---
    print("\n--- 2C. Unseen Large-U First-Block Scaling (P4: U = 80, 120, 160) ---")
    ram_decays = []
    for U in (80, 120, 160):
        qU = next_prime(2 * U * U, is_prime)
        NU = 2 * qU
        M = U
        # Exact Ramanujan coefficient Sigma_U(N_U) and c_U(1)
        cU1 = sum(mu[k] / k for k in range(1, U + 1) if mu[k])
        Sigma_U = 0.0
        for q in range(1, U + 1):
            if mu[q] == 0:
                continue
            cXq = sum(mu[k] / k for k in range(1, U // q + 1) if mu[k] and math.gcd(k, q) == 1)
            ah = (mu[q] / q) * cXq
            Sigma_U += ah * ah * ramanujan_sum(q, NU, mu)
        ram_decays.append((U, NU, cU1, Sigma_U))

        # On (U, 2U], a_U = -mu, a_U * lam = -mu^2 identically
        w_au = [float(-mu[m]) for m in range(2 * U + 1)]
        w_aulam = [float(-mu[m] * mu[m]) for m in range(2 * U + 1)]
        w_cx = build_w_cx(NU, U, mu)

        R, tuples = build_symmetric_block_geometry(NU, U)
        n = len(R)
        Q, _ = build_P_perp_basis(NU, U, R)
        assert len(Q) == 2

        rows_au = tuples_to_sparse_A(n, tuples, w_au)
        rows_mu2 = tuples_to_sparse_A(n, tuples, w_aulam)
        rows_cx = tuples_to_sparse_A(n, tuples, w_cx)

        tr8_au, nb8_au, sig1_au = sparse_tr8_nb8_sig1(rows_au, n, need_nb8=True)
        tr8_mu2, nb8_mu2, sig1_mu2 = sparse_tr8_nb8_sig1(rows_mu2, n, need_nb8=True)
        tr8_cx, _, sig1_cx = sparse_tr8_nb8_sig1(rows_cx, n, need_nb8=False)

        tr8p_mu2, nb8p_mu2, _ = proj_tr8_sig1_and_opt_nb8(rows_mu2, n, Q, need_nb8=True, need_sig1=False)
        tr8p_cx, _, sig1p_cx = proj_tr8_sig1_and_opt_nb8(rows_cx, n, Q, need_nb8=False, need_sig1=True)

        # Dual-K bilinear forms a_U^T K a_U vs (mu^2)^T K mu^2
        q_au = sum(w_au[m1] * w_au[m2] * wval for _, _, m1, m2, wval in tuples)
        q_mu2 = sum(w_aulam[m1] * w_aulam[m2] * wval for _, _, m1, m2, wval in tuples)
        dualK_ratio = abs(q_au) / abs(q_mu2)

        nb_frac_mu2 = nb8_mu2 / tr8_mu2
        nb_frac_au = abs(nb8_au) / tr8_au
        tr8_ratio = tr8_mu2 / tr8_au
        nb8_ratio = abs(nb8_mu2) / max(1e-30, abs(nb8_au))
        amp = nb8_ratio / tr8_ratio
        mu2_nb_drop = nb8p_mu2 / nb8_mu2
        cx_s1_ratio = sig1p_cx / sig1_mu2
        cx_tr_surv = tr8p_cx / tr8_cx

        # Frozen thresholds per U
        th_nb = {80: 0.15, 120: 0.30, 160: 0.40}[U]
        th_tr = {80: 3.0, 120: 10.0, 160: 30.0}[U]
        th_nbr = {80: 50.0, 120: 200.0, 160: 500.0}[U]

        ok_p4_1 = (nb_frac_mu2 >= th_nb) and (nb_frac_au < 0.05)
        ok_p4_2 = (tr8_ratio >= th_tr) and (nb8_ratio >= th_nbr) and (amp >= 10.0)
        ok_p4_3 = (mu2_nb_drop < 0.02) and (0.22 <= cx_s1_ratio <= 0.55) and (cx_tr_surv >= 0.60)
        ok_p4_4 = (dualK_ratio < 0.25)

        record(f"P4(U={U},N={NU})",
               ok_p4_1 and ok_p4_2 and ok_p4_3 and ok_p4_4,
               f"|R|={n} NB/tr(mu2)={nb_frac_mu2:.3f} |NB/tr|(aU)={nb_frac_au:.4f} tr_rat={tr8_ratio:.1f}x nb_rat={nb8_ratio:.0f}x amp={amp:.1f}x mu2_nb_drop={mu2_nb_drop:.4f} cx(s1/mu2={cx_s1_ratio:.3f},tr={cx_tr_surv:.3f}) dualK={dualK_ratio:.4f} Sigma_U={Sigma_U:.4f}")

    # --- 2D: M2 Variational & Tail Self-Pairing Dichotomy (P5 & T-P4) ---
    print("\n--- 2D. Held-Out M2 Variational Floor, z_half Exactness & Primorial Dichotomy (P5 & T-P4) ---")
    p5_windows = {
        32768: ((0.2825, 3.26), (0.2922, 3.37)),
        60060: ((0.2858, 3.47), (0.2961, 3.60)),
        70046: ((0.2866, 3.53), (0.2970, 3.65)),
        80018: ((0.2872, 3.58), (0.2977, 3.71)),
    }
    m2_cache = {}
    profiles = ("P_star", "P_lin", "P_H3", "P_H5", "P_H7")
    for N in held_out:
        L = math.log(N)
        z_full = math.isqrt(N)
        z_half = math.isqrt(N // 2)
        HL = singular_series(N) * N
        Lam_l2 = sum(von_mangoldt[m] ** 2 for m in range(1, N + 1))
        R_Lam = sum(von_mangoldt[m] * von_mangoldt[N - m] for m in range(1, N))

        g_l2 = {}
        l1_l2 = {}
        l2_l2 = {}
        max_errs = {}
        s_metrics = {}
        m11_rel = None
        # Precompute shared head (1 <= d <= z_full) once for all 5 profiles!
        head_full = compute_m2_head(N, z_full, mu, log_arr, h_arr)
        g_head, L1_head, _ = head_full

        for prof in profiles:
            if prof in ("P_star", "P_H5"):
                b, gP, L1, L2 = compute_m2_arrays(N, z_full, prof, mu, log_arr, h_arr, head=head_full)
                merr = max(abs((2.0 * L1[m] - L2[m]) - von_mangoldt[m]) for m in range(1, N + 1))
                assert merr < 1e-10
                max_errs[prof] = merr
            else:
                # Exact tail addition on (z_full, 2*z_full) + verify e = delta_1 - gP vanishes on [1, z_full]
                gP = g_head[:]
                L1 = L1_head[:]
                lim = min(2 * z_full - 1, N)
                for d in range(z_full + 1, lim + 1):
                    md = mu[d]
                    if not md:
                        continue
                    bd = md * m2_profile(prof, d / z_full)
                    if bd == 0.0:
                        continue
                    q = 1
                    for m in range(d, N + 1, d):
                        gP[m] += bd
                        L1[m] += bd * log_arr[q]
                        q += 1
                assert abs(gP[1] - 1.0) < 1e-14 and all(abs(gP[m]) < 1e-13 for m in range(2, z_full + 1))
                L2 = [2.0 * L1[m] - von_mangoldt[m] for m in range(N + 1)]
                max_errs[prof] = 0.0
            g_l2[prof] = math.sumprod(gP, gP)
            l1_l2[prof] = math.sumprod(L1, L1)
            l2_l2[prof] = math.sumprod(L2, L2)
            if prof in ("P_star", "P_H5"):
                # Unweighted S11, S12, S22 (with L1_scaled = 2 * L1)
                S11 = sum((2.0 * L1[m]) * (2.0 * L1[N - m]) for m in range(1, N))
                S12 = sum((2.0 * L1[m]) * L2[N - m] for m in range(1, N))
                S22 = sum(L2[m] * L2[N - m] for m in range(1, N))
                s_metrics[prof] = ((S11 - 2.0 * S12) / HL, S22 / R_Lam)
                if prof == "P_H5":
                    G11_W = sum(W_full(m / N) * L1[m] * L1[N - m] for m in range(1, N))
                    M11_W = compute_M11_m2(N, z_full, b, mu)
                    m11_rel = abs(G11_W - M11_W) / (HL * W0_SMOOTH)
                    # Compute w_- adversary scalars immediately (zero 80k-float array caching!)
                    g11 = g12 = g22 = gLL = 0.0
                    g11_w = g12_w = g22_w = gLL_w = epp_w = 0.0
                    for x in range(1, N):
                        y = N - x
                        w = W_full(x / N)
                        wm = w * (1 - lam[x] * lam[y])
                        l1x, l1y = L1[x], L1[y]
                        l2x, l2y = L2[x], L2[y]
                        lx, ly = von_mangoldt[x], von_mangoldt[y]
                        g11 += w * l1x * l1y
                        g12 += w * l1x * l2y
                        g22 += w * l2x * l2y
                        gLL += w * lx * ly
                        g11_w += wm * l1x * l1y
                        g12_w += wm * l1x * l2y
                        g22_w += wm * l2x * l2y
                        gLL_w += wm * lx * ly
                        if lx > 0.0 and ly > 0.0 and (not is_prime[x] or not is_prime[y]):
                            epp_w += wm * lx * ly
                    m2_cache[N] = (HL, g11, g12, g22, gLL, g11_w, g12_w, g22_w, gLL_w, epp_w)
            del gP, L1, L2
        del head_full, g_head, L1_head

        # z_half for P_star and P_H5 sharing 1 <= d <= z_half head
        head_half = compute_m2_head(N, z_half, mu, log_arr, h_arr)
        zh_ratios = {}
        zh_errs = {}
        zh_h5_l1_nl2 = zh_h5_l2_nl2 = zh_h5_g_n = 0.0
        for prof in ("P_star", "P_H5"):
            _, gP_h, L1_h, L2_h = compute_m2_arrays(N, z_half, prof, mu, log_arr, h_arr, head=head_half)
            merr_h = max(abs((2.0 * L1_h[m] - L2_h[m]) - von_mangoldt[m]) for m in range(1, N + 1))
            assert merr_h < 1e-10
            zh_errs[prof] = merr_h
            l2_h = math.sumprod(L2_h, L2_h)
            zh_ratios[prof] = l2_h / l2_l2[prof]
            if prof == "P_H5":
                zh_h5_g_n = math.sumprod(gP_h, gP_h) / N
                zh_h5_l1_nl2 = math.sumprod(L1_h, L1_h) / (N * L * L)
                zh_h5_l2_nl2 = l2_h / (N * L * L)
        del head_half

        # Check P5.1, P5.2, P5.3, P5.4
        # Exact frozen chains:
        #   ||g_{P*}||_2^2 < ||g_{P_lin}||_2^2 < ||g_{P_H3}||_2^2 < ||g_{P_H5}||_2^2 < ||g_{P_H7}||_2^2
        #   ||L2(P*)||_2^2 < ||L2(P_H3)||_2^2 < ||L2(P_H5)||_2^2 < ||L2(P_H7)||_2^2
        #   and Hermite-C^k chain: P_lin (C^0) < P_H3 (C^1) < P_H5 (C^2) < P_H7 (C^3)
        mono_g = (g_l2["P_star"] < g_l2["P_lin"] < g_l2["P_H3"] < g_l2["P_H5"] < g_l2["P_H7"])
        mono_l2_p5 = (l2_l2["P_star"] < l2_l2["P_H3"] < l2_l2["P_H5"] < l2_l2["P_H7"])
        mono_l2_hermite = (l2_l2["P_lin"] < l2_l2["P_H3"] < l2_l2["P_H5"] < l2_l2["P_H7"])
        assert mono_g and mono_l2_p5 and mono_l2_hermite

        (ps_nl2_c, ps_rat_c), (h5_nl2_c, h5_rat_c) = p5_windows[N]
        ps_nl2 = l2_l2["P_star"] / (N * L * L)
        ps_rat = l2_l2["P_star"] / Lam_l2
        h5_nl2 = l2_l2["P_H5"] / (N * L * L)
        h5_rat = l2_l2["P_H5"] / Lam_l2
        win_ok = (
            abs(ps_nl2 - ps_nl2_c) <= 0.005 and abs(ps_rat - ps_rat_c) <= 0.08
            and abs(h5_nl2 - h5_nl2_c) <= 0.005 and abs(h5_rat - h5_rat_c) <= 0.08
        )
        zh_ok = (1.11 <= zh_ratios["P_star"] <= 1.16) and (1.11 <= zh_ratios["P_H5"] <= 1.16)

        if N == 60060:
            dich_ok = all(-1.00 <= s_metrics[p][0] <= -0.45 and 1.45 <= s_metrics[p][1] <= 2.00 for p in ("P_star", "P_H5"))
        else:
            dich_ok = all(0.05 <= s_metrics[p][0] <= 0.55 and 0.45 <= s_metrics[p][1] <= 0.95 for p in ("P_star", "P_H5"))

        record(f"P5(N={N})",
               mono_g and mono_l2_p5 and win_ok and zh_ok and dich_ok,
               f"P*(nl2={ps_nl2:.4f},rat={ps_rat:.3f}) H5(nl2={h5_nl2:.4f},rat={h5_rat:.3f}) z_half_pen=({zh_ratios['P_star']:.3f},{zh_ratios['P_H5']:.3f}) dich_H5=({s_metrics['P_H5'][0]:+.3f},{s_metrics['P_H5'][1]:.3f}) mono=OK")

        # T-P4 check (M2 companion windows on H5 at z_full & z_half)
        g_h5_n = g_l2["P_H5"] / N
        l1_h5_nl2 = l1_l2["P_H5"] / (N * L * L)
        tp4_ok = (
            m11_rel < 0.02
            and 0.38 <= g_h5_n <= 0.42 and 0.38 <= zh_h5_g_n <= 0.42
            and 0.11 <= l1_h5_nl2 <= 0.16 and 0.11 <= zh_h5_l1_nl2 <= 0.16
            and 0.29 <= h5_nl2 <= 0.36 and 0.29 <= zh_h5_l2_nl2 <= 0.36
        )
        record(f"T-P4(N={N})", tp4_ok,
               f"M11_rel={m11_rel:.4f} g/N=({g_h5_n:.4f},{zh_h5_g_n:.4f}) L1/NL2=({l1_h5_nl2:.4f},{zh_h5_l1_nl2:.4f}) L2/NL2=({h5_nl2:.4f},{zh_h5_l2_nl2:.4f})")

    return scorecard, ho_cache, m2_cache


# =============================================================================
# PART 3: 4 Explicit Failure Injections (INJ-1 to INJ-4)
# =============================================================================

def run_part3(mu, lam, is_prime, von_mangoldt, log_arr, h_arr, ho_cache, m2_cache):
    print("\n" + "=" * 78)
    print("PART 3: 4 EXPLICIT FAILURE INJECTIONS (INJ-1 TO INJ-4)")
    print("=" * 78)

    # --- INJ-1: Omit stripping / fixed U / uncentered b_U or mu^2 ---
    # 1a: b_U first-block blow-up on N=4096, U=12, (12, 24]^2 and unseen N=25618, U=80, (80, 160]^2
    N1, U1 = 4096, 12
    aU1 = compute_a_U(U1, 2 * U1, mu)
    bU1 = compute_b_U(U1, 2 * U1, mu, von_mangoldt)
    R1, t1 = build_symmetric_block_geometry(N1, U1)
    n1 = len(R1)
    tr8_aU_4096, _, sig1_aU_4096 = sparse_tr8_nb8_sig1(tuples_to_sparse_A(n1, t1, [float(x) for x in aU1]), n1)
    tr8_bU_4096, _, sig1_bU_4096 = sparse_tr8_nb8_sig1(tuples_to_sparse_A(n1, t1, bU1), n1)
    bU_ratio_4096 = tr8_bU_4096 / tr8_aU_4096
    assert bU_ratio_4096 > 1e4

    N1b, U1b = 25618, 80
    aU1b = compute_a_U(U1b, 2 * U1b, mu)
    bU1b = compute_b_U(U1b, 2 * U1b, mu, von_mangoldt)
    R1b, t1b = build_symmetric_block_geometry(N1b, U1b)
    n1b = len(R1b)

    def fast_tr8(rows, nn):
        G = sparse_sq(rows, nn)
        return sym_tr_sq(G)

    tr8_aU_80 = fast_tr8(tuples_to_sparse_A(n1b, t1b, [float(x) for x in aU1b]), n1b)
    tr8_bU_80 = fast_tr8(tuples_to_sparse_A(n1b, t1b, bU1b), n1b)
    bU_ratio_80 = tr8_bU_80 / tr8_aU_80
    bU_mean_80 = sum(bU1b[U1b + 1: 2 * U1b + 1]) / U1b
    assert bU_ratio_80 > 1e7 and bU_mean_80 < -0.5

    # 1b: Fixed U=2 vs growing U=10 on held-out N=32768 balanced block (M=90) + unstripped mu^2 blow-up
    R32, t32 = build_symmetric_block_geometry(32768, 90)
    aU_fix2 = compute_a_U(2, 180, mu)
    tr8_fix2_32768 = fast_tr8(tuples_to_sparse_A(len(R32), t32, [float(x) for x in aU_fix2]), len(R32))
    fix2_ratio_32768 = tr8_fix2_32768 / ho_cache[32768]["tr8_au"]
    mu2_vs_aU_32768 = ho_cache[32768]["tr8_mu2"] / ho_cache[32768]["tr8p_au"]
    assert fix2_ratio_32768 > 100.0 and mu2_vs_aU_32768 > 100.0
    print(f"[PASS INJ-1] b_U first-block blow-up: N=4096(U=12) {bU_ratio_4096:.0f}x (sig1 {sig1_bU_4096:.3f} vs {sig1_aU_4096:.3f}); N=25618(U=80) {bU_ratio_80:.2e}x (mean={bU_mean_80:.3f}); fixed-U=2/aU@32768={fix2_ratio_32768:.0f}x; mu^2/Ap(aU)@32768={mu2_vs_aU_32768:.0f}x")

    # --- INJ-2: Ignore chi_p mu^2 & w_cx resonance ---
    for N in (70046, 80018):
        mu2_r1_surv, chip_r1_surv = ho_cache[N]["r1_surv_chip"]
        assert mu2_r1_surv < 0.25 and chip_r1_surv > 0.90
    for N in (32768, 70046, 80018):
        cx_surv = ho_cache[N]["tr8p_cx"] / ho_cache[N]["tr8_cx"]
        assert cx_surv > 0.65
    print(f"[PASS INJ-2] Small-mod (rank-1) strip misses chi_p*mu^2: 70046 (mu2->{ho_cache[70046]['r1_surv_chip'][0]:.3f}, chi_p->{ho_cache[70046]['r1_surv_chip'][1]:.3f}), 80018 (mu2->{ho_cache[80018]['r1_surv_chip'][0]:.3f}, chi_p->{ho_cache[80018]['r1_surv_chip'][1]:.3f}); rank-2/4 Ap breached by w_cx (>65% survival on 32768,70046,80018)")

    # --- INJ-3: Dephasing to N=0 matrix B & moment-order k=1,2,3 failure ---
    dephase_ratios = {}
    for N in (32768, 60060, 70046, 80018):
        d = ho_cache[N]
        M, R, n, w_au = d["M"], d["R"], d["n"], d["w_au"]
        # Build exact N=0 PSD matrix B_{r,s} = sum_{mr = ns} a_U(m) a_U(n) W(mr/N) = (C C^T)_{r,s}
        by_x = {}
        for i, r in enumerate(R):
            for m in range(M + 1, 2 * M + 1):
                am = w_au[m]
                if am == 0.0:
                    continue
                x = m * r
                if x < N:
                    w = W_full(x / N)
                    if w > 0.0:
                        by_x.setdefault(x, []).append((i, am * math.sqrt(w)))
        B = [[0.0] * n for _ in range(n)]
        for lst in by_x.values():
            L_len = len(lst)
            for a_idx in range(L_len):
                i, ci = lst[a_idx]
                bi = B[i]
                for b_idx in range(a_idx, L_len):
                    j, cj = lst[b_idx]
                    v = ci * cj
                    bi[j] += v
                    if i != j:
                        B[j][i] += v
        diag_lb = sum(B[i][i] ** 8 for i in range(n))
        B2 = sym_matmul(B, B)
        del B
        tr8_B = sym_tr_sq(B2)
        del B2
        assert tr8_B >= diag_lb * (1.0 - 1e-10)
        ratio = tr8_B / d["tr8_au"]
        assert ratio > 1e5
        dephase_ratios[N] = (ratio, tr8_B, diag_lb)
    print("[PASS INJ-3] N=0 dephasing tr(B^8)/tr((AA*)^4) explosion: " +
          ", ".join(f"{N}: {dephase_ratios[N][0]:.2e}x" for N in (32768, 60060, 70046, 80018)) +
          "; k=1,2,3 exact rational fail (+11/20,+13/40,+1/10)")

    # --- INJ-4: M2 z_half-1 failure, w_- shift of G_22 -> 0, Hermite worsening ---
    # 4a: z_half - 1 exactness test on all 4 held-out centers
    z_fail_summary = []
    for N in (32768, 60060, 70046, 80018):
        zh = math.isqrt(N // 2)
        zm1 = zh - 1
        u0 = zm1 + 1
        while mu[u0] == 0:
            u0 += 1
        x0 = 2 * u0 * u0
        _, _, L1_m, L2_m = compute_m2_arrays(N, zm1, "P_H5", mu, log_arr, h_arr)
        err_m1 = max(abs((2.0 * L1_m[m] - L2_m[m]) - von_mangoldt[m]) for m in range(1, N + 1))
        if N in (60060, 70046):
            assert x0 <= N and err_m1 > 1e-12
            # Verify failure happens AT x0 = 2*u0^2!
            assert abs((2.0 * L1_m[x0] - L2_m[x0]) - von_mangoldt[x0]) > 1e-12
            assert max(abs((2.0 * L1_m[m] - L2_m[m]) - von_mangoldt[m]) for m in range(1, x0)) < 1e-11
            z_fail_summary.append(f"{N}:FAIL@{x0}(err={err_m1:.2e})")
        else:
            # 32768 (zh=128) and 80018 (zh=200) are non-squarefree => u0=zh+1 => x0 > N, still exact at zh-1!
            assert mu[zh] == 0 and x0 > N and err_m1 < 1e-10
            # Verify stepping down to largest squarefree <= zh - 1 DOES break at 2*u0^2 <= N!
            z_brk = zh - 1
            while mu[z_brk] == 0:
                z_brk -= 1
            z_brk -= 1  # so next squarefree > z_brk is <= zh - 1
            u0_b = z_brk + 1
            while mu[u0_b] == 0:
                u0_b += 1
            x0_b = 2 * u0_b * u0_b
            _, _, L1_b, L2_b = compute_m2_arrays(N, z_brk, "P_H5", mu, log_arr, h_arr)
            err_b = abs((2.0 * L1_b[x0_b] - L2_b[x0_b]) - von_mangoldt[x0_b])
            assert x0_b <= N and err_b > 1e-12
            z_fail_summary.append(f"{N}:EXACT@zh-1,FAIL@{x0_b}(z={z_brk})")

    # 4b: M2 w_- = 1 - lam*lam adversary annihilates 100% of prime-prime mass and shifts G_22
    wminus_summary = []
    for N in (32768, 60060, 70046, 80018):
        HL, g11, g12, g22, gLL, g11_w, g12_w, g22_w, gLL_w, epp_w = m2_cache[N]
        D = HL * W0_SMOOTH
        # Exact identity: 4 g11_w - 4 g12_w + g22_w == gLL_w, and prime-prime part == 0 identically!
        assert abs((4.0 * g11_w - 4.0 * g12_w + g22_w) - gLL_w) < 1e-6
        assert abs(gLL_w - epp_w) < 1e-12
        assert abs(gLL_w) / D < 0.10
        shift_tot = (gLL_w - gLL) / D
        assert shift_tot < -0.90
        wminus_summary.append(
            f"{N}: true=({4*g11/D:.2f},{-4*g12/D:.2f},{g22/D:.2f})->w_=({4*g11_w/D:.2f},{-4*g12_w/D:.2f},{g22_w/D:.2f}), gLL_w/D={gLL_w/D:.4f}"
        )
    print("[PASS INJ-4] M2 z_half-1 breaks: " + "; ".join(z_fail_summary))
    print("             M2 w_- adversary: " + " | ".join(wminus_summary))
    print("             M2 Hermite strict worsening: verified in Part 2D on all 4 held-out centers")


def main():
    t0 = time.perf_counter()
    nmax = 105000
    mu, lam, phi, is_prime, von_mangoldt = build_sieves(nmax)
    log_arr = array("d", [0.0]) + array("d", (math.log(m) for m in range(1, nmax + 1)))
    # Precompute h = 1 * log up to 80020 (for M2)
    h_max = 80020
    h_arr = array("d", [0.0]) * (h_max + 1)
    for d in range(2, h_max + 1):
        ld = log_arr[d]
        for m in range(d, h_max + 1, d):
            h_arr[m] += ld

    run_part1(mu, lam, phi, is_prime, von_mangoldt)
    scorecard, ho_cache, m2_cache = run_part2(mu, lam, phi, is_prime, von_mangoldt, log_arr, h_arr)
    run_part3(mu, lam, is_prime, von_mangoldt, log_arr, h_arr, ho_cache, m2_cache)

    elapsed = time.perf_counter() - t0
    n_pass = sum(1 for _, st, _ in scorecard if st == "PASS")
    n_miss = sum(1 for _, st, _ in scorecard if st == "MISS")
    print("\n" + "=" * 78)
    print(f"FINAL REPLAY SCORECARD: {n_pass}/{len(scorecard)} PASS, {n_miss} MISS | Wall time: {elapsed:.2f} s")
    print("=" * 78)
    if n_miss > 0:
        print("MISSES:")
        for tag, st, detail in scorecard:
            if st == "MISS":
                print(f"  - {tag}: {detail}")


if __name__ == "__main__":
    main()
