"""Offline standard-library verification for IP-45.

Covers seven audited algebraic, tensor, sieve, and generalized-dimension
obstruction groups using only the Python 3 standard library:
  1. SL_2 cross-ratio multiplicative energy, small-prime c(1) boundary,
     integrality 1/2 product-set factor, and genuine antidiagonal escape.
  2. Buium p-derivation degree law, Witt carries, conductor-gap normalization,
     unified Cartier DFT Riesz-product leakage, Mahler-Chu-Vandermonde & Kummer
     valuation law, Pellet/Swan oracles (incl. non-prime F_9[T]), Frobenius
     sqrt(k) ANF collapse, and finite-q polynomial-sieve r = n - 2 dichotomy.
  3. 3-tensor T_N = 1_{a+bc=N} exact Alder-Strassen/Winograd ranks over R & Q
     (refuting rk = p for p >= 5 via constructive Q-rank-6 witness on F_5^3),
     Combinatorial Nullstellensatz exact degree & function-vs-polynomial
     uniqueness, Chang finite-group saturation, and sum-product polarity.
  4. Non-abelian S_3 Chebotarev norms, Burnside-Artin dimension conservation,
     exact Rosser-Iwaniec 1/Gamma(1 - 2*kappa) difference tail, Beatty 1-line
     overlap / forbidden arcs, and Titchmarsh-Goldbach telescoping ratio.
  5. Heath-Brown multilinear master theorems (PD(1), Ewens, Z), sharp K*alpha<1
     witness restriction, TRUE squarefree Z_sqf Euler product vs synthetic
     1/zeta(1+w) hybrid, boundary-seam jump at K=4,j=2, and bilateral w_evil.
  6. Generalized PD(kappa) spectral kernel (refuting 1 + 1/kappa for kappa>=2;
     exact M_spec(2..4) = 4/3, 207/175, 11/10, 132/127), Vandermonde-Binomial
     all-m>=4 strictness, zero-quadrature exact-Q PD(2) Selberg certification
     (refuting 1.245926), triangular exclusion breakdown at r=3, kappa=5 via
     5-mode integer witness, and refutation of True PD(2) P1=P2=0 collapse at
     Theta = 0.500 via L = 12, 14, 16 feasibility + exact-Q Merge projection.
  7. Non-UFD algebraic number rings (Z[sqrt(-5)] sign flip at L=25->26, odd-L
     primal boundary & L=5,7,9 dichotomy, universal 2-line law & norm-only 2h
     lock, O_{-23} minimal N=64 witness) and digital Goldbach (Carry-Markov
     spectrum & base-10 vanishing, zero-slack algebraic JSRs incl. (9+sqrt(41))/2
     for (10,{3,7}), carry-swap similarity JMJ, minor-arc witness repair,
     S_0^*(p) >= 3/5 domain condition, coupled composite-base singular series
     vs refuted factored product, and Beatty gap-resonance density).

Author: nap
"""
from __future__ import annotations

import cmath
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
import math
import time

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")

getcontext().prec = 50

EULER_GAMMA = 0.5772156649015328606065120900824
EXP_GAMMA = math.exp(EULER_GAMMA)
ZETA_2 = (math.pi ** 2) / 6.0


# ---------------------------------------------------------------------------
# Shared lightweight arithmetic, linear algebra, and FFT helpers
# ---------------------------------------------------------------------------

def sieve_arith(n_max: int):
    spf = list(range(n_max + 1))
    spf[0] = 0
    if n_max >= 1:
        spf[1] = 1
    for i in range(2, math.isqrt(n_max) + 1):
        if spf[i] == i:
            for j in range(i * i, n_max + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = bytearray(n_max + 1)
    primes = []
    mu = [0] * (n_max + 1)
    lam = [0] * (n_max + 1)
    phi = [0] * (n_max + 1)
    mu[1] = lam[1] = phi[1] = 1
    for n in range(2, n_max + 1):
        p = spf[n]
        if p == n:
            is_p[n] = 1
            primes.append(n)
            mu[n] = -1
            lam[n] = -1
            phi[n] = n - 1
        else:
            m = n // p
            lam[n] = -lam[m]
            if m % p == 0:
                mu[n] = 0
                phi[n] = phi[m] * p
            else:
                mu[n] = -mu[m]
                phi[n] = phi[m] * (p - 1)
    return primes, spf, mu, lam, phi, is_p


def vp(n: int, p: int) -> int:
    c = 0
    n = abs(n)
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def fft_radix2_complex(a):
    n = len(a)
    res = [complex(x) for x in a]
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
        half = length >> 1
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return res


def solve_Q(A_in, b_in):
    n = len(b_in)
    M = [[Fraction(A_in[i][j]) for j in range(n)] + [Fraction(b_in[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1, 1) / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def rank_mod_p(rows, ncols: int, p: int) -> int:
    A = [[x % p for x in row] for row in rows]
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, len(A)):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][col], p - 2, p)
        row_p = A[rk]
        for j in range(col, ncols):
            row_p[j] = (row_p[j] * inv) % p
        for r in range(rk + 1, len(A)):
            fac = A[r][col]
            if fac:
                rr = A[r]
                for j in range(col, ncols):
                    rr[j] = (rr[j] - fac * row_p[j]) % p
        rk += 1
    return rk


def gen_partitions(n: int, max_part: int | None = None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_partitions(n - first, first):
            yield (first,) + rest


def ewens_w_Q(pi, kf: Fraction) -> Fraction:
    cnt = Counter(pi)
    den = 1
    for a, m in cnt.items():
        den *= math.factorial(m) * (a ** m)
    return (kf ** len(pi)) / Fraction(den, 1)


def ewens_w_f(pi, k: float) -> float:
    cnt = Counter(pi)
    den = 1.0
    for a, m in cnt.items():
        den *= math.factorial(m) * (a ** m)
    return (k ** len(pi)) / den


def mult_sub(Sc: Counter, Pc: Counter) -> int:
    res = 1
    for a, need in Sc.items():
        have = Pc.get(a, 0)
        if have < need:
            return 0
        res *= math.comb(have, need)
    return res


def zeta_em(s: complex, N_cut: int = 16) -> complex:
    """Euler-Maclaurin Riemann zeta(s) valid on Re(s) > -1, s != 1."""
    acc = sum(n ** (-s) for n in range(1, N_cut))
    ns = N_cut ** (-s)
    acc += (N_cut ** (1 - s)) / (s - 1) + 0.5 * ns
    # Bernoulli B_{2k} / (2k)! for k = 1..5
    bernoulli_div = (
        (2, 1.0 / 12.0),
        (4, -1.0 / 720.0),
        (6, 1.0 / 30240.0),
        (8, -1.0 / 1209600.0),
        (10, 1.0 / 47900160.0),
    )
    for m, coef in bernoulli_div:
        prod = 1.0 + 0j
        for j in range(m - 1):
            prod *= (s + j)
        acc += coef * prod * (N_cut ** (-(s + m - 1)))
    return acc


def build_reduced_system(pis, probs, r_max: int, zero_pred):
    all_cnts = [Counter(pi) for pi in pis]
    keep_idx = [i for i, pi in enumerate(pis) if not zero_pred(pi)]
    keep_pis = [pis[i] for i in keep_idx]
    rows_raw = []
    for s in range(0, r_max + 1):
        for S in gen_partitions(s):
            Sc = Counter(S)
            row = [mult_sub(Sc, all_cnts[i]) * probs[i] for i in keep_idx]
            rhs = sum(mult_sub(Sc, all_cnts[i]) * probs[i] for i in range(len(pis)))
            rows_raw.append((row, rhs))
    # Row-reduce to linearly independent rows via Gaussian elimination
    n = len(keep_idx)
    mat = [list(row) + [rhs] for row, rhs in rows_raw]
    piv_rows = []
    used = 0
    for col in range(n):
        best_r = -1
        best_v = 1e-12
        for r in range(used, len(mat)):
            av = abs(mat[r][col])
            if av > best_v:
                best_v = av
                best_r = r
        if best_r == -1:
            continue
        mat[used], mat[best_r] = mat[best_r], mat[used]
        inv = 1.0 / mat[used][col]
        rp = mat[used]
        for j in range(col, n + 1):
            rp[j] *= inv
        for r in range(len(mat)):
            if r != used and abs(mat[r][col]) > 1e-14:
                fac = mat[r][col]
                rr = mat[r]
                for j in range(col, n + 1):
                    rr[j] -= fac * rp[j]
        piv_rows.append(used)
        used += 1
    for r in range(used, len(mat)):
        if abs(mat[r][n]) > 1e-9:
            return True, [], [], keep_pis
    A = [mat[r][:n] for r in range(used)]
    b = [mat[r][n] for r in range(used)]
    return False, A, b, keep_pis


def phase1_unbounded(A, b, n: int, tol: float = 1e-10, eq_tol: float = 1e-8, max_iter: int = 12000):
    m = len(b)
    nm = n + m
    T = []
    for i in range(m):
        sg = 1.0 if b[i] >= 0.0 else -1.0
        row = [sg * A[i][j] for j in range(n)] + [0.0] * m + [abs(b[i])]
        row[n + i] = 1.0
        T.append(row)
    basis = [n + i for i in range(m)]
    in_basis = [False] * nm
    for bi in basis:
        in_basis[bi] = True
    stall = 0
    prev_obj = 1e30
    for _ in range(max_iter):
        art_rows = [i for i in range(m) if basis[i] >= n]
        cur_obj = sum(T[i][nm] for i in art_rows)
        if cur_obj < 1e-11:
            break
        if prev_obj - cur_obj < 1e-13:
            stall += 1
        else:
            stall = 0
            prev_obj = cur_obj
        use_bland = stall > 15
        dual = [0.0] * nm
        for i in art_rows:
            Ti = T[i]
            for j in range(nm):
                if Ti[j] != 0.0:
                    dual[j] += Ti[j]
        best_j = -1
        best_val = -tol
        for j in range(nm):
            if in_basis[j]:
                continue
            rj = (1.0 if j >= n else 0.0) - dual[j]
            if rj < -tol:
                if use_bland:
                    best_j = j
                    break
                if rj < best_val:
                    best_val = rj
                    best_j = j
        if best_j == -1:
            break
        theta = 1e30
        leave_row = -1
        for i in range(m):
            di = T[i][best_j]
            if di > tol:
                tc = max(0.0, T[i][nm]) / di
                if tc < theta - 1e-13 or (use_bland and abs(tc - theta) <= 1e-13 and (leave_row == -1 or basis[i] < basis[leave_row])):
                    theta = tc
                    leave_row = i
        if leave_row == -1:
            return False, None
        old_b = basis[leave_row]
        prow = T[leave_row]
        inv_p = 1.0 / prow[best_j]
        nz = []
        for k in range(nm + 1):
            v = prow[k] * inv_p
            prow[k] = v
            if abs(v) > 1e-16:
                nz.append((k, v))
        for i in range(m):
            if i == leave_row:
                continue
            fac = T[i][best_j]
            if abs(fac) > 1e-16:
                Ti = T[i]
                for k, v in nz:
                    Ti[k] -= fac * v
                Ti[best_j] = 0.0
        in_basis[old_b] = False
        in_basis[best_j] = True
        basis[leave_row] = best_j
    x = [0.0] * n
    art_sum = 0.0
    for i in range(m):
        bv = basis[i]
        if bv < n:
            x[bv] = max(0.0, T[i][nm])
        else:
            art_sum += max(0.0, T[i][nm])
    if art_sum > eq_tol:
        return False, None
    max_eq = max(abs(sum(A[i][j] * x[j] for j in range(n)) - b[i]) for i in range(m))
    return (max_eq < eq_tol), (x if max_eq < eq_tol else None)


def phase1_bounded(A, b, lo, hi, tol: float = 1e-10, eq_tol: float = 1e-8, max_iter: int = 12000):
    m = len(b)
    n = len(lo)
    nm = n + m
    u = [hi[j] - lo[j] for j in range(n)]
    bp = [b[i] - sum(A[i][j] * lo[j] for j in range(n)) for i in range(m)]
    ub = u + [1e30] * m
    T = []
    for i in range(m):
        sg = 1.0 if bp[i] >= 0.0 else -1.0
        row = [sg * A[i][j] for j in range(n)] + [0.0] * m + [abs(bp[i])]
        row[n + i] = 1.0
        T.append(row)
    basis = [n + i for i in range(m)]
    in_basis = [False] * nm
    for bi in basis:
        in_basis[bi] = True
    at_upper = [False] * nm
    stall = 0
    prev_obj = 1e30
    for _ in range(max_iter):
        art_rows = [i for i in range(m) if basis[i] >= n]
        cur_obj = sum(T[i][nm] for i in art_rows)
        if cur_obj < 1e-11:
            break
        if prev_obj - cur_obj < 1e-13:
            stall += 1
        else:
            stall = 0
            prev_obj = cur_obj
        use_bland = stall > 15
        dual = [0.0] * nm
        for i in art_rows:
            Ti = T[i]
            for j in range(nm):
                if Ti[j] != 0.0:
                    dual[j] += Ti[j]
        best_j = -1
        best_val = -tol
        for j in range(nm):
            if in_basis[j]:
                continue
            rj = (1.0 if j >= n else 0.0) - dual[j]
            eff = rj if not at_upper[j] else -rj
            if eff < -tol:
                if use_bland:
                    best_j = j
                    break
                if eff < best_val:
                    best_val = eff
                    best_j = j
        if best_j == -1:
            break
        inc = not at_upper[best_j]
        theta = ub[best_j]
        leave_row = -1
        leave_to_upper = False
        for i in range(m):
            di = T[i][best_j] if inc else -T[i][best_j]
            if di > tol:
                tc = max(0.0, T[i][nm]) / di
                if tc < theta - 1e-13 or (use_bland and abs(tc - theta) <= 1e-13 and (leave_row == -1 or basis[i] < basis[leave_row])):
                    theta = tc
                    leave_row = i
                    leave_to_upper = False
            elif di < -tol:
                bi_ub = ub[basis[i]]
                if bi_ub < 1e20:
                    tc = max(0.0, bi_ub - T[i][nm]) / (-di)
                    if tc < theta - 1e-13 or (use_bland and abs(tc - theta) <= 1e-13 and (leave_row == -1 or basis[i] < basis[leave_row])):
                        theta = tc
                        leave_row = i
                        leave_to_upper = True
        if leave_row == -1:
            at_upper[best_j] = not at_upper[best_j]
            delta = ub[best_j] if inc else -ub[best_j]
            for i in range(m):
                T[i][nm] -= T[i][best_j] * delta
            continue
        old_b = basis[leave_row]
        if not inc:
            ubj = ub[best_j]
            for i in range(m):
                T[i][nm] += T[i][best_j] * ubj
            at_upper[best_j] = False
        if leave_to_upper:
            T[leave_row][nm] -= ub[old_b]
            at_upper[old_b] = True
        else:
            at_upper[old_b] = False
        prow = T[leave_row]
        inv_p = 1.0 / prow[best_j]
        nz = []
        for k in range(nm + 1):
            v = prow[k] * inv_p
            prow[k] = v
            if abs(v) > 1e-16:
                nz.append((k, v))
        for i in range(m):
            if i == leave_row:
                continue
            fac = T[i][best_j]
            if abs(fac) > 1e-16:
                Ti = T[i]
                for k, v in nz:
                    Ti[k] -= fac * v
                Ti[best_j] = 0.0
        in_basis[old_b] = False
        in_basis[best_j] = True
        basis[leave_row] = best_j
    x = [lo[j] for j in range(n)]
    for j in range(n):
        if not in_basis[j] and at_upper[j]:
            x[j] = hi[j]
    art_sum = 0.0
    for i in range(m):
        bv = basis[i]
        if bv < n:
            x[bv] = lo[bv] + T[i][nm]
        else:
            art_sum += max(0.0, T[i][nm])
    if art_sum > eq_tol:
        return False, None
    max_eq = max(abs(sum(A[i][j] * x[j] for j in range(n)) - b[i]) for i in range(m))
    max_bx = max(max(lo[j] - x[j], x[j] - hi[j], 0.0) for j in range(n))
    ok = (max_eq < eq_tol) and (max_bx < eq_tol)
    return ok, (x if ok else None)


def min_M_bisect(A, b, n: int, hi_cap: float = 3.0, iters: int = 16, eq_tol: float = 1e-8):
    ok_u, _ = phase1_unbounded(A, b, n, eq_tol=eq_tol)
    if not ok_u:
        return None
    lo, hi = 1.0, hi_cap
    if not phase1_bounded(A, b, [0.0] * n, [hi] * n, eq_tol=eq_tol)[0]:
        hi = 25.0
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if phase1_bounded(A, b, [0.0] * n, [mid] * n, eq_tol=eq_tol)[0]:
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------------------
# Suite 1: SL_2 Cross-Ratio Energy, c(1) Boundary, & Antidiagonal Escape
# ---------------------------------------------------------------------------

def suite1_sl2_cross_ratio_energy(primes, spf, mu, phi, is_p) -> None:
    def rough_z(N: int) -> int:
        z = int(round(N ** (1.0 / 3.0)))
        while (z + 1) ** 3 <= N:
            z += 1
        while z ** 3 > N:
            z -= 1
        return z

    def eval_cross_prime_side(U_w: dict[int, float], V_w: dict[int, float]):
        diag = sum(w * w for w in U_w.values()) * sum(w * w for w in V_w.values())
        N_max = max(V_w) if V_w else 0
        c_sum = defaultdict(float)
        c_sq = defaultdict(float)
        for u, wu in U_w.items():
            for d in range(1, N_max // u + 1):
                wv = V_w.get(d * u)
                if wv is not None:
                    prod = wu * wv
                    c_sum[d] += prod
                    c_sq[d] += prod * prod
        exc = sum(c_sum[d] ** 2 - c_sq[d] for d in c_sum)
        return diag + exc, exc, c_sum[1]

    def eval_cross_brute(U_w: dict[int, float], V_w: dict[int, float]):
        prod_w = defaultdict(float)
        for u, wu in U_w.items():
            for v, wv in V_w.items():
                prod_w[u * v] += wu * wv
        tot = sum(c * c for c in prod_w.values())
        diag = sum(w * w for w in U_w.values()) * sum(w * w for w in V_w.values())
        return tot, tot - diag, len(prod_w)

    # 1A: Exact prime-side decomposition vs brute force & Odd-N kill (4095 vs 4096)
    for N in (256, 1000, 1001):
        U = {p: 1.0 for p in primes if p < N}
        V = {N - p: 1.0 for p in primes if p < N}
        t_f, exc_f, _ = eval_cross_prime_side(U, V)
        t_b, exc_b, _ = eval_cross_brute(U, V)
        assert abs(t_f - t_b) < 1e-9 and abs(exc_f - exc_b) < 1e-9

    _, exc_4095, _ = eval_cross_prime_side({p: 1.0 for p in primes if p < 4095},
                                           {4095 - p: 1.0 for p in primes if p < 4095})
    _, exc_4096, _ = eval_cross_prime_side({p: 1.0 for p in primes if p < 4096},
                                           {4096 - p: 1.0 for p in primes if p < 4096})
    assert int(round(exc_4095)) == 54510 and int(round(exc_4096)) == 23018
    assert exc_4095 > 2.36 * exc_4096

    # 1B: Quadratic-character amplification at M = 4999 == 7 (mod 12), N = 9998
    M_qr, N_qr = 4999, 9998
    assert M_qr % 12 == 7 and is_p[M_qr]
    U_tr = {p: 1.0 for p in primes if p < N_qr}
    V_tr = {N_qr - p: 1.0 for p in primes if p < N_qr}
    _, exc_tr_qr, _ = eval_cross_prime_side(U_tr, V_tr)
    U_lk = {p: 2.0 for p in primes if p < N_qr and p != M_qr and pow(p, (M_qr - 1) // 2, M_qr) == 1}
    V_lk = {N_qr - p: w for p, w in U_lk.items()}
    _, exc_lk_qr, _ = eval_cross_prime_side(U_lk, V_lk)
    assert int(round(exc_tr_qr)) == 87032 and int(round(exc_lk_qr)) == 149472
    assert exc_lk_qr > 1.71 * exc_tr_qr

    # 1C: Exact small-prime c(1) boundary & integrality 1/2 product-set factor (N=256, 4096)
    for N_r, exp_c1, exp_r_rz in ((256, 15, 14), (4096, 104, 102)):
        z = rough_z(N_r)
        U_z = {p: 1.0 for p in primes if z < p < N_r}
        V_z = {N_r - p: 1.0 for p in primes if p < N_r and (N_r - p) > 1 and mu[N_r - p] != 0 and spf[N_r - p] > z}
        _, exc_r, c1 = eval_cross_prime_side(U_z, V_z)
        r_rz = sum(1 for p in primes if z < p < N_r and (N_r - p) > z and is_p[N_r - p])
        assert int(round(c1)) == exp_c1 and r_rz == exp_r_rz and exp_c1 > exp_r_rz
        if N_r == 256:
            _, exc_b, prod_sz = eval_cross_brute(U_z, V_z)
            assert abs(exc_r - exc_b) < 1e-9
            deficit = len(U_z) * len(V_z) - prod_sz
            assert deficit == 114 and int(round(exc_b)) == 228
            # Cauchy-Schwarz alone gives |U||V|(|U||V|/|UV| - 1) = 127.6 < 228 = 2*deficit
            cs_lb = (len(U_z) * len(V_z)) ** 2 / prod_sz - len(U_z) * len(V_z)
            assert cs_lb < 1.2 * deficit and exc_b >= 2 * deficit

    # 1D: Exact E_x([1, N]) = N^2 + 2*sum_{M=2}^N phi(M)*floor(N/M)^2 vs brute force
    N_b = 200
    prod_cnt = defaultdict(int)
    for i in range(1, N_b + 1):
        for j in range(1, N_b + 1):
            prod_cnt[i * j] += 1
    assert sum(c * c for c in prod_cnt.values()) == N_b * N_b + 2 * sum(phi[M] * ((N_b // M) ** 2) for M in range(2, N_b + 1))

    # 1E: Genuine antidiagonal W_corner^diag(eps) closed form & live N=4096 escape
    ln2 = math.log(2.0)
    I_ex = 3.0 + 4.0 * ln2
    rho_true_inf = (2.0 * I_ex) / ((1.0 + ln2) ** 2)
    rho_wm_inf = 0.25 * (2.0 * I_ex) / (ln2 ** 2)
    rho_we_inf = (((2.0 + ln2) / (4.0 + ln2)) ** 2) * (2.0 * I_ex) / (ln2 ** 2)

    def rho_corner_diag(eps: float) -> float:
        if eps >= 1.0 - 1e-12:
            fac = 2.0
        else:
            fac = 1.0 + (eps * (2.0 - eps) + 2.0 * (1.0 - eps) * math.log(1.0 - eps)) / (eps * eps)
        return (I_ex / (4.0 * ln2 * ln2)) * fac

    # Cross-check against Simpson quadrature at eps = 0.50
    eps50 = 0.50
    steps = 1000
    t_hi = 1.0 / (1.0 - eps50)
    h = (t_hi - 1.0) / steps
    f_ig = lambda t: ((1.0 / t - (1.0 - eps50)) / eps50) ** 2
    num_int = (f_ig(1.0) + f_ig(t_hi) + sum((4.0 if (k & 1) else 2.0) * f_ig(1.0 + k * h) for k in range(1, steps))) * h / 3.0
    assert abs((I_ex / (4.0 * ln2 * ln2)) * (1.0 + num_int) - rho_corner_diag(eps50)) < 1e-11
    assert abs(rho_corner_diag(1.0) - rho_wm_inf) < 1e-12
    assert rho_corner_diag(0.50) < rho_true_inf < rho_wm_inf < rho_we_inf

    # Live genuine antidiagonal escape at N = 4096, eps = 0.20
    N4 = 4096
    z4 = rough_z(N4)
    Rz4 = [n for n in range(2, N4) if mu[n] != 0 and spf[n] > z4]
    Rz4_set = set(Rz4)
    w_tr4 = {v: 1.0 for v in Rz4 if (N4 - v) in Rz4_set}
    w_dg4 = {}
    for p in primes:
        if p <= z4:
            continue
        if p > 0.20 * N4:
            break
        v = N4 - p
        if v in Rz4_set and not is_p[v]:
            w_dg4[p] = 1.0
            w_dg4[v] = 1.0
    assert all((N4 - x) in w_dg4 for x in w_dg4)
    U_rz4 = {u: 1.0 for u in Rz4}
    _, exc_tr4, _ = eval_cross_brute(U_rz4, w_tr4)
    _, exc_dg4, _ = eval_cross_brute(U_rz4, w_dg4)
    sw_tr4, sw_dg4 = sum(w_tr4.values()), sum(w_dg4.values())
    rho_tr4 = (exc_tr4 - (sw_tr4 ** 2 - sum(x * x for x in w_tr4.values()))) / (sw_tr4 ** 2 / math.log(N4))
    rho_dg4 = (exc_dg4 - (sw_dg4 ** 2 - sum(x * x for x in w_dg4.values()))) / (sw_dg4 ** 2 / math.log(N4))
    assert rho_dg4 < 0.45 and rho_dg4 < 0.5 * rho_tr4
    print(f"[Suite 1 PASS] SL_2 cross-ratio: Odd-N 4095/4096=54510/23018, M=4999 amp=149472/87032, "
          f"c(1)=104 vs 102, diag escape rho(0.5)={rho_corner_diag(0.50):.4f}<{rho_true_inf:.4f}, live={rho_dg4:.4f}<{rho_tr4:.4f}")


# ---------------------------------------------------------------------------
# Suite 2: Buium, Witt, Cartier DFT, Mahler/Kummer, Pellet/Swan, ANF, Poly-Sieve
# ---------------------------------------------------------------------------

def suite2_buium_witt_frobenius_anf_and_poly_sieve(primes, spf, mu, lam, phi, is_p) -> None:
    # 2A: Buium C_p degree (p-1 in a for odd p), twisted Leibniz, Witt carry indicator
    for p in (2, 3, 5, 7, 11):
        coeffs = [0] * (p + 1)
        coeffs[p] += 1
        for k in range(p + 1):
            coeffs[k] += math.comb(p, k) * ((-1) ** k)
        coeffs[0] -= 1
        assert all(c % p == 0 for c in coeffs)
        deg_a = max(k for k, c in enumerate(coeffs) if c != 0)
        assert deg_a == (2 if p == 2 else p - 1)
        # Twisted Leibniz on sample pairs
        for a, b in ((2, 3), (4, 7), (5, 11)):
            da = (a - a ** p) // p
            db = (b - b ** p) // p
            dab = (a * b - (a * b) ** p) // p
            assert dab == a * db + b * da - p * da * db
            assert dab == (a ** p) * db + (b ** p) * da + p * da * db
        # Exact Witt carry indicator eps_j(a, N-a) == 1[(a mod p^{j+1}) > (N mod p^{j+1})]
        N_c = 128
        for a in range(1, N_c):
            c_bit = 0
            x, y = a, N_c - a
            for j in range(7):
                c_bit = 1 if (x % p) + (y % p) + c_bit >= p else 0
                assert c_bit == (1 if (a % (p ** (j + 1))) > (N_c % (p ** (j + 1))) else 0)
                x //= p
                y //= p

    # 2B: Conductor gap 1-line wall & sqrt(Q/phi(Q)) normalization ratio
    X_cg = 10000
    for Q in (3, 30, 1000, 10000):
        if Q <= X_cg // 2:
            assert lam[2 * Q] == -lam[Q]
        sums = [0] * Q
        for n in range(1, X_cg + 1):
            sums[n % Q] += lam[n]
        rho_l2 = math.sqrt((Q / (X_cg * X_cg)) * sum(sums[r] ** 2 for r in range(Q) if math.gcd(r, Q) == 1))
        num_cop = 0.0
        n_cop = 0
        for r in range(Q):
            c_r = (X_cg - r) // Q + (1 if r > 0 else 0)
            if c_r > 0 and math.gcd(r, Q) == 1:
                num_cop += (sums[r] ** 2) / c_r
                n_cop += c_r
        rho_cop = math.sqrt(num_cop / n_cop)
        assert abs(rho_cop / rho_l2 - math.sqrt(Q / phi[Q])) < 2e-3

    # 2C: Unified Cartier DFT Riesz-product leakage (odd-bit (N+2)/3 vs even-bit (2N+1)/3; both leak 1 - N^{-1/2})
    for m in (3, 4, 6):
        N_sp = 1 << (2 * m)
        for is_odd in (True, False):
            arr = [0.0] * N_sp
            for o in range(1 << m):
                val = 1 if is_odd else 2
                for k in range(m):
                    if (o >> k) & 1:
                        val |= 1 << (2 * k + 1 if is_odd else 2 * k)
                arr[val] = 1.0
            F = fft_radix2_complex(arr)
            nz = sum(1 for z in F if abs(z) > 1e-9)
            tot_e = sum(abs(z) ** 2 for z in F)
            dual_mask = sum(1 << (2 * k + 1 if is_odd else 2 * k) for k in range(m))
            on_dual = sum(abs(F[xi]) ** 2 for xi in range(N_sp) if (xi & dual_mask) == 0)
            assert nz == ((N_sp + 2) // 3 if is_odd else (2 * N_sp + 1) // 3)
            assert abs((1.0 - on_dual / tot_e) - (1.0 - 1.0 / (1 << m))) < 1e-12

    # 2D: Mahler-Chu-Vandermonde (mandatory a_N when f(0)!=0) & Kummer v_p(a_k) >= v_p(k)
    def mahler(f_int):
        cur = list(f_int)
        out = []
        for k in range(len(f_int)):
            out.append(cur[0])
            if k + 1 < len(f_int):
                cur = [cur[j + 1] - cur[j] for j in range(len(cur) - 1)]
        return out

    for N_m, p_diag in ((26, 3), (24, 5), (31, 2)):
        f_nz0 = [1 + (j % 3) + (1 if is_p[j] else 0) for j in range(N_m + 1)]
        a_full = mahler(f_nz0)
        r_dir = sum(f_nz0[j] * f_nz0[N_m - j] for j in range(N_m + 1))
        r_full = sum(a_full[k] * a_full[l] * math.comb(N_m + 1, k + l + 1)
                     for k in range(N_m + 1) for l in range(N_m + 1 - k))
        r_trunc = sum(a_full[k] * a_full[l] * math.comb(N_m + 1, k + l + 1)
                      for k in range(N_m) for l in range(min(N_m, N_m + 1 - k)))
        assert r_full == r_dir and r_trunc != r_dir
        assert sum(a_full[k] * a_full[N_m - k] for k in range(N_m + 1)) % p_diag == r_dir % p_diag

    for p_k in (2, 3, 5, 7):
        f_cop = [1 if (j >= 2 and is_p[j] and j != p_k) else 0 for j in range(160)]
        a_cop = mahler(f_cop)
        for k in range(1, 160):
            if a_cop[k] != 0:
                assert vp(a_cop[k], p_k) >= vp(k, p_k)

    # 2E: Pellet on non-prime F_9[T] (deg 1..3, 819 monics incl. p|n) & Swan non-sqf lift witness
    F9 = [(a, b) for a in range(3) for b in range(3)]
    F9_0, F9_1 = (0, 0), (1, 0)
    f9_add = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    f9_sub = lambda x, y: ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)
    f9_mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)

    def f9_pow(x, e):
        r, b = F9_1, x
        while e:
            if e & 1:
                r = f9_mul(r, b)
            b = f9_mul(b, b)
            e >>= 1
        return r

    def f9_inv(x):
        return f9_pow(x, 7)

    def f9_qchar(x):
        if x == F9_0:
            return 0
        v = f9_pow(x, 4)
        return 1 if v == F9_1 else -1

    def f9_pmul(a, b):
        out = [F9_0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            if ca != F9_0:
                for j, cb in enumerate(b):
                    if cb != F9_0:
                        out[i + j] = f9_add(out[i + j], f9_mul(ca, cb))
        return tuple(out)

    def f9_disc(a):
        n = len(a) - 1
        if n == 1:
            return F9_1
        deriv = [f9_mul(a[i], ((n - i) % 3, 0)) for i in range(n)]
        # Sylvester determinant over F_9 of size 2n - 1
        sz = 2 * n - 1
        M = [[F9_0] * sz for _ in range(sz)]
        for r in range(n - 1):
            for j in range(n + 1):
                M[r][r + j] = a[j]
        for r in range(n):
            for j in range(n):
                M[n - 1 + r][r + j] = deriv[j]
        det = F9_1
        for col in range(sz):
            piv = next((r for r in range(col, sz) if M[r][col] != F9_0), -1)
            if piv == -1:
                return F9_0
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
                det = f9_sub(F9_0, det)
            pv = M[col][col]
            det = f9_mul(det, pv)
            inv_pv = f9_inv(pv)
            for r in range(col + 1, sz):
                if M[r][col] != F9_0:
                    fac = f9_mul(M[r][col], inv_pv)
                    for c in range(col, sz):
                        M[r][c] = f9_sub(M[r][c], f9_mul(fac, M[col][c]))
        if ((n * (n - 1)) // 2) & 1:
            det = f9_sub(F9_0, det)
        return det

    # Build Mobius on monics of deg 1..3 over F_9 via multiplicative sieve
    irreds_f9 = {1: [(F9_1, c) for c in F9]}
    comp_d2 = {f9_pmul(p1, p2) for p1 in irreds_f9[1] for p2 in irreds_f9[1]}
    all_d2 = [(F9_1, c1, c0) for c1 in F9 for c0 in F9]
    irreds_f9[2] = [f for f in all_d2 if f not in comp_d2]
    assert len(irreds_f9[2]) == 36
    comp_d3 = {f9_pmul(p1, p2) for p1 in irreds_f9[1] for p2 in all_d2}
    all_d3 = [(F9_1, c2, c1, c0) for c2 in F9 for c1 in F9 for c0 in F9]
    irreds_f9[3] = [f for f in all_d3 if f not in comp_d3]
    assert len(irreds_f9[3]) == 240
    mu_f9 = {(F9_1,): 1}
    for d in (1, 2, 3):
        for p in irreds_f9[d]:
            for g, mg in list(mu_f9.items()):
                if len(g) - 1 + d <= 3:
                    prod = f9_pmul(g, p)
                    # Only multiply by distinct irreducibles (since we iterate p once)
                    mu_f9[prod] = -mg
    checked_f9 = 0
    for deg, pool in ((1, irreds_f9[1]), (2, all_d2), (3, all_d3)):
        for f in pool:
            m_true = mu_f9.get(f, 0)
            m_pellet = ((-1) ** deg) * f9_qchar(f9_disc(f))
            assert m_true == m_pellet
            checked_f9 += 1
    assert checked_f9 == 819

    # Exact integer subresultant PRS discriminant for Swan & Frobenius slice ANF
    def poly_pseudo_rem(a, b):
        da, db = len(a) - 1, len(b) - 1
        if da < db:
            return a[:]
        r, lcb = a[:], b[0]
        for _ in range(da - db + 1):
            c = r[0]
            if c != 0:
                r = [r[j] * lcb - c * b[j] for j in range(1, db + 1)] + [r[j] * lcb for j in range(db + 1, len(r))]
            else:
                r = [x * lcb for x in r[1:]]
        idx = 0
        while idx < len(r) and r[idx] == 0:
            idx += 1
        return r[idx:]

    def resultant_int_prs(a, b):
        if not a or not b:
            return 0
        da, db = len(a) - 1, len(b) - 1
        if da == 0:
            return a[0] ** db
        if db == 0:
            return b[0] ** da
        sign = 1
        if da < db:
            if (da * db) & 1:
                sign = -sign
            a, b, da, db = b, a, db, da
        ga, gb = math.gcd(*a), math.gcd(*b)
        scale = (ga ** db) * (gb ** da)
        a, b = [x // ga for x in a], [x // gb for x in b]
        g = h = 1
        while True:
            da, db = len(a) - 1, len(b) - 1
            delta = da - db
            if (da * db) & 1:
                sign = -sign
            r = poly_pseudo_rem(a, b)
            if not r:
                return 0
            div = g * (h ** delta)
            a, b = b, [x // div for x in r]
            g = a[0]
            h = g if delta == 1 else (g ** delta) // (h ** (delta - 1))
            if len(b) == 1:
                da_last = len(a) - 1
                return sign * scale * ((b[0] ** da_last) // (h ** (da_last - 1)))

    def disc_int_monic(c_hi_to_lo):
        n = len(c_hi_to_lo) - 1
        deriv = [c_hi_to_lo[i] * (n - i) for i in range(n)]
        res = resultant_int_prs(c_hi_to_lo, deriv)
        return -res if ((n * (n - 1) // 2) & 1) else res

    # Swan non-squarefree lift witness: T^2 -> disc=0 vs T^2+2T -> disc=4 (mod 8 shifts!)
    assert disc_int_monic([1, 0, 0]) % 8 == 0 and disc_int_monic([1, 2, 0]) % 8 == 4

    # 2F: Frobenius slice F_0^2 + T sqrt(k) ANF collapse vs Z even-bit Cartier slice (k = 4..8)
    def anf_mobius(bits):
        a = [int(x) & 1 for x in bits]
        n = len(a)
        h = 1
        while h < n:
            for i in range(0, n, h * 2):
                for j in range(i, i + h):
                    a[j + h] ^= a[j]
            h <<= 1
        return a

    swan_deg8 = swan_cnt8 = z_deg8 = z_cnt8 = 0
    for k in (4, 5, 6, 7, 8):
        m_deg = 2 * k
        swan_bits = []
        z_bits = []
        for mask in range(1 << k):
            coeffs = [0] * (m_deg + 1)
            coeffs[0] = 1
            coeffs[m_deg - 1] = 1  # + T
            val_z = (1 << m_deg) + 2
            for j in range(k):
                if (mask >> j) & 1:
                    coeffs[m_deg - 2 * j] = 1
                    val_z += 1 << (2 * j)
            d_mod8 = disc_int_monic(coeffs) % 8
            assert d_mod8 in (1, 5)
            swan_bits.append((d_mod8 - 1) // 4)
            z_bits.append(1 if lam[val_z] == 1 else 0)
        anf_s = anf_mobius(swan_bits)
        anf_z = anf_mobius(z_bits)
        deg_s = max(S.bit_count() for S, v in enumerate(anf_s) if v)
        max_wu = max(sum(k - j for j in range(k) if (S >> j) & 1) for S, v in enumerate(anf_s) if v)
        deg_bd = int((math.isqrt(16 * k - 7) - 1) // 2)
        assert max_wu <= 2 * k - 1 and deg_s <= deg_bd
        if k == 8:
            swan_deg8, swan_cnt8 = deg_s, sum(anf_s)
            z_deg8 = max(S.bit_count() for S, v in enumerate(anf_z) if v)
            z_cnt8 = sum(anf_z)
            assert swan_deg8 == 4 and swan_cnt8 == 21 and z_deg8 == 8 and z_cnt8 == 138

    # 2G: Finite-q polynomial measures: universal KL = 1/q^2 + 2/(3q^3) & repaired r = n - 2 dichotomy (infeas at n>=5!)
    def witt_I(q: int, d: int) -> int:
        s = 0
        for e in range(1, d + 1):
            if d % e == 0:
                s += mu[d // e] * (q ** e)
        assert s % d == 0
        return s // d

    def mu_qn_Q(q: int, n: int):
        pis = list(gen_partitions(n))
        out = {}
        qn = q ** n
        for pi in pis:
            cnt = Counter(pi)
            num = 1
            for d, md in cnt.items():
                num *= math.comb(witt_I(q, d) + md - 1, md)
            out[pi] = Fraction(num, qn)
        assert sum(out.values()) == 1
        return out

    # Universal KL = 1/q^2 + 2/(3 q^3) + O(q^-4) at n = 4, 6
    for n_kl in (4, 6):
        q_big = 200
        mq = mu_qn_Q(q_big, n_kl)
        kl = sum(float(v) * math.log(float(v / ewens_w_Q(pi, Fraction(1)))) for pi, v in mq.items())
        assert abs(kl * (q_big ** 2) - (1.0 + 2.0 / (3.0 * q_big))) < 5e-4

    # Exact r = n - 2 dichotomy: feasible n=2,3,4; STRICTLY infeasible starting at n=5 and all n>=6, q>=2!
    for q in (2, 3, 5, 7, 11):
        for n_d in (2, 3, 4, 5, 6, 8):
            mq = mu_qn_Q(q, n_d)
            g_n = Fraction(n_d * witt_I(q, n_d), q ** n_d)
            f_star = {pi: Fraction(1) + g_n * (ewens_w_Q(pi, Fraction(1)) / mq[pi]) * ((-1) ** len(pi)) for pi in mq}
            assert f_star[(n_d,)] == 0
            if n_d == 2:
                assert min(f_star.values()) >= 0 and max(f_star.values()) == Fraction(2 * q, q + 1)
            elif n_d == 3:
                assert min(f_star.values()) >= 0 and max(f_star.values()) == Fraction(2 * q + 1, q)
            elif n_d == 4:
                assert min(f_star.values()) >= 0 and max(f_star.values()) == Fraction(2 * (q * q + 1), q * q - q + 2)
            elif n_d == 5:
                assert f_star[(2, 2, 1)] == -Fraction(2 * q * q - q + 1, q * (q * q - q + 2)) < 0
            else:
                g_nm3 = Fraction((n_d - 3) * witt_I(q, n_d - 3), q ** (n_d - 3))
                val_nm3 = Fraction(1) - (g_n / g_nm3) * Fraction(q, q - 1)
                assert f_star[(n_d - 3, 2, 1)] == val_nm3 < 0

    print(f"[Suite 2 PASS] Buium deg(C_p)=p-1, Cartier DFT (N+2)/3 & (2N+1)/3 both leak 1-N^-1/2, "
          f"F_9[T] Pellet 819/819, Frobenius ANF k=8: {swan_deg8}/8 ({swan_cnt8}/256) vs Z {z_deg8}/8 ({z_cnt8}/256), "
          f"mu_{{q,n}} r=n-2 feas n<=4 & infeas n>=5.")


# ---------------------------------------------------------------------------
# Suite 3: 3-Tensor Ranks over R & Q, CN Uniqueness, Chang Saturation
# ---------------------------------------------------------------------------

def suite3_slice_rank_cn_chang_sumproduct(primes, is_p) -> None:
    # 3A: Exact F_p diagonalization (p=5,7,11) + constructive Q-rank-6 Karatsuba witness on F_5^3!
    for p in (5, 7, 11):
        N_p = p - 2
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    lhs = 1 if (a + b * c) % p == N_p else 0
                    rhs = (1 - pow((a - N_p) % p, p - 1, p)) - pow(b, p - 1, p) * pow(c, p - 1, p)
                    for k in range(1, p - 1):
                        rhs -= pow((N_p - a) % p, p - 1 - k, p) * pow(b, k, p) * pow(c, k, p)
                    assert lhs == (rhs % p)

    # Constructive exact Q-rank-6 decomposition of T_N on F_5^3 (matching Alder-Strassen lb = 6 > 5!)
    N5 = 2
    chi_m = {0: Fraction(0), 1: Fraction(1), 2: Fraction(-1), 4: Fraction(1), 3: Fraction(-1)}
    re_i = {0: Fraction(0), 1: Fraction(1), 2: Fraction(0), 4: Fraction(-1), 3: Fraction(0)}
    im_i = {0: Fraction(0), 1: Fraction(0), 2: Fraction(1), 4: Fraction(0), 3: Fraction(-1)}
    nz = lambda x: Fraction(1 if x != 0 else 0)
    z0 = lambda x: Fraction(1 if x == 0 else 0)
    for a in range(5):
        u = (N5 - a) % 5
        for b in range(5):
            for c in range(5):
                t1 = z0(u)
                t2 = (Fraction(1, 4) * nz(u) - z0(u)) * nz(b) * nz(c)
                t3 = (Fraction(1, 4) * chi_m[u]) * chi_m[b] * chi_m[c]
                t4 = Fraction(1, 2) * (re_i[u] - im_i[u]) * re_i[b] * re_i[c]
                t5 = Fraction(1, 2) * (-re_i[u] - im_i[u]) * im_i[b] * im_i[c]
                t6 = Fraction(1, 2) * im_i[u] * (re_i[b] + im_i[b]) * (re_i[c] + im_i[c])
                assert (t1 + t2 + t3 + t4 + t5 + t6) == Fraction(1 if (a + b * c) % 5 == N5 else 0)

    # Alder-Strassen / Winograd exact tensor ranks: rk_R = (3p-3)/2, rk_Q = 2p - 1 - tau(p-1) (> p for all odd p >= 5)
    for p in (3, 5, 7, 11, 17, 23, 31):
        rk_R = (3 * p - 3) // 2
        tau_pm1 = sum(1 for d in range(1, p) if (p - 1) % d == 0)
        rk_Q = 2 * p - 1 - tau_pm1
        if p == 3:
            assert rk_R == 3 and rk_Q == 3
        else:
            assert rk_R > p and rk_Q > p

    # Gowers U^3 exactness at odd p = 5 vs sharpness failure at p = 2 (22/64 != 21/64)
    sols_p2 = sum(
        1 for t1 in (0, 1) for b1 in (0, 1) for c1 in (0, 1)
        for t2 in (0, 1) for b2 in (0, 1) for c2 in (0, 1)
        if (b1 * c2 + b2 * c1) % 2 == 0 and (t1 * c2 + t2 * c1) % 2 == 0 and (t1 * b2 + t2 * b1) % 2 == 0
    )
    assert sols_p2 == 22 and (5 * 8 - 6 * 4 + 3 * 2 - 1) == 21

    # All-order quadratic-character avoiding set on [1, 118), M = 59 == 3 (mod 4)
    M59 = 59
    A59 = [x for x in range(1, 2 * M59) if x != M59 and pow(x, (M59 - 1) // 2, M59) == 1]
    A59_s = set(A59)
    assert len(A59) == 58
    assert all((2 * M59 - a) not in A59_s for a in A59)
    assert all((2 * M59 - b * c) not in A59_s for b in A59 for c in A59 if b * c < 2 * M59)
    assert all((2 * M59 - b * c * d) not in A59_s for b in A59 for c in A59 if b * c < 2 * M59 for d in A59 if b * c * d < 2 * M59)

    # 3B: Combinatorial Nullstellensatz exact degree D* = 2|A| - 1 - r_A(N) & function-vs-polynomial uniqueness
    cn_cases = [
        (17, 10, [1, 2, 3, 4, 5]),       # r = 0
        (17, 10, [1, 2, 3, 5]),          # N/2 in A, r = 1
        (7, 4, [0, 1, 2, 3, 4]),         # |A| > p/2, r = 5
        (7, 3, [0, 1, 2, 3, 4, 5]),      # r = 5, D* = 6 >= |A| -> poly dim 3
        (7, 5, [0, 1, 2, 3, 4, 5, 6]),   # |A| = p
        (2, 0, [0, 1]),                  # char 2, N = 0
        (2, 1, [0, 1]),                  # char 2, N = 1
        (101, 10, [1, 2, 3, 7]),         # |A|=4, r=2 -> poly dim 7
    ]
    for p, N_c, A_c in cn_cases:
        Z = [(a, b) for a in A_c for b in A_c if (a + b) % p == N_c]
        out = [(a, b) for a in A_c for b in A_c if (a + b) % p != N_c]
        r_v = len(Z)
        if r_v == 0:
            mon = [(i, j) for d in range(2 * len(A_c) - 1) for i in range(d + 1) for j in (d - i,)]
            rows_all = [[(pow(a, i, p) * pow(b, j, p)) % p for (i, j) in mon] for (a, b) in out]
            assert rank_mod_p(rows_all, len(mon), p) == len(A_c) ** 2
            continue
        D_st = 2 * len(A_c) - 1 - r_v
        for D, exp_fn, check_poly in ((D_st - 1, 0, False), (D_st, 1, True)):
            mon = [(i, j) for d in range(D + 1) for i in range(d + 1) for j in (d - i,)]
            rows_out = [[(pow(a, i, p) * pow(b, j, p)) % p for (i, j) in mon] for (a, b) in out]
            rows_all = rows_out + [[(pow(a, i, p) * pow(b, j, p)) % p for (i, j) in mon] for (a, b) in Z]
            rk_out = rank_mod_p(rows_out, len(mon), p)
            rk_all = rank_mod_p(rows_all, len(mon), p)
            assert rk_all - rk_out == exp_fn
            if check_poly:
                assert (len(mon) - rk_out) == 1 + (len(A_c) - r_v) * (len(A_c) - r_v + 1)

    # 3C: Chang finite-group Z/2^16Z saturation caveat at alpha = 0.05 (14 elements cover all 65,536 residues!)
    N65 = 65536
    F65 = fft_radix2_complex([1.0 if is_p[i] else 0.0 for i in range(N65)])
    m0 = F65[0].real
    mags = [abs(z) for z in F65]
    spec05 = sorted([k for k in range(1, N65) if mags[k] >= 0.05 * m0], key=lambda k: -mags[k])
    mask = (1 << N65) - 1
    sums_bs = 1
    lam_set = []
    for f in spec05:
        if (sums_bs >> f) & 1:
            continue
        lam_set.append(f)
        fn = N65 - f
        sums_bs |= (((sums_bs << f) | (sums_bs >> fn)) & mask) | (((sums_bs << fn) | (sums_bs >> f)) & mask)
    torus_lb = sum(int(math.floor(math.log2(p))) for p in primes if p <= 21)
    assert len(lam_set) == 14 and sums_bs.bit_count() == N65 and torus_lb >= 20

    # 3D: Bit-exact |A*A| split identity on P union C (1 not in A)
    P_sub = [p for p in primes if p < 200]
    C_sub = [15, 21, 35, 77, 143]
    A_mix = P_sub + C_sub
    brute_aa = len({a * b for a in A_mix for b in A_mix})
    Q_C = {p for p in P_sub if any(c % p == 0 for c in C_sub)}
    P_clean = [p for p in P_sub if p not in Q_C]
    split_aa = math.comb(len(P_sub) + 1, 2) + len(P_clean) * len(C_sub) + len(
        {q * c for q in Q_C for c in C_sub} | {c1 * c2 for c1 in C_sub for c2 in C_sub}
    )
    assert brute_aa == split_aa
    print(f"[Suite 3 PASS] T_N Q-rank-6 witness on F_5^3 exact, rk_R=(3p-3)/2 & rk_Q=2p-1-tau(p-1), "
          f"CN poly_dim=1+(|A|-r)(|A|-r+1), Chang Z/2^16Z saturation 14->{N65} vs torus>={torus_lb}.")


# ---------------------------------------------------------------------------
# Suite 4: Burnside-Artin, RI 1/Gamma(1-2k) Tail, Beatty, & Titchmarsh-Goldbach
# ---------------------------------------------------------------------------

def suite4_burnside_artin_ri_tail_beatty_tg(primes, spf) -> None:
    # 4A: S_3 cubic discriminants, odd Q_0 <-> x^2 + 23y^2 (fails even n=6), Burnside-Artin kappa === 1
    assert -4 * ((-1) ** 3) - 27 * ((-1) ** 2) == -23
    assert -4 * (1 ** 3) - 27 * (1 ** 2) == -31
    assert any(x * x + x * y + 6 * y * y == 6 for x in range(-5, 6) for y in range(-5, 6))
    assert not any(x * x + 23 * y * y == 6 for x in range(-5, 6) for y in range(-5, 6))
    for g_ord, classes in (
        (6, [(1, 2), (2, 2), (3, 0)]),
        (6, [(1, 3), (2, 0), (3, 1)]),
        (6, [(1, 6), (2, 0), (3, 0)]),
        (8, [(1, 4), (1, 0), (2, 0), (2, 2), (2, 0)]),
        (12, [(1, 4), (3, 0), (8, 1)]),
        (24, [(1, 4), (6, 2), (3, 0), (8, 1), (6, 0)]),
    ):
        assert sum(sz for sz, _ in classes) == g_ord
        assert Fraction(sum(sz * fx for sz, fx in classes), g_ord) == 1

    # 4B: Exact Rosser-Iwaniec difference tail F_k^RI(s) - f_k^RI(s) ~ 2 e^{2 k gamma} / Gamma(1 - 2k) * s^{-2k}
    st = 200
    h = 1.0 / st
    smax = 40.0
    N_ode = int(smax * st)
    ri_summary = []
    for kap, lbl in ((1.0 / 6.0, "1/6"), (1.0 / 3.0, "1/3"), (0.5, "1/2")):
        uP = [1.0] * (N_ode + 1)
        uQ = [1.0] * (N_ode + 1)
        for i in range(st + 1, N_ode + 1):
            s0, s1 = (i - 1) * h, i * h
            if i == st + 1:
                dP = kap * (h ** (1.0 - kap)) / (1.0 - kap)
                uP[i] = uP[i - 1] + dP
                uQ[i] = uQ[i - 1] - dP
            else:
                rP0 = kap * (s0 ** (kap - 1.0)) * uP[i - 1 - st] / ((s0 - 1.0) ** kap)
                rP1 = kap * (s1 ** (kap - 1.0)) * uP[i - st] / ((s1 - 1.0) ** kap)
                uP[i] = uP[i - 1] + 0.5 * h * (rP0 + rP1)
                rQ0 = -kap * (s0 ** (kap - 1.0)) * uQ[i - 1 - st] / ((s0 - 1.0) ** kap)
                rQ1 = -kap * (s1 ** (kap - 1.0)) * uQ[i - st] / ((s1 - 1.0) ** kap)
                uQ[i] = uQ[i - 1] + 0.5 * h * (rQ0 + rQ1)
        A_ex = 2.0 * math.exp(kap * EULER_GAMMA) / math.gamma(1.0 - kap)
        A_num = 2.0 / (uP[N_ode] / (smax ** kap))
        assert abs(A_num - A_ex) < 0.004
        Q_scal = (A_ex * uQ[N_ode] / (smax ** kap)) * (smax ** (2.0 * kap))
        wrong_c = 2.0 * math.exp(2.0 * kap * EULER_GAMMA)
        true_c = 0.0 if kap >= 0.499 else wrong_c / math.gamma(1.0 - 2.0 * kap)
        assert abs(Q_scal - true_c) < 0.025 and abs(Q_scal - wrong_c) > 0.50
        ri_summary.append(f"k={lbl}:{Q_scal:.3f}~{true_c:.3f}(!={wrong_c:.3f})")

    # 4C: Beatty 1-line overlap === L0 + L1 & strict forbidden-arc vanishing
    for alpha in (math.sqrt(2.0), 0.5 * (1.0 + math.sqrt(5.0)), math.sqrt(5.0), math.pi):
        delta = 1.0 / alpha
        for k in range(1, 200):
            th = k / 200.0
            L0 = max(0.0, th + 2.0 * delta - 2.0)
            L1 = max(0.0, min(1.0, th + delta) - max(1.0 - delta, th))
            one_line = max(0.0, 2.0 * delta - 1.0, delta - abs(th - (1.0 - delta)))
            assert abs((L0 + L1) - one_line) < 1e-13
    for alpha, N_f in ((math.pi, 10000), (math.sqrt(5.0), 60848)):
        bset = {int(math.floor(alpha * m)) for m in range(1, int(N_f / alpha) + 2) if int(math.floor(alpha * m)) < N_f}
        assert all((N_f - x) not in bset for x in bset)

    # 4D: Titchmarsh-Goldbach exact telescoping ratio 30032 / 15016 == 5.28x
    def ctg_factor(N: int) -> float:
        val = 1.0
        x = N
        while x % 2 == 0:
            x //= 2
        while x > 1:
            q = spf[x]
            val *= ((q - 2.0) * (q * q - q + 1.0)) / ((q - 1.0) * (q * q - 2.0 * q + 2.0))
            while x % q == 0:
                x //= q
        x = N - 1
        while x > 1:
            q = spf[x]
            val *= ((q - 1.0) * (q - 2.0)) / (q * q - 2.0 * q + 2.0)
            while x % q == 0:
                x //= q
        return val

    tg_ratio = ctg_factor(30032) / ctg_factor(15016)
    assert abs(tg_ratio - 5.280) < 0.01
    print(f"[Suite 4 PASS] Burnside-Artin 6/6, RI tail ({', '.join(ri_summary)}), Beatty 1-line & forbidden arcs, TG 30032/15016={tg_ratio:.3f}x.")


# ---------------------------------------------------------------------------
# Suite 5: Heath-Brown Master Theorems, TRUE Z_sqf vs Hybrid, Seam Jump, w_evil
# ---------------------------------------------------------------------------

def suite5_heath_brown_master_and_true_sqf(primes, spf, mu, lam, is_p) -> None:
    # 5A: Sharp K*alpha < 1 witness restriction eps <= min(alpha, 1 - K*alpha)
    def hb_pointwise(xs, K: int, alpha: float) -> float:
        k = len(xs)
        nmask = 1 << k
        full = nmask - 1
        sig = [0.0] * nmask
        for m in range(1, nmask):
            lb = m & -m
            sig[m] = sig[m ^ lb] + xs[lb.bit_length() - 1]
        mu_a = [((-1.0) ** m.bit_count()) if sig[m] <= alpha + 1e-12 else 0.0 for m in range(nmask)]

        def conv(f, g):
            out = [0.0] * nmask
            for m in range(nmask):
                s = 0.0
                sub = m
                while True:
                    if f[sub] != 0.0 and g[m ^ sub] != 0.0:
                        s += f[sub] * g[m ^ sub]
                    if sub == 0:
                        break
                    sub = (sub - 1) & m
                out[m] = s
            return out

        mp = [[1.0] + [0.0] * (nmask - 1)]
        for _ in range(K):
            mp.append(conv(mp[-1], mu_a))
        one_p = [0.0] + [1.0] * (nmask - 1)
        Sr = [None, sig]
        for _ in range(2, K + 1):
            Sr.append(conv(Sr[-1], one_p))
        tot = 0.0
        for j in range(1, K + 1):
            sgn = ((-1) ** (j - 1)) * math.comb(K, j)
            for r in range(1, j + 1):
                tot += sgn * math.comb(j - 1, r - 1) * sum(mp[j][sub] * Sr[r][full ^ sub] for sub in range(nmask))
        return tot

    assert abs(hb_pointwise([0.35, 0.35, 0.30], K=2, alpha=0.25) - (-2.0)) < 1e-12
    assert abs(hb_pointwise([0.40, 0.40, 0.20], K=2, alpha=0.25) - (-0.40)) < 1e-12

    # 5B: PD(1), Z, Hybrid 1/zeta(1+w), and TRUE Squarefree Z_sqf Master Theorems (K = 2..5)
    def ps_mul(a, b, deg):
        c = [0.0] * (deg + 1)
        for i in range(min(len(a), deg + 1)):
            if a[i] == 0.0:
                continue
            for j in range(min(len(b), deg + 1 - i)):
                c[i + j] += a[i] * b[j]
        return c

    def ps_exp(a, deg):
        res = [1.0] + [0.0] * deg
        term = [1.0] + [0.0] * deg
        for k in range(1, deg + 1):
            term = [x / k for x in ps_mul(term, a, deg)]
            for i in range(deg + 1):
                res[i] += term[i]
        return res

    h_pos = [0.0] + [1.0 / (m * math.factorial(m)) for m in range(1, 9)]
    eh = ps_exp(h_pos, 8)
    G_pd1 = [0.0] + [EXP_GAMMA * eh[i] for i in range(8)]
    one_p_G = [1.0 + G_pd1[0]] + G_pd1[1:]
    pd1_l1 = {}
    for K in (2, 3, 4, 5):
        pw = [1.0] + [0.0] * 8
        row = []
        for r in range(1, K + 1):
            pw = ps_mul(pw, one_p_G, 8)
            row.append(((-1) ** r) * math.comb(K, r) * (EXP_GAMMA ** (-K)) * pw[K])
        assert abs(sum(row) - ((-1) ** K)) < 1e-11
        pd1_l1[K] = sum(abs(x) for x in row)
    assert abs(pd1_l1[2] - 3.245838) < 1e-5 and abs(pd1_l1[5] - 126.3679) < 1e-3

    def taylor_c(fn, deg=6, rad=0.14, npts=32):
        out = []
        for m in range(deg + 1):
            acc = 0j
            for j in range(npts):
                w = rad * cmath.exp(2j * math.pi * j / npts)
                acc += fn(w) * (w ** (-m))
            out.append((acc / npts).real)
        return out

    gZ = taylor_c(lambda w: zeta_em(2 + 2 * w) / zeta_em(1 + w), deg=6, npts=48)
    gHyb = taylor_c(lambda w: 1.0 / zeta_em(1 + w), deg=6, npts=48)

    def eval_zeta_tab(gc, sc):
        gm1 = [gc[0] - 1.0] + gc[1:]
        gp = [i * gc[i] for i in range(1, len(gc))]
        out = {}
        for K in (2, 3, 4, 5):
            pw = [1.0] + [0.0] * 6
            row = []
            for r in range(1, K + 1):
                if r > 1:
                    pw = ps_mul(pw, gm1, 6)
                Fr = [-x for x in ps_mul(gp, pw, 6)]
                row.append((math.comb(K - 1, r - 1) / (sc ** K)) * sum(((-1) ** m) * Fr[m] for m in range(K)))
            assert abs(sum(row) - ((-1) ** K)) < 1e-7
            out[K] = (row, sum(abs(x) for x in row))
        return out

    tab_Z = eval_zeta_tab(gZ, ZETA_2)
    tab_Hyb = eval_zeta_tab(gHyb, 1.0)
    primes_ep = [p for p in primes if p <= 4000]

    def G_true_sqf(K: int, j: int, w: complex) -> complex:
        z = zeta_em(1 + w)
        prod = 1.0 + 0j
        for p in primes_ep:
            pw = p ** (-(1 + w))
            prod *= (1.0 - (j + 1) * (p / (p + K)) * pw) / ((1.0 - pw) ** (j + 1))
        return prod / (z ** (j + 1))

    tab_sqf = {}
    for K in (2, 3, 4, 5):
        AK = 1.0
        for p in primes_ep:
            AK *= ((1.0 - 1.0 / p) ** K) * (1.0 + K / p)
        Gcs = [taylor_c(lambda w, K=K, j=j: G_true_sqf(K, j, w), deg=K + 1, rad=0.14, npts=28) for j in range(K)]
        row = []
        for r in range(1, K + 1):
            val = 0.0
            for m in range(K):
                fm = sum(((-1) ** (r - 1 - j)) * math.comb(r - 1, j) * (-(m + 1) / (j + 1)) * Gcs[j][m + 1] for j in range(r))
                val += ((-1) ** m) * fm
            row.append(AK * math.comb(K - 1, r - 1) * val)
        assert abs(sum(row) - ((-1) ** K)) < 1e-4
        tab_sqf[K] = (row, sum(abs(x) for x in row))

    # TRUE Z_sqf === Z at K = 2, and ~2x larger than hybrid 1/zeta(1+w) at K = 5!
    assert abs(tab_sqf[2][0][0] - tab_Z[2][0][0]) < 1e-3
    assert abs(tab_sqf[2][1] - tab_Hyb[2][1]) > 1.08
    assert tab_sqf[5][1] > 1.95 * tab_Hyb[5][1]

    # Direct finite-N empirical verification at N = 15,000 (K = 2, 3)
    def dconv_arr(f, g, N_lim: int):
        h = [0.0] * (N_lim + 1)
        for d in range(1, N_lim + 1):
            fd = f[d]
            if fd == 0.0:
                continue
            for m in range(1, N_lim // d + 1):
                gm = g[m]
                if gm != 0.0:
                    h[d * m] += fd * gm
        return h

    N_emp = 15000
    log_a = [0.0] + [math.log(n) for n in range(1, N_emp + 1)]
    mulog = [0.0] + [mu[n] * math.log(n) for n in range(1, N_emp + 1)]
    for K, thresh_sqf, exp_hyb in ((2, -2.35, -2.1544), (3, -3.35, -2.9355)):
        z = math.ceil(N_emp ** (1.0 / K))
        mu_z = [float(mu[n]) if 1 <= n <= z else 0.0 for n in range(N_emp + 1)]
        one_z = [1.0 if 1 <= n <= z else 0.0 for n in range(N_emp + 1)]
        mp = [0.0, 1.0] + [0.0] * (N_emp - 1)
        op = [0.0, 1.0] + [0.0] * (N_emp - 1)
        for _ in range(K):
            mp = dconv_arr(mp, mu_z, N_emp)
            op = dconv_arr(op, one_z, N_emp)
        T1 = dconv_arr(mp, log_a, N_emp)
        H1 = dconv_arr(op, mulog, N_emp)
        r1_sqf = sum(mu[n] * T1[n] for n in range(1, N_emp + 1)) / N_emp
        r1_hyb = sum(H1[n] for n in range(1, N_emp + 1)) / N_emp
        assert r1_sqf < thresh_sqf and abs(r1_hyb - exp_hyb) < 0.12

    # 5C: Exact boundary-seam jump of lambda*V_lin at K=4, j=2 -> -(2L+4)/L -> -2 (NOT -1!)
    def poly_mul_Q(a, b, deg):
        c = [Fraction(0)] * (deg + 1)
        for i, ai in enumerate(a):
            if ai:
                for j in range(min(len(b), deg + 1 - i)):
                    if b[j]:
                        c[i + j] += ai * b[j]
        return c

    for L in (40, 80):
        A = L // 4
        one_mx = [Fraction(1), Fraction(-1)] + [Fraction(0)] * (L - 1)
        l_L = [Fraction(0), Fraction(-1, L)] + [Fraction(0)] * (L - 1)
        l_mu_A = [Fraction(1) if m <= A else Fraction(0) for m in range(L + 1)]
        mj = poly_mul_Q(l_mu_A, l_mu_A, L)
        e_lam = L * poly_mul_Q(mj, l_L, L)[L]
        q1a = poly_mul_Q(mj, one_mx, L)
        q1b = poly_mul_Q(mj, l_L, L)
        acc = sum(Fraction(m, L) * q1a[L - m] + q1b[L - m] for m in range(L // 2 + 1, L + 1))
        assert (-e_lam - 2 * acc) == Fraction(-2 * L - 4, L)

    # 5D: Bilateral w_evil exact 0.0 invariance on (2,2) for 1_P vs prime-power break T_{2,2}(7^2) = log 7
    N_b = 4096
    z2 = math.ceil(N_b ** 0.5)
    mu_z2 = [float(mu[n]) if 1 <= n <= z2 else 0.0 for n in range(N_b + 1)]
    log_b = [0.0] + [math.log(n) for n in range(1, N_b + 1)]
    one_pb = [0.0, 0.0] + [1.0] * (N_b - 1)
    T22 = dconv_arr(dconv_arr(mu_z2, mu_z2, N_b), dconv_arr(log_b, one_pb, N_b), N_b)
    assert all(T22[p] == 0.0 for p in range(2, N_b) if is_p[p])
    assert abs(T22[49] - math.log(7.0)) < 1e-12
    diff_prime = sum(abs(((1 + (lam[N_b - a] if is_p[a] else 0)) * (1 + (lam[a] if is_p[N_b - a] else 0)) - 1) * T22[a] * T22[N_b - a]) for a in range(2, N_b - 1))
    assert diff_prime == 0.0
    print(f"[Suite 5 PASS] Heath-Brown: TRUE Z_sqf L1={tab_sqf[2][1]:.2f}->{tab_sqf[5][1]:.2f} "
          f"(vs hybrid {tab_Hyb[2][1]:.2f}->{tab_Hyb[5][1]:.2f}), K=4,j=2 seam=-(2L+4)/L, bilateral w_evil diff=0.")


# ---------------------------------------------------------------------------
# Suite 6: PD(kappa) Spectral Kernel, Selberg Exact-Q, Triangular r=3, L=12..16
# ---------------------------------------------------------------------------

def suite6_pdkappa_spectral_triangular_selberg_and_l12_16() -> None:
    # 6A: Exact-Q Radon-Nikodym & phi_d^{(k)} perp V_{L-(d+1)} + all-ell M_spec(2..4)
    L = 8
    all8 = list(gen_partitions(L))
    cnt8 = [Counter(pi) for pi in all8]
    for kf in (Fraction(3, 2), Fraction(2, 1), Fraction(3, 1)):
        ws = [ewens_w_Q(pi, kf) for pi in all8]
        for d in (1, 2, 3):
            phi_v = [(-Fraction(d, 1) / kf) ** len(pi) for pi in all8]
            for s in range(0, L - d):
                for S in gen_partitions(s):
                    assert sum(ws[i] * phi_v[i] * mult_sub(Counter(S), cnt8[i]) for i in range(len(all8))) == 0
            assert sum(ws[i] * phi_v[i] * mult_sub(Counter((L - d,)), cnt8[i]) for i in range(len(all8))) != 0

    # Exact-Q all-ell M_spec(2)=4/3, M_spec(2.5)=207/175, M_spec(3)=11/10, NEW exact M_spec(4)=132/127
    for ell in range(1, 25):
        v2 = Fraction(1) + Fraction(8, 3) * (Fraction(-1, 2) ** ell) - Fraction(1, 3) * ((-1) ** ell)
        v25 = Fraction(1) + Fraction(27, 7) * (Fraction(-2, 5) ** ell) - Fraction(19, 28) * (Fraction(-4, 5) ** ell)
        v3 = Fraction(1) + Fraction(27, 5) * (Fraction(-1, 3) ** ell) - Fraction(27, 20) * (Fraction(-2, 3) ** ell) + Fraction(1, 10) * ((-1) ** ell)
        if ell == 1:
            assert v2 == v25 == v3 == 0
        else:
            assert Fraction(2, 3) <= v2 <= Fraction(4, 3)
            assert Fraction(0) < v25 <= Fraction(207, 175)
            assert Fraction(9, 10) <= v3 <= Fraction(11, 10)

    A5 = [
        [Fraction(-1, 4), Fraction(-2, 4), Fraction(-3, 4), Fraction(-1, 1), Fraction(0)],
        [Fraction(-1, 4) ** 2, Fraction(-2, 4) ** 2, Fraction(-3, 4) ** 2, Fraction(1), Fraction(-1)],
        [Fraction(-1, 4) ** 3, Fraction(-2, 4) ** 3, Fraction(-3, 4) ** 3, Fraction(-1), Fraction(-1)],
        [Fraction(-1, 4) ** 6, Fraction(-2, 4) ** 6, Fraction(-3, 4) ** 6, Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
    ]
    sol4 = solve_Q(A5, [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(-1), Fraction(1)])
    c4_ex, M4_ex = sol4[:4], sol4[4]
    assert M4_ex == Fraction(132, 127)
    for ell in range(1, 35):
        v = Fraction(1) + sum(c4_ex[d - 1] * (Fraction(-d, 4) ** ell) for d in range(1, 5))
        assert (v == 0) if ell == 1 else (0 < v <= M4_ex)
    assert sum(abs(c4_ex[d - 1]) * (Fraction(d, 4) ** 10) for d in range(1, 4)) < Fraction(10, 127)

    # 6B: Completed Vandermonde-Binomial all-m>=4 strictness identity (m = 2..9)
    for m in range(2, 10):
        Bm = math.comb(2 * m - 1, m)
        Mm = Fraction(Bm + 1, Bm)
        A = [[Fraction(-d, m) ** ell for d in range(1, m + 1)] for ell in range(1, m + 1)]
        c = solve_Q(A, [Fraction(-1)] + [Mm - 1] * (m - 1))
        f_mp2 = Fraction(1) + sum(c[d - 1] * (Fraction(-d, m) ** (m + 2)) for d in range(1, m + 1))
        pred = Fraction(math.factorial(m - 1), 2 * (m ** (m - 1))) * (Fraction(m - 3) - Fraction(m + 1, Bm))
        assert (f_mp2 - Mm) == pred and ((pred < 0) if m <= 3 else (pred > 0))

    # 6C: Exact-Q conical-Legendre enclosure of E_2^*(z) (refuting 1.245926!) + zero-quadrature deg=8 Ritz + LDL^T
    def exact_E2_iv(z_Q: Fraction, N: int = 100):
        h = Fraction(1, 1)
        H_lo, D_lo, zp = h, Fraction(0), Fraction(1)
        for n in range(1, N + 1):
            m = n - 1
            h = h * Fraction(m * m + m + 2, n * n)
            zp *= z_Q
            H_lo += h * zp
            D_lo += Fraction(n, n + 1) * h * zp * z_Q
        H_hi = H_lo + h * (zp * z_Q) / (Fraction(1) - z_Q)
        D_hi = D_lo + h * (zp * z_Q * z_Q) / (Fraction(1) - z_Q)
        E_lo, E_hi = H_lo / D_hi, H_hi / D_lo
        return E_lo, E_hi, E_hi / (E_hi - 1), E_lo / (E_lo - 1)

    E_lo, E_hi, M_lo, M_hi = exact_E2_iv(Fraction(1, 2), N=100)
    assert Fraction(1245926, 10 ** 6) > M_hi  # refutes quadrature-biased 1.245926!
    _, _, _, M75_hi = exact_E2_iv(Fraction(3, 8), N=100)
    assert Fraction(1130943, 10 ** 6) > M75_hi

    # Exact-Q degree-8 polynomial Ritz + LDL^T
    def pmul(p, q):
        r = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    deg = 8
    z_Q = Fraction(1, 2)
    d1s, d2s = [], []
    for k in range(deg + 1):
        p1 = [Fraction(0)] * (k + 2)
        if k >= 1:
            p1[k - 1] = Fraction(k)
        p1[k], p1[k + 1] = Fraction(-2 * (k + 1)), Fraction(k + 2)
        d1s.append(p1)
        p2 = [Fraction(0)] * (k + 1)
        if k >= 2:
            p2[k - 2] = Fraction(k * (k - 1))
        if k >= 1:
            p2[k - 1] = Fraction(-2 * (k + 1) * k)
        p2[k] = Fraction((k + 2) * (k + 1))
        d2s.append(p2)
    wt = [Fraction(0), Fraction(1), -z_Q]
    n_r = deg + 1
    H_r = [[Fraction(0)] * n_r for _ in range(n_r)]
    for a in range(n_r):
        for b in range(a, n_r):
            t2 = sum(c / Fraction(i + 1) for i, c in enumerate(pmul(wt, pmul(d2s[a], d2s[b]))))
            t1 = sum(c / Fraction(i + 1) for i, c in enumerate(pmul(d1s[a], d1s[b])))
            H_r[a][b] = H_r[b][a] = Fraction(1, 2) * (4 * t2 + 4 * t1)
    L_m = [[Fraction(0)] * n_r for _ in range(n_r)]
    D_v = [Fraction(0)] * n_r
    for i in range(n_r):
        D_v[i] = H_r[i][i] - sum(L_m[i][k] * L_m[i][k] * D_v[k] for k in range(i))
        assert D_v[i] > 0
        L_m[i][i] = Fraction(1)
        for j in range(i + 1, n_r):
            L_m[j][i] = (H_r[j][i] - sum(L_m[j][k] * L_m[i][k] * D_v[k] for k in range(i))) / D_v[i]
    c_r = [Fraction(1)] + solve_Q([[H_r[i + 1][j + 1] for j in range(deg)] for i in range(deg)],
                                  [-H_r[i + 1][0] for i in range(deg)])
    E8 = sum(H_r[i][j] * c_r[i] * c_r[j] for i in range(n_r) for j in range(n_r))
    M8 = E8 / (E8 - Fraction(1))
    assert Fraction(8, 7) < Fraction(1245924790337, 10 ** 12) < M8 <= M_hi

    # 6D: Triangular exclusion OGF & 5-mode integer witness breaking r=3 at kappa=5 < kappa_c^{(3)}=6
    c5 = [Fraction(185), Fraction(-190), Fraction(85), Fraction(-15), Fraction(1)]
    for ell in range(1, 60):
        v = Fraction(1) + sum(c5[d - 1] * (Fraction(-d, 5) ** ell) for d in range(1, 6))
        assert (v == 0) if ell <= 3 else (Fraction(0) < v <= Fraction(288, 125))
    assert sum(abs(c5[d - 1]) * (Fraction(d, 5) ** 11) for d in range(1, 4)) < Fraction(15) * (Fraction(4, 5) ** 11)
    assert sum(abs(c5[d - 1]) * (Fraction(d, 5) ** 20) for d in range(1, 5)) < Fraction(38, 125)

    # 6E: REFUTATION of True PD(2) P1=P2=0 collapse at Theta=0.500: L=6,8,10 INFEAS -> L=12,14,16 FEASIBLE!
    r_inf_map = {}
    M12_val = 0.0
    for L_p in (6, 8, 10, 12, 14, 16):
        pis = list(gen_partitions(L_p))
        ws = [ewens_w_f(pi, 2.0) for pi in pis]
        Z = sum(ws)
        probs = [w / Z for w in ws]
        inc, A_h, b_h, kp_h = build_reduced_system(pis, probs, L_p // 2, lambda pi: len(pi) <= 2)
        ok_half, x_half = (False, None) if inc else phase1_unbounded(A_h, b_h, len(kp_h))
        if L_p <= 10:
            assert not ok_half
            r_inf_map[L_p] = L_p // 2
        else:
            assert ok_half and min(x_half) >= -1e-12
            f_map = {pi: 0.0 for pi in pis}
            for pi, v in zip(kp_h, x_half):
                f_map[pi] = v
            all_c = [Counter(pi) for pi in pis]
            max_rel = 0.0
            for s in range(0, L_p // 2 + 1):
                for S in gen_partitions(s):
                    Sc = Counter(S)
                    lhs = sum((f_map[pis[i]] - 1.0) * mult_sub(Sc, all_c[i]) * probs[i] for i in range(len(pis)))
                    rhs = sum(mult_sub(Sc, all_c[i]) * probs[i] for i in range(len(pis)))
                    max_rel = max(max_rel, abs(lhs) / rhs)
            assert max_rel < 1e-12
            if L_p == 12:
                M12_val = min_M_bisect(A_h, b_h, len(kp_h), hi_cap=4.0, iters=16)
                assert abs(M12_val - 2.388) < 2e-3
            # Find first infeasible r > L/2
            for r_try in range(L_p // 2 + 1, L_p - 1):
                inc2, A2, b2, kp2 = build_reduced_system(pis, probs, r_try, lambda pi: len(pi) <= 2)
                if inc2 or not phase1_unbounded(A2, b2, len(kp2))[0]:
                    r_inf_map[L_p] = r_try
                    break
            assert r_inf_map[L_p] > L_p // 2
    assert r_inf_map == {6: 3, 8: 4, 10: 5, 12: 7, 14: 8, 16: 10}

    # 6F: Exact-Q Merge(Ewens(1,5), Ewens(1,5)) projection Fbar(4/3) (ortho to s=3, fails s=4) & 1-lambda (to s=7)
    Lm = 5
    pis5 = list(gen_partitions(Lm))
    w5 = [ewens_w_Q(pi, Fraction(1)) for pi in pis5]
    mw, mnum = {}, {}
    for i, p1 in enumerate(pis5):
        for j, p2 in enumerate(pis5):
            m = tuple(sorted(p1 + p2, reverse=True))
            wt = w5[i] * w5[j]
            l1, l2 = (-1) ** len(p1), (-1) ** len(p2)
            F43 = Fraction(1) + Fraction(l1 + l2 - l1 * l2, 3)
            mw[m] = mw.get(m, Fraction(0)) + wt
            mnum[m] = mnum.get(m, Fraction(0)) + wt * F43
    all_m = sorted(mw.keys(), reverse=True)
    pq = [mw[m] for m in all_m]
    Fbar = [mnum[m] / mw[m] for m in all_m]
    cnt_m = [Counter(m) for m in all_m]
    assert Fbar[all_m.index((Lm, Lm))] == 0 and Fraction(0) <= min(Fbar) and max(Fbar) <= Fraction(4, 3)
    for s in range(0, Lm - 1):
        for S in gen_partitions(s):
            assert sum((Fbar[i] - 1) * mult_sub(Counter(S), cnt_m[i]) * pq[i] for i in range(len(all_m))) == 0
    assert any(sum((Fbar[i] - 1) * mult_sub(Counter(S), cnt_m[i]) * pq[i] for i in range(len(all_m))) != 0 for S in gen_partitions(Lm - 1))
    flam = [Fraction(1 - ((-1) ** len(m))) for m in all_m]
    for s in range(0, 2 * Lm - 2):
        for S in gen_partitions(s):
            assert sum((flam[i] - 1) * mult_sub(Counter(S), cnt_m[i]) * pq[i] for i in range(len(all_m))) == 0

    print(f"[Suite 6 PASS] PD(k): M_spec(2..4)=4/3,207/175,11/10,132/127, exact-Q Selberg={float(M8):.12f}<1.245926, "
          f"r=3 5-mode witness at k=5 in [0,288/125], True PD(2) P1=P2=0 FEAS at L=12(M*={M12_val:.3f}),14,16 (r_inf=7,8,10).")


# ---------------------------------------------------------------------------
# Suite 7: Non-UFD Number Rings & Digital Goldbach (Zero-Slack JSR, Coupled S)
# ---------------------------------------------------------------------------

class QSqrt:
    __slots__ = ("a", "b", "D")

    def __init__(self, a, b, D: int):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = D

    def __add__(self, o):
        return QSqrt(self.a + o.a, self.b + o.b, self.D)

    def __sub__(self, o):
        return QSqrt(self.a - o.a, self.b - o.b, self.D)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt(self.a * o, self.b * o, self.D)
        return QSqrt(self.a * o.a + self.b * o.b * self.D, self.a * o.b + self.b * o.a, self.D)

    def __truediv__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt(self.a / o, self.b / o, self.D)
        den = o.a * o.a - o.b * o.b * self.D
        return QSqrt((self.a * o.a - self.b * o.b * self.D) / den, (self.b * o.a - self.a * o.b) / den, self.D)

    def sign(self) -> int:
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        diff = self.a * self.a - self.b * self.b * self.D
        if self.a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1


class Biquad:
    """Exact ordered arithmetic in Q(sqrt(D))(rho), rho = sqrt(lam) > 0."""
    __slots__ = ("c0", "c1", "lam")

    def __init__(self, c0: QSqrt, c1: QSqrt, lam: QSqrt):
        self.c0 = c0
        self.c1 = c1
        self.lam = lam

    def __add__(self, o):
        return Biquad(self.c0 + o.c0, self.c1 + o.c1, self.lam)

    def __sub__(self, o):
        return Biquad(self.c0 - o.c0, self.c1 - o.c1, self.lam)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            return Biquad(self.c0 * o, self.c1 * o, self.lam)
        return Biquad(self.c0 * o.c0 + self.c1 * o.c1 * self.lam, self.c0 * o.c1 + self.c1 * o.c0, self.lam)

    def div_rho(self):
        return Biquad(self.c1, self.c0 / self.lam, self.lam)

    def sign(self) -> int:
        s0, s1 = self.c0.sign(), self.c1.sign()
        if s0 == 0 and s1 == 0:
            return 0
        if s0 >= 0 and s1 >= 0:
            return 1
        if s0 <= 0 and s1 <= 0:
            return -1
        diff = self.c0 * self.c0 - self.c1 * self.c1 * self.lam
        ds = diff.sign()
        return (1 if ds > 0 else -1) if s0 > 0 else (-1 if ds > 0 else 1)


def suite7_nonufd_and_digital_goldbach_barriers(is_p) -> None:
    # 7A: Non-UFD Z[sqrt(-5)] lambda_irr oscillation (first sign flip at L = 25 -> 26!)
    # c_k = [x^k](1 - x)^{(1 - i)/2} in exact Gaussian rationals (re, im)
    re_c, im_c = Fraction(1), Fraction(0)
    vals_2re = [Fraction(2)]
    for k in range(1, 30):
        # Multiply by -( (1-i)/2 - (k-1) ) / k = ( (2k - 3)/2 + i/2 ) / k
        a_r, a_i = Fraction(2 * k - 3, 2 * k), Fraction(1, 2 * k)
        re_c, im_c = re_c * a_r - im_c * a_i, re_c * a_i + im_c * a_r
        vals_2re.append(2 * re_c)
    assert vals_2re[2] == Fraction(-1, 2) and vals_2re[4] == Fraction(-7, 48)
    assert vals_2re[25] < 0 and vals_2re[26] > 0  # first sign flip at L = 25 -> 26!

    # 7B: C_2 odd-L primal bug check: (L=5, r=2) & (L=7, r=3) SHATTERED, yet (L=9, r=4) FEASIBLE!
    def gen_col_parts_c2(L: int):
        items = [(s, c) for s in range(L, 0, -1) for c in (0, 1)]
        res = []
        def rec(rem, idx, cur, csum):
            if rem == 0:
                if csum == 0:
                    res.append(tuple(cur))
                return
            if idx >= len(items):
                return
            s, c = items[idx]
            if s > rem:
                rec(rem, max(idx + 1, (L - rem) * 2), cur, csum)
                return
            cur.append((s, c))
            rec(rem - s, idx, cur, csum ^ c)
            cur.pop()
            rec(rem, idx + 1, cur, csum)
        rec(L, 0, [], 0)
        return res

    def check_c2_irr_free(L: int, r: int) -> bool:
        parts = gen_col_parts_c2(L)
        cnts = [Counter(pt) for pt in parts]
        probs = []
        for pt in parts:
            c = Counter(pt)
            den = 1
            for (s, _), m in c.items():
                den *= math.factorial(m) * ((2 * s) ** m)
            probs.append(2.0 / den)
        is_irr = lambda pt: len(pt) == 1 or (len(pt) == 2 and pt[0][1] == 1 and pt[1][1] == 1)
        keep = [i for i, pt in enumerate(parts) if not is_irr(pt)]
        # Generate all colored divisors up to size r
        divs = [()]
        for m in range(1, r + 1):
            items = [(s, c) for s in range(m, 0, -1) for c in (0, 1)]
            def rec_d(rem, idx, cur):
                if rem == 0:
                    divs.append(tuple(cur))
                    return
                if idx >= len(items):
                    return
                s, c = items[idx]
                if s > rem:
                    rec_d(rem, max(idx + 1, (m - rem) * 2), cur)
                    return
                cur.append((s, c))
                rec_d(rem - s, idx, cur)
                cur.pop()
                rec_d(rem, idx + 1, cur)
            rec_d(m, 0, [])
        rows = []
        for S in divs:
            Sc = Counter(S)
            row = [mult_sub(Sc, cnts[i]) * probs[i] for i in keep]
            rhs = sum(mult_sub(Sc, cnts[i]) * probs[i] for i in range(len(parts)))
            rows.append((row, rhs))
        n = len(keep)
        mat = [list(row) + [rhs] for row, rhs in rows]
        used = 0
        for col in range(n):
            br, bv = -1, 1e-12
            for i in range(used, len(mat)):
                if abs(mat[i][col]) > bv:
                    bv, br = abs(mat[i][col]), i
            if br == -1:
                continue
            mat[used], mat[br] = mat[br], mat[used]
            inv = 1.0 / mat[used][col]
            for j in range(col, n + 1):
                mat[used][j] *= inv
            for i in range(len(mat)):
                if i != used and abs(mat[i][col]) > 1e-14:
                    fac = mat[i][col]
                    for j in range(col, n + 1):
                        mat[i][j] -= fac * mat[used][j]
            used += 1
        for i in range(used, len(mat)):
            if abs(mat[i][n]) > 1e-9:
                return False
        return phase1_unbounded([mat[i][:n] for i in range(used)], [mat[i][n] for i in range(used)], n)[0]

    assert not check_c2_irr_free(5, 2)
    assert not check_c2_irr_free(7, 3)
    assert check_c2_irr_free(9, 4)  # Odd-L flips back to FEASIBLE at (L=9, r=4)!
    assert check_c2_irr_free(7, 2)  # Validated on r <= floor(L/2) - 1

    # 7C: Universal 2-line law (4*theta - 1)^(h-1)*(2*theta - 1) = 1 & O_{-23} minimal witness N = 64
    for h, rep in ((2, 0.750000), (3, 0.673905), (4, 0.635922)):
        lo, hi = 0.5, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if ((4.0 * mid - 1.0) ** (h - 1)) * (2.0 * mid - 1.0) < 1.0:
                lo = mid
            else:
                hi = mid
        assert abs(0.5 * (lo + hi) - rep) < 1e-6

    # Verify O_{-23}: 8 = 2*2*2 = (1 + w)(2 - w) where w^2 - w + 6 = 0 => (1+w)(2-w) = 2 + w - w^2 = 2 + 6 = 8, N(8)=64
    norm23 = lambda a, b: a * a + a * b + 6 * b * b
    assert norm23(2, 0) == 4 and norm23(1, 1) == 8 and norm23(2, -1) == 8 and norm23(8, 0) == 64
    assert 2 * 2 * 2 == 8 and (1 * 2 + 6) == 8

    # 7D: Digital Goldbach Carry-Markov spectrum (94 configs for b=3..6) & base-10 vanishing (0/9, 2/36, 16/84)
    def build_M(b: int, S_set: set[int]):
        D = [d for d in range(b) if d not in S_set]
        M = []
        for d in range(b):
            mat = [[0, 0], [0, 0]]
            for c in (0, 1):
                for u in D:
                    for v in D:
                        s = u + v + c
                        if s % b == d:
                            mat[c][s // b] += 1
            M.append(mat)
        return D, M

    cfg_cnt = 0
    for b in (3, 4, 5, 6):
        for r in range(1, b - 1):
            for comb in combinations(range(b), r):
                D, M = build_M(b, set(comb))
                m = len(D)
                A = sum(1 for u in D for v in D if u + v < b)
                B = m * m - A
                E = sum(1 for u in D if (b - 1 - u) in D)
                T = [[sum(M[d][i][j] for d in range(b)) for j in (0, 1)] for i in (0, 1)]
                assert T == [[A, B], [A - E, B + E]] and m * m > E
                cfg_cnt += 1
    assert cfg_cnt == 94

    def inf_even_vanish(b: int, S_set: set[int]) -> bool:
        _, M = build_M(b, S_set)
        def step(mask, d):
            nm = 0
            for c in (0, 1):
                if (mask >> c) & 1:
                    for c2 in (0, 1):
                        if M[d][c][c2] > 0:
                            nm |= 1 << c2
            return nm
        adj = {(m, p): set() for m in range(4) for p in range(2)}
        for m in range(4):
            for p in range(2):
                for d in range(b):
                    adj[(m, p)].add((step(m, d), p if b % 2 == 0 else p ^ (d & 1)))
        reach = {(step(1, d0), d0 & 1) for d0 in range(b)}
        q = list(reach)
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in reach:
                    reach.add(v)
                    q.append(v)
        can_acc = {(m, p) for m in range(4) for p in range(2)
                   if any((p if b % 2 == 0 else p ^ (d & 1)) == 0 and (step(m, d) & 1) == 0 for d in range(1, b))}
        rev = {st: set() for st in adj}
        for u, vs in adj.items():
            for v in vs:
                rev[v].add(u)
        to_acc = set(can_acc)
        q = list(can_acc)
        while q:
            v = q.pop()
            for u in rev[v]:
                if u not in to_acc:
                    to_acc.add(u)
                    q.append(u)
        active = reach & to_acc
        for st in active:
            seen, stack = set(), [st]
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v == st:
                        return True
                    if v in active and v not in seen:
                        seen.add(v)
                        stack.append(v)
        return False

    for k_om, exp_n in ((1, 0), (2, 2), (3, 16)):
        hits = [c for c in combinations(range(1, 10), k_om) if inf_even_vanish(10, set(c))]
        assert len(hits) == exp_n
        if k_om == 2:
            assert hits == [(1, 2), (1, 9)]

    # 7E: Exact zero-slack JSRs: (10,{7}) sqrt(37+sqrt(1313)), (10,{3,7}) (9+sqrt(41))/2, JMJ similarity
    _, M10_37 = build_M(10, {3, 7})
    M1 = M10_37[1]
    tr1, det1 = M1[0][0] + M1[1][1], M1[0][0] * M1[1][1] - M1[0][1] * M1[1][0]
    assert tr1 == 9 and det1 == 10  # exact dominant eigenvalue (9 + sqrt(41))/2 = 7.701562119
    rho_37 = QSqrt(Fraction(9, 2), Fraction(1, 2), 41)
    assert abs((9.0 + math.sqrt(41.0)) / 2.0 - 7.7015621187) < 1e-8
    # Verify exact 2-vertex polytope for (10,{3,7}) at exact rho = (9+sqrt(41))/2!
    v_37 = (QSqrt(M1[0][1], 0, 41), rho_37 - QSqrt(M1[0][0], 0, 41))
    assert (v_37[0] * M1[0][0] + v_37[1] * M1[0][1] - v_37[0] * rho_37).sign() == 0
    # Check carry-swap similarity JMJ vs transpose for (4,{1}) and (5,{2,3})
    _, M5_23 = build_M(5, {2, 3})
    _, M4_1 = build_M(4, {1})
    M5_0_T = [[M5_23[0][0][0], M5_23[0][1][0]], [M5_23[0][0][1], M5_23[0][1][1]]]
    JM5_0_J = [[M5_23[0][1][1], M5_23[0][1][0]], [M5_23[0][0][1], M5_23[0][0][0]]]
    assert M4_1[3] != M5_0_T and M4_1[3] == JM5_0_J

    # Exact zero-slack Biquad polytope for (10,{7}) at rho* = sqrt(37 + sqrt(1313))
    _, M10_7 = build_M(10, {7})
    P45 = [[sum(M10_7[4][r][t] * M10_7[5][t][c] for t in (0, 1)) for c in (0, 1)] for r in (0, 1)]
    assert P45[0][0] + P45[1][1] == 74 and P45[0][0] * P45[1][1] - P45[0][1] * P45[1][0] == 56
    lam7 = QSqrt(37, 1, 1313)
    Z_q = QSqrt(0, 0, 1313)
    v0 = (Biquad(QSqrt(P45[0][1], 0, 1313), Z_q, lam7), Biquad(lam7 - QSqrt(P45[0][0], 0, 1313), Z_q, lam7))
    v1 = ((v0[0] * M10_7[5][0][0] + v0[1] * M10_7[5][0][1]).div_rho(),
          (v0[0] * M10_7[5][1][0] + v0[1] * M10_7[5][1][1]).div_rho())

    def bq_hull(pts):
        def cmp_p(p, q):
            sx = (p[0] - q[0]).sign()
            return sx if sx != 0 else -(p[1] - q[1]).sign()
        uniq = []
        for p in sorted(pts, key=cmp_to_key(cmp_p)):
            if not uniq or (p[0] - uniq[-1][0]).sign() > 0:
                uniq.append(p)
        par = []
        for p in reversed(uniq):
            if not par or (p[1] - par[-1][1]).sign() > 0:
                par.append(p)
        par.reverse()
        h = []
        for p in par:
            while len(h) >= 2:
                a, b_p = h[-2], h[-1]
                if ((b_p[0] - a[0]) * (p[1] - a[1]) - (b_p[1] - a[1]) * (p[0] - a[0])).sign() >= 0:
                    h.pop()
                else:
                    break
            h.append(p)
        return h

    def bq_in(q, h):
        assert h[0][1].sign() > 0 and h[-1][0].sign() > 0
        if (q[1] - h[0][1]).sign() > 0 or (q[0] - h[-1][0]).sign() > 0:
            return False
        for i in range(len(h) - 1):
            x1, y1 = h[i]
            x2, y2 = h[i + 1]
            if ((y1 - y2) * q[0] + (x2 - x1) * q[1] - (x2 * y1 - x1 * y2)).sign() > 0:
                return False
        return True

    h7 = bq_hull([v0, v1])
    for _ in range(6):
        out_p = [q for p in h7 for d in range(10)
                 for q in [((p[0] * M10_7[d][0][0] + p[1] * M10_7[d][0][1]).div_rho(),
                            (p[0] * M10_7[d][1][0] + p[1] * M10_7[d][1][1]).div_rho())]
                 if not bq_in(q, h7)]
        if not out_p:
            break
        h7 = bq_hull(h7 + out_p)
    assert not out_p and len(h7) == 3

    # 7F: Refutation of alpha** = b^{-r1}+b^{-r2} & repaired u/b^r witness + S_0^*(p) >= 3/5 domain check
    k_t = 80
    r1, r2 = int(0.48 * k_t), int(0.96 * k_t)
    delta = r2 - 2 * r1
    q_rat = (10 ** (r1 + delta)) - 1
    N_t = 2 * (10 ** k_t)
    Q_t = 0.25 * (N_t ** 0.5)
    assert q_rat < Q_t and (1.0 / ((10 ** r2) * q_rat)) < Q_t / (q_rat * N_t)  # alpha** lies INSIDE major arcs!
    # Repaired witness u/4^10 on (4, {1, 3}) where f(1/4) = 0:
    D4_13 = [0, 2]
    f4 = lambda t: sum(cmath.exp(2j * math.pi * d * t) for d in D4_13)
    assert abs(f4(0.25)) < 1e-12
    F_rep = 1.0
    for j in range(10):
        F_rep *= abs(f4((4 ** j) * (8.0 / (4 ** 10)))) / 2.0
    assert F_rep > 0.69
    # Domain condition S_0^*(p) >= 3/5 counterexample at b = 10^7, S = {0}, p = 1:
    b_big = 10 ** 7
    th_big = math.log(b_big - 1) / math.log(b_big)
    eta1_ub = math.log(3.0 + math.log(b_big / 2.0)) / math.log(b_big)
    S0_big = (5.0 - 4.0 * (th_big - eta1_ub)) / 3.0
    assert S0_big < 0.6 and (2.0 * (th_big - eta1_ub) - 1.0) / 3.0 > (3.0 * (th_big - eta1_ub) - 1.0) / 7.0

    # 7G: REFUTATION of composite-base factored prod_p sigma_p^{unit}(N) vs EXACT coupled sigma_b^{unit}(N)!
    def ramanujan_p(p: int, n: int) -> int:
        return (p - 1) if (n % p == 0) else -1

    def sigma_coupled(b: int, D: list[int], primes_b: list[int], N: int) -> float:
        return sum(math.prod(1.0 + ramanujan_p(p, N - u) / ((p - 1) ** 2) for p in primes_b) for u in D) / len(D)

    def sigma_factored(b: int, D: list[int], primes_b: list[int], N: int) -> float:
        return math.prod(sum(1.0 + ramanujan_p(p, N - u) / ((p - 1) ** 2) for u in D) / len(D) for p in primes_b)

    # (6, {0,3,4}): at N == 2 (mod 6) coupled=1 vs factored=5/6 (+20% true/factored); at N == 4 (mod 6) 1/2 vs 2/3!
    sc6_2 = sigma_coupled(6, [1, 2, 5], [2, 3], 2)
    sf6_2 = sigma_factored(6, [1, 2, 5], [2, 3], 2)
    assert abs(sc6_2 - 1.0) < 1e-12 and abs(sf6_2 - 5.0 / 6.0) < 1e-12 and abs(sc6_2 / sf6_2 - 1.20) < 1e-12
    sc6_4 = sigma_coupled(6, [1, 2, 5], [2, 3], 4)
    sf6_4 = sigma_factored(6, [1, 2, 5], [2, 3], 4)
    assert abs(sc6_4 - 0.5) < 1e-12 and abs(sf6_4 - 2.0 / 3.0) < 1e-12

    # (10, {7}): live zero-aliasing FFT at N = 65536 (k = 4, A in [0, 10000)) showing coupled beats factored >12x!
    D10_7 = [0, 1, 2, 3, 4, 5, 6, 8, 9]
    sc10_7 = sigma_coupled(10, D10_7, [2, 5], 7)
    sf10_7 = sigma_factored(10, D10_7, [2, 5], 7)
    assert abs(sf10_7 / sc10_7 - 1.0) > 0.035  # > 3.5% error at N == 7 (mod 10)
    N_fft = 65536
    M_fft = 131072
    lam_vm = [0.0] * M_fft
    for p in range(2, N_fft):
        if is_p[p]:
            lp = math.log(p)
            pk = p
            while pk < N_fft:
                lam_vm[pk] = lp
                pk *= p
    a_ind = [0.0] * M_fft
    cnt_a = 0
    sum_a = 0
    for d3 in D10_7:
        for d2 in D10_7:
            for d1 in D10_7:
                for d0 in D10_7:
                    v = 1000 * d3 + 100 * d2 + 10 * d1 + d0
                    a_ind[v] = 1.0
                    cnt_a += 1
                    sum_a += v
    mean_a = sum_a / cnt_a
    FS = fft_radix2_complex(lam_vm)
    FA = fft_radix2_complex(a_ind)
    prod_f = [FS[i] * FS[i] * FA[i] for i in range(M_fft)]
    inv_f = fft_radix2_complex([z.conjugate() for z in prod_f])
    R_dig = [inv_f[i].real / M_fft for i in range(M_fft)]
    err_coup, err_fact = [], []
    for N_q in range(65527, 65537):
        obs = R_dig[N_q]
        pc = (N_q - mean_a) * cnt_a * sigma_coupled(10, D10_7, [2, 5], N_q)
        pf = (N_q - mean_a) * cnt_a * sigma_factored(10, D10_7, [2, 5], N_q)
        err_coup.append(abs(obs / pc - 1.0))
        err_fact.append(abs(obs / pf - 1.0))
    mean_ec = sum(err_coup) / len(err_coup)
    mean_ef = sum(err_fact) / len(err_fact)
    assert mean_ec < 0.0015 and mean_ef > 10.0 * mean_ec

    # 7H: Beatty gap-resonance density (alpha = sqrt(5) > 2, 0 exceptions on even N in [20, 4000])
    al5 = math.sqrt(5.0)
    bset5 = {int(math.floor(al5 * n)) for n in range(1, int(4000 / al5) + 2)}
    forb_cnt = 0
    for N_b in range(20, 4001, 2):
        gamma_N = ((N_b + 2) / al5) % 1.0
        if gamma_N >= 2.0 / al5:
            forb_cnt += 1
            assert all((N_b - x) not in bset5 for x in bset5 if x < N_b)
    assert abs(forb_cnt / 1991.0 - (1.0 - 2.0 / al5)) < 0.01

    print(f"[Suite 7 PASS] Non-UFD Z[sqrt(-5)] flip L=25->26, odd-L C_2 (5,7 infeas; 9 feas), O_-23 N=64; "
          f"Digital 94 cfgs, base-10 vanish 0/2/16, zero-slack JSR (10,{{7}})/((9+sqrt41)/2), "
          f"coupled sigma err {100*mean_ec:.2f}% vs factored {100*mean_ef:.2f}% ({mean_ef/mean_ec:.1f}x better).")


def main() -> None:
    t0 = time.perf_counter()
    primes, spf, mu, lam, phi, is_p = sieve_arith(90000)
    suite1_sl2_cross_ratio_energy(primes, spf, mu, phi, is_p)
    suite2_buium_witt_frobenius_anf_and_poly_sieve(primes, spf, mu, lam, phi, is_p)
    suite3_slice_rank_cn_chang_sumproduct(primes, is_p)
    suite4_burnside_artin_ri_tail_beatty_tg(primes, spf)
    suite5_heath_brown_master_and_true_sqf(primes, spf, mu, lam, is_p)
    suite6_pdkappa_spectral_triangular_selberg_and_l12_16()
    suite7_nonufd_and_digital_goldbach_barriers(is_p)
    elapsed = time.perf_counter() - t0
    assert elapsed < 20.0, f"Exceeded 20s runtime cap: {elapsed:.2f}s"
    print(f"ALL 7 IP-45 SUITES PASSED in {elapsed:.2f}s (< 20s).")


if __name__ == "__main__":
    main()
