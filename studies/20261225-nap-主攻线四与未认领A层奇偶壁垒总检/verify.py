#!/usr/bin/env python3
"""
Mainline #4 & Unclaimed Tier-A Parity Obstructions — Unified CI Verification Suite.

Author: nap
Policy: Pure Python 3 standard library only, zero external deps, zero PII.
Run:    python -E -S -B -X utf8 verify.py

Finite tests for five thematic suites. No asymptotic certification is implied.
6-Kill Adversary Battery (w_-, w_+, w_evil, f_flip^rand, f_bool_D^{mod N}, S_alpha)
on real even targets N in {40014, 60666, 200004} plus targeted boundary controls:
  Suite 1: Mainline #4 (IP-14 cross-scale propagation, SV-62 positive sampling,
           IP-22 same-color reflected complement LP & group dichotomy).
  Suite 2: Double-Rough & SP-32 / IP-19 (IP-25+ variable multipliers, SV-67/68
           empty-label double-box, SP-32 Krein & f_{bool,D}^{mod N}, IP-19 l^1 scaling).
  Suite 3: SV-66 / SV-67 / SV-68 Empty-Label Cluster (over-half thin-shell H*,
           3-channel Gram & CS gap kill, mean conservation & zero-mean calibration).
  Suite 4: Complex Contour / Laplace / Kloosterman / Harper (Newman head samples,
           Buchstab-Ingham & Ramanujan-Soldner zero, Kloosterman support,
           Harper Monte Carlo samples).
  Suite 5: Real Kernels / Carmichael-Korselt / Reciprocity & CRT Idempotent /
           Short-Shift Gowers / Fixed-N CRT Entropy / Info-Geom Q_AA-Invariance.
"""
from array import array
import sys
import bisect
import cmath
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product as iprod
import math
from math import exp, gcd, isqrt, log, pi
import random
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not run with -O)")

C2_TWIN = 0.66016181584686957392781211001455577843262336028473
EULER_GAMMA = 0.57721566490153286060651209008240243104215933593992
TARGETS = [40014, 60666, 200004]


# =============================================================================
# 0. Shared Arithmetic Tables, Exact Simplex, & 6-Kill Adversary Infrastructure
# =============================================================================

def build_tables(limit):
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    is_prime = bytearray(limit + 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    car = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    Omega = [0] * (limit + 1)
    tau = [0] * (limit + 1)
    rad = [1] * (limit + 1)
    mu[1] = lam[1] = phi[1] = car[1] = tau[1] = 1

    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_prime[n] = 1
            mu[n] = lam[n] = -1
            phi[n] = car[n] = n - 1
            omega[n] = Omega[n] = 1
            tau[n] = 2
            rad[n] = n
        else:
            m = n // p
            lam[n] = -lam[m]
            Omega[n] = Omega[m] + 1
            if m % p == 0:
                mu[n] = 0
                omega[n] = omega[m]
                phi[n] = phi[m] * p
                rad[n] = rad[m]
                pe = p
                e = 1
                rest = m
                while rest % p == 0:
                    pe *= p
                    rest //= p
                    e += 1
                tau[n] = tau[rest] * (e + 1)
                lam_pe = (pe // 4) if (p == 2 and pe >= 8) else (pe - pe // p)
                car[n] = math.lcm(car[rest], lam_pe)
            else:
                mu[n] = -mu[m]
                omega[n] = omega[m] + 1
                phi[n] = phi[m] * (p - 1)
                rad[n] = rad[m] * p
                tau[n] = tau[m] * 2
                car[n] = math.lcm(car[m], p - 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes


def distinct_primes(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        res.append(p)
        while n % p == 0:
            n //= p
    return res


def factor_list(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        n //= p
    return out


def prime_factor_powers(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res.append((p, e))
    return res


def squarefree_divisors(n, spf, max_d=None):
    pfs = distinct_primes(n, spf)
    divs = [(1, 1)]
    for p in pfs:
        if max_d is None:
            divs += [(d * p, -s) for d, s in divs]
        else:
            divs += [(d * p, -s) for d, s in divs if d * p <= max_d]
    return divs


def singular_series(N, primes):
    S = 2.0 * C2_TWIN
    tmp = N
    for p in primes:
        if p * p > tmp:
            break
        if tmp % p == 0:
            while tmp % p == 0:
                tmp //= p
            if p > 2:
                S *= (p - 1.0) / (p - 2.0)
    if tmp > 2:
        S *= (tmp - 1.0) / (tmp - 2.0)
    return S


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return 0 if v == 0 else (1 if v == 1 else -1)


def jacobi(a, n):
    assert n > 0 and (n & 1) == 1
    a %= n
    t = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                t = -t
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def v2(n):
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def build_six_adversaries(N, spf, is_prime, lam, primes, seed=20261225):
    rng = random.Random(seed + N)
    lo = N // 3 + 1
    hi = (2 * N - 1) // 3
    I_cop = [m for m in range(lo, hi + 1) if gcd(m, N) == 1]
    P_I = [p for p in I_cop if is_prime[p]]
    P_I_set = set(P_I)
    A_N = [N - p for p in P_I]
    G_N = [m for m in A_N if is_prime[m]]

    # f_flip^rand
    f_flip = {}
    for p in P_I:
        q = N - p
        if q in P_I_set:
            if p < q:
                f_flip[p], f_flip[q] = (2.0, 0.0) if rng.random() < 0.5 else (0.0, 2.0)
            elif p == q:
                f_flip[p] = 0.0
        else:
            f_flip[p] = 1.0
    assert sum(f_flip[p] * f_flip[N - p] for p in P_I if (N - p) in P_I_set) == 0.0

    # f_bool_D^{mod N}
    D_bool = max(7, int(N ** 0.35))
    n_del = sum(1 for p in P_I if (N - p) in P_I_set and p <= N - p)
    while D_bool > 5:
        pair_reps = []
        seen = set()
        for c in I_cop:
            if c in seen:
                continue
            if not is_prime[c] and spf[c] > D_bool and not is_prime[N - c]:
                nc = N - c
                if c == nc:
                    continue
                seen.add(c)
                if not is_prime[nc] and spf[nc] > D_bool:
                    seen.add(nc)
                    pair_reps.append(c if rng.random() < 0.5 else nc)
                else:
                    pair_reps.append(c)
        if len(pair_reps) >= n_del:
            break
        D_bool = int(D_bool * 0.85)
    f_bool_set = set(P_I)
    removed = 0
    for p in P_I:
        q = N - p
        if q in P_I_set:
            if p < q:
                f_bool_set.discard(p if rng.random() < 0.5 else q)
                removed += 1
            elif p == q:
                f_bool_set.discard(p)
                removed += 1
    rng.shuffle(pair_reps)
    assert len(pair_reps) >= removed
    for c in pair_reps[:removed]:
        f_bool_set.add(c)
    assert sum(1 for x in f_bool_set if (N - x) in f_bool_set) == 0
    for ell in primes:
        if ell > D_bool:
            break
        if N % ell != 0:
            assert sum(1 for x in P_I if x % ell != 0) == sum(1 for x in f_bool_set if x % ell != 0)

    # S_alpha (PNT-profiled Q-rough Boolean set on I_*, alpha < 0.28044)
    Q_lim = int(N ** 0.26)
    Q_salpha = 3
    for p in primes:
        if p > Q_lim:
            break
        if sum(1 for m in I_cop if spf[m] > p) >= 2.08 * len(P_I):
            Q_salpha = p
    S_rough_I = [m for m in I_cop if spf[m] > Q_salpha]
    S_rough_set = set(S_rough_I)
    rho = len(P_I) / len(S_rough_I)
    assert rho < 0.49
    S_alpha_set = set()
    visited = set()
    for m in S_rough_I:
        if m in visited:
            continue
        n = N - m
        if n in S_rough_set:
            visited.add(m)
            visited.add(n)
            if m == n:
                continue
            u = rng.random()
            if u < rho:
                S_alpha_set.add(m)
            elif u < 2.0 * rho:
                S_alpha_set.add(n)
        else:
            visited.add(m)
            if rng.random() < rho:
                S_alpha_set.add(m)
    assert sum(1 for x in S_alpha_set if (N - x) in S_alpha_set) == 0

    def w_2d(name, m, n):
        if name == "true":
            return 1.0
        if name == "w_-":
            return 1.0 - lam[m] * lam[n]
        if name == "w_+":
            return 1.0 + lam[m] * lam[n]
        if name == "w_evil":
            return (1.0 + is_prime[m] * lam[n]) * (1.0 + lam[m] * is_prime[n])
        if name == "g_flip_2d":
            gm = f_flip[m] if is_prime[m] else 1.0
            gn = f_flip[n] if is_prime[n] else 1.0
            return gm * gn
        if name == "f_bool_2d":
            gm = (1.0 if m in f_bool_set else 0.0) if is_prime[m] else 1.0
            gn = (1.0 if n in f_bool_set else 0.0) if is_prime[n] else 1.0
            return gm * gn
        if name == "S_alpha_2d":
            if m in S_alpha_set and n in S_alpha_set:
                return 0.0
            return 0.0 if (is_prime[m] and is_prime[n]) else 1.0
        raise ValueError(name)

    return dict(
        N=N, L=log(N), S=singular_series(N, primes), lo=lo, hi=hi,
        I_cop=I_cop, P_I=P_I, P_I_set=P_I_set, A_N=A_N, G_N=G_N,
        R_star=len(G_N), f_flip=f_flip, f_bool_set=f_bool_set, D_bool=D_bool,
        S_alpha_set=S_alpha_set, Q_salpha=Q_salpha, rho_salpha=rho, w_2d=w_2d,
    )


def build_boolean_S_on_rough(N, E_list, P_set, seed=20261225):
    rng = random.Random(seed + 777 * N + len(E_list))
    E_set = set(E_list)
    core = [m for m in E_list if (N - m) in E_set]
    u = sum(1 for m in core if m in P_set) / len(core)
    assert u < 0.5
    S_set = set()
    visited = set()
    for m in E_list:
        if m in visited:
            continue
        n = N - m
        if n in E_set:
            visited.add(m); visited.add(n)
            if m == n:
                continue
            r = rng.random()
            if r < u:
                S_set.add(m)
            elif r < 2.0 * u:
                S_set.add(n)
        else:
            visited.add(m)
            if rng.random() < u:
                S_set.add(m)
    assert sum(1 for m in S_set if (N - m) in S_set) == 0
    return S_set, u


# Exact Fraction Simplex Solvers
def simplex_min_eq_two_phase(A_rows, b_vec, c_vec):
    """Exact two-phase Simplex in Fraction arithmetic: min c^T x s.t. A x = b, x >= 0."""
    Q = Fraction
    m, n = len(A_rows), len(c_vec)
    A, b = [], []
    for row, rhs in zip(A_rows, b_vec):
        if rhs < 0:
            A.append([-Q(v) for v in row]); b.append(-Q(rhs))
        else:
            A.append([Q(v) for v in row]); b.append(Q(rhs))
    N_tot = n + m
    tab = [[Q(0)] * (N_tot + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = A[i][j]
        tab[i][n + i] = Q(1)
        tab[i][N_tot] = b[i]
    basis = [n + i for i in range(m)]
    for j in range(n):
        tab[m][j] = -sum(tab[i][j] for i in range(m))
    tab[m][N_tot] = -sum(b)

    def pivot(pr, pc):
        piv = tab[pr][pc]
        rp = tab[pr]
        for j in range(len(rp)):
            rp[j] /= piv
        for i in range(len(tab)):
            if i == pr:
                continue
            fac = tab[i][pc]
            if fac != 0:
                ri = tab[i]
                for j in range(len(rp)):
                    ri[j] -= fac * rp[j]
        basis[pr] = pc

    def solve_tab(ncols):
        while True:
            pc = -1
            for j in range(ncols):
                if tab[m][j] < 0:
                    pc = j
                    break
            if pc == -1:
                return True
            pr = -1
            best = None
            for i in range(m):
                a_ij = tab[i][pc]
                if a_ij > 0:
                    ratio = tab[i][ncols] / a_ij
                    if best is None or ratio < best or (ratio == best and basis[i] < basis[pr]):
                        best = ratio
                        pr = i
            if pr == -1:
                return False
            pivot(pr, pc)

    assert solve_tab(N_tot)
    if -tab[m][N_tot] > 0:
        return False, None, None
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if tab[i][j] != 0:
                    pivot(i, j)
                    break
    keep = [i for i in range(m) if basis[i] < n]
    m2 = len(keep)
    tab2 = [[tab[i][j] for j in range(n)] + [tab[i][N_tot]] for i in keep]
    tab2.append([Q(v) for v in c_vec] + [Q(0)])
    basis2 = [basis[i] for i in keep]
    for ii, bc in enumerate(basis2):
        cb = tab2[m2][bc]
        if cb != 0:
            for j in range(n + 1):
                tab2[m2][j] -= cb * tab2[ii][j]
    tab, m, basis = tab2, m2, basis2
    assert solve_tab(n)
    x_sol = [Q(0)] * n
    for i in range(m):
        x_sol[basis[i]] = tab[i][n]
    return True, -tab[m][n], x_sol


def simplex_max_ineq_exact(A, b, c):
    """Maximize c^T x s.t. A x <= b, x >= 0 over exact Fraction."""
    F = Fraction
    m, n = len(A), len(c)

    def _piv(T, r, col):
        piv = T[r][col]
        rr = T[r]
        if piv != 1:
            rr = [v / piv for v in rr]
            T[r] = rr
        nc = len(rr)
        for i in range(len(T)):
            if i != r and T[i][col] != 0:
                fac = T[i][col]
                ri = T[i]
                T[i] = [ri[j] - fac * rr[j] for j in range(nc)]

    def _run(T, basis, n_v, m_c):
        cols = n_v + m_c
        iters = 0
        bland = False
        while True:
            iters += 1
            if iters > 400:
                bland = True
            obj = T[-1]
            ent = -1
            if not bland:
                bv = F(0)
                for j in range(cols):
                    if obj[j] < bv:
                        bv = obj[j]
                        ent = j
            else:
                for j in range(cols):
                    if obj[j] < 0:
                        ent = j
                        break
            if ent == -1:
                break
            leave = -1
            br = None
            for i in range(m_c):
                aij = T[i][ent]
                if aij > 0:
                    ratio = T[i][-1] / aij
                    if br is None or ratio < br or (ratio == br and basis[i] < basis[leave]):
                        br = ratio
                        leave = i
            if leave == -1:
                return "UNBOUNDED", None, None
            _piv(T, leave, ent)
            basis[leave] = ent
        x = [F(0)] * n_v
        for i, bj in enumerate(basis):
            if bj < n_v:
                x[bj] = T[i][-1]
        dual = [T[-1][n_v + i] for i in range(m_c)]
        return T[-1][-1], x, dual

    if not any(F(bi) < 0 for bi in b):
        T = [[F(A[i][j]) for j in range(n)] + [F(1 if i == k else 0) for k in range(m)] + [F(b[i])] for i in range(m)]
        T.append([F(-cj) for cj in c] + [F(0)] * (m + 1))
        return _run(T, [n + i for i in range(m)], n, m)
    T = [[F(A[i][j]) for j in range(n)] + [F(-1)] + [F(1 if i == k else 0) for k in range(m)] + [F(b[i])] for i in range(m)]
    T.append([F(0)] * n + [F(1)] + [F(0)] * (m + 1))
    basis = [n + 1 + i for i in range(m)]
    pr = min(range(m), key=lambda i: T[i][-1])
    _piv(T, pr, n)
    basis[pr] = n
    res1, _, _ = _run(T, basis, n + 1, m)
    if res1 == "UNBOUNDED" or T[-1][-1] < 0:
        return "INFEASIBLE", None, None
    if n in basis:
        r = basis.index(n)
        for j in range(n + 1 + m):
            if j != n and T[r][j] != 0:
                _piv(T, r, j)
                basis[r] = j
                break
    T2 = [row[:n] + row[n + 1:] for row in T[:-1]]
    basis = [bj - 1 if bj > n else bj for bj in basis]
    obj2 = [F(-cj) for cj in c] + [F(0)] * (m + 1)
    for r, bj in enumerate(basis):
        if obj2[bj] != 0:
            fac = obj2[bj]
            rr = T2[r]
            obj2 = [obj2[j] - fac * rr[j] for j in range(n + m + 1)]
    T2.append(obj2)
    return _run(T2, basis, n, m)


def auto_conv_int(vec):
    """Pack Boolean digits at base 2^16. No coefficient can reach the base."""
    population = sum(vec)
    assert all(v in (0, 1) for v in vec) and population < 2**16
    digits = array("H", vec)
    assert digits.itemsize == 2
    if sys.byteorder == "big":
        digits.byteswap()
    value = int.from_bytes(digits.tobytes(), "little")
    out = array("H")
    out.frombytes((value * value).to_bytes(4*len(vec), "little"))
    if sys.byteorder == "big":
        out.byteswap()
    assert out[-1] == 0 and sum(out) == population**2 and max(out) <= population
    return out


# =============================================================================
# SUITE 1: Mainline #4 (IP-14, SV-62, IP-22)
# =============================================================================

def run_suite1_mainline4(tables):
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 1: Mainline #4 (IP-14 Propagation, SV-62 Sampling, IP-22 Coloring LP)")
    print("=" * 78)
    spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables
    Q = Fraction

    # 1A: density threshold and 20-block pairing on three finite samples
    M = 4000
    du = 1.0 / M
    w = [0.0] * (6 * M + 1)
    for k in range(M, 2 * M + 1):
        w[k] = 1.0 / (k * du)
    for k in range(2 * M + 1, 3 * M + 1):
        u = k * du
        w[k] = (1.0 + log(u - 1.0)) / u
    uw_prev = 3.0 * w[3 * M]
    for k in range(3 * M + 1, 6 * M + 1):
        u = k * du
        uw_curr = uw_prev + 0.5 * du * (w[k - M] + w[k - M - 1])
        w[k] = uw_curr / u
        uw_prev = uw_curr
    u_star = None
    for k in range(3 * M, 4 * M):
        f0 = (k * du) * w[k] - 2.0
        f1 = ((k + 1) * du) * w[k + 1] - 2.0
        if f0 <= 0.0 <= f1:
            u_star = k * du + (-f0) / (f1 - f0) * du
            break
    alpha_star = 1.0 / u_star
    assert abs(u_star - 3.5658466) < 2e-5 and abs(alpha_star - 0.2804383) < 2e-5
    lo, hi = 0.35, 0.499999
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if (4.0 / mid) * log((1.0 - mid) / mid) > 1.0:
            lo = mid
        else:
            hi = mid
    assert abs(0.5 * (lo + hi) - 0.4706201) < 1e-6

    for N, Q_rough in ((40014, 7), (60666, 7), (200004, 11)):
        rough_flag = [i >= 2 and spf[i] > Q_rough for i in range(N)]
        B = 20
        blk_len = (N + B - 1) // B
        rho_blk = []
        for b in range(B):
            b_lo, b_hi = max(2, b * blk_len), min(N - 1, (b + 1) * blk_len - 1)
            p_cnt = sum(is_prime[i] for i in range(b_lo, b_hi + 1))
            r_cnt = sum(1 for i in range(b_lo, b_hi + 1) if rough_flag[i])
            rho_blk.append(p_cnt / r_cnt if r_cnt > 0 else 0.0)
        rng = random.Random(20261225 + N)
        f_S = [0] * N
        for m in range(2, N):
            if not rough_flag[m]:
                continue
            n = N - m
            if m == n:
                continue
            rm = min(0.99, rho_blk[min(B - 1, m // blk_len)])
            if rough_flag[n]:
                if m < n:
                    rn = min(0.99, rho_blk[min(B - 1, n // blk_len)])
                    if rm + rn > 1.0:
                        sc = 1.0 / (rm + rn)
                        rm *= sc; rn *= sc
                    u = rng.random()
                    if u < rm:
                        f_S[m] = 1
                    elif u < rm + rn:
                        f_S[n] = 1
            elif rng.random() < rm:
                f_S[m] = 1
        f_P = [int(is_prime[i]) for i in range(N)]
        assert sum(f_S[i] * f_S[N - i] for i in range(1, N)) == 0
        assert 2 * sum(f_S) == sum((f_S[i] - f_S[N - i]) ** 2 for i in range(1, N))
        max_chi0 = max(abs(sum(f_S[i] - f_P[i] for i in range(1, N) if i % ell != 0)) for ell in primes if ell <= Q_rough)
        assert max_chi0 / math.sqrt(N) < 0.5
        titch_ratio = sum(tau[N - n] for n in range(1, N) if f_S[n]) / sum(tau[N - n] for n in range(1, N) if f_P[n])
        assert 0.92 <= titch_ratio <= 1.08
        r_P, r_S = auto_conv_int(f_P), auto_conv_int(f_S)
        assert r_S[N] == 0 and r_P[N] > 0
        mean_near = math.fsum(r_S[N+2*k]/r_P[N+2*k] for k in range(-10, 11) if k) / 20
        E4_ratio = sum(x*x for x in r_S)/sum(x*x for x in r_P)
        r3_S = sum(r_S[N+3-i] for i in range(N) if f_S[i])
        r3_P = sum(r_P[N+3-i] for i in range(N) if f_P[i])
        expected = {40014: (530, 636, 1541388, 1665223),
                    60666: (832, 824, 3286908, 3232977),
                    200004: (2237, 2141, 25599810, 25508493)}
        assert (r_S[N+2], r_P[N+2], r3_S, r3_P) == expected[N]
        assert 0.95 <= mean_near <= 1.05 and 0.92 <= E4_ratio <= 1.08
        assert r3_S != r3_P and titch_ratio != 1 and E4_ratio != 1
        print(f"  [1A] N={N} r(N+2)={r_S[N+2]}/{r_P[N+2]} r3(N+3)={r3_S}/{r3_P} "
              f"near20={mean_near:.6f} E4={E4_ratio:.6f} Titch={titch_ratio:.6f}")
    print(f"  [1A] alpha_*={alpha_star:.6f}, alpha_Sel=0.470620; exact r=0, approximate moments.")

    # 1B: SV-62 positive-parameter sampling & 5-adversary lock
    def D_m_func(fn, m_len):
        return sum(max(0.0, -((-1) ** n) * exp(n) * (fn(n) - exp(n))) for n in range(1, m_len + 1)) / m_len
    for a in (Q(-1), Q(-1, 2), Q(0), Q(1)):
        for m_len in range(1, 16):
            loss = sum(max(Q(0), -((-1) ** n) * a) for n in range(1, m_len + 1)) / Q(m_len)
            assert loss == abs(a)*((m_len+int(a > 0))//2)/m_len
            if m_len % 2 == 0:
                assert loss == abs(a)/2
            if m_len == 3 and a == 1:
                assert loss == Q(2, 3)
    assert D_m_func(lambda x: exp(x) - 1.0, 10) > 2000.0
    assert D_m_func(lambda x: exp(x) - exp(-0.5 * x), 10) > 15.0
    for N in (40014, 60666, 200002, 200004):
        L = log(N); t = log(L)
        A = singular_series(N, primes) * N / (3.0 * L * L)
        ps = [p for p in range(N // 3 + 1, (2 * N - 1) // 3 + 1) if is_prime[p]]
        c_true, c_wm, c_wp, c_ev = Counter(), Counter(), Counter(), Counter()
        for p in ps:
            m = N - p
            j = Omega[m] - 1
            c_true[j] += 1
            wm = 1 + lam[m]
            wev = (1 + lam[m]) * (1 - is_prime[m])
            assert wev == wm
            c_wm[j] += wm
            c_wp[j] += 1 - lam[m]
            c_ev[j] += wev
        for j in c_true:
            assert c_wm[j] == c_ev[j] == (1 - ((-1) ** j)) * c_true[j]
            assert c_wp[j] == (1 + ((-1) ** j)) * c_true[j]
        D6_t = D_m_func(lambda x: sum(v * (float(x) / t) ** j for j, v in c_true.items()) / A, 6)
        D6_m = D_m_func(lambda x: sum(v * (float(x) / t) ** j for j, v in c_wm.items()) / A, 6)
        assert min(D6_t, D6_m) > 20000.0
        print(f"  [1B] N={N} true/w- D6={D6_t:.2f}/{D6_m:.2f}")
    print("  [1B] Finite coefficient identities and both parities of m checked.")

    # 1C: numerical Buchstab terms and finite Fraction LPs
    c1, c2 = 1.0, log(4.0)
    t_unbal = t_bal = 0.0
    du3 = (1.0 / 3.0 - 0.2) / 300
    for i in range(300):
        u = 0.2 + (i + 0.5) * du3
        v_lo, v_hi = u, 0.5 * (1.0 - u)
        dv3 = (v_hi - v_lo) / 150
        for j in range(150):
            v = v_lo + (j + 0.5) * dv3
            val = du3 * dv3 / (u * v * (1.0 - u - v))
            if u + v < 0.5:
                t_unbal += val
            else:
                t_bal += val
    total_C1 = 5.0 * w[5 * M]
    c4 = total_C1 - c1 - c2 - (t_unbal + t_bal)
    assert abs(total_C1 - 2.807272) < 2e-4
    rough_grid = c1 - t_unbal - 2.0*t_bal - 3.0*c4
    # Integrate out v first. Split the unbalanced part at u=1/4.
    def simpson(fn, a, b, steps=4096):
        h = (b-a)/steps
        return math.fsum((1 if j in (0, steps) else 2+2*(j%2))*fn(a+j*h)
                         for j in range(steps+1))*h/3
    T = simpson(lambda u: log((1-2*u)/u)/(u*(1-u)), 1/5, 1/3)
    U = simpson(lambda u: log((1-2*u)**2/u)/(u*(1-u)), 1/5, 1/4)
    # On [3,4], u*omega(u) = 1+log(2) + integral_2^(u-1) omega(t)dt.
    # Swap integrals once to evaluate 5*omega(5) without a grid in u.
    C3 = 1 + log(2)
    C4 = C3 + simpson(lambda t: (1+log(t-1))/t, 2, 3)
    C5 = C4 + C3*log(4/3) + simpson(lambda t: (1+log(t-1))*log(4/(t+1))/t, 2, 3)
    c4_refined = C5-1-log(4)-T
    net = 1-U-2*(T-U)-3*c4_refined
    assert abs(rough_grid-net) < 4e-4 and abs(net-0.230335229668) < 1e-10
    print(f"  [1C] T={T:.12f} U={U:.12f}, coarse={rough_grid:.12f}, integrated={net:.12f}")
    assert abs(((c2 + c4) - (c1 + t_unbal + t_bal)) - (-0.004911)) < 4e-4
    assert -6.0 * c4 < -0.08

    for N in (846, 1458, 2002):
        lo, hi = N // 3 + 1, (2 * N - 1) // 3
        p_cut = int(N ** 0.2)
        while (p_cut + 1) ** 5 <= N:
            p_cut += 1
        while p_cut ** 5 > N:
            p_cut -= 1
        W = [m for m in range(lo, hi + 1) if is_prime[N - m] and spf[m] > p_cut]
        facs = {m: factor_list(m, spf) for m in W}
        is_p_W = [1 if len(facs[m]) == 1 else 0 for m in W]
        D_half = isqrt((2 * N) // 3)
        qs_all = [q for q in primes if p_cut < q <= D_half]
        for label, q_max, exp_zero in (("b038", int(N ** 0.38), True), ("b050", D_half, False)):
            qs = [q for q in qs_all if q <= q_max]
            rows = [[1] * len(W)] + [[1 if m % 3 == v else 0 for m in W] for v in (1, 2)]
            for q in qs:
                rows.append([1 if m % q == 0 else 0 for m in W])
                for v in (1, 2):
                    rows.append([1 if (m % q == 0 and (m // q) % 3 == v) else 0 for m in W])
            rows = [r for r in rows if any(r)]
            feas, min_G, _ = simplex_min_eq_two_phase(rows, [sum(r) for r in rows], is_p_W)
            assert feas and ((min_G == 0) if exp_zero else (min_G > 0))
            assert min_G == (0 if exp_zero else {846: 16, 1458: 15, 2002: 25}[N])
            print(f"  [1C] Full finite pool N={N} {label} min G={min_G}")

    for N, mode, D_val, beta, extra_p in (
        (40014, "mod5", 5, 0.38, (7, 11)), (40014, "mod3", 3, 0.40, (5, 7)),
        (60666, "mod5", 5, 0.40, (7, 11)), (60666, "mod3", 3, 0.40, (5, 7)),
        (200004, "mod5", 5, 0.40, (7, 11)), (200004, "leg35", 15, 0.40, (7, 11)),
    ):
        lo, hi = N // 3 + 1, (2 * N - 1) // 3
        p_cut = int(N ** 0.2)
        while (p_cut + 1) ** 5 <= N:
            p_cut += 1
        while p_cut ** 5 > N:
            p_cut -= 1
        W = [m for m in range(lo, hi + 1) if is_prime[N - m] and spf[m] > p_cut]
        facs = {m: factor_list(m, spf) for m in W}
        D_half = isqrt((2 * N) // 3)
        P_set = [m for m in W if len(facs[m]) == 1]
        net_1l = sum(1 - sum(1 for q in set(facs[m]) if q <= D_half) for m in W)
        net_wm = sum((1 + lam[m]) * (1 - sum(1 for q in set(facs[m]) if q <= D_half)) for m in W)
        assert 3**50 > N * 2**50  # N^.49 > sqrt(2N/3)
        assert all(any(p <= D_half for p in facs[m]) for m in W if len(facs[m]) >= 2)
        assert (net_1l, net_wm) == {40014: (338, -54), 60666: (236, -74), 200004: (750, -206)}[N]
        if mode == "leg35":
            gamma = lambda x: (legendre(x, 3), legendre(x, 5))
            colors, id_col = ((1, 1), (1, -1), (-1, 1), (-1, -1)), (1, 1)
        else:
            gamma = lambda x, d=D_val: x % d
            colors, id_col = tuple(v for v in range(1, D_val) if gcd(v, D_val) == 1), 1
        q_cut = int(N ** beta)
        S_inv = [m for m in W if len(facs[m]) >= 2 and facs[m][0] > q_cut]
        cells = defaultdict(list)
        for m in S_inv:
            cells[(gamma(m), tuple(legendre(m, ell) for ell in extra_p))].append(m)
        reps = []
        for _, ms in sorted(cells.items()):
            ms.sort()
            picks = [ms[0], ms[len(ms) // 2], ms[-1]]
            nm = [x for x in ms if len({gamma(q) for q in facs[x]}) > 1]
            if nm:
                picks += [nm[0], nm[len(nm) // 2], nm[-1]]
            for x in picks:
                if x not in reps:
                    reps.append(x)
        rows = [[1 if gamma(m) == v else 0 for m in reps] for v in colors]
        rhs = [sum(1 for m in P_set if gamma(m) == v) for v in colors]
        for ell in extra_p:
            rows.append([legendre(m, ell) for m in reps])
            rhs.append(sum(legendre(m, ell) for m in P_set))
        rows += [[m for m in reps], [m * m for m in reps]]
        rhs += [sum(P_set), sum(m * m for m in P_set)]
        c_mono = [1 if len({gamma(q) for q in facs[m]}) == 1 else 0 for m in reps]
        feas, min_H_add, _ = simplex_min_eq_two_phase(rows, rhs, c_mono)
        G_id = sum(1 for m in P_set if gamma(m) == id_col)
        assert feas and (min_H_add == 0 if mode == "mod5" else min_H_add == G_id)
        print(f"  [1C] N={N} beta={beta} {mode} sampled G_id/H_add={G_id}/{min_H_add}, "
              f"beta=.49 separator true/w-={net_1l}/{net_wm}")
    print(f"  Suite 1 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 2: Double-Rough & SP-32 / IP-19 (IP-25+, SV-67/68 Box-2, SP-32, IP-19)
# =============================================================================

def all_chars_mod(N):
    tmp = N
    pps = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            pe = 1
            while tmp % d == 0:
                tmp //= d
                pe *= d
            pps.append((d, pe))
        d += 1
    if tmp > 1:
        pps.append((tmp, tmp))
    units = [a for a in range(1, N) if gcd(a, N) == 1]
    comp_orders, comp_dlogs, comp_pes = [], [], []
    for p, pe in pps:
        if p == 2:
            if pe == 2:
                comp_orders.append(1); comp_dlogs.append({1: 0}); comp_pes.append(pe)
            elif pe == 4:
                comp_orders.append(2); comp_dlogs.append({1: 0, 3: 1}); comp_pes.append(pe)
            else:
                ord5 = pe // 4
                d1, d2 = {}, {}
                cur = 1
                for b in range(ord5):
                    d1[cur], d2[cur] = 0, b
                    d1[(pe - cur) % pe], d2[(pe - cur) % pe] = 1, b
                    cur = (cur * 5) % pe
                comp_orders.extend([2, ord5]); comp_dlogs.extend([d1, d2]); comp_pes.extend([pe, pe])
        else:
            phi_pe = (pe // p) * (p - 1)
            pf = []
            t, q = phi_pe, 2
            while q * q <= t:
                if t % q == 0:
                    pf.append(q)
                    while t % q == 0:
                        t //= q
                q += 1
            if t > 1:
                pf.append(t)
            g = 2
            while not (gcd(g, p) == 1 and all(pow(g, phi_pe // q, pe) != 1 for q in pf)):
                g += 1
            dl, cur = {}, 1
            for k in range(phi_pe):
                dl[cur] = k
                cur = (cur * g) % pe
            comp_orders.append(phi_pe); comp_dlogs.append(dl); comp_pes.append(pe)
    k_dim = len(comp_orders)
    u_exps = [tuple(comp_dlogs[i][a % comp_pes[i]] for i in range(k_dim)) for a in units]
    m1_exps = tuple(comp_dlogs[i][(comp_pes[i] - 1) % comp_pes[i]] for i in range(k_dim))
    chars = []
    for ks in iprod(*(range(o) for o in comp_orders)):
        ang_m1 = sum(ks[i] * m1_exps[i] / comp_orders[i] for i in range(k_dim))
        par = 1 if abs(cmath.exp(2j * pi * ang_m1).real - 1.0) < 1e-6 else -1
        vals = {a: cmath.exp(2j * pi * sum(ks[i] * ex[i] / comp_orders[i] for i in range(k_dim))) for a, ex in zip(units, u_exps)}
        chars.append((par, vals))
    return units, chars


def run_suite2_triage4(tables):
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 2: IP-25+ Variable Multipliers, SV-67/68 Box-2, SP-32 Krein & IP-19 l^1")
    print("=" * 78)
    spf, is_p, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables
    F = Fraction

    # 2A: IP-25+ Pigeonhole domination & w_blend
    ln2 = log(2.0)
    c_blend = ((1.0 - ln2) ** 2) / (ln2 ** 2)
    assert abs((1.0 - c_blend) * (4.0 * ln2) + c_blend * (4.0 * ln2 + ln2 ** 2) - (1.0 + ln2) ** 2) < 1e-12
    assert (2.0 * ln2) / ((1.0 + ln2) ** 2) < 0.5
    for N in TARGETS:
        I = range(N // 3 + 1, N - N // 3)
        for t1, t2 in ((0.25, 0.25), (1.0 / 3.0, 1.0 / 3.0), (1.0 / 3.0, 0.25)):
            c1, c2_cut = int(N ** t1), int(N ** t2)
            F_pts = [m for m in I if spf[m] > c1 and spf[N - m] > c2_cut]
            for wname in ("true", "w-", "evil", "blend"):
                W = P1 = P2 = PP = 0.0
                for m in F_pts:
                    n = N - m
                    pm, pn = is_p[m], is_p[n]
                    if wname == "true":
                        w = 1.0
                    elif wname == "w-":
                        w = 1.0 - lam[m] * lam[n]
                    elif wname == "evil":
                        w = (1.0 + pm * lam[n]) * (1.0 + lam[m] * pn)
                    else:
                        w = (1.0 - c_blend) * (1.0 - lam[m] * lam[n]) + c_blend * (1.0 + pm * lam[n]) * (1.0 + lam[m] * pn)
                    W += w; P1 += w * pm; P2 += w * pn; PP += w * pm * pn
                pz, pzs = P1 / W, P2 / W
                phi_v = W * (pz * pzs - math.sqrt(max(0.0, pz * (1.0 - pz) * pzs * (1.0 - pzs))))
                pig_v = W * max(0.0, pz + pzs - 1.0)
                if wname == "true":
                    assert phi_v < pig_v
                else:
                    assert PP == 0.0 and pz + pzs <= 1.0 + 1e-12 and phi_v <= 1e-12
    print("  [2A] IP-25+: Finite comparisons to the pigeonhole bound and the specified blend.")

    # 2B: SV-67/68 Double-Box LP (488, 502, 626) + 5-adversary kill & Selberg stopping envelope
    for N, exp_t in ((488, (4, 8, 4, F(0), F(0))), (502, (7, 11, 4, F(0), F(3))), (626, (5, 11, 6, F(0), F(0)))):
        I = range(N // 3 + 1, N - N // 3)
        z = isqrt(N // 4)
        U2 = [m for m in I if spf[m] > 2 and spf[N - m] > 2]
        type_mult = {}
        for m in U2:
            n = N - m
            if m <= n:
                mult = 1 if m == n else 2
                def pf_f(x):
                    ps = distinct_primes(x, spf)
                    rm = sum(1 for p in ps if 2 < p <= z)
                    qm = 1 if ps[0] > z else 0
                    pm = 1 if (len(ps) == 1 and spf[x] == x) else 0
                    return rm, qm, pm, 1 - rm, qm - (1 - rm)
                rm, qm, pm, tm, jm = pf_f(m)
                rn, qn, pn, tn, jn = pf_f(n)
                key = ((1, qm + qn, pm + pn, rm + rn, tm * qn + tn * qm, 2 * tm * tn, 2 * jm * jn), 2 * pm * pn)
                type_mult[key] = type_mult.get(key, 0) + mult
        keys = sorted(type_mult)
        nv = len(keys)
        A_eq = [[F(0)] * nv for _ in range(7)]
        b_eq = [F(0)] * 7
        c_obj = [F(0)] * nv
        for j, (row, opp) in enumerate(keys):
            cnt = type_mult[(row, opp)]
            for i in range(7):
                cf = F(cnt * row[i], 2)
                A_eq[i][j] = cf
                b_eq[i] += cf
            c_obj[j] = F(cnt * opp, 2)
        A_in = [r[:] for r in A_eq] + [[-v for v in r] for r in A_eq]
        b_in = b_eq[:] + [-v for v in b_eq]
        vc, _, _ = simplex_max_ineq_exact(A_in, b_in, [-v for v in c_obj])
        A_b = A_in + [[F(1 if k == j else 0) for k in range(nv)] for j in range(nv)]
        b_b = b_in + [F(2)] * nv
        vb, _, _ = simplex_max_ineq_exact(A_b, b_b, [-v for v in c_obj])
        R_c = sum(1 for m in U2 if is_p[m] and is_p[N - m])
        QQ_c = sum(1 for m in U2 if spf[m] > z and spf[N - m] > z)
        assert (R_c, QQ_c, QQ_c - R_c, -vc, -vb) == exp_t
        print(f"  [2B] N={N} cone/box2={-vc}/{-vb}")

    for N in TARGETS:
        I = range(N // 3 + 1, N - N // 3)
        zcut = isqrt(N // 4)
        U2 = [m for m in I if spf[m] > 2 and spf[N - m] > 2]
        P_m, A_m, Q_m, J_m = {}, {}, {}, {}
        for m in U2:
            ps = distinct_primes(m, spf)
            rm = sum(1 for p in ps if 2 < p <= zcut)
            qm = 1 if ps[0] > zcut else 0
            pm = int(is_p[m])
            P_m[m] = pm; A_m[m] = qm - pm; Q_m[m] = qm; J_m[m] = qm - (1 - rm)
        rng = random.Random(20261225 + N)
        g_fl = {m: 1 for m in U2}
        for m in U2:
            n = N - m
            if m < n and P_m[m] and P_m[n]:
                g_fl[m], g_fl[n] = (2, 0) if rng.random() < 0.5 else (0, 2)
            elif m == n and P_m[m]:
                g_fl[m] = 0
        def ev_b(wfn):
            R = QQ = JJ = AP2 = PA = AA = 0
            for m in U2:
                n = N - m
                w = wfn(m, n)
                if w == 0:
                    continue
                R += w * P_m[m] * P_m[n]
                QQ += w * Q_m[m] * Q_m[n]
                JJ += w * J_m[m] * J_m[n]
                AP2 += w * (A_m[m] - P_m[m]) * (A_m[n] - P_m[n])
                PA += w * (P_m[m] * A_m[n] + A_m[m] * P_m[n])
                AA += w * A_m[m] * A_m[n]
            return R, QQ - R, QQ, JJ, AP2, PA, AA
        tr = ev_b(lambda m, n: 1)
        wm = ev_b(lambda m, n: 1 - lam[m] * lam[n])
        we = ev_b(lambda m, n: (1 + P_m[m] * lam[n]) * (1 + lam[m] * P_m[n]))
        wf = ev_b(lambda m, n: g_fl[m] * g_fl[n])
        assert wm[0] == 0 and wm[2] - 2 * tr[1] == -2 * tr[6] <= 0 and wm[4] == -2 * tr[5] < 0
        assert we[0] == 0 and we[3] == tr[3] and we[4] < 0
        assert wf[0] == 0 and wf[3] == tr[3] and wf[4] < 0
        # 1D-product Selberg stopping envelope > 10x R
        D_1d = max(3, int(N ** 0.125))
        ds_sel = [d for d in range(1, D_1d + 1) if mu[d] != 0]
        G_tot = sum(1.0 / phi[d] for d in ds_sel)
        lam_sel = {d: mu[d] * (d / phi[d]) * (sum(1.0 / phi[r] for r in ds_sel if r <= D_1d // d and gcd(r, d) == 1) / G_tot) for d in ds_sel}
        s_val = [0.0] * (N + 1)
        for d, ld in lam_sel.items():
            for m in range(d, N, d):
                s_val[m] += ld
        env_sum = sum((s_val[m] ** 2) * (s_val[N - m] ** 2) for m in I)
        assert env_sum > 10.0 * tr[0]
    print("  [2B] SV-67/68 Box-2: Exact LP (488/502/626), 0-err [J,J] on w_evil/f_flip, & >10x Selberg stopping envelope verified.")

    # 2C: SP-32 Mod-N Selberg-Krein Resonance & Upgraded f_{bool,D}^{mod N}
    def bump_W(u):
        if u <= 1.0 / 3.0 or u >= 2.0 / 3.0:
            return 0.0
        t = 6.0 * (u - 0.5)
        return 0.0 if t * t >= 1.0 else exp(-1.0 / (1.0 - t * t))

    for N in (1002, 1005, 2310):
        units, chars = all_chars_mod(N)
        phiN = len(units)
        D = int(N ** 0.48)
        W = [bump_W(n / N) for n in range(N)]
        Lam = [0.0] * N
        for n in range(2, N):
            p = spf[n]
            t = n
            while t % p == 0:
                t //= p
            if t == 1:
                Lam[n] = log(p)
        LamD = [0.0] * N; LamGY2 = [0.0] * N; LamGY3 = [0.0] * N
        logD = log(D)
        for d in range(1, D + 1):
            if mu[d] != 0 and gcd(d, N) == 1:
                td = log(D / d) / logD
                for n in range(d, N, d):
                    LamD[n] += mu[d] * logD * td
                    LamGY2[n] += mu[d] * logD * (td ** 2)
                    LamGY3[n] += mu[d] * logD * (td ** 3)
        G_t = sum(Lam[n] * Lam[N - n] * W[n] * W[N - n] for n in units)
        M_D = sum((2.0 * Lam[n] * LamD[N - n] - LamD[n] * LamD[N - n]) * W[n] * W[N - n] for n in units)
        E_sel = sum(((Lam[n] - LamD[n]) * W[n]) ** 2 for n in units)
        E_gy2 = sum(((Lam[n] - LamGY2[n]) * W[n]) ** 2 for n in units)
        E_gy3 = sum(((Lam[n] - LamGY3[n]) * W[n]) ** 2 for n in units)
        assert E_sel < E_gy2 < E_gy3
        rng = random.Random(20261225 + N)
        Lam_fl = list(Lam)
        for n in units:
            m = N - n
            if n < m and Lam[n] > 0.0 and Lam[m] > 0.0:
                Lam_fl[n], Lam_fl[m] = (Lam[n] + Lam[m], 0.0) if rng.random() < 0.5 else (0.0, Lam[n] + Lam[m])
            elif n == m:
                Lam_fl[n] = 0.0
        Ep_t = Em_t = max_Ep = max_cf = 0.0
        for par, vals in chars:
            ht = sum((Lam[n] - LamD[n]) * W[n] * vals[n] for n in units)
            hf = sum((Lam_fl[n] - LamD[n]) * W[n] * vals[n] for n in units)
            if par == 1:
                Ep_t += (abs(ht) ** 2) / phiN
                max_Ep = max(max_Ep, abs(ht - hf))
            else:
                Em_t += (abs(ht) ** 2) / phiN
            max_cf = max(max_cf, abs(ht - hf))
        assert abs((M_D + Ep_t - Em_t) - G_t) < 1e-10 and max_Ep < 1e-11 and max_cf / (math.sqrt(N) * log(N)) < 0.25

    for N, theta, do_chars in ((4014, 0.35, True), (10002, 0.40, False), (100002, 0.40, False)):
        D = int(N ** theta)
        W = [bump_W(n / N) for n in range(N)]
        LamD = [0.0] * N
        for d in range(1, D + 1):
            if mu[d] != 0 and gcd(d, N) == 1:
                c = mu[d] * log(D / d)
                for n in range(d, N, d):
                    LamD[n] += c
        u_win = [n for n in range(N // 3 + 1, N - N // 3) if gcd(n, N) == 1]
        LN = log(N)
        f_tr = {n: int(is_p[n]) for n in u_win}
        rng = random.Random(20261225 + N)
        f_b = dict(f_tr)
        deleted = 0
        for n in u_win:
            m = N - n
            if n < m and f_b[n] == 1 and f_b[m] == 1:
                f_b[n if rng.random() < 0.5 else m] = 0
                deleted += 1
            elif n == m and f_b[n] == 1:
                f_b[n] = 0
                deleted += 1
        dr = [n for n in u_win if (not is_p[n]) and spf[n] > D and (not is_p[N - n])]
        rng.shuffle(dr)
        added = 0
        for c in dr:
            if added >= deleted:
                break
            if f_b[c] == 0 and f_b[N - c] == 0:
                f_b[c] = 1
                added += 1
        assert added == deleted and sum(f_b[n] * f_b[N - n] for n in u_win) == 0
        assert max(abs(sum(f_b[n] - f_tr[n] for n in u_win if n % ell != 0)) for ell in range(2, D + 1) if is_p[ell]) == 0
        Et_u = sum(((f_tr[n] * LN - LamD[n]) * W[n]) ** 2 for n in u_win)
        Et_b = sum(((f_b[n] * LN - LamD[n]) * W[n]) ** 2 for n in u_win)
        assert 0.97 < Et_b / Et_u < 1.03
        if do_chars:
            _, ch_b = all_chars_mod(N)
            ep_b = sum(abs(sum(f_b[n] * vals[n] for n in u_win)) ** 2 for par, vals in ch_b if par == 1) / len(ch_b)
            assert abs(2.0 * ep_b - sum(f_b.values())) < 1e-9
    print("  [2C] SP-32 Krein: Selberg and GY2/GY3 energy samples, E_+ and prime-modulus principal character tests.")

    # 2D: fixed-cutoff Farkas LPs and comparison of candidate costs.
    for N in (846, 1458, 2010, 4014):
        lo, hi = N // 4 + 1, (3 * N - 1) // 4
        pts = [(m, distinct_primes(m, spf)) for m in range(lo, hi + 1) if is_p[N - m] and mu[m] != 0 and (spf[m] ** 5 > N)]
        D_cut = isqrt((3 * N) // 4)
        P_c = sum(1 for _, ps in pts if len(ps) == 1)
        T3 = [(m, ps) for m, ps in pts if len(ps) == 3]
        used, K_pack = set(), 0
        for _, ps in sorted(T3, key=lambda t: t[1]):
            if not any(p in used for p in ps):
                used.update(ps); K_pack += 1
        p_lo = int(N ** 0.2)
        while p_lo ** 5 <= N:
            p_lo += 1
        cube_hi = int(((3 * N) // 4) ** (1.0 / 3.0))
        while (cube_hi + 1) ** 3 <= (3 * N) // 4:
            cube_hi += 1
        cube_ub = 1 + sum(1 for p in range(p_lo, cube_hi + 1) if is_p[p] and N % p != 0)
        act_d = {1}
        for _, ps in T3:
            ds = [1]
            for p in ps:
                ds += [d * p for d in ds if d * p <= D_cut]
            act_d.update(ds)
        act_d = sorted(act_d)
        r = len(act_d)
        b = [P_c + len(T3)] + [0] * (r - 1)
        comp_v = set()
        for _, ps in T3:
            dset = {1}
            for p in ps:
                dset |= {d * p for d in dset if d * p <= D_cut}
            vec = tuple(1 if d in dset else 0 for d in act_d)
            for k in range(1, r):
                b[k] += vec[k]
            comp_v.add(vec)
        comp_v = sorted(comp_v)
        opt, sol, _ = simplex_max_ineq_exact([list(v) + [-x for x in v] for v in comp_v] + [[1] * (2 * r)],
                                             [0] * len(comp_v) + [1], list(b) + [-x for x in b])
        y = [sol[k] - sol[r + k] for k in range(r)]
        l1_f = sum(abs(yk) for yk in y) / y[0]
        assert (1 + K_pack) <= l1_f <= cube_ub and float(opt) < math.sqrt(N) * log(N)
        assert l1_f == {846: 2, 1458: Fraction(5, 2), 2010: 2, 4014: 3}[N]
        print(f"  [2D] N={N} fixed cutoff normalized l1={l1_f}")

    for N_chk in (60666, 100002):
        lo, hi = N_chk // 4 + 1, (3 * N_chk - 1) // 4
        W_pts = [(m, distinct_primes(m, spf)) for m in range(lo, hi + 1) if is_p[N_chk - m] and mu[m] != 0 and (spf[m] ** 5 > N_chk)]
        Dplus = isqrt((3 * N_chk) // 4)
        p_lo = int(N_chk ** 0.2)
        while p_lo ** 5 <= N_chk:
            p_lo += 1
        plist = [p for p in range(p_lo, Dplus + 1) if is_p[p] and N_chk % p != 0]
        pqs = [p * q for i, p in enumerate(plist) for q in plist[i + 1:] if p * q <= Dplus]
        cert_nu = F(0); uns_nu = Q4 = 0
        for m, ps in W_pts:
            sq = isqrt(m)
            w_le = sum(1 for p in ps if p <= sq)
            sgn = -1 if (len(ps) % 2 == 1) else 1
            cv = F(2, 3) - F(1, 3) * sgn - F(1, 3) * w_le - sum(F(1, 6) * (1 - sgn) for d in pqs if m % d == 0)
            assert cv <= (1 if len(ps) == 1 else 0)
            if len(ps) == 4:
                Q4 += 1
            nu_m = 1 + mu[m]
            cert_nu += nu_m * cv
            uns_nu += nu_m * (1 - w_le)
        assert cert_nu == -2 * Q4 <= 0 and uns_nu == -6 * Q4 <= 0

    primes_100k = [p for p in primes if p < 100000]
    crossed = False
    for exp10 in (5, 6, 7, 8, 9, 10):
        Nb = 10 ** exp10 + 2
        p_lo = int(Nb ** 0.2)
        while p_lo ** 5 <= Nb:
            p_lo += 1
        cube_hi = int(((3 * Nb) // 4) ** (1.0 / 3.0))
        while (cube_hi + 1) ** 3 <= (3 * Nb) // 4:
            cube_hi += 1
        Dplus = isqrt((3 * Nb) // 4)
        cube_ub = 1 + sum(1 for p in primes_100k if p_lo <= p <= cube_hi and Nb % p != 0)
        plist = [p for p in primes_100k if p_lo <= p <= Dplus and Nb % p != 0]
        pi2 = sum(max(0, bisect.bisect_right(plist, Dplus // p) - (i + 1)) for i, p in enumerate(plist) if p * p < Dplus)
        candD_l1 = (4.0 + pi2) / 3.0
        if candD_l1 > cube_ub:
            crossed = True
        cost = candD_l1 * math.sqrt(Nb) * log(Nb) / (C2_TWIN * Nb / (log(Nb) ** 2))
        assert cost > 20.0
        if exp10 >= 9:
            assert candD_l1 > cube_ub
            print(f"  [2D] N={Nb} candidate={candD_l1:.4f} cube bound={cube_ub} cost ratio={cost:.5f}")
    assert crossed
    print("  [2D] IP-19 fixed-cutoff samples and two certificate costs compared.")
    print(f"  Suite 2 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 3: SV-66 / SV-67 / SV-68 Empty-Label Cluster
# =============================================================================

def smooth_step(u):
    if u <= 0.0:
        return 1.0
    if u >= 1.0:
        return 0.0
    return 1.0 - (3.0 * u * u - 2.0 * u * u * u)


def phi_sv66(t, nu):
    a, b = 0.5 - 4.0 * nu, 0.5 - 3.0 * nu
    return 1.0 if t <= a else (0.0 if t >= b else smooth_step((t - a) / (b - a)))


def psi_sv66(t, nu_psi):
    if t <= nu_psi / 3.0:
        return nu_psi - t
    if t >= nu_psi:
        return 0.0
    a, h = nu_psi / 3.0, (2.0 / 3.0) * nu_psi
    s = (t - a) / h
    return h * (2 * s ** 3 - 3 * s ** 2 + 1) - h * (s ** 3 - 2 * s ** 2 + s)


def compare_flip(adv, left, right, baseline, scale, expected, label):
    """Compare a fixed kernel with explicitly replacing its prime term."""
    N = adv["N"]
    flip = adv["f_flip"]
    assert all(left[p] == right[p] == 0 for p in flip)
    # On these centers a pair containing exactly one prime has flip weight 1.
    # On prime pairs both shifted factors gain opposite signs.
    fixed = math.fsum(adv["w_2d"]("g_flip_2d", m, N-m)*left[m]*right[N-m] for m in left)/scale
    def inside(x, kernel):
        return kernel[x] + (1-flip[x] if x in flip else 0)
    internal = math.fsum(inside(m, left)*inside(N-m, right) for m in left)/scale
    assert abs(fixed-baseline) < 1e-10
    assert abs(internal-(baseline-adv["R_star"]/scale)) < 1e-10
    assert abs(internal-expected) < 1e-6
    print(f"  [{label}] N={N} R*={adv['R_star']} fixed/internal flip={fixed:.6f}/{internal:.6f}")


def run_suite3_sv66_68(tables, adv_map):
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 3: SV-66 Thin-Shell H*, SV-67 3-Channel Gram & SV-68 Zero-Mean Calib")
    print("=" * 78)
    spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables

    # 3A: SV-66 binomial inversion + H_gamma 7-prime flip + over-half rigidity + 6-Kill H*
    for m in range(0, 21):
        assert 1 + sum(((-1) ** r) * (1 - r) * math.comb(m, r) for r in range(2, m + 1)) == (1 if m <= 1 else 0)
    assert Fraction(-20) - Fraction(3, 5) * (-84) == Fraction(152, 5)  # +30.4 > 0 flip!

    for N in TARGETS:
        eps, nu, eta, nu_psi = 1.0 / 12.0, 1.0 / 48.0, 0.14, 0.10
        L = log(N)
        B = singular_series(N, primes) * N / (3.0 * L * L)
        lo, hi = N // 3 + 1, (2 * N) // 3 - 1
        # Over-half prime-witness coverage 100%
        a_max = int((1.0 / 3.0) * (N ** 0.45))
        q_min = int(N ** 0.55) + 1
        for a in range(1, a_max + 1):
            assert any(is_prime[q] for q in range(max(q_min, (N // 3) // a + 1), ((2 * N) // 3 - 1) // a + 1))

        P_band = [p for p in primes if int(N ** (0.5 - 3 * nu)) < p <= int(N ** (0.5 - 2 * nu)) and N % p != 0]
        c_comp = 1.0 / sum(1.0 / (p - 1.0) for p in P_band) if P_band else 0.0
        y_eta = N ** eta
        d_cut_phi = int(N ** (0.5 - 3 * nu))
        d_cut_cr = int(N ** (0.5 - 4.5 * nu))
        d_cut_psi = int(N ** nu_psi)
        Hstar, in_U = {}, {}
        for x in range(lo, hi + 1):
            dp = sum(md * phi_sv66(log(d) / L, nu) for d, md in squarefree_divisors(x, spf, d_cut_phi))
            cv = 0.0
            for p in P_band:
                if x % p == 0:
                    cv += sum(md * psi_sv66(log(d) / L, nu_psi) for d, md in squarefree_divisors(x // p, spf, d_cut_psi))
            cv *= c_comp
            hv = 0.0 if is_prime[x] else (dp + cv)
            rpfs = [p for p in distinct_primes(x, spf) if p > y_eta]
            cr = 0.0
            if len(rpfs) >= 2:
                subs = [(1, 0)]
                for p in rpfs:
                    subs += [(d * p, r + 1) for d, r in subs if d * p <= d_cut_cr]
                for d, r in subs:
                    if r >= 2:
                        td = log(d) / L
                        cr += (1 - r) * sum(mf * phi_sv66(td + log(f) / L, nu) for f, mf in squarefree_divisors(x // d, spf, d_cut_phi // d))
            Hstar[x] = hv + cr
            in_U[x] = (spf[x] > y_eta)
            if in_U[x] and (not is_prime[x]) and mu[x] != 0 and cv == 0.0:
                if not any((0.5 - 4.5 * nu) < log(e) / L <= 0.5 for e, _ in squarefree_divisors(x, spf, isqrt(N))):
                    omega_le = sum(1 for p in distinct_primes(x, spf) if log(p) / L <= 0.5 - 4.5 * nu)
                    assert abs(Hstar[x] - (1.0 - omega_le)) < 1e-12 and Hstar[x] <= 1e-12
        adv = adv_map[N]
        res = {k: sum(adv["w_2d"](k, m, N - m) * Hstar[m] * Hstar[N - m] for m in range(lo, hi + 1)) / B for k in ("true", "w_-", "w_+", "w_evil")}
        assert abs(res["w_evil"] - res["true"]) < 1e-12 and res["w_-"] < res["true"] - 0.3 and res["w_+"] > res["true"] + 0.3
        compare_flip(adv, Hstar, Hstar, res["true"], B,
                     {40014: -.375405, 60666: -1.028004, 200004: -.666221}[N], "3A")

    # 3B: SV-67 3-Channel Gram & Step-2 CS Gap Kill
    for N in TARGETS:
        eps, nu, nu_psi = 0.08, 0.02, 0.12
        L = log(N)
        B = singular_series(N, primes) * N / (3.0 * L * L)
        lo, hi = N // 3 + 1, (2 * N) // 3 - 1
        P_band = [p for p in primes if int(N ** 0.32) < p <= int(N ** 0.36) and N % p != 0]
        d_phi, d_psi = int(N ** (0.5 - 3 * nu)), int(N ** nu_psi)
        D_phi, A0, C_raw = {}, {}, {}
        for x in range(lo, hi + 1):
            dp = sum(md * phi_sv66(log(d) / L, nu) for d, md in squarefree_divisors(x, spf, d_phi))
            cv = sum(sum(md * psi_sv66(log(d) / L, nu_psi) for d, md in squarefree_divisors(x // p, spf, d_psi)) for p in P_band if x % p == 0)
            D_phi[x] = dp; A0[x] = dp - is_prime[x]; C_raw[x] = cv
        scale = sum(is_prime[x] for x in range(lo, hi + 1)) / sum(C_raw.values())
        C = {x: C_raw[x] * scale for x in range(lo, hi + 1)}
        U_pts = [m for m in range(lo, hi + 1) if spf[m] > 3 and spf[N - m] > 3]
        assert abs(sum(A0[m] * C[m] for m in U_pts) - sum(D_phi[m] * C[m] for m in U_pts)) < 1e-12
        a_m = c_p = x_p = 0.0
        for m in U_pts:
            n = N - m
            ap, am = 0.5 * (A0[m] + A0[n]), 0.5 * (A0[m] - A0[n])
            cp = 0.5 * (C[m] + C[n])
            a_m += am * am; c_p += cp * cp; x_p += ap * cp
        assert (x_p * x_p / c_p) / a_m < 0.35
        adv = adv_map[N]
        g_t = [sum(A0[m] * A0[N - m] for m in U_pts) / B, sum(A0[m] * C[N - m] for m in U_pts) / B, sum(C[m] * C[N - m] for m in U_pts) / B]
        g_e = [sum(adv["w_2d"]("w_evil", m, N - m) * A0[m] * A0[N - m] for m in U_pts) / B,
               sum(adv["w_2d"]("w_evil", m, N - m) * A0[m] * C[N - m] for m in U_pts) / B,
               sum(adv["w_2d"]("w_evil", m, N - m) * C[m] * C[N - m] for m in U_pts) / B]
        g_m = sum(adv["w_2d"]("w_-", m, N - m) * A0[m] * A0[N - m] for m in U_pts) / B
        assert all(abs(g_e[i] - g_t[i]) < 1e-12 for i in range(3)) and g_m < 0.15 < 0.35 < g_t[0]
        print(f"  [3B] N={N} CS ratio={(x_p*x_p/c_p)/a_m:.6f} Gram true/evil agree within 1e-12")

    # 3C: SV-68 Asymptotic Floor (28.3x short) & Real-Even Conservation + Zero-Mean Kill
    eps = 0.05
    c_eps = 1.0 + log((0.5 + eps) / (0.5 - eps))
    alpha_min = (exp(-EULER_GAMMA) / (eps / 2.0)) * (log((0.5 - eps) / (eps / 2.0)) - 1.0) + c_eps
    assert abs(alpha_min - 43.655355) < 1e-4 and (alpha_min ** 2) / (232.1 ** 2) < 0.04
    for N in TARGETS:
        L = log(N)
        lo, hi = N // 3 + 1, (2 * N) // 3 - 1
        H_len = hi - lo + 1
        B = singular_series(N, primes) * H_len / (L * L)
        z_cut = int(N ** 0.45)
        cp = [p for p in primes if 2 < p <= z_cut and N % p != 0]
        Q_mid, B1a, B1b, B2a, B2b, Q0 = cp[0:8], cp[8:11], cp[11:14], cp[14:17], cp[17:20], cp[20:26]
        U_i, Q_i, T_v, K1, K2, S_m, q0h = {}, {}, {}, {}, {}, {}, {}
        for n in range(lo, hi + 1):
            uv = 1 if spf[n] > 2 else 0
            U_i[n] = uv; Q_i[n] = 1 if spf[n] > z_cut else 0
            rc = sum(1 for p in distinct_primes(n, spf) if 2 < p <= z_cut) if uv else 0
            T_v[n] = float(uv * (1 - rc))
            K1[n] = sum(1 for p in B1a if n % p == 0) * sum(1 for p in B1b if n % p == 0)
            K2[n] = sum(1 for p in B2a if n % p == 0) * sum(1 for p in B2b if n % p == 0)
            sm = sum(1 for p in Q_mid if n % p == 0)
            S_m[n] = 1 - sm + (sm * (sm - 1)) // 2
            q0h[n] = sum(1 for p in Q0 if n % p == 0)
        sQ, sT = float(sum(Q_i.values())), sum(T_v.values())
        W_m, F_b, F_m = {}, {}, {}
        for idx, Ki in ((1, K1), (2, K2)):
            li = (sQ - sT) / float(sum(Ki[n] * U_i[n] for n in range(lo, hi + 1)))
            Wi = {n: T_v[n] + li * Ki[n] * U_i[n] for n in range(lo, hi + 1)}
            Gi = {n: Q_i[n] - Wi[n] for n in range(lo, hi + 1)}
            W_m[idx] = Wi
            F_b[idx] = {n: (1 - Ki[n]) * Gi[n] for n in range(lo, hi + 1)}
            F_m[idx] = {n: (1 - Ki[n]) * S_m[n] * Gi[n] for n in range(lo, hi + 1)}
            assert all(v >= -1e-12 for v in F_m[idx].values())
        tau0 = sum(F_m[1].values()) / sum(q0h[n] * F_m[1][n] for n in range(lo, hi + 1))
        F1z = {n: F_m[1][n] * (1.0 - tau0 * q0h[n]) for n in range(lo, hi + 1)}
        # Exact conservation |alpha_JW - alpha_F| < 1e-13
        for Fd, Wd in ((F_b[1], W_m[1]), (F_m[1], W_m[1]), (F1z, W_m[1])):
            assert abs(sum(Fd.values()) - sum(Fd[n] + Wd[n] - Q_i[n] for n in range(lo, hi + 1))) < 1e-11
        adv = adv_map[N]
        z_t = sum(F1z[m] * F_m[2][N - m] for m in range(lo, hi + 1)) / B
        z_e = sum(adv["w_2d"]("w_evil", m, N - m) * F1z[m] * F_m[2][N - m] for m in range(lo, hi + 1)) / B
        z_m = sum(adv["w_2d"]("w_-", m, N - m) * F1z[m] * F_m[2][N - m] for m in range(lo, hi + 1)) / B
        assert abs(z_e - z_t) < 1e-12 and z_m < z_t
        compare_flip(adv, F1z, F_m[2], z_t, B,
                     {40014: -1.014370, 60666: -1.295979, 200004: -2.864168}[N], "3C")
    print("  [3C] SV-68: finite calibration and zero-mean tests passed.")
    print(f"  Suite 3 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 4: Newman Contour, Buchstab-Ingham, Kloosterman R_{Q,S}, & Harper GMC
# =============================================================================

def c_ein(s, max_terms=100):
    s = complex(s)
    term = total = s
    for k in range(2, max_terms + 1):
        term = -term * s / k
        add = term / k
        total += add
        if abs(add) < 1e-15 * (1.0 + abs(total)):
            break
    return total


def c_E1(s):
    s = complex(s)
    return -EULER_GAMMA - cmath.log(s) + c_ein(s)


def exact_var_steinhaus(items, y, spf):
    norm2 = sum(w * w for _, w in items)
    if norm2 == 0.0:
        return 0.0, 0.0
    fibers = defaultdict(list)
    for a, w in items:
        if w == 0.0:
            continue
        tmp, sp, rp = a, 1, 1
        while tmp > 1:
            p = spf[tmp]
            while tmp % p == 0:
                tmp //= p
                if p <= y:
                    sp *= p
                else:
                    rp *= p
        fibers[rp].append((sp, w))
    C_uv = defaultdict(float)
    r1_mass = 0.0
    for rp, lst in fibers.items():
        if rp == 1:
            r1_mass = sum(w * w for _, w in lst)
        m_len = len(lst)
        if m_len < 2:
            continue
        if m_len <= 400:
            for i in range(m_len):
                si, wi = lst[i]
                for j in range(i + 1, m_len):
                    sj, wj = lst[j]
                    g = gcd(si, sj)
                    u, v = si // g, sj // g
                    if u < v:
                        C_uv[(u, v)] += wi * wj
                    elif v < u:
                        C_uv[(v, u)] += wi * wj
        else:
            all_semi = True
            p_to = defaultdict(list)
            for s_v, w_v in lst:
                p1 = spf[s_v]
                rem = s_v // p1
                if rem == 1 or spf[rem] != rem or p1 == rem:
                    all_semi = False
                    break
                p_to[p1].append((rem, w_v))
                p_to[rem].append((p1, w_v))
            if all_semi:
                sw2 = sum(w * w for _, w in lst)
                sw4 = sum(w ** 4 for _, w in lst)
                pt = defaultdict(list)
                for q_l in p_to.values():
                    kl = len(q_l)
                    for i in range(kl):
                        q1, w1 = q_l[i]
                        for j in range(i + 1, kl):
                            q2, w2 = q_l[j]
                            pt[(q1, q2) if q1 < q2 else (q2, q1)].append(w1 * w2)
                sh_sq = 0.0
                for key, vals in pt.items():
                    for x in vals:
                        C_uv[key] += x
                        sh_sq += x * x
                C_uv[("_u_", rp)] += (sw2 * sw2 - sw4) - 2.0 * sh_sq
            else:
                for i in range(m_len):
                    si, wi = lst[i]
                    for j in range(i + 1, m_len):
                        sj, wj = lst[j]
                        g = gcd(si, sj)
                        u, v = si // g, sj // g
                        if u < v:
                            C_uv[(u, v)] += wi * wj
                        elif v < u:
                            C_uv[(v, u)] += wi * wj
    tot_sq = sum(val if isinstance(k[0], str) else 2.0 * val * val for k, val in C_uv.items())
    return tot_sq / (norm2 * norm2), r1_mass / norm2


def mc_harper_khintchine(items, y, spf, n_trials=600, seed=20261225):
    rng = random.Random(seed)
    norm2 = sum(w * w for _, w in items)
    fibers = defaultdict(list)
    p_idx = {}
    for a, w in items:
        if w == 0.0:
            continue
        tmp, sp, rp = a, [], 1
        while tmp > 1:
            p = spf[tmp]
            while tmp % p == 0:
                tmp //= p
                if p <= y:
                    idx = p_idx.get(p)
                    if idx is None:
                        idx = len(p_idx)
                        p_idx[p] = idx
                    sp.append(idx)
                else:
                    rp *= p
        fibers[rp].append((tuple(sp), w))
    det = 0.0
    ap, ag = [], []
    for lst in fibers.values():
        if len(lst) == 1:
            det += lst[0][1] ** 2
        elif all(len(sp) == 2 for sp, _ in lst):
            ap.append([(sp[0], sp[1], w) for sp, w in lst])
        else:
            ag.append(lst)
    det /= norm2
    if not ap and not ag:
        return math.sqrt(det), det
    n_p, two_pi = len(p_idx), 2.0 * pi
    cos, sin, sqrt, rand = math.cos, math.sin, math.sqrt, rng.random
    k1 = 0.0
    for _ in range(n_trials):
        angs = [two_pi * rand() for _ in range(n_p)]
        tot = 0.0
        for lst in ap:
            sr = si = 0.0
            for i1, i2, w in lst:
                th = angs[i1] + angs[i2]
                sr += w * cos(th); si += w * sin(th)
            tot += sr * sr + si * si
        for lst in ag:
            sr = si = 0.0
            for sp, w in lst:
                th = sum(angs[i] for i in sp)
                sr += w * cos(th); si += w * sin(th)
            tot += sr * sr + si * si
        k1 += sqrt(det + tot / norm2)
    return k1 / n_trials, det


def run_suite4_analytic4(tables, adv_map):
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 4: Newman Contour, Buchstab-Ingham, Kloosterman R_{Q,S}, & Harper GMC")
    print("=" * 78)
    spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables
    ctx0 = adv_map[40014]

    # 4A: squarefree reflection and its radical correction, on the actual windows.
    for n in TARGETS:
        for m in adv_map[n]["A_N"]:
            divs = squarefree_divisors(m, spf)
            for x in (1, isqrt(m), m):
                lhs = lam[m]*sum(sign for d, sign in divs if d <= x)
                rhs = -lam[m//rad[m]]*sum(sign for d, sign in divs if d*x < rad[m])
                assert lhs == rhs
                if (n, m, x) == (40014, 26675, 1):
                    assert lhs == 1 and -sum(sign for d, sign in divs if d*x < m) == 0
    assert 26675 in ctx0["A_N"] and 26675 == 5**2 * 11 * 97
    sqf_m = [m for m in ctx0["A_N"] if mu[m] != 0]
    for m in sqf_m[:250]:
        divs = squarefree_divisors(m, spf)
        for frac in (0.2, 0.5, 0.8):
            x = max(1, min(m - 1, int(m ** frac)))
            assert lam[m] * sum(s for d, s in divs if d <= x) == -sum(s for d, s in divs if d * x < m)
    p_cache0 = {m: distinct_primes(m, spf) for m in ctx0["I_cop"]}
    L0, norm0 = ctx0["L"], ctx0["S"] * len(ctx0["A_N"])
    for z in (2.0 + 0j, -1.0 + 0j, -1.0 + 3.0j):
        s = z / L0
        lhs = sum(lam[m] * math.prod(1.0 - cmath.exp(-s * log(p)) for p in p_cache0[m]) for m in ctx0["A_N"]) / (s * norm0)
        rhs = sum(lam[m // rad[m]] * cmath.exp(-s * log(rad[m])) * math.prod(1.0 - cmath.exp(s * log(p)) for p in p_cache0[m]) for m in ctx0["A_N"]) / (s * norm0)
        assert abs(lhs - rhs) < 1e-12

    def eval_Q1(z, items, nrm, L, pc):
        if abs(z) < 1e-13:
            return sum(w * log(pc[m][0]) for m, w in items if len(pc[m]) == 1) / nrm
        s = z / L
        return sum(w * math.prod(1.0 - cmath.exp(-s * log(p)) for p in pc[m]) for m, w in items) / (s * nrm)

    # Numerical contour and sampled winding only. Separate integer disk certificates cover nine functions.
    for label, items, nrm in (
        ("true", [(m, 1.0) for m in ctx0["A_N"]], norm0),
        ("f_flip", [(40014 - p, ctx0["f_flip"][p]) for p in ctx0["P_I"]], norm0),
        ("S_alpha", [(40014 - a, 1.0) for a in ctx0["S_alpha_set"]], ctx0["S"] * len(ctx0["S_alpha_set"])),
    ):
        q0 = eval_Q1(0.0, items, nrm, L0, p_cache0).real
        I_r = I_l = 0.0j
        R_nk, th_nk, Mq = 2.5, 0.5, 40
        dphi = pi / Mq
        for j in range(Mq):
            zr = R_nk * cmath.exp(1j * (-0.5 * pi + (j + 0.5) * dphi))
            zl = R_nk * cmath.exp(1j * (0.5 * pi + (j + 0.5) * dphi))
            I_r += eval_Q1(zr, items, nrm, L0, p_cache0) * cmath.exp(th_nk * zr) * (1.0 / zr + zr / (R_nk * R_nk)) * (1j * zr) * dphi
            I_l += eval_Q1(zl, items, nrm, L0, p_cache0) * cmath.exp(th_nk * zl) * (1.0 / zl + zl / (R_nk * R_nk)) * (1j * zl) * dphi
        assert abs(((I_r + I_l) / (2j * pi)).real - q0) < 1e-11
        assert sum(w for _, w in items) * L0 / nrm > 3.0
        vals = [eval_Q1(5.0 * cmath.exp(2j * pi * k / 72), items, nrm, L0, p_cache0) for k in range(72)]
        wind = sum(cmath.phase(vals[(k + 1) % 72] / vals[k]) for k in range(72))
        assert round(wind / (2.0 * pi)) == 0
    print("  [4A] N=40014: 72-node winding samples=0. See the separate integer disk checks.")
    # Euler normalization for z=-1. Use an integral tail for zeta(x), and
    # 1-1/((p-1)*(p**x-1)) for the factors of H beyond the cutoff.
    for N in TARGETS:
        ctx = adv_map[N]
        L, S, M = ctx["L"], ctx["S"], 200004
        s = -1/L
        x = 1+s
        zhi = math.fsum(j**(-x) for j in range(1, M+1))-M**(1-x)/(1-x)
        zlo = zhi-M**(-x)
        Hhi = math.prod((1-p**(-s)/(p-1) if N%p else 1)/(1-p**(-x)) for p in primes if p<=M)
        Hlo = Hhi*(1-4*M**(-x)/x)
        assert 0 < Hlo < Hhi and zlo < zhi < 0
        scales = (S*s*zhi/Hhi, S*s*zlo/Hlo)
        assert 0 < scales[1]-scales[0] < 1e-4
        print(f"  [4A] N={N} Euler factor S/E approx [{scales[0]:.8f},{scales[1]:.8f}]")
        pc = {m: distinct_primes(m, spf) for m in ctx["I_cop"]}
        expected = {40014: (1.07, -.69, 1.07, 1.08), 60666: (1.04, -.86, 1.03, 1.12),
                    200004: (.99, -.83, .99, 1.08)}
        sample = [("true", [(m, 1) for m in ctx["A_N"]]),
                  ("w-", [(m, 1+lam[m]) for m in ctx["A_N"]]),
                  ("flip", [(N-p, ctx["f_flip"][p]) for p in ctx["P_I"]]),
                  ("S_alpha", [(N-a, 1) for a in sorted(ctx["S_alpha_set"])])]
        for (tag, items), target in zip(sample, expected[N], strict=True):
            raw = eval_Q1(-1, items, S*len(items), L, pc).real
            a, b = sorted(raw*t for t in scales)
            assert max(abs(a-target), abs(b-target)) < .005
            print(f"    {tag}: raw={raw:.8f}, normalized approx [{a:.7f},{b:.7f}]")

    # 4B: Buchstab parity identity, Ramanujan-Soldner real zero -ln(mu_RS), & 1D/2D Ingham
    steps = 1200
    h = 1.0 / steps
    n_pts = 6 * steps + 1
    om, rh, wo, we = [0.0] * n_pts, [0.0] * n_pts, [0.0] * n_pts, [0.0] * n_pts
    for i in range(n_pts):
        u = i * h
        if u <= 1.0 + 1e-12:
            rh[i] = 1.0
        if 1.0 - 1e-12 <= u <= 2.0 + 1e-12 and i > 0:
            om[i] = wo[i] = 1.0 / u
    for i in range(steps + 1, n_pts):
        rh[i] = rh[i - 1] + 0.5 * h * (-rh[i - 1 - steps] / ((i - 1) * h) - rh[i - steps] / (i * h))
    for i in range(2 * steps + 1, n_pts):
        u, up = i * h, (i - 1) * h
        om[i] = (up * om[i - 1] + 0.5 * h * (om[i - 1 - steps] + om[i - steps])) / u
        wo[i] = (up * wo[i - 1] + 0.5 * h * (we[i - 1 - steps] + we[i - steps])) / u
        we[i] = (up * we[i - 1] + 0.5 * h * (wo[i - 1 - steps] + wo[i - steps])) / u
    assert max(abs(i * h * (wo[i] - we[i]) - rh[i - steps]) for i in range(steps, n_pts)) < 2e-5

    # Exact Ramanujan-Soldner zero s_0 = -ln(mu_RS) of e^{-gamma} e^{Ein(s)} + s = 0
    eg = exp(-EULER_GAMMA)
    s0 = -0.37 + 0j
    for _ in range(40):
        es = cmath.exp(c_ein(s0))
        f = eg * es + s0
        fp = eg * es * ((1.0 - cmath.exp(-s0)) / s0) + 1.0
        s0 -= f / fp
    assert abs(exp(-s0.real) - 1.451369234883381) < 1e-10
    # 1D/2D Ingham-Fejer^2 across TARGETS
    def K_f2(x):
        ax = 3.0 * x
        return 1.0 if abs(ax) < 1e-12 else (math.sin(ax) / ax) ** 4
    for N in TARGETS:
        ctx = adv_map[N]
        L, U_N = ctx["L"], ctx["S"] * N / (3.0 * ctx["L"] ** 2)
        u_c = L / log(N / 2.0)
        u_m = {m: L / log(spf[m]) for m in ctx["I_cop"]}
        assert max(u_m[m] for m in ctx["G_N"]) < 1.15 and min(u_m[m] for m in ctx["A_N"] if not is_prime[m]) > 2.05
        ing_wm = sum((1.0 + lam[m]) * exp(-(u_m[m] - u_c)) * K_f2(u_m[m] - u_c) for m in ctx["A_N"]) / U_N
        ing_fl = sum(ctx["f_flip"][p] * exp(-(u_m[N - p] - u_c)) * K_f2(u_m[N - p] - u_c) for p in ctx["P_I"]) / U_N
        ing_sa = sum(exp(-(u_m[N - a] - u_c)) * K_f2(u_m[N - a] - u_c) for a in ctx["S_alpha_set"]) / U_N
        ing_true = sum(exp(-(u_m[m]-u_c))*K_f2(u_m[m]-u_c) for m in ctx["A_N"])/U_N
        assert 0 < ing_wm < 0.001 and ing_fl > 0.90 and ing_sa > 0.90
        print(f"  [4B] N={N} Ingham true/w-/flip/S_alpha={ing_true:.6f}/{ing_wm:.7f}/{ing_fl:.6f}/{ing_sa:.6f}")
    print(f"  [4B] Buchstab numerical check, Ramanujan-Soldner real root s_0={s0.real:.10f}")

    # 4C: reciprocity on the tested prime-factor bands.
    for m in ctx0["I_cop"][:150]:
        n = 40014 - m
        for q in distinct_primes(m, spf):
            for s in distinct_primes(n, spf):
                if q != s:
                    assert ((m // q) - 40014 * pow(q, -1, s)) % s == 0
    for N in TARGETS:
        ctx = adv_map[N]
        lo, hi = ctx["lo"], ctx["hi"]
        q_lo = int(round(2.33 * math.sqrt(N)))
        q_hi = int(round(1.35 * q_lo))
        assert 3*q_hi < N
        Q_p = [p for p in primes if q_lo <= p < q_hi and N % p != 0]
        m_to_q = {}
        for q in Q_p:
            for m in range(((lo + q - 1) // q) * q, hi + 1, q):
                if gcd(m, N) == 1:
                    m_to_q[m] = q
        act = []
        for m, q in m_to_q.items():
            s = m_to_q.get(N - m)
            if s is not None and q != s:
                assert not is_prime[m] and not is_prime[N - m]  # 100% CC-support!
                act.append((m, N - m, cmath.exp(2j * pi * (((N * pow(q, -1, s)) % s) / s))))
        res = {nm: sum(ctx["w_2d"](nm, m, n) * ph for m, n, ph in act).real
               for nm in ("true", "w_-", "w_evil", "g_flip_2d", "f_bool_2d", "S_alpha_2d")}
        for nm in ("w_evil", "g_flip_2d", "f_bool_2d", "S_alpha_2d"):
            assert abs(res[nm] - res["true"]) == 0.0
        ip21 = ((hi - lo + 1) * sum(cmath.exp(2j * pi * (((N * pow(q, -1, s)) % s) / s)) / (q * s) for q in Q_p for s in Q_p if q != s)).real
        assert res["true"] / len(act) > 0.85 and abs(ip21) / len(act) < 0.15
        assert len(act) == {40014: 10, 60666: 10, 200004: 34}[N]
        print(f"  [4C] N={N} active CC pairs={len(act)} real true/IP21={res['true']:.5f}/{ip21:.5f}")
    # Step-2 SV-61 refutation on N=40014
    z6 = int(40014 ** (1.0 / 6.0))
    E_set = [m for m in ctx0["I_cop"] if spf[m] > z6 and spf[40014 - m] > z6]
    assert sum(ctx0["w_2d"]("g_flip_2d", m, 40014 - m) for m in E_set if is_prime[m] and is_prime[40014 - m]) == 0.0
    assert sum(abs(1.0 - ctx0["w_2d"]("g_flip_2d", m, 40014 - m)) for m in E_set if not is_prime[m]) == 0.0
    print("  [4C] Four weights agree on tested composite supports; N=40014 PP deletion checked.")

    # 4D: Harper Conditional Variance, f_flip L^2-inflation, & Step-2 GMC Reversal
    alpha_th = 1.0 / (1.0 + log(2.0))
    rat = alpha_th / (1.0 - alpha_th)
    k1_th = math.sqrt(alpha_th) + math.sqrt(1.0 - alpha_th) * exp(rat) * 0.5 * math.sqrt(pi) * math.erfc(math.sqrt(rat))
    assert abs(k1_th - 0.983020) < 2e-6
    for N in TARGETS:
        ctx = adv_map[N]
        y_c = N // 3
        r13 = lambda m: (mu[m] != 0 and spf[m] ** 3 > m)
        v_t, r1_t = exact_var_steinhaus([(m, 1.0) for m in ctx["A_N"] if r13(m)], y_c, spf)
        v_m, _ = exact_var_steinhaus([(m, 1.0 + lam[m]) for m in ctx["A_N"] if r13(m)], y_c, spf)
        v_fl, r1_fl = exact_var_steinhaus([(N - p, ctx["f_flip"][p]) for p in ctx["P_I"] if r13(N - p)], y_c, spf)
        v_sa, r1_sa = exact_var_steinhaus([(N - a, 1.0) for a in ctx["S_alpha_set"] if r13(N - a)], y_c, spf)
        assert v_m >= 0.99 and (1.0 - r1_fl) > 0.70 and v_fl < 0.10 and v_sa < 0.25
        # Empty r=1 only after r13. Count the entire smooth fiber separately.
        smooth = {m for m in ctx["A_N"] if 3*max(distinct_primes(m, spf))**2 <= N}
        assert len(smooth) == {40014: 164, 60666: 324, 200004: 813}[N]
        assert not any(r13(m) for m in smooth)
        if N == 60666:
            assert 40369 in smooth and factor_list(40369, spf) == [7, 73, 79]
        assert sum(1 for m in ctx["A_N"] if r13(m) and (not is_prime[m]) and (m // spf[m]) <= isqrt(N // 3)) == 0
        # Step-2 GMC reversal at y = exp(sqrt(L))
        y_s2 = int(exp(ctx["L"] ** 0.5))
        frac_gt1 = sum(1 for m in ctx["A_N"] if max(distinct_primes(m, spf)) > y_s2) / len(ctx["A_N"])
        v_s2, _ = exact_var_steinhaus([(m, 1.0) for m in ctx["A_N"]], y_s2, spf)
        k1_s2, _ = mc_harper_khintchine([(m, 1.0) for m in ctx["A_N"]], y_s2, spf, n_trials=400, seed=999 + N)
        assert frac_gt1 > 0.95 and v_s2 < 0.02 and k1_s2 > 0.99
        print(f"  [4D] N={N} r=1 full/r13={len(smooth)}/0, MC K1={k1_s2:.8f} (400 trials, seed={999+N})")
    print(f"  Suite 4 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 5: Real Kernels, Carmichael-Korselt, Reciprocity/CRT, Gowers/Entropy/IG
# =============================================================================

def symmetric_eigs_jacobi(A):
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(120 * n * n):
        p, q, mv = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > mv:
                    mv = abs(M[i][j]); p, q = i, j
        if mv < 1e-13:
            break
        diff = M[q][q] - M[p][p]
        if abs(M[p][q]) < abs(diff) * 1e-36:
            t = M[p][q] / diff
        else:
            ph = diff / (2.0 * M[p][q])
            t = 1.0 / (abs(ph) + math.sqrt(ph * ph + 1.0))
            if ph < 0.0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau_j = s / (1.0 + c)
        h = t * M[p][q]
        M[p][p] -= h; M[q][q] += h; M[p][q] = M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                g, k = M[r][p], M[r][q]
                M[r][p] = M[p][r] = g - s * (k + g * tau_j)
                M[r][q] = M[q][r] = k + s * (g - k * tau_j)
    return sorted(M[i][i] for i in range(n))


def run_suite5_final_batch(tables, adv_map):
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 5: Real Kernels, Carmichael-Korselt, Reciprocity/CRT & Gowers/Entropy/IG")
    print("=" * 78)
    spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables
    F = Fraction

    # 5A: Real Kernels (1A IP-23 double-zero, 1B presieved, 1C SV-64 circle cosine)
    int02 = (F(552, 3) * 8 - F(220, 4) * 16 + F(30, 5) * 32 - F(5, 6) * 64) / 3840
    c_bern = [F(1536), F(8192, 5), F(6912, 5), F(1008), F(3136, 5), F(384)]
    int24 = F(2, 7680) * sum(c_bern) / 6
    int46 = (F(64, 6) + F(44 * 16, 4)) / 7680
    assert 2 * (int02 + int24 + int46) == F(1)
    assert (552 * 2 - 110 * 4 + 10 * 8 - F(5, 4) * 16) / 3840 == F(181, 960)

    a_star = pi / log(3.0)
    def K_dz6(x):
        if x == 0.0:
            return 1.0
        ax = a_star * x
        return (1.0 - (11.0 / 5.0) * ax * ax) * ((math.sin(ax) / ax) ** 6)
    def cofactor_terms(v):
        lv = log(v)
        return [((e * log(q)) / lv, lv - log(q)) for q, e in prime_factor_powers(v, spf)]

    for N in TARGETS:
        adv = adv_map[N]
        I_cop, w_2d = adv["I_cop"], adv["w_2d"]
        ct = {m: cofactor_terms(m) for m in I_cop}
        # Exact w_evil Z_N(1.7) identity
        t_chk = 1.7
        def F_t(v):
            return 1.0 + 0j if is_prime[v] else sum(w * cmath.exp(1j * t_chk * x) for w, x in ct[v])
        Zt = Ze = sl = 0.0j
        for m in I_cop:
            n = N - m
            Fm, Fn = F_t(m), F_t(n)
            Zt += Fm * Fn
            Ze += w_2d("w_evil", m, n) * Fm * Fn
            if is_prime[m]:
                sl += lam[n] * Fn
        error = abs(Ze - (Zt + 2.0 * sl + adv["R_star"]))
        assert error < 1e-9
        # D_N^(a_*) on true, w_-, w_evil, g_flip
        d_t = d_m = d_e = d_g = 0.0
        for m in I_cop:
            n = N - m
            kv = 1.0 if (is_prime[m] and is_prime[n]) else sum(wm * wn * K_dz6(xm + xn) for wm, xm in ct[m] for wn, xn in ct[n])
            d_t += kv
            d_m += w_2d("w_-", m, n) * kv
            d_e += w_2d("w_evil", m, n) * kv
            d_g += w_2d("g_flip_2d", m, n) * kv
        assert d_t <= adv["R_star"] + 1e-9 and d_m <= 1e-9 and d_e <= 1e-9 and abs(d_g - (d_t - adv["R_star"])) < 1e-9
        # 1C K_2 short-prime D_le <= 0 & exact 0-err f_flip
        z6 = N ** (1.0 / 6.0)
        v_t = v_le = v_wm = v_fl = v_sa = 0.0
        def ev_k2(m):
            if is_prime[m]:
                return 1.0, 0.0
            lm, sq = log(m), math.sqrt(m)
            tot = dle = 0.0
            for q, e in prime_factor_powers(m, spf):
                u = log(q) / lm
                v = ((e * log(q)) / lm) * (0.5 * math.cos(2 * pi * u) + 0.5 * math.cos(4 * pi * u))
                tot += v
                if q <= sq:
                    dle += v
            return tot, dle
        for p in adv["P_I"]:
            m = N - p
            if spf[m] > z6:
                tot, dle = ev_k2(m)
                v_t += tot; v_le += dle; v_wm += (1.0 + lam[m]) * tot; v_fl += adv["f_flip"][p] * tot
        v_sa = sum(ev_k2(N - a)[0] for a in adv["S_alpha_set"] if spf[N - a] > z6)
        assert v_le <= 1e-12 and v_wm <= 1e-9 and abs(v_fl - v_t) < 1e-11 and v_sa > 0.80 * v_t
        print(f"  [5A] N={N} residual={error:.2e} D_le={v_le:.5f} flip error={abs(v_fl-v_t):.3g}")
    assert min(math.cos((2 * pi / log(200004)) * log(p)) for p in adv_map[200004]["P_I"]) > 0.80
    print("  [5A] Family 1 (IP-23/SV-64): g_6 exact, w_evil Z_N identity (<1e-9), K2 D_le<=0, & micro-freq triviality verified.")

    # 5B: Family 2 (Carmichael-Euler 2A & Korselt-Euler 2B)
    for m in range(9, 20001, 2):
        if omega[m] == 2 and Omega[m] == 2:
            assert gcd(m - 1, car[m]) == phi[m] // car[m]
    semi_all = semi_all2 = semi_r = semi_r2 = 0
    for m in range(10001, 80001, 2):
        if omega[m] == 2 and Omega[m] == 2:
            semi_all += 1; eq2 = (phi[m] // car[m] == 2)
            semi_all2 += eq2
            if spf[m] > 30:
                semi_r += 1; semi_r2 += eq2
    assert abs(semi_r2 / semi_r - 0.75 * C2_TWIN) < 0.03 and (semi_all2 / semi_all) > 0.75 * C2_TWIN
    # Non-principal character peak identity at ell = 11 on N = 40014
    dlog11, cur = {}, 1
    for k in range(10):
        dlog11[cur] = k; cur = (cur * 2) % 11
    X5 = [40014 - p for p in adv_map[40014]["P_I"] if spf[40014 - p] > 40014 ** 0.2]
    r_1_11 = sum(1 for m in X5 if is_prime[m] and m % 11 == 1)
    for a in range(1, 10):
        lg = lp = cd = 0.0j
        for m in X5:
            if m % 11 == 0:
                continue
            ch = cmath.exp(2j * pi * a * dlog11[m % 11] / 10)
            gm = 0 if any(q % 11 == 1 for q, _ in prime_factor_powers(m, spf)) else 1
            lg += ch * gm; lp += ch
            if not is_prime[m] and gm == 0:
                cd += ch
        assert abs((lg - lp) - (-r_1_11 - cd)) < 1e-11
    for N, (L_lo, L_hi) in ((40014, (10, 100)), (60666, (10, 100)), (200004, (15, 225))):
        adv = adv_map[N]
        z5 = N ** 0.2
        # 2A small-s iota_2^{-0.4} killed by w_-=w_evil; exact 0-err f_flip
        thr = 2.0 ** (-0.4)
        def i2s(m):
            if omega[m] <= 1:
                return 1.0
            v2s = [v2(q - 1) for q, _ in prime_factor_powers(m, spf)]
            return 2.0 ** (-0.4 * (sum(v2s) - max(v2s)))
        ex_t = sum(i2s(N - p) - thr for p in adv["P_I"] if mu[N - p] != 0 and spf[N - p] > z5)
        ex_m = sum((1.0 + lam[N - p]) * (i2s(N - p) - thr) for p in adv["P_I"] if mu[N - p] != 0 and spf[N - p] > z5)
        ex_f = sum(adv["f_flip"][p] * (i2s(N - p) - thr) for p in adv["P_I"] if mu[N - p] != 0 and spf[N - p] > z5)
        assert ex_m <= 1e-9 and abs(ex_f - ex_t) < 1e-11
        # 2B Korselt survival drop replicated by f_flip & S_alpha
        L_p = [ell for ell in primes if L_lo < ell <= L_hi]
        Kc, Mc = {}, {}
        for m in adv["I_cop"]:
            if spf[m] <= z5:
                continue
            gcm = gcd(m - 1, car[m])
            Kc[m] = sum(1 for ell in L_p if (m - 1) % ell == 0 and gcm % ell == 0)
            Mc[m] = sum(1 for ell in L_p if (m - 1) % ell == 0)
        def surv(sw):
            ks = sum(wt * Kc[N - a] for a, wt in sw if (N - a) in Kc)
            ms = sum(wt * Mc[N - a] for a, wt in sw if (N - a) in Mc)
            return 1.0 - ks / ms
        assert surv([(p, 1.0 + lam[N - p]) for p in adv["P_I"]]) > 0.94
        assert surv([(p, 1.0) for p in adv["P_I"]]) < 0.75
        assert surv([(p, adv["f_flip"][p]) for p in adv["P_I"]]) < 0.75
        assert surv([(a, 1.0) for a in adv["S_alpha_set"]]) < 0.75
        values = [surv([(p, 1.0) for p in adv["P_I"]]),
                  surv([(p, 1.0+lam[N-p]) for p in adv["P_I"]]),
                  surv([(p, adv["f_flip"][p]) for p in adv["P_I"]]),
                  surv([(p, 1.0) for p in adv["S_alpha_set"]])]
        print(f"  [5B] N={N} iota2^(-.4) w-={ex_m:.4f} Korselt survival=" +
              "/".join(f"{v:.6f}" for v in values))

    # 5C: Family 3 (AL-25/35 Reciprocity & CRT Idempotent 3B)
    def eval_idem(m, N, trunc_R=None):
        pp = prime_factor_powers(m, spf)
        if len(pp) <= 1:
            return 0.0j, 0.0j
        facs = [q ** e for q, e in pp]
        r = len(facs)
        I1 = I2 = 0.0j
        for mask in range(1, (1 << r) - 1):
            d = 1
            for bit in range(r):
                if (mask >> bit) & 1:
                    d *= facs[bit]
            if trunc_R is not None and d > trunc_R:
                continue
            k = m // d
            z1 = cmath.exp(2j * pi * (((N * pow(d, -1, k)) % k) / k))
            I1 += z1; I2 += z1 * z1
        return I1, I2

    for N in TARGETS:
        adv = adv_map[N]
        z3, z5 = N ** (1.0 / 3.0), N ** 0.2
        def ev_L2(sw):
            tot = lo_s = hi_s = gc = ss = 0.0
            for a, wt in sw:
                if a % 4 != 1 or jacobi(N, a) != -1:
                    continue
                m = N - a
                if mu[m] == 0 or spf[m] <= z3:
                    continue
                sq = math.sqrt(m)
                sm = 0.0
                for ell in distinct_primes(m, spf):
                    v = -jacobi(N, ell)
                    sm += v
                    if ell <= sq:
                        lo_s += wt * v
                    else:
                        hi_s += wt * v
                tot += wt * sm
                if is_prime[m]:
                    gc += wt
                elif omega[m] == 2:
                    ss += wt * abs(sm)
            return tot, lo_s, hi_s, gc, ss
        tt, tl, _, gt, tsem = ev_L2([(p, 1.0) for p in adv["P_I"]])
        wmt, wml, wmh, _, _ = ev_L2([(p, 1.0 + lam[N - p]) for p in adv["P_I"]])
        flt, _, _, _, _ = ev_L2([(p, adv["f_flip"][p]) for p in adv["P_I"]])
        sat, _, _, _, sasem = ev_L2([(a, 1.0) for a in adv["S_alpha_set"]])
        assert abs(tt - gt) < 1e-12 and tsem == 0.0 and abs(wmt) < 1e-12
        assert abs(wml - 2.0 * tl) < 1e-12 and abs(wmh + 2.0 * tl) < 1e-12
        assert sasem == 0.0 and sat > 0.70 * tt
        if N % 4 == 2:
            assert abs(flt - tt) < 1e-12

        # 3B CRT Idempotent E_2 >= 7/4, negative linear minorant, 100% trunc collapse, 0-err 2D CC
        Rt = int(N ** 0.35)
        E2 = {}
        min_s = 1e9
        for m in adv["I_cop"]:
            if mu[m] == 0 or spf[m] <= z5:
                continue
            I1, I2 = eval_idem(m, N)
            e2 = abs(I1) ** 2 + abs(I2) ** 2
            E2[m] = e2
            if omega[m] == 2:
                min_s = min(min_s, e2)
                if spf[m] > Rt:
                    i1t, i2t = eval_idem(m, N, trunc_R=Rt)
                    assert i1t == 0j and i2t == 0j
        assert min_s >= 1.75 - 1e-12
        lm_T = sum(1.0 - (4.0 / 7.0) * E2[N - p] for p in adv["P_I"] if (N - p) in E2)
        s0_T = sum(1.0 for p in adv["P_I"] if (N - p) in E2 and E2[N - p] < 1.74)
        s0_wm = sum(1.0 + lam[N - p] for p in adv["P_I"] if (N - p) in E2 and E2[N - p] < 1.74)
        s0_fl = sum(adv["f_flip"][p] for p in adv["P_I"] if (N - p) in E2 and E2[N - p] < 1.74)
        s0_sa = sum(1.0 for a in adv["S_alpha_set"] if (N - a) in E2 and E2[N - a] < 1.74)
        assert lm_T < 0.0 and s0_wm <= 4.0 and abs(s0_fl - s0_T) < 1e-11 and s0_sa > 0.80 * s0_T
        print(f"  [5C] N={N} S0={s0_T:g}/{s0_wm:g}/{s0_fl:g}/{s0_sa:g}")
    # 3B 2D 100% CC check at N = 40014
    adv0 = adv_map[40014]
    I1m = {m: (0j if omega[m] <= 1 else eval_idem(m, 40014)[0]) for m in adv0["I_cop"]}
    cT = sum(I1m[m] * I1m[40014 - m].conjugate() for m in adv0["I_cop"])
    cE = sum(adv0["w_2d"]("w_evil", m, 40014 - m) * I1m[m] * I1m[40014 - m].conjugate() for m in adv0["I_cop"])
    cF = sum(adv0["w_2d"]("g_flip_2d", m, 40014 - m) * I1m[m] * I1m[40014 - m].conjugate() for m in adv0["I_cop"])
    assert abs(cE - cT) == 0.0 and abs(cF - cT) == 0.0
    print("  [5C] 2D composite-support comparison at N=40014 only: exact agreement.")

    # 5D: Family 4 (4A Gowers, 4B CRT Entropy, 4C Info-Geom Q_AA Invariance)
    H_blk, gamma_16 = 300, 1.0 / log(5.0)
    block_cfg = {40014: ([7, 11], 3), 60666: ([7, 11, 13], 3), 200004: ([11, 13, 17], 3)}
    for N in TARGETS:
        adv = adv_map[N]
        lo, hi = adv["lo"], adv["hi"]
        z6 = N ** (1.0 / 6.0)
        E_16 = [m for m in adv["I_cop"] if is_prime[m] or (omega[m] == 2 and Omega[m] == 2 and spf[m] > z6)]
        E_set = set(E_16)
        core = [m for m in E_16 if (N - m) in E_set]
        S_eta, _ = build_boolean_S_on_rough(N, E_16, adv["P_I_set"])

        # 4A Gowers sign-lock (w_- <= 0, w_+ >= 0, both inflate off/norm) & S_eta shifted ~0
        n_b = (hi - lo + 1 + H_blk - 1) // H_blk
        gowers = {}
        for nm in ("true", "w_-", "w_+", "w_evil", "S_eta"):
            blk = [0.0] * n_b
            diag = ws = 0.0
            for m in core:
                n = N - m
                if nm == "S_eta":
                    v = (1.0 if m in S_eta else -gamma_16) * (1.0 if n in S_eta else -gamma_16)
                    wt = 1.0
                else:
                    wt = adv["w_2d"](nm, m, n)
                    v = wt * (1.0 if is_prime[m] else -gamma_16) * (1.0 if is_prime[n] else -gamma_16)
                if nm == "w_-":
                    assert v <= 1e-12
                elif nm == "w_+":
                    assert v >= -1e-12
                blk[(m - lo) // H_blk] += v; diag += v * v; ws += wt
            offn = (sum(s * s for s in blk) - diag) / (0.5 * ws * ws / n_b)
            gowers[nm] = offn
            if nm != "true":
                assert offn > 0.10
        assert abs(gowers["true"]) < .01
        sh_offs = []
        for delta in (-6, -4, -2, 2, 4, 6):
            M = N + delta
            cM = [m for m in E_16 if (M - m) in E_set]
            blk = [0.0] * n_b; dg = 0.0
            for m in cM:
                v = (1.0 if m in S_eta else -gamma_16) * (1.0 if (M - m) in S_eta else -gamma_16)
                blk[(m - lo) // H_blk] += v; dg += v * v
            sh_offs.append((sum(s * s for s in blk) - dg) / (0.5 * len(cM) ** 2 / n_b))
        assert abs(sum(sh_offs) / len(sh_offs)) < 0.04
        avg = sum(sh_offs)/len(sh_offs)
        assert abs(avg - {40014: .005457, 60666: .003954, 200004: -.000266}[N]) < 1e-6
        print(f"  [5D] N={N} Gowers true/w-/w+/S_eta=" +
              "/".join(f"{gowers[k]:.6f}" for k in ("true", "w_-", "w_+", "S_eta")) +
              f", six-shift mean={avg:.6f}")

        # 4B Fixed-N CRT Entropy Decrement
        B_p, q_n = block_cfg[N]
        I_full = list(range(lo, hi + 1))
        M_len = len(I_full)
        Y_v = [lam[m] * lam[N - m] for m in I_full]
        p_pos = sum(1 for y in Y_v if y == 1) / M_len
        H_Y = -(p_pos * log(p_pos) + (1 - p_pos) * log(1 - p_pos))
        C_N = sum(Y_v) / M_len
        MI_sum = 0.0
        for p in B_p:
            cnt_r = [0] * p
            cnt_ry = [[0, 0] for _ in range(p)]
            for idx, m in enumerate(I_full):
                r = m % p; cnt_r[r] += 1; cnt_ry[r][1 if Y_v[idx] == 1 else 0] += 1
            mi = sum((cnt_ry[r][yi] / M_len) * log((cnt_ry[r][yi] / M_len) / ((cnt_r[r] / M_len) * py))
                     for r in range(p) for yi, py in ((0, 1.0 - p_pos), (1, p_pos)) if cnt_ry[r][yi] > 0)
            MI_sum += mi
            e_div = (cnt_ry[0][1] - cnt_ry[0][0]) / cnt_r[0]
            assert abs(e_div - C_N) <= math.sqrt(2.0 * p * mi) + 1e-12
        assert MI_sum < H_Y
        H_B = sum(1.0 / p for p in B_p)
        j_lo, j_hi = (lo + min(B_p) - 1) // min(B_p), hi // max(B_p)
        J_l = range(j_lo, j_hi + 1)
        def h_n2a(x):
            return 0 if (x % 2 == 0 or x % q_n == 0) else ((1 if x % 4 == 1 else -1) * jacobi(x, q_n))
        rhs_n2a = Fraction(0)
        for p1 in B_p:
            for p2 in B_p:
                if p1 != p2:
                    nz = [h_n2a(N - p1 * mp) * h_n2a(N - p2 * mp) for mp in J_l]
                    nz = [v for v in nz if v != 0]
                    rhs_n2a += Fraction(sum(nz), len(nz)*p1*p2)
        sq_sum = sum(Fraction(1, p) for p in B_p)**2
        rhs_n2a /= sq_sum
        rhs_wm = 1-sum(Fraction(1, p*p) for p in B_p)/sq_sum
        assert rhs_n2a < 0 < rhs_wm < 1
        print(f"  [5D] N={N} CRT w-/N2a={rhs_wm} and {rhs_n2a}")
        for nm, cap in (("w_evil", 0.22), ("g_flip_2d", 0.05), ("S_alpha_2d", 0.05)):
            num = sum(adv["w_2d"](nm, m, N - m) * lam[m] * lam[N - m] for m in I_full)
            den = sum(adv["w_2d"](nm, m, N - m) for m in I_full)
            assert abs(num / den) < cap

        # 4C Info-Geom I-Projection & Exact Q_AA Invariance under g_flip_2d
        K_bins = 6
        llo, lhi = log(z6), log(math.sqrt(N))
        def lbin(m, poracle):
            if poracle(m):
                return 0
            return min(K_bins - 1, max(0, int(((log(spf[m]) - llo) / (lhi - llo)) * K_bins))) + 1
        rho_T = None
        for nm in ("true", "w_-", "g_flip_2d", "S_1/6"):
            Pi = [[0.0] * (K_bins + 1) for _ in range(K_bins + 1)]
            tot = 0.0
            for m in core:
                n = N - m
                if nm == "S_1/6":
                    i, j, wt = lbin(m, lambda x: x in S_eta), lbin(n, lambda x: x in S_eta), 1.0
                else:
                    i, j, wt = lbin(m, lambda x: bool(is_prime[x])), lbin(n, lambda x: bool(is_prime[x])), adv["w_2d"](nm, m, n)
                Pi[i][j] += wt; tot += wt
            for i in range(K_bins + 1):
                for j in range(K_bins + 1):
                    Pi[i][j] /= tot
            mg = [sum(Pi[i]) for i in range(K_bins + 1)]
            u = mg[0]
            S_mat = [[(Pi[i][j] / math.sqrt(mg[i] * mg[j])) if (mg[i] > 0 and mg[j] > 0) else 0.0 for j in range(K_bins + 1)] for i in range(K_bins + 1)]
            Q_AA = [[S_mat[i][j] for j in range(1, K_bins + 1)] for i in range(1, K_bins + 1)]
            rhoQ = symmetric_eigs_jacobi(Q_AA)[-1]
            v_v = [math.sqrt(mg[i] / (1.0 - u)) for i in range(1, K_bins + 1)]
            ray = sum(v_v[i] * Q_AA[i][j] * v_v[j] for i in range(K_bins) for j in range(K_bins))
            assert abs(ray - (1.0 - 2.0 * u + Pi[0][0]) / (1.0 - u)) < 1e-12
            if nm == "true":
                rho_T, marginal_T, matrix_T = rhoQ, 1-u, Q_AA
            elif nm == "w_-":
                assert abs(u - 0.5) < 1e-12 and abs(rhoQ) < 1e-10
            elif nm == "g_flip_2d":
                assert abs(rhoQ - rho_T) < 1e-12
                assert max(abs(a-b) for row, ref in zip(Q_AA, matrix_T) for a, b in zip(row, ref)) < 1e-12
                assert 1-u > marginal_T
                print(f"  [5D] N={N} Q_AA rho={rho_T:.7f}, composite mass={marginal_T:.7f}->{1-u:.7f}")
            elif nm == "S_1/6":
                I_pi = sum(Pi[i][j] * log(Pi[i][j] / (mg[i] * mg[j])) for i in range(K_bins + 1) for j in range(K_bins + 1) if Pi[i][j] > 0)
                I_min = 2 * u * log(1 / (1 - u)) + (1 - 2 * u) * log((1 - 2 * u) / ((1 - u) ** 2))
                assert (I_pi - I_min) < 0.04
                print(f"  [5D] N={N} S_1/6 KL excess={I_pi-I_min:.7f}")
    print(f"  Suite 5 passed in {time.perf_counter() - t0:.2f}s.\n")


def main():
    t0 = time.perf_counter()
    cpu0 = time.process_time()
    tables = build_tables(205000)
    spf, is_prime, mu, lam, phi, car, omega, Omega, tau, rad, primes = tables
    adv_map = {N: build_six_adversaries(N, spf, is_prime, lam, primes) for N in TARGETS}
    print(f"Prepared shared tables (<=205,000) & 6-Kill Adversary Battery in {time.perf_counter() - t0:.2f}s.\n")

    run_suite1_mainline4(tables)
    run_suite2_triage4(tables)
    run_suite3_sv66_68(tables, adv_map)
    run_suite4_analytic4(tables, adv_map)
    run_suite5_final_batch(tables, adv_map)

    dt = time.perf_counter() - t0
    cpu = time.process_time() - cpu0
    print(f"Runtime: CPU {cpu:.2f}s, wall {dt:.2f}s")
    assert cpu < 60.0, f"Exceeded 60s CPU budget: {cpu:.2f}s"
    print("=" * 78)
    print(f"Five finite IP-35 suites passed in {dt:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
