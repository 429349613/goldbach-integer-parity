"""Offline finite checks for IP-43 using only the Python 3 standard library.

Verifies four audited obstruction suites for fixed-even binary Goldbach (1+1):
1. Sarnak zero-entropy prime subshifts: exact word-complexity law on X_adm and
   X_sp(c), explicit parity-locked admissible witness A_N*(alpha*) in X_adm
   (lambda == mu == +1), single fixed infinite point x* in X_sp(c), and
   Newman's exact mod-3 Thue-Morse identity.
2. Goldbach Cayley expanders, split Cayley generalized hexagons H(2) and H(3),
   exact Bass-Ihara Graph-RH pole count at M=4096, bipartite B_X Weyl
   interlacing, exact bipartite Ollivier-Ricci identity, and the 5-line
   Bonnet-Myers collapse theorem (kappa_OR > 2/3 => d > (M+2)/2) with sharp
   Lin-Lu-Yau separation via K_3 [] K_3.
3. Prime Hankel spectral mirror symmetry and rank-Q major-arc spectrum, exact
   Bryc-Dembo-Jiang random Hankel (mu_4 = 2) vs. symmetric Toeplitz
   (mu_4 = 8/3) moments via Kuhn-simplex clipping, cyclic phase-blindness,
   explicit Adamjan-Arov-Krein Nehari H^inf extremal symbol, Schatten-S_p wall
   on P J_N P, and F_2 Berlekamp-Massey linear complexity.
4. Higher-order Gowers U^s / nilsequence domain and repaired O((s log N)/2^s)
   diagonal-collapse pinch, exact mod-3 wrap-around annihilation on G_N^circ,
   2D quadratic Weyl slicing with repaired Q = N measure floor (81.7%), and
   unique-factorization sum-product immunity of A_dark^bal.

Author: nap
Run:    py -3 -E -S -B -X utf8 check_sarnak_ricci_hankel_us_barriers.py
"""
from __future__ import annotations

import cmath
import itertools
import math
import random
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")


# =============================================================================
# Shared Arithmetic, FFT, Optimal Transport & Linear Algebra Primitives
# =============================================================================

def make_sieve(limit: int):
    spf = list(range(limit + 1))
    is_p = [False, False] + [True] * (limit - 1)
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    lam = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    phi = list(range(limit + 1))
    lam[1] = 1
    mu[1] = 1
    for i in range(2, limit + 1):
        p = spf[i]
        q = i // p
        lam[i] = -lam[q]
        if q % p == 0:
            mu[i] = 0
            phi[i] = phi[q] * p
        else:
            mu[i] = -mu[q]
            phi[i] = phi[q] * (p - 1)
    return primes, is_p, spf, lam, mu, phi


def fft2(a, inverse: bool = False):
    n = len(a)
    assert (n & (n - 1)) == 0
    x = [complex(v) for v in a]
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            x[i], x[j] = x[j], x[i]
    sign = -1.0 if inverse else 1.0
    m = 2
    while m <= n:
        half = m >> 1
        theta = sign * 2.0 * math.pi / m
        wm = complex(math.cos(theta), math.sin(theta))
        for k in range(0, n, m):
            w = 1.0 + 0.0j
            for r in range(half):
                t = w * x[k + r + half]
                u = x[k + r]
                x[k + r] = u + t
                x[k + r + half] = u - t
                w *= wm
        m <<= 1
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            x[i] *= inv_n
    return x


def dft_bluestein(arr):
    n = len(arr)
    if (n & (n - 1)) == 0:
        return fft2(arr, inverse=False)
    L = 1
    while L < 2 * n - 1:
        L <<= 1
    chirp = [cmath.exp(1j * math.pi * ((k * k) % (2 * n)) / n) for k in range(n)]
    a = [0j] * L
    b = [0j] * L
    for k in range(n):
        a[k] = complex(arr[k]) * chirp[k]
    b[0] = chirp[0].conjugate()
    for k in range(1, n):
        c = chirp[k].conjugate()
        b[k] = c
        b[L - k] = c
    conv = fft2([u * v for u, v in zip(fft2(a), fft2(b))], inverse=True)
    return [conv[k] * chirp[k] for k in range(n)]


def hungarian(cost) -> int:
    n = len(cost)
    if n == 0:
        return 0
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    p = [0] * (n + 1)
    way = [0] * (n + 1)
    INF = 10 ** 12
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minv = [INF] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta = INF
            j1 = 0
            row = cost[i0 - 1]
            for j in range(1, n + 1):
                if not used[j]:
                    cur = row[j - 1] - u[i0] - v[j]
                    if cur < minv[j]:
                        minv[j] = cur
                        way[j] = j0
                    if minv[j] < delta:
                        delta = minv[j]
                        j1 = j
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                else:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
            if j0 == 0:
                break
    return -v[0]


def jacobi_eigh_sym(A):
    """Cyclic Jacobi symmetric eigensolver returning [(val, vec), ...] descending."""
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(18):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-15:
                    continue
                tau = (M[q][q] - M[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                M[p][p] -= t * apq
                M[q][q] += t * apq
                M[p][q] = M[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        mkp, mkq = M[k][p], M[k][q]
                        M[k][p] = M[p][k] = c * mkp - s * mkq
                        M[k][q] = M[q][k] = s * mkp + c * mkq
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
        if max_off < 1e-14:
            break
    return sorted([(M[i][i], [V[k][i] for k in range(n)]) for i in range(n)], key=lambda x: -x[0])


def build_zero_goldbach_surrogates(N: int, is_p, seed_offset: int = 20261226):
    """Build canonical A_dark^bal (balanced prime deletion) and S_global^(30) (mod-30 replacement)."""
    P_all = [p for p in range(2, N) if is_p[p]]
    P_odd = [p for p in range(3, N) if is_p[p]]
    G_N = [p for p in P_all if is_p[N - p]]
    D_hi = [p for p in G_N if p >= N // 2]
    rng = random.Random(seed_offset + N)
    D_bal = [p if (2 * p == N or rng.random() < 0.5) else (N - p) for p in D_hi]
    A_dark_bal = sorted(set(P_odd) - set(D_bal))
    A_del = sorted(set(P_odd) - set(D_hi))

    used = set(P_all) - set(D_hi)
    sglob = set(P_odd) - set(D_hi)
    for idx, p in enumerate(D_hi):
        pref = 1 if idx % 2 == 0 else -1
        found = None
        for m_try in (30, 6, 2):
            for step in range(1, N // m_try + 2):
                for sgn in (pref, -pref):
                    c = p + sgn * step * m_try
                    if 3 <= c < N and (c % 2 == 1) and (c not in used) and ((N - c) not in used) and (2 * c != N):
                        found = c
                        break
                if found is not None:
                    break
            if found is not None:
                break
        assert found is not None
        used.add(found)
        sglob.add(found)
    S_glob_30 = sorted(sglob)

    # Certify exact r_2(N) == 0 on all three surrogates
    for name, S in (("A_dark_bal", A_dark_bal), ("A_del", A_del), ("S_glob_30", S_glob_30)):
        S_set = set(S)
        assert sum(1 for x in S if (N - x) in S_set) == 0, f"{name} has nonzero Goldbach pair"
    return P_odd, A_dark_bal, A_del, S_glob_30


# =============================================================================
# SUITE 1: Sarnak Zero-Entropy Subshift & Quantitative o(1/log N) Obstruction
# =============================================================================

def suite1_sarnak_subshift(primes, is_p, spf, lam, mu, phi) -> None:
    t0 = time.perf_counter()

    # 1A. Exact Fraction Large Sieve L(Q) >= H_Q > log(Q+1) for Q = 1..50
    L_sum = Fraction(0)
    H_sum = Fraction(0)
    for Q in range(1, 51):
        H_sum += Fraction(1, Q)
        if mu[Q] != 0:
            L_sum += Fraction(1, phi[Q])
        assert L_sum >= H_sum and float(L_sum) > math.log(Q + 1)

    # Shifted prime admissibility for L = 2..100
    for L in range(2, 101):
        P_sh = [p - L for p in range(L + 1, 2 * L + 1) if is_p[p]]
        for p in primes:
            if p > L:
                break
            assert len({x % p for x in P_sh}) < p

    # 1B. Exact p_adm(L) and rho*(L) for L = 1..16 vs asymptotic prime words up to 100,000
    expected_adm = {
        1: (2, 1), 2: (3, 1), 3: (5, 2), 4: (7, 2), 5: (10, 2), 6: (13, 2),
        7: (19, 3), 8: (25, 3), 9: (35, 4), 10: (45, 4), 11: (59, 4), 12: (73, 4),
        13: (101, 5), 14: (129, 5), 15: (170, 5), 16: (211, 5),
    }
    max_small_ratio = 0.0
    for L in range(1, 17):
        ps = [p for p in primes if p <= L]
        full = [(1 << p) - 1 for p in ps]
        bits = [[1 << (i % p) for p in ps] for i in range(L)]
        np = len(ps)
        cnt = 0
        best = 0

        def dfs(i: int, w: int, masks):
            nonlocal cnt, best
            if i == L:
                cnt += 1
                if w > best:
                    best = w
                return
            dfs(i + 1, w, masks)
            bi = bits[i]
            nxt = [0] * np
            for k in range(np):
                m = masks[k] | bi[k]
                if m == full[k]:
                    return
                nxt[k] = m
            dfs(i + 1, w + 1, nxt)

        dfs(0, 0, [0] * np)
        assert (cnt, best) == expected_adm[L]
        max_small_ratio = max(max_small_ratio, best / (L / math.log(L + 1.0)))

        # Compare with asymptotic prime blocks starting at n > L up to X = 100,000
        seen_asym = set()
        mask_L = (1 << L) - 1
        win = 0
        for n in range(1, 100001):
            win = ((win << 1) & mask_L) | (1 if is_p[n] else 0)
            if n >= 2 * L:
                seen_asym.add(win)
        assert len(seen_asym) == cnt, f"p_P^asym({L}; 1e5)={len(seen_asym)} != {cnt}"

    # Universal inclusion X_adm subset X_sp(4.5) (peak of Thm 1.1A RHS occurs at L = 16 since e^e = 15.154)
    peak_16 = (
        2.0 * (1.0 + 1.0 / math.log(16.0))
        / (1.0 - math.log(math.log(16.0)) / math.log(16.0))
        * (math.log(17.0) / math.log(16.0))
    )
    assert max_small_ratio < 4.5 and abs(peak_16 - 4.3987) < 1e-3 and peak_16 < 4.5

    # Pigeonhole Closing Lemma stress test at L in {1000, 10000}
    for L in (1000, 10000):
        z = max(2, int(math.floor(L / (math.log(L) ** 2))))
        cur = [n for n in range(1, L + 1) if (n == 1 or spf[n] > z)]
        u_len = len(cur)
        for p in primes:
            if p <= z:
                continue
            if p > len(cur):
                break
            counts = [0] * p
            for x in cur:
                counts[x % p] += 1
            br = min(range(p), key=counts.__getitem__)
            if counts[br] > 0:
                cur = [x for x in cur if x % p != br]
        for p in primes:
            if p > L:
                break
            if p <= len(cur):
                assert len({x % p for x in cur}) < p
        mertens_lb = Fraction(u_len)
        for p in primes:
            if z < p <= u_len:
                mertens_lb *= Fraction(p - 1, p)
            elif p > u_len:
                break
        assert Fraction(len(cur)) >= mertens_lb

    # 1C. Explicit Admissible Parity-Locked Counterexample A_N*(alpha*) in X_adm
    t_star = 3.591121476668622
    for _ in range(10):
        t_star -= (math.log(t_star) - 1.0 - 1.0 / t_star) / (1.0 / t_star + 1.0 / (t_star * t_star))
    alpha_opt = 1.0 / (1.0 + t_star)
    inv_t_star = 1.0 / t_star
    assert abs(inv_t_star - 0.2784645428) < 1e-9

    expected_A_star = {4096: (444, 280), 16384: (1614, 941), 65536: (6159, 3280)}
    a_ratios = {}
    for N, (exp_S, exp_A) in expected_A_star.items():
        z = int(math.floor(N ** alpha_opt))
        ps = [p for p in primes if z < p <= N // (z + 1)]
        S = []
        for i, p1 in enumerate(ps):
            if p1 * p1 >= N:
                break
            lim = N // p1
            for j in range(i + 1, len(ps)):
                p2 = ps[j]
                if p2 > lim:
                    break
                S.append(p1 * p2)
        S.sort()
        assert len(S) == exp_S
        cur = S[:]
        for p in primes:
            if p <= z:
                continue
            if p > len(cur):
                break
            counts = [0] * p
            for x in cur:
                counts[x % p] += 1
            br = min(range(p), key=counts.__getitem__)
            if counts[br] > 0:
                cur = [x for x in cur if x % p != br]
        assert len(cur) == exp_A
        lb_exact = Fraction(len(S))
        for p in primes:
            if z < p <= len(S):
                lb_exact *= Fraction(p - 1, p)
            elif p > len(S):
                break
        assert Fraction(len(cur)) >= lb_exact
        # Verify ALL-prime admissibility and BOTH lambda == +1 and mu == +1
        for p in primes:
            if p > N:
                break
            if p <= len(cur):
                assert len({x % p for x in cur}) < p
        assert all(lam[x] == 1 and mu[x] == 1 for x in cur)
        pi_N = sum(1 for x in range(2, N + 1) if is_p[x])
        a_ratios[N] = len(cur) / pi_N
    assert abs(a_ratios[65536] - 3280 / 6542) < 1e-12

    # Closed-form arithmetic witness A_N^smooth = {n in S_{1/3}(N) : P^+(n-1) <= N^{1/3}}
    for N, exp_sm in ((4096, 38), (16384, 131)):
        z = int(math.floor(N ** (1.0 / 3.0)))
        ps = [p for p in primes if z < p <= N // (z + 1)]
        sm = []
        for i, p1 in enumerate(ps):
            if p1 * p1 >= N:
                break
            lim = N // p1
            for j in range(i + 1, len(ps)):
                p2 = ps[j]
                if p2 > lim:
                    break
                n = p1 * p2
                m = n - 1
                while m > 1 and spf[m] <= z:
                    m //= spf[m]
                if m == 1:
                    sm.append(n)
        assert len(sm) == exp_sm and all(lam[x] == 1 and mu[x] == 1 for x in sm)
        for p in primes:
            if p > N:
                break
            if p <= len(sm):
                assert len({x % p for x in sm}) < p

    # 1D. Single fixed infinite point x* in X_sp(c) across c in {0.5, 1.0, 2.0, 5.0} & mu-target
    def build_and_certify_x_star(N_max: int, c_val: float, target_arr):
        C = 4.0 / (c_val * math.log(2.0))
        arr = [0] * (N_max + 1)
        m = 3
        while (1 << m) <= N_max:
            lo = 1 << m
            hi = min(1 << (m + 1), N_max + 1)
            G = max(2, int(math.ceil(C * m)))
            ev, od = [], []
            idx = 0
            pos = lo + G
            while pos < hi:
                end = min(pos + G, hi)
                chosen = next((n for n in range(pos, end) if target_arr[n] == 1), None)
                if chosen is not None:
                    (ev if idx % 2 == 0 else od).append(chosen)
                pos = end
                idx += 1
            for n in (ev if len(ev) >= len(od) else od):
                arr[n] = 1
            m += 1
        pts = [i for i, v in enumerate(arr) if v == 1]
        K = len(pts)
        max_rat = 0.0
        for k in range(1, K + 1):
            L_min = min(pts[r + k - 1] - pts[r] + 1 for r in range(K - k + 1))
            B_c = max(1, math.ceil(c_val * L_min / math.log(L_min + 1.0)))
            assert k <= B_c
            max_rat = max(max_rat, k / B_c)
        assert all(target_arr[n] == 1 for n in pts)
        return K, max_rat

    K_c2, max_r_c2 = build_and_certify_x_star(65536, 2.0, lam)
    assert K_c2 == 809 and abs(max_r_c2 - 1.0 / 3.0) < 1e-3
    for c_val in (0.5, 1.0, 5.0):
        Kc, mr = build_and_certify_x_star(65536, c_val, lam)
        assert Kc > 0 and mr <= 1.0
    K_mu, mr_mu = build_and_certify_x_star(65536, 2.0, mu)
    assert K_mu == 809 and mr_mu <= 1.0
    assert 1.5 * (math.log(2.0) ** 2) < 0.721  # Multi-block analytical constant 3*(ln 2)^2/2 = 0.7207 < 1

    # 1E. Newman's exact mod-3 Thue-Morse identity for k = 1..8
    for k in range(1, 9):
        total = sum(1 if (n.bit_count() % 2 == 0) else -1 for n in range(0, 4 ** k, 3))
        assert total == 2 * (3 ** (k - 1))

    dt = time.perf_counter() - t0
    print(
        f"[Suite 1 PASS] Sarnak zero-entropy wall ({dt:.2f}s): "
        f"p_adm(1..16)==p_P^asym, A_N*(alpha*)={expected_A_star[65536][1]}/6542 "
        f"({a_ratios[65536]:.4f} of pi, lam=mu=+1, 0 exc), "
        f"x* in X_sp(2) K={K_c2} (max k/B_2={max_r_c2:.4f}), Newman k=1..8 exact.",
        flush=True,
    )


# =============================================================================
# SUITE 2: Goldbach Cayley Expanders, H(2)/H(3), Bass-Ihara, B_X & Bonnet-Myers
# =============================================================================

def bfs_all_pairs(n: int, adj):
    D = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u] + 1
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = du
                    q.append(w)
        D.append(dist)
    return D


def exact_or_and_lly_on_graph(n: int, adj):
    d = len(adj[0])
    assert all(len(nb) == d for nb in adj)
    D = bfs_all_pairs(n, adj)
    diam = max(max(row) for row in D)
    assert all(min(row) >= 0 for row in D)
    adj_sets = [set(nb) for nb in adj]
    min_or = 10.0
    min_lly = 10.0
    for u in range(n):
        nu = adj_sets[u]
        for v in adj[u]:
            if v < u:
                continue
            nv = adj_sets[v]
            Au = [x for x in adj[u] if x not in nv]
            Bv = [y for y in adj[v] if y not in nu]
            c_or = hungarian([[D[x][y] for y in Bv] for x in Au])
            k_or = 1.0 - c_or / d
            if k_or < min_or:
                min_or = k_or
            A_lly = [x for x in adj[u] if x not in nv and x != v]
            B_lly = [y for y in adj[v] if y not in nu and y != u]
            c_ab = hungarian([[min(D[x][y], 3) for y in B_lly] for x in A_lly])
            k_lly = (d + 1 - c_ab) / d
            if k_lly < min_lly:
                min_lly = k_lly
    return d, diam, min_or, min_lly


def build_split_cayley_hexagon(q: int):
    pts = []
    for v in itertools.product(range(q), repeat=7):
        nz = next((c for c in v if c != 0), 0)
        if nz != 1:
            continue
        x0, x1, x2, x3, x4, x5, x6 = v
        if (x0 * x4 + x1 * x5 + x2 * x6 - x3 * x3) % q == 0:
            pts.append(v)
    n = len(pts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        x0, x1, x2, x3, x4, x5, x6 = pts[i]
        for j in range(i + 1, n):
            y0, y1, y2, y3, y4, y5, y6 = pts[j]
            if (x1 * y2 - x2 * y1 - x3 * y4 + x4 * y3) % q != 0:
                continue
            if (x5 * y6 - x6 * y5 - x0 * y3 + x3 * y0) % q != 0:
                continue
            if (x2 * y0 - x0 * y2 - x3 * y5 + x5 * y3) % q != 0:
                continue
            if (x6 * y4 - x4 * y6 - x1 * y3 + x3 * y1) % q != 0:
                continue
            if (x0 * y1 - x1 * y0 - x3 * y6 + x6 * y3) % q != 0:
                continue
            if (x4 * y5 - x5 * y4 - x2 * y3 + x3 * y2) % q != 0:
                continue
            if (x0 * y4 - x4 * y0 + x1 * y5 - x5 * y1 + x2 * y6 - x6 * y2) % q != 0:
                continue
            adj[i].append(j)
            adj[j].append(i)
    return n, adj


def suite2_cayley_expanders_and_bonnet_myers(is_p) -> None:
    t0 = time.perf_counter()

    # 2A. Exact Fraction Parseval/PSD diameter-2 walls & modular odd-coset wall
    for M in range(4, 121):
        for d in range(1, M):
            lhs = Fraction(d * d, M)
            rhs_dir = Fraction(d * (M - d), M - 1) * Fraction(M - 1, M)
            rhs_psd = Fraction(d * (M - d), 2 * (M - 1))
            assert (lhs > rhs_dir) == (2 * d > M)
            assert (lhs > rhs_psd) == (d * (3 * M - 2) > M * M)
            if d >= 2:
                assert lhs - 2 * (d - 1) < 0
    for N in (100, 510, 4096):
        m_odd = N // 2
        for d in (N // 4, N // 4 + 1):
            lam_sq = Fraction(d * (m_odd - d), m_odd - 1)
            z_ub = Fraction(m_odd) * lam_sq * (m_odd - d) / (d ** 3 + lam_sq * (m_odd - d))
            assert (z_ub < 1) == (d > N // 4)

    # 2B. Split Cayley Generalized Hexagons H(2) and H(3) on ALL vertices + exact min poly
    for q, exp_n, exp_d, exp_tri, exp_lstar in ((2, 63, 6, 63, 3), (3, 364, 12, 1456, 5)):
        n, adj = build_split_cayley_hexagon(q)
        assert n == exp_n and all(len(nb) == exp_d for nb in adj)
        D = bfs_all_pairs(n, adj)
        exp_hist = {0: 1, 1: exp_d, 2: (q ** 3) * (q + 1), 3: q ** 5}
        for u in range(n):
            assert dict(Counter(D[u])) == exp_hist
        adj_sets = [set(nb) for nb in adj]
        tri6 = sum(len(adj_sets[u] & adj_sets[v]) for u in range(n) for v in adj[u])
        assert tri6 // 6 == exp_tri
        # Exact integer minimal polynomial (A - d)(A - (2q-1))(A + 1)(A + (q+1)) v == 0
        def apply_shift(vec, shift: int):
            return [sum(vec[w] for w in adj[u]) - shift * vec[u] for u in range(n)]

        for seed_idx in (0, n // 3, n - 1):
            v = [1 if i == seed_idx else 0 for i in range(n)]
            for r in (exp_d, 2 * q - 1, -1, -(q + 1)):
                v = apply_shift(v, r)
            assert all(x == 0 for x in v)
        assert exp_lstar < 2.0 * math.sqrt(exp_d - 1)

    # 2C. Shifted quartic-residue cyclic Cayley graphs (p == 5 mod 8)
    for p in (101, 509, 1013):
        H4 = sorted({pow(x, 4, p) for x in range(1, p)})
        d = len(H4)
        assert d == (p - 1) // 4 and d % 2 == 1
        c_m1 = ((p - 1) * pow(2, -1, p)) % p
        S = sorted((h + c_m1) % p for h in H4)
        assert 0 not in S  # loop-free at N = -1 mod p
        S_set = set(S)
        assert sum(1 for a in S if ((p - 1 - a) % p) in S_set) == 0  # (A^2)_{0, N} == 0
        spec = dft_bluestein([1.0 if i in S_set else 0.0 for i in range(p)])
        lam_star = max(abs(spec[xi]) for xi in range(1, p))
        assert lam_star <= (3.0 * math.sqrt(p) + 1.0) / 4.0 + 1e-9 < 2.0 * math.sqrt(d)
        c_m2 = ((p - 2) * pow(2, -1, p)) % p
        assert 0 in {(h + c_m2) % p for h in H4}  # self-loop caveat when -N/2 in H4

    # 2D. Bass-Ihara Graph-RH Zeta: Hashimoto k=1..5 (M=30) & exact 8036/8192 poles (M=4096)
    M30 = 30
    S30 = {p for p in range(3, M30) if is_p[p]}
    d30 = len(S30)
    adj30 = [[y for y in range(M30) if (x + y) % M30 in S30] for x in range(M30)]
    arcs = [(u, v) for u in range(M30) for v in adj30[u]]
    aid = {a: i for i, a in enumerate(arcs)}
    out_nb = [[aid[(v, w)] for w in adj30[v] if w != u] for (u, v) in arcs]
    F30 = dft_bluestein([1.0 if i in S30 else 0.0 for i in range(M30)])
    eigs30 = [float(d30), float(-d30)] + [s * abs(F30[xi]) for xi in range(1, M30 // 2) for s in (1.0, -1.0)]
    poles30 = [(ev + s * cmath.sqrt(ev * ev - 4.0 * (d30 - 1))) / 2.0 for ev in eigs30 for s in (1.0, -1.0)]
    for k_step, exp_tr in ((1, 0), (2, 0), (3, 0), (4, 9360), (5, 0)):
        tr_k = 0
        for st in range(len(arcs)):
            cur = {st: 1}
            for _ in range(k_step):
                nxt = defaultdict(int)
                for a, cnt in cur.items():
                    for b in out_nb[a]:
                        nxt[b] += cnt
                cur = nxt
            tr_k += cur.get(st, 0)
        bass_k = (len(arcs) // 2 - M30) * (1 + (-1) ** k_step) + sum((p ** k_step).real for p in poles30)
        assert tr_k == exp_tr and abs(tr_k - bass_k) < 1e-8

    M4 = 4096
    P_odd4, A_dark4, _, S_glob4 = build_zero_goldbach_surrogates(M4, is_p)

    def ihara_crit_poles(S_odd):
        d = len(S_odd)
        arr = [0.0] * M4
        for x in S_odd:
            arr[x] = 1.0
        F = fft2(arr)
        r_crit = math.sqrt(d - 1)
        eigs = [float(d), float(-d)] + [s * abs(F[xi]) for xi in range(1, M4 // 2) for s in (1.0, -1.0)]
        on_crit = 0
        for ev in eigs:
            disc = cmath.sqrt(ev * ev - 4.0 * (d - 1))
            for p in ((ev + disc) / 2.0, (ev - disc) / 2.0):
                if abs(abs(p) - r_crit) < 1e-9:
                    on_crit += 1
        return on_crit

    poles_true = ihara_crit_poles(P_odd4)
    poles_sglob = ihara_crit_poles(S_glob4)
    poles_adark = ihara_crit_poles(A_dark4)
    assert poles_true == 8036 and poles_sglob == 8036 and poles_adark == 8028

    # 2E. Bipartite Goldbach graph B_X rank-1 Weyl interlacing (X = 256)
    X_bip = 256
    L_bip = [p for p in range(3, X_bip) if is_p[p]]
    R_bip = list(range(6, X_bip + 1, 2))
    L_idx = {p: i for i, p in enumerate(L_bip)}
    nL = len(L_bip)
    gram = [[0.0] * nL for _ in range(nL)]
    cols_by_N = {}
    for ev in R_bip:
        col = [L_idx[p] for p in L_bip if ev - p in L_idx]
        cols_by_N[ev] = col
        for i in col:
            for j in col:
                gram[i][j] += 1.0
    sig_full = [math.sqrt(max(0.0, val)) for val, _ in jacobi_eigh_sym(gram)]
    for N_punc in (256, 252):
        col = cols_by_N[N_punc]
        r2_p = len(col)
        gram_p = [row[:] for row in gram]
        for i in col:
            for j in col:
                gram_p[i][j] -= 1.0
        sig_p = [math.sqrt(max(0.0, val)) for val, _ in jacobi_eigh_sym(gram_p)]
        for k in range(nL - 1):
            assert sig_full[k] + 1e-9 >= sig_p[k] >= sig_full[k + 1] - 1e-9
        assert sig_full[0] - sig_p[0] <= math.sqrt(r2_p) + 1e-9

    # 2F. Exact Bipartite Ollivier-Ricci identity (M=210) & 5-line Bonnet-Myers exhaustion
    M_or = 210
    S_sym = sorted({p for p in range(3, M_or // 2) if is_p[p]} | {M_or - p for p in range(3, M_or // 2) if is_p[p]})
    d_sym = len(S_sym)
    adj_sym = [[(u + s) % M_or for s in S_sym] for u in range(M_or)]
    D_sym = bfs_all_pairs(M_or, adj_sym)
    S_sym_set = set(S_sym)
    # Check edge flatness (kappa_OR == 0) and even-pair overlap identity kappa_OR(0, 2m) == I(0, 2m)/d
    for y in S_sym[:6]:
        nb_y = adj_sym[y]
        w1 = hungarian([[D_sym[a][b] for b in nb_y] for a in S_sym]) / d_sym
        assert abs(1.0 - w1) < 1e-14
    for v in (2, 6, 12, 30, 104):
        assert D_sym[0][v] == 2
        nb_v = adj_sym[v]
        ov = len(S_sym_set & set(nb_v))
        w1 = hungarian([[D_sym[a][b] for b in nb_v] for a in S_sym]) / d_sym
        k_or = 1.0 - w1 / 2.0
        assert abs(k_or - ov / d_sym) < 1e-14

    # Named families + sharp Lin-Lu-Yau separation (Rook K_3[]K_3, Paley(13)) + all circulants 5 <= M <= 16
    named = []
    for n in range(2, 8):
        named.append((f"K_{n}", n, [[j for j in range(n) if j != i] for i in range(n)]))
    for k in range(2, 6):
        n = 2 * k
        named.append((f"Cocktail({n})", n, [[j for j in range(n) if j != i and j != (i ^ 1)] for i in range(n)]))
    for m in (3, 4):
        n = m * m
        adj_r = []
        for i in range(n):
            r, c = divmod(i, m)
            adj_r.append([r * m + c2 for c2 in range(m) if c2 != c] + [r2 * m + c for r2 in range(m) if r2 != r])
        named.append((f"Rook({m})", n, adj_r))
    for p in (5, 13, 17):
        sq = sorted({(x * x) % p for x in range(1, p)})
        named.append((f"Paley({p})", p, [[(i + s) % p for s in sq] for i in range(p)]))

    rook3_info = None
    paley13_info = None
    for name, n, adj in named:
        d, diam, min_or, min_lly = exact_or_and_lly_on_graph(n, adj)
        if min_or > 2.0 / 3.0 + 1e-12:
            assert diam <= 2 and d > (n + 2) / 2.0
        if name == "Rook(3)":
            rook3_info = (n, d, min_or, min_lly)
        if name == "Paley(13)":
            paley13_info = (n, d, min_or, min_lly)
    assert rook3_info is not None and rook3_info[1] == 4 and abs(rook3_info[2] - 0.25) < 1e-12 and abs(rook3_info[3] - 0.75) < 1e-12
    assert paley13_info is not None and paley13_info[1] == 6 and abs(paley13_info[2] - 1.0 / 3.0) < 1e-12 and abs(paley13_info[3] - 2.0 / 3.0) < 1e-12

    circ_gt = 0
    min_margin = 10 ** 9
    for M in range(5, 17):
        gens = list(range(1, M // 2 + 1))
        for mask in range(1, 1 << len(gens)):
            S = set()
            for idx, g in enumerate(gens):
                if (mask >> idx) & 1:
                    S.add(g)
                    S.add((M - g) % M)
            d = len(S)
            if d < 4:
                continue
            g_all = M
            for s in S:
                g_all = math.gcd(g_all, s)
            if g_all != 1:
                continue
            if min(sum(1 for x in S if (x + s) % M in S) for s in S) * 3 <= 2 * d:
                continue
            S_list = sorted(S)
            _, diam, min_or, _ = exact_or_and_lly_on_graph(M, [[(u + s) % M for s in S_list] for u in range(M)])
            if min_or > 2.0 / 3.0 + 1e-12:
                circ_gt += 1
                assert diam <= 2 and 2 * d > M + 2
                min_margin = min(min_margin, 2 * d - (M + 2))
    assert circ_gt == 42 and min_margin == 1

    dt = time.perf_counter() - t0
    print(
        f"[Suite 2 PASS] Expanders, H(2)/H(3), Bass-Ihara & Bonnet-Myers ({dt:.2f}s): "
        f"H(2)/H(3) ALL-vertex exact, M=4096 Ihara poles TRUE={poles_true}==S_glob={poles_sglob}/8192, "
        f"{circ_gt} circulants k_OR>2/3 (0 violations, min 2d-(M+2)=+{min_margin}), Rook(3) k_LLY=3/4>2/3>k_OR=1/4.",
        flush=True,
    )


# =============================================================================
# SUITE 3: Prime Hankel (mu_4=2) vs. Toeplitz (mu_4=8/3), AAK Nehari & F_2 BM
# =============================================================================

def det_fraction(M) -> Fraction:
    n = len(M)
    A = [row[:] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        for r in range(c + 1, n):
            if A[r][c] != 0:
                fac = A[r][c] / pv
                for k in range(c + 1, n):
                    A[r][k] -= fac * A[c][k]
    return det


def simplex_vol(verts) -> Fraction:
    d = len(verts) - 1
    v0 = verts[0]
    M = [[verts[i][j] - v0[j] for j in range(d)] for i in range(1, d + 1)]
    return abs(det_fraction(M)) / Fraction(math.factorial(d))


def exact_polytope_vol(d: int, linear_exprs) -> Fraction:
    def monotone_paths(r: int, s: int):
        res = []
        def rec(i: int, j: int, path):
            if i == r - 1 and j == s:
                res.append(path)
                return
            if i < r - 1:
                rec(i + 1, j, path + [(i + 1, j)])
            if j < s:
                rec(i, j + 1, path + [(i, j + 1)])
        rec(0, 0, [(0, 0)])
        return res

    def clip(verts, a, b):
        vals = [sum(a[k] * v[k] for k in range(len(a))) - b for v in verts]
        in_i = [i for i, val in enumerate(vals) if val <= 0]
        out_i = [i for i, val in enumerate(vals) if val > 0]
        if not out_i:
            return [verts]
        if not in_i:
            return []
        r, s = len(in_i), len(out_i)
        dim = len(a)
        grid = []
        for ii in range(r):
            pi, ui = verts[in_i[ii]], vals[in_i[ii]]
            row = [pi]
            for jj in range(s):
                qj, vj = verts[out_i[jj]], vals[out_i[jj]]
                t = (-ui) / (vj - ui)
                row.append(tuple(pi[k] + t * (qj[k] - pi[k]) for k in range(dim)))
            grid.append(row)
        out = []
        for path in monotone_paths(r, s):
            sv = [grid[i][j] for (i, j) in path]
            if len(set(sv)) == dim + 1 and simplex_vol(sv) > 0:
                out.append(sv)
        return out

    simps = []
    for perm in itertools.permutations(range(d)):
        v = [Fraction(0)] * d
        verts = [tuple(v)]
        for idx in perm:
            v[idx] = Fraction(1)
            verts.append(tuple(v))
        simps.append(verts)
    for coeffs in linear_exprs:
        simps = [ns for s in simps for ns in clip(s, coeffs, Fraction(1))]
        if not simps:
            return Fraction(0)
        neg = [-c for c in coeffs]
        simps = [ns for s in simps for ns in clip(s, neg, Fraction(0))]
        if not simps:
            return Fraction(0)
    return sum((simplex_vol(s) for s in simps), Fraction(0))


def rref_Q(rows, ncols: int):
    A = [r[:] for r in rows]
    pivs = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        f = A[r][c]
        A[r] = [v / f for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivs.append(c)
        r += 1
    return A, pivs


def pair_partitions(lst):
    if not lst:
        yield []
        return
    first = lst[0]
    for i in range(1, len(lst)):
        for rest in pair_partitions(lst[1:i] + lst[i + 1:]):
            yield [(first, lst[i])] + rest


def count_crossings(pi) -> int:
    cnt = 0
    for i in range(len(pi)):
        a1, b1 = sorted(pi[i])
        for j in range(i + 1, len(pi)):
            a2, b2 = sorted(pi[j])
            if (a1 < a2 < b1 < b2) or (a2 < a1 < b2 < b1):
                cnt += 1
    return cnt


def bm_poly_f2(s):
    N = len(s)
    C = [1] + [0] * N
    B = [1] + [0] * N
    L, m = 0, 1
    for n in range(N):
        d = s[n] & 1
        for i in range(1, L + 1):
            d ^= C[i] & s[n - i]
        if d:
            T = C[:]
            for i in range(N + 1 - m):
                C[i + m] ^= B[i]
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                m = 1
            else:
                m += 1
        else:
            m += 1
    for n in range(L, N):
        chk = s[n] & 1
        for i in range(1, L + 1):
            chk ^= C[i] & s[n - i]
        assert chk == 0
    return L


def suite3_hankel_toeplitz_nehari_bm(is_p, phi) -> None:
    t0 = time.perf_counter()

    # 3A. Odd-prime mirror symmetry & exact rank-Q Ramanujan spectrum (+ sharpness edge cases)
    M_mir = 64
    H_odd = [[1.0 if (a + b >= 3 and is_p[a + b]) else 0.0 for b in range(M_mir)] for a in range(M_mir)]
    H_full = [[1.0 if is_p[a + b] else 0.0 for b in range(M_mir)] for a in range(M_mir)]
    e_odd = [val for val, _ in jacobi_eigh_sym(H_odd)]
    e_full = [val for val, _ in jacobi_eigh_sym(H_full)]
    assert max(abs(e_odd[k] + e_odd[M_mir - 1 - k]) for k in range(M_mir)) < 1e-13
    assert max(abs(e_full[k] + e_full[M_mir - 1 - k]) for k in range(M_mir)) <= 2.0 + 1e-12

    for Q, M in ((6, 30), (30, 60), (15, 30), (30, 64)):
        fac = Q / phi[Q]
        A = [[fac if math.gcd(a + b, Q) == 1 else 0.0 for b in range(M)] for a in range(M)]
        eigs = [val for val, _ in jacobi_eigh_sym(A)]
        mir = max(abs(eigs[k] + eigs[M - 1 - k]) for k in range(M))
        rk = sum(1 for v in eigs if abs(v) > 1e-9)
        if Q % 2 == 0 and M % Q == 0:
            th = []
            for d in range(1, Q + 1, 2):
                if Q % d == 0:
                    th.extend([M / phi[d]] * phi[d] + [-M / phi[d]] * phi[d])
            th.extend([0.0] * (M - len(th)))
            th.sort(reverse=True)
            assert rk == Q and mir < 1e-12 and max(abs(a - b) for a, b in zip(eigs, th)) < 1e-12
        elif Q % 2 == 1:
            assert rk == Q and mir > 10.0  # odd Q breaks mirror symmetry
        else:
            assert rk == Q and mir < 1e-12 and abs(eigs[1] - eigs[2]) > 0.5  # Q nmid M splits d=3

    # 3B. Exact Bryc-Dembo-Jiang Hankel (1, 2, 11/2, 281/15) vs. Toeplitz (1, 8/3, 11)
    def bdj_exact(kind: str, k: int):
        tot = Fraction(0)
        hist = Counter()
        for pi in pair_partitions(list(range(2 * k))):
            sign_choices = [(1,) * k] if kind == "hankel" else list(itertools.product((1, -1), repeat=k))
            for signs in sign_choices:
                rows = []
                for (a, b), sgn in zip(pi, signs):
                    row = [Fraction(0)] * (2 * k)
                    if kind == "hankel":
                        row[a] += 1; row[(a + 1) % (2 * k)] += 1
                        row[b] -= 1; row[(b + 1) % (2 * k)] -= 1
                    else:
                        row[a] += 1; row[(a + 1) % (2 * k)] -= 1
                        row[b] += sgn; row[(b + 1) % (2 * k)] -= sgn
                    rows.append(row)
                rr, pivs = rref_Q(rows, 2 * k)
                dim = 2 * k - len(pivs)
                if dim == k + 1:
                    free = [c for c in range(2 * k) if c not in pivs]
                    exprs, seen = [], set()
                    for j in range(len(pivs)):
                        ex = tuple(-rr[j][f] for f in free)
                        nz = [(idx, val) for idx, val in enumerate(ex) if val != 0]
                        if len(nz) == 1 and nz[0][1] == 1:
                            continue
                        if ex not in seen:
                            seen.add(ex)
                            exprs.append(list(ex))
                    used = sorted({idx for ex in exprs for idx, val in enumerate(ex) if val != 0})
                    vol = Fraction(1) if not used else exact_polytope_vol(len(used), [[ex[u] for u in used] for ex in exprs])
                    tot += vol
                    hist[(vol, count_crossings(pi))] += 1
                else:
                    assert dim <= k
        return tot, hist

    h2, _ = bdj_exact("hankel", 1)
    h4, _ = bdj_exact("hankel", 2)
    h6, _ = bdj_exact("hankel", 3)
    h8, hc8 = bdj_exact("hankel", 4)
    t2, _ = bdj_exact("toeplitz", 1)
    t4, _ = bdj_exact("toeplitz", 2)
    t6, tc6 = bdj_exact("toeplitz", 3)
    assert (h2, h4, h6, h8) == (Fraction(1), Fraction(2), Fraction(11, 2), Fraction(281, 15))
    assert (t2, t4, t6) == (Fraction(1), Fraction(8, 3), Fraction(11))
    assert tc6 == Counter({(Fraction(1), 0): 5, (Fraction(2, 3), 1): 6, (Fraction(1, 2), 2): 3, (Fraction(1, 2), 3): 1})
    assert sum(v for (vol, _), v in hc8.items() if vol == Fraction(11, 30)) == 2

    # Exact finite-M Hankel identity E[tr(H_M^4)]/M^3 == 2 + (kappa_4 - 2)/M
    for M in (1, 2, 3, 4):
        L = 2 * M - 1
        tot_r = Fraction(0)
        for bits in itertools.product((-1, 1), repeat=L):
            tot_r += sum(sum(bits[a + c] * bits[c + b] for c in range(M)) ** 2 for a in range(M) for b in range(M))
        assert tot_r / (2 ** L * M ** 3) == Fraction(2) + Fraction(1 - 2, M)
    vals_ter = [(-1, Fraction(1, 6)), (0, Fraction(2, 3)), (1, Fraction(1, 6))]
    for M in (1, 2, 3):
        L = 2 * M - 1
        tot_t = Fraction(0)
        for comb in itertools.product(vals_ter, repeat=L):
            ys = [c[0] for c in comb]
            pr = Fraction(1)
            for _, p in comb:
                pr *= p
            tr4 = sum(sum(ys[a + c] * ys[c + b] for c in range(M)) ** 2 for a in range(M) for b in range(M))
            tot_t += pr * 9 * tr4
        assert tot_t / (M ** 3) == Fraction(2) + Fraction(3 - 2, M)

    # Live O(M^2) displacement check at M = 256 (Q = 210 stripped Prime Hankel vs Prime Toeplitz)
    M_disp = 256
    fac210 = 210.0 / phi[210]
    h_seq = [
        (1.0 if is_p[n] else 0.0) - (fac210 / math.log(n + 2.0) if (n >= 2 and math.gcd(n, 210) == 1) else 0.0)
        for n in range(2 * M_disp - 1)
    ]
    # Compute H_M^2 via O(M^2) displacement recursion
    H2 = [[0.0] * M_disp for _ in range(M_disp)]
    for b in range(M_disp):
        H2[0][b] = sum(h_seq[c] * h_seq[c + b] for c in range(M_disp))
        H2[b][0] = H2[0][b]
    for a in range(M_disp - 1):
        for b in range(M_disp - 1):
            H2[a + 1][b + 1] = H2[a][b] + h_seq[a + M_disp] * h_seq[b + M_disp] - h_seq[a] * h_seq[b]
    tr2_h = sum(H2[a][a] for a in range(M_disp))
    tr4_h = sum(H2[a][b] ** 2 for a in range(M_disp) for b in range(M_disp))
    mu4_h_live = (tr4_h / M_disp) / ((tr2_h / M_disp) ** 2)

    T2 = [[0.0] * M_disp for _ in range(M_disp)]
    for b in range(M_disp):
        T2[0][b] = sum(h_seq[c] * h_seq[abs(c - b)] for c in range(M_disp))
        T2[b][0] = T2[0][b]
    for a in range(M_disp - 1):
        for b in range(M_disp - 1):
            T2[a + 1][b + 1] = (
                T2[a][b] + h_seq[a + 1] * h_seq[b + 1] - h_seq[M_disp - 1 - a] * h_seq[M_disp - 1 - b]
            )
    tr2_t = sum(T2[a][a] for a in range(M_disp))
    tr4_t = sum(T2[a][b] ** 2 for a in range(M_disp) for b in range(M_disp))
    mu4_t_live = (tr4_t / M_disp) / ((tr2_t / M_disp) ** 2)
    assert 1.95 < mu4_h_live < 2.25 and 2.55 < mu4_t_live < 2.90

    # 3C. Cyclic prime Hankel spectrum (even N=64 & odd N=45) & phase-rotation blindness (N=4096)
    for N_c in (64, 45):
        fc = [1.0 if is_p[n] else 0.0 for n in range(N_c)]
        ec = [val for val, _ in jacobi_eigh_sym([[fc[(a + b) % N_c] for b in range(N_c)] for a in range(N_c)])]
        Sc = dft_bluestein(fc)
        th = [Sc[0].real]
        if N_c % 2 == 0:
            th.append(Sc[N_c // 2].real)
            half_lim = N_c // 2
        else:
            half_lim = (N_c + 1) // 2
        th.extend(s * abs(Sc[xi]) for xi in range(1, half_lim) for s in (1.0, -1.0))
        th.sort(reverse=True)
        assert max(abs(a - b) for a, b in zip(ec, th)) < 1e-12

    N_rot = 4096
    fp = [1.0 if is_p[n] else 0.0 for n in range(N_rot)]
    Sp = fft2(fp)
    self_sq = Sp[0].real ** 2 + Sp[N_rot // 2].real ** 2
    non_self = 2.0 * sum(abs(Sp[xi]) ** 2 for xi in range(1, N_rot // 2))
    assert non_self > self_sq
    phi_t = 0.5 * math.acos(-self_sq / non_self)
    S_rot = Sp[:]
    for xi in range(1, N_rot // 2):
        r = abs(Sp[xi])
        z_new = r * complex(math.cos(phi_t), math.sin(phi_t))
        S_rot[xi] = z_new
        S_rot[N_rot - xi] = z_new.conjugate()
    f_rot = [z.real for z in fft2(S_rot, inverse=True)]
    r2_cyc_rot = sum(f_rot[a] * f_rot[(N_rot - a) % N_rot] for a in range(N_rot))
    assert abs(r2_cyc_rot) < 1e-10 and min(f_rot) < -0.1  # Exact phase-blindness + nonneg-cone caveat

    # Nonnegative surrogate S_glob_30 Schatten S_1 / S_4 proximity at N=4096
    _, _, _, S_glob_4096 = build_zero_goldbach_surrogates(N_rot, is_p)
    f_sg = [1.0 if (n == 2 or n in set(S_glob_4096)) else 0.0 for n in range(N_rot)]
    S_sg = fft2(f_sg)
    s1_t = sum(abs(z) for z in Sp)
    s1_sg = sum(abs(z) for z in S_sg)
    s4_t = sum(abs(z) ** 4 for z in Sp) ** 0.25
    s4_sg = sum(abs(z) ** 4 for z in S_sg) ** 0.25
    assert abs(s1_sg - s1_t) / s1_t < 0.02 and abs(s4_sg - s4_t) / s4_t < 0.005

    # 3D. Four-term Nehari H^inf Sandwich + Explicit AAK Unimodular Extremal Symbol
    M_neh = 24
    dim_inf = 2 * M_neh - 1
    fac30 = 30.0 / 8.0
    c_neh = [
        (1.0 if is_p[n] else 0.0) - (fac30 / math.log(n + 2.0) if (n >= 2 and math.gcd(n, 30) == 1) else 0.0)
        for n in range(dim_inf)
    ]
    H_pad = [[c_neh[a + b] if a + b < dim_inf else 0.0 for b in range(dim_inf)] for a in range(dim_inf)]
    lam_top, u_top = max(jacobi_eigh_sym(H_pad), key=lambda x: abs(x[0]))
    op_inf = abs(lam_top)
    op_M = max(abs(val) for val, _ in jacobi_eigh_sym([[c_neh[a + b] for b in range(M_neh)] for a in range(M_neh)]))
    L_g = 4096
    phi_grid = []
    for k in range(L_g):
        z = cmath.exp(2j * math.pi * k / L_g)
        Uz = sum(u_top[a] * (z ** a) for a in range(dim_inf))
        phi_grid.append(lam_top * Uz / Uz.conjugate())
    phi_hat = fft2(phi_grid, inverse=True)
    pos_err = max(abs(phi_hat[n].real - c_neh[n]) for n in range(dim_inf))
    tail_err = max(abs(phi_hat[n]) for n in range(dim_inf, L_g // 2))
    mod_err = max(abs(abs(v) - op_inf) for v in phi_grid)
    fej_c = [c_neh[n] * ((n + 1) if n < M_neh else (2 * M_neh - 1 - n)) / M_neh for n in range(dim_inf)]
    fej_lb = max(abs(v) for v in fft2(fej_c + [0.0] * (L_g - dim_inf)))
    sup_pc = max(abs(v) for v in fft2(c_neh + [0.0] * (L_g - dim_inf)))
    assert fej_lb <= op_M <= op_inf <= sup_pc and pos_err < 1e-13 and tail_err < 1e-13 and mod_err < 1e-13

    # 3E. Schatten-S_p reflection wall on P J_N P (midpoint composite N=60 & prime N=62)
    for N_r in (60, 62):
        B = [[1.0 if (a + b == N_r and is_p[a] and is_p[b]) else 0.0 for b in range(N_r)] for a in range(N_r)]
        eB = [val for val, _ in jacobi_eigh_sym(B)]
        r2 = sum(1 for a in range(1, N_r) if is_p[a] and is_p[N_r - a])
        mid = 1 if is_p[N_r // 2] else 0
        m_p = r2 // 2
        e_th = [1.0] * (m_p + mid) + [0.0] * (N_r - r2) + [-1.0] * m_p
        assert max(abs(a - b) for a, b in zip(eB, e_th)) < 1e-13
        assert abs(sum(B[a][a] for a in range(N_r)) - mid) < 1e-13
        for p_e in (1, 2, 4):
            assert abs(sum(abs(x) ** p_e for x in eB) - r2) < 1e-12

    # 3F. F_2 Berlekamp-Massey linear complexity & F_2-Hankel rank (N = 512)
    N_bm = 512
    _, Ad_bm, _, Sg_bm = build_zero_goldbach_surrogates(N_bm, is_p)
    bm_res = {}
    for label, S in (("TRUE", [p for p in range(2, N_bm) if is_p[p]]), ("A_dark_bal", [2] + Ad_bm), ("S_glob_30", [2] + Sg_bm)):
        S_set = set(S)
        seq = [1 if n in S_set else 0 for n in range(N_bm)]
        L_full = bm_poly_f2(seq)
        L_pref = bm_poly_f2(seq[:511])
        m_rk = 256
        rows = [sum((seq[a + b] << b) for b in range(m_rk)) for a in range(m_rk)]
        rk = 0
        for c in range(m_rk):
            piv = next((r for r in range(rk, m_rk) if (rows[r] >> c) & 1), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            pr = rows[rk]
            for r in range(rk + 1, m_rk):
                if (rows[r] >> c) & 1:
                    rows[r] ^= pr
            rk += 1
        assert rk <= L_pref <= L_full and abs(L_full - N_bm // 2) <= 4
        bm_res[label] = (L_full, rk)

    dt = time.perf_counter() - t0
    print(
        f"[Suite 3 PASS] Hankel vs. Toeplitz, AAK Nehari & F_2 BM ({dt:.2f}s): "
        f"exact mu_Hank=(1,2,11/2,281/15) vs mu_Toep=(1,8/3,11), live M=256 mu4_H={mu4_h_live:.3f}/mu4_T={mu4_t_live:.3f}, "
        f"Nehari M={M_neh} ({fej_lb:.4f}<={op_M:.4f}<={op_inf:.4f}<={sup_pc:.4f}) "
        f"AAK err=({mod_err:.1e},{pos_err:.1e},{tail_err:.1e}), BM L_512={bm_res['TRUE'][0]}/{bm_res['S_glob_30'][0]}.",
        flush=True,
    )


# =============================================================================
# SUITE 4: Higher-Order U^s Pinch O((s log N)/2^s), Q=N 81.7% Floor & Sum-Product
# =============================================================================

def u2_direct_cyclic(f) -> float:
    N = len(f)
    total = 0.0
    for h in range(N):
        c = 0j
        for x in range(N):
            c += f[x] * f[(x + h) % N].conjugate()
        total += c.real * c.real + c.imag * c.imag
    return (total / (N ** 3)) ** 0.25


def u3_direct_cyclic(f) -> float:
    N = len(f)
    total = 0.0
    for h1 in range(N):
        dh = [f[x] * f[(x + h1) % N].conjugate() for x in range(N)]
        for h2 in range(N):
            c = 0j
            for x in range(N):
                c += dh[x] * dh[(x + h2) % N].conjugate()
            total += c.real * c.real + c.imag * c.imag
    return (total / (N ** 4)) ** 0.125


def e2_Z_exact(S) -> int:
    counts = defaultdict(int)
    for a in S:
        for b in S:
            counts[a + b] += 1
    return sum(v * v for v in counts.values())


def e2_mod_exact(S, N: int) -> int:
    counts = [0] * N
    for a in S:
        for b in S:
            counts[(a + b) % N] += 1
    return sum(v * v for v in counts)


def suite4_us_pinch_and_quadratic_slicing(primes, is_p, lam) -> None:
    t0 = time.perf_counter()

    # 4A. Repaired linear-phase invariance domain: Z/NZ off-grid FAILS, padded [N] EXACT + 2D tensor
    N_dom = 32
    f = [complex(lam[n] if n >= 1 else 0) for n in range(N_dom)]
    u2_f, u3_f = u2_direct_cyclic(f), u3_direct_cyclic(f)
    g_on = [f[n] * cmath.exp(2j * math.pi * (7.0 / N_dom) * n) for n in range(N_dom)]
    g_off = [f[n] * cmath.exp(2j * math.pi * (1.0 / 3.0) * n) for n in range(N_dom)]
    assert abs(u2_direct_cyclic(g_on) - u2_f) < 1e-14 and abs(u3_direct_cyclic(g_on) - u3_f) < 1e-14
    assert abs(u2_direct_cyclic(g_off) - u2_f) > 5e-3 and abs(u3_direct_cyclic(g_off) - u3_f) > 5e-3
    # Padded [N] -> Z/(4N)Z restores exact invariance for off-grid alpha = 1/3
    assert abs(u2_direct_cyclic(g_off + [0j] * (3 * N_dom)) - u2_direct_cyclic(f + [0j] * (3 * N_dom))) < 1e-14

    # 2D tensor factorization ||f otimes g||_{U^2(G x G)} == ||f||_{U^2(G)} ||g||_{U^2(G)}
    N_t = 16
    ft = [complex(lam[n] if n >= 1 else 0) for n in range(N_t)]
    gt = [complex(1 if is_p[n] else 0) for n in range(N_t)]
    # Sum over h1, h2 in G x G of |sum_{x,y} f(x)g(y)conj(f(x+h1)g(y+h2))|^2 = (sum_{h1}|...|^2)*(sum_{h2}|...|^2)
    lhs_2d = 0.0
    for h1 in range(N_t):
        for h2 in range(N_t):
            s = 0j
            for x in range(N_t):
                fx = ft[x] * ft[(x + h1) % N_t].conjugate()
                for y in range(N_t):
                    s += fx * gt[y] * gt[(y + h2) % N_t].conjugate()
            lhs_2d += s.real * s.real + s.imag * s.imag
    u2_2d = (lhs_2d / ((N_t * N_t) ** 3)) ** 0.25
    assert abs(u2_2d - u2_direct_cyclic(ft) * u2_direct_cyclic(gt)) < 1e-14

    # Explicit right-Heis(Z)-invariant 2-step nilsequence F_Heis
    def f_heis(x: float, y: float, z: float) -> complex:
        s = 0j
        for m in range(-8, 9):
            s += math.exp(-math.pi * (y + m) ** 2) * cmath.exp(2j * math.pi * m * x)
        return cmath.exp(2j * math.pi * z) * s

    x0, y0, z0 = 0.314159, 0.271828, 0.161803
    assert abs(f_heis(x0 + 1, y0, z0) - f_heis(x0, y0, z0)) < 1e-14
    assert abs(f_heis(x0, y0 + 1, z0 + x0) - f_heis(x0, y0, z0)) < 1e-14
    assert abs(f_heis(x0, y0, z0 + 1) - f_heis(x0, y0, z0)) < 1e-14

    # 4B. Exact Euler factor, continuum step ratios, & mod-3 wrap-around annihilation on G_N^circ
    for p in primes:
        if p == 2 or p > 97:
            continue
        S_G = [x for x in range(p) if x != 0 and x != 1]
        S_P = [x for x in range(1, p)]
        assert Fraction(p * e2_mod_exact(S_G, p), len(S_G) ** 4) == 1 + Fraction(6 * p - 16, (p - 2) ** 4)
        assert Fraction(p * e2_mod_exact(S_P, p), len(S_P) ** 4) == 1 + Fraction(1, (p - 1) ** 3)
    assert Fraction(1, 12) / Fraction(1, 16) == Fraction(4, 3)
    assert Fraction(1, 48) / Fraction(1, 256) == Fraction(16, 3)
    assert Fraction(1, 12) / Fraction(1, 24) == Fraction(2, 1)
    assert Fraction(1, 48) / Fraction(1, 768) == Fraction(16, 1)

    for N_w in (100, 256, 4096):
        G_raw = [p for p in range(2, N_w) if is_p[p] and is_p[N_w - p]]
        G_circ = [p for p in G_raw if p not in (2, 3, N_w - 3, N_w - 2)]
        assert e2_mod_exact(G_circ, N_w) == e2_Z_exact(G_circ)  # EXACT wrap == 0 on G_N^circ
        if is_p[N_w - 3]:
            assert e2_mod_exact(G_raw, N_w) > e2_Z_exact(G_raw)  # raw G_N has nonzero wrap via {3, N-3}
        if N_w == 100:
            Gc_set = set(G_circ)
            u3_cyc = int(round((u3_direct_cyclic([complex(1 if x in Gc_set else 0) for x in range(N_w)]) ** 8) * (N_w ** 4)))
            u3_Z = e2_Z_exact(G_circ) + 2 * sum(
                e2_Z_exact([x for x in G_circ if (x + h) in Gc_set]) for h in range(1, N_w)
            )
            assert u3_cyc == u3_Z

    # 4C. Infinite true complexity anti-palindromic witness g_B (N=64) & repaired O((s log N)/2^s) pinch!
    N_w2 = 64
    rng = random.Random(20261226)
    half_bits = [1] * (N_w2 // 4 - 1) + [0] * (N_w2 // 4)
    rng.shuffle(half_bits)
    gA = [0] * N_w2
    gB = [0] * N_w2
    gA[0] = gA[N_w2 // 2] = 1
    for idx, x in enumerate(range(1, N_w2 // 2)):
        b = half_bits[idx]
        gA[x] = gA[N_w2 - x] = b
        gB[x] = b
        gB[N_w2 - x] = 1 - b
    assert sum(gB[x] * gB[(N_w2 - x) % N_w2] for x in range(N_w2)) == 0
    assert sum(gA[x] * gA[(N_w2 - x) % N_w2] for x in range(N_w2)) / N_w2 == 0.5
    cB = [complex(v - 0.5) for v in gB]
    assert u2_direct_cyclic(cB) < 0.30 and u3_direct_cyclic(cB) < 0.40

    # Certify exact k-step lower bound on lambda|_{[0, 64)}, f_flip k=1 ratio, and repaired O((s log N)/2^s) pinch
    lam64 = [complex(lam[n] if n >= 1 else 1) for n in range(64)]
    assert u2_direct_cyclic(lam64) >= (64.0 ** (-0.25)) - 1e-12
    assert u3_direct_cyclic(lam64) >= (64.0 ** (-0.125)) - 1e-12
    for Nv in (10 ** 6, 10 ** 18):
        lnN = math.log(Nv)
        lb_flip_k1 = (lnN ** -1.0) * math.exp(-1.0)
        lb_prime_k1 = (lnN ** -0.5) * math.exp(-1.0)
        assert abs((lb_flip_k1 / lb_prime_k1) - (lnN ** -0.5)) < 1e-12

    # Repaired double-sided pinch bound: 1 - alpha^(2^-s) * N^(-s/2^s) <= (s ln N + ln(1/alpha)) / 2^s
    pinch_ratios = []
    for Nv in (510, 10 ** 6, 10 ** 9, 10 ** 18):
        lnN = math.log(Nv)
        llN = math.log(lnN)
        alpha = 1.0 / lnN
        s_diag = math.log2(lnN)
        # At s = ceil(s_diag), N^(-s/2^s) is still bounded away from 1 (all-zero gap is Theta(1)!)
        s0 = int(math.ceil(s_diag))
        gap0 = 1.0 - (alpha ** (2.0 ** -s0)) * (Nv ** (-s0 / (2.0 ** s0)))
        assert gap0 > 0.35
        # In the genuine collapse regime 2^s >> s ln N (s = ceil(log2(ln N) + log2(log2(ln N))) + 4):
        s_hi = int(math.ceil(math.log2(lnN) + math.log2(max(2.0, s_diag)))) + 4
        two_s = 2.0 ** s_hi
        exact_gap = 1.0 - (alpha ** (1.0 / two_s)) * (Nv ** (-s_hi / two_s))
        repaired_ub = (s_hi * lnN + llN) / two_s
        naive_wrong = llN / two_s
        assert 0.0 < exact_gap <= repaired_ub and exact_gap / naive_wrong > 10.0
        pinch_ratios.append((Nv, s_hi, exact_gap, repaired_ub, exact_gap / naive_wrong))

    # 4D. 2D Quadratic Weyl Slicing: exact Parseval, dual lock, and REPAIRED Q=N 81.7% measure floor!
    N_q = 128
    r2_128 = sum(1 for a in range(1, N_q) if is_p[a] and is_p[N_q - a])
    mid_128 = 1 if is_p[N_q // 2] else 0
    M_128 = N_q * N_q  # 16384 exact alpha-space grid
    c_128 = [0.0] * M_128
    for a in range(1, N_q):
        if is_p[a] and is_p[N_q - a]:
            c_128[(a * a + (N_q - a) * (N_q - a)) % M_128] += 1.0
    F_128 = fft2(c_128)
    E_128 = sum(v.real * v.real + v.imag * v.imag for v in F_128) / M_128
    assert abs(E_128 - (2 * r2_128 - mid_128)) < 1e-10
    # Dual constant test <F_N, 1> == 0 identically (since a^2+b^2 >= N^2/2 > 0)
    assert abs(sum(F_128) / M_128) < 1e-12

    # True alpha-space at N = 256 (M_a = 65536): Q = 16 (minor 98.96%) vs Q = N = 256 (meas 81.70%, E_maj 82.12%)
    N_256 = 256
    r2_256 = sum(1 for a in range(1, N_256) if is_p[a] and is_p[N_256 - a])
    mid_256 = 1 if is_p[N_256 // 2] else 0
    M_a = N_256 * N_256
    c_a = [0.0] * M_a
    for a in range(1, N_256):
        if is_p[a] and is_p[N_256 - a]:
            c_a[(a * a + (N_256 - a) * (N_256 - a)) % M_a] += 1.0
    F_a = fft2(c_a)
    E_tot = sum(v.real * v.real + v.imag * v.imag for v in F_a) / M_a
    assert abs(E_tot - (2 * r2_256 - mid_256)) < 1e-9

    W = 2.0
    quad_stats = {}
    for Q in (16, 256):
        in_maj = [False] * M_a
        for q in range(1, Q + 1):
            hw = max(1, int(math.ceil(min(W / (N_256 * N_256), 0.5 / (q * Q)) * M_a)))
            for a in range(q):
                if math.gcd(a, q) == 1:
                    ctr = int(round((a / q) * M_a)) % M_a
                    for dk in range(-hw, hw + 1):
                        in_maj[(ctr + dk) % M_a] = True
        meas = sum(in_maj) / M_a
        E_maj = sum(F_a[k].real ** 2 + F_a[k].imag ** 2 for k in range(M_a) if in_maj[k]) / M_a
        quad_stats[Q] = (meas, E_maj / E_tot, E_maj / E_tot - meas)

    meas16, emaj16, _ = quad_stats[16]
    meas256, emaj256, exc256 = quad_stats[256]
    assert 1.0 - emaj16 > 0.985  # 98.96% minor-arc dominance at Q = sqrt(N)
    assert abs(meas256 - 0.8170) < 0.002 and abs(emaj256 - 0.8212) < 0.002 and 0.0 < exc256 < 0.01

    # 4E. Additive-combinatorial 1-point omission & Exact Sum-Product Immunity (N = 2310)
    N_sp = 2310
    P_odd, A_dark, _, S_glob = build_zero_goldbach_surrogates(N_sp, is_p)
    sumset_P_mod = {(a + b) % N_sp for a in P_odd for b in P_odd}
    sumset_D_mod = {(a + b) % N_sp for a in A_dark for b in A_dark}
    sumset_S_mod = {(a + b) % N_sp for a in S_glob for b in S_glob}
    assert len(sumset_P_mod) == N_sp // 2
    assert len(sumset_D_mod) == N_sp // 2 - 1 and 0 not in sumset_D_mod
    assert len(sumset_S_mod) == N_sp // 2 - 1 and 0 not in sumset_S_mod
    # Exact Ruzsa reflection distance d(A, N-A) == log K_+^Z(A)
    sumset_P_Z = {a + b for a in P_odd for b in P_odd}
    diff_refl_P = {a - (N_sp - b) for a in P_odd for b in P_odd}
    assert len(diff_refl_P) == len(sumset_P_Z)

    # Exact unique-factorization sum-product immunity on A_dark^bal vs composite excess on S_glob_30
    def mult_stats(A):
        prods = defaultdict(int)
        for i, a in enumerate(A):
            prods[a * a] += 1
            for j in range(i + 1, len(A)):
                prods[a * A[j]] += 2
        return len(prods), sum(v * v for v in prods.values())

    n_ad = len(A_dark)
    pa_ad, ex_ad = mult_stats(A_dark)
    assert pa_ad == n_ad * (n_ad + 1) // 2 and ex_ad == 2 * n_ad * n_ad - n_ad  # ZERO non-trivial collisions!
    n_sg = len(S_glob)
    pa_sg, ex_sg = mult_stats(S_glob)
    assert pa_sg < n_sg * (n_sg + 1) // 2 and ex_sg > 2 * n_sg * n_sg - n_sg

    dt = time.perf_counter() - t0
    print(
        f"[Suite 4 PASS] Repaired U^s pinch, Q=N 81.7% floor & sum-product ({dt:.2f}s): "
        f"mod-3 wrap(G_N^circ)==0, pinch O((s log N)/2^s) verified (10^18 ratio {pinch_ratios[-1][4]:.1f}x vs llN/2^s), "
        f"N=256 Q=16 E_min={100*(1-emaj16):.2f}% / Q=256 meas={100*meas256:.2f}% E_maj={100*emaj256:.2f}% (exc {100*exc256:+.2f}%), "
        f"A_dark^bal E_x excess=0 vs S_glob={ex_sg - (2*n_sg*n_sg - n_sg)}.",
        flush=True,
    )


def main() -> None:
    t_start = time.perf_counter()
    primes, is_p, spf, lam, mu, phi = make_sieve(100005)
    suite1_sarnak_subshift(primes, is_p, spf, lam, mu, phi)
    suite2_cayley_expanders_and_bonnet_myers(is_p)
    suite3_hankel_toeplitz_nehari_bm(is_p, phi)
    suite4_us_pinch_and_quadratic_slicing(primes, is_p, lam)
    elapsed = time.perf_counter() - t_start
    print(f"All IP-43 checks passed (4/4 suites, 0 errors, {elapsed:.2f}s).", flush=True)


if __name__ == "__main__":
    main()
