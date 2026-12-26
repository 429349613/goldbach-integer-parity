#!/usr/bin/env python3
"""
Finite checks of multiplicative Sidon bounds, seven primality tests and Beurling L2 examples.

Author: nap
Policy: Pure Python 3 standard library only, zero external deps, zero PII.
Run:    python -E -S -B -X utf8 verify.py

Finite tests, with no assertion of an asymptotic theorem:
  Part 1: A_ext (including the fixed-C counterexample), QuadProd, P2/P3
          samples, and the modulus-3 bias of A_del.
  Part 2: Conditional threshold calculations, sampled DFT and Boolean moments.
  Part 3: Beurling L2, semiprime shadows and five feasible S_UF choices.
  Part 4: Seven finite non-factoring primality-witness examples
          (Kronecker-Hurwitz/Gauss genus, weight-1 S_3 level-23 cusp form, Artin order,
          split/Fibonacci 2-torus, binary quadratic norm diff, mod-3 arithmetic
          derivative, and Joint-Product Euler / Dual-Torus W_JointFL).
"""
import cmath
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
import math
import random
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not run with -O)")


# =============================================================================
# Shared Arithmetic Tables & 6-Kill (+ 7th Kill) Adversary Battery
# =============================================================================

def sieve_tables(limit):
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == j:
                        spf[j] = i
        p = spf[i]
        q = i // p
        lam[i] = -lam[q]
        if q % p == 0:
            mu[i] = 0
            omega[i] = omega[q]
        else:
            mu[i] = -mu[q]
            omega[i] = omega[q] + 1
    is_p = bytearray(limit + 1)
    for p in primes:
        is_p[p] = 1
    return spf, mu, lam, omega, is_p, primes


def divisors(n):
    res = []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            res.append(d)
            if d * d != n:
                res.append(n // d)
    return res


def factorize(n, spf):
    res = {}
    while n > 1:
        p = spf[n]
        c = 0
        while n % p == 0:
            n //= p
            c += 1
        res[p] = c
    return res


def prime_factors_distinct(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        res.append(p)
        while n % p == 0:
            n //= p
    return res


def squarefree_divisors(n, spf, max_d=None):
    pfs = prime_factors_distinct(n, spf)
    divs = [(1, 1, 0)]
    for p in pfs:
        nxt = []
        for d, m, w in divs:
            nd = d * p
            if max_d is None or nd <= max_d:
                nxt.append((nd, -m, w + 1))
        divs.extend(nxt)
    return divs


def v2(n):
    if n == 0:
        return 999
    c = 0
    while (n & 1) == 0:
        c += 1
        n >>= 1
    return c


def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def mult_order_prime_power(a, p, e, spf):
    mod = p ** e
    a %= mod
    phi = (p - 1) * (p ** (e - 1))
    fac = factorize(p - 1, spf)
    if e > 1:
        fac[p] = fac.get(p, 0) + (e - 1)
    ord_val = phi
    for q in fac:
        while ord_val % q == 0 and pow(a, ord_val // q, mod) == 1:
            ord_val //= q
    return ord_val


def mult_order(a, m, spf):
    fac = factorize(m, spf)
    res = 1
    for p, e in fac.items():
        res = math.lcm(res, mult_order_prime_power(a, p, e, spf))
    return res


def carmichael_lambda(n, spf):
    fac = factorize(n, spf)
    res = 1
    for p, e in fac.items():
        c = (1 << (e - 2)) if (p == 2 and e >= 3) else ((p - 1) * (p ** (e - 1)))
        res = math.lcm(res, c)
    return res


def fib_mod(k, mod):
    a, b = 0, 1
    for bit in bin(k)[2:]:
        c = (a * ((2 * b - a) % mod)) % mod
        d = (a * a + b * b) % mod
        if bit == "1":
            a, b = d, (c + d) % mod
        else:
            a, b = c, d
    return a


def build_6_adversaries(N, is_p, lam, spf, Q_cut, seed=20261225):
    rng = random.Random(seed + N)

    # f_flip^rand
    f_flip = [0] * N
    for m in range(2, N):
        if is_p[m]:
            f_flip[m] = 1
    for p in range(2, N // 2 + 1):
        q = N - p
        if is_p[p] and is_p[q]:
            if p == q:
                f_flip[p] = 0
            elif rng.random() < 0.5:
                f_flip[p], f_flip[q] = 0, 2
            else:
                f_flip[p], f_flip[q] = 2, 0
    assert sum(f_flip[m] * f_flip[N - m] for m in range(1, N)) == 0
    assert set(f_flip).issubset({0, 1, 2})

    # f_bool^{mod N}
    units = [a for a in range(1, N) if math.gcd(a, N) == 1]
    f_bool = [0] * N
    for a in units:
        if is_p[a]:
            f_bool[a] = 1
    deleted = 0
    for a in units:
        b = N - a
        if a < b and f_bool[a] == 1 and f_bool[b] == 1:
            if rng.random() < 0.5:
                f_bool[a] = 0
            else:
                f_bool[b] = 0
            deleted += 1
        elif a == b and f_bool[a] == 1:
            f_bool[a] = 0
            deleted += 1
    cands = [a for a in units if a < N - a and f_bool[a] == 0 and f_bool[N - a] == 0]
    rng.shuffle(cands)
    added = 0
    for a in cands:
        if added >= deleted:
            break
        f_bool[a] = 1
        added += 1
    assert sum(f_bool[m] * f_bool[N - m] for m in range(1, N)) == 0
    assert set(f_bool).issubset({0, 1})

    # S_alpha (PNT-profiled Q_cut-rough Boolean set, r(N) == 0)
    rough = [n for n in range(2, N) if spf[n] > Q_cut and n != N // 2]
    rough_set = set(rough)
    B = max(250, N // 25)
    rho = {}
    for start in range(2, N, B):
        end = min(N, start + B)
        pr_cnt = sum(1 for x in range(start, end) if is_p[x])
        rg = [x for x in range(start, end) if x in rough_set]
        d = min(0.495, pr_cnt / max(1, len(rg)))
        for x in rg:
            rho[x] = d
    S_alpha = [0] * N
    visited = set()
    for m in rough:
        if m in visited:
            continue
        n = N - m
        if n in rough_set and n != m:
            visited.add(m)
            visited.add(n)
            rm, rn = rho[m], rho[n]
            if rm + rn > 0.99:
                sc = 0.99 / (rm + rn)
                rm *= sc
                rn *= sc
            u = rng.random()
            if u < rm:
                S_alpha[m] = 1
            elif u < rm + rn:
                S_alpha[n] = 1
        else:
            visited.add(m)
            if rng.random() < rho[m]:
                S_alpha[m] = 1
    assert sum(S_alpha[m] * S_alpha[N - m] for m in range(1, N)) == 0
    assert set(S_alpha).issubset({0, 1})
    assert all(spf[n] > Q_cut for n in range(2, N) if S_alpha[n])

    return f_flip, f_bool, S_alpha, rho


def eval_single_sided_6adv(N, vals_on_m, mask_m, is_p, lam, f_flip, f_bool, S_alpha):
    s_T = s_wm = s_wp = s_ev = s_fl = s_bo = s_sa = 0.0
    for m in mask_m:
        v = vals_on_m[m]
        p = N - m
        if is_p[p]:
            s_T += v
            lm = lam[m]
            s_wm += (1 + lm) * v
            s_wp += (1 - lm) * v
            wev = (1 + lm) * (1 - is_p[m])
            s_ev += wev * v
        if f_flip[p]:
            s_fl += f_flip[p] * v
        if f_bool[p]:
            s_bo += f_bool[p] * v
        if S_alpha[p]:
            s_sa += S_alpha[p] * v
    return s_T, s_wm, s_wp, s_ev, s_fl, s_bo, s_sa


# =============================================================================
# PART 1: Multiplicative-Sidon Rigidity W2.1, QuadProd W2.2, Enemy E** & A_del
# =============================================================================

def count_triples_and_eoff(A_arr, N, eoff_cap=10000):
    elems = [x for x in range(2, N) if A_arr[x] > 0]
    elem_set = set(elems)
    triples = 0
    for i, a in enumerate(elems):
        if a * a >= N:
            break
        for j in range(i, len(elems)):
            ab = a * elems[j]
            if ab >= N:
                break
            if ab in elem_set:
                triples += 1
    sub = [x for x in elems if x <= eoff_cap]
    r_map = defaultdict(int)
    for i in range(len(sub)):
        a = sub[i]
        r_map[a * a] += 1
        for j in range(i + 1, len(sub)):
            r_map[a * sub[j]] += 2
    e_tot = sum(c * c for c in r_map.values())
    e_diag = 2 * len(sub) * len(sub) - len(sub)
    return triples, e_tot - e_diag, len(elems)


def count_c4_eoff_upper_composites(comp_list, spf):
    """Exact lower bound on E_x^{off}(A) coming from 4-cycles in bipartite factorizations of composites."""
    adj = defaultdict(list)
    for c in comp_list:
        p = spf[c]
        adj[p].append(c // p)
    pair_cnt = defaultdict(int)
    for p, cofs in adj.items():
        L = len(cofs)
        for i in range(L):
            a = cofs[i]
            for j in range(i + 1, L):
                b = cofs[j]
                key = (a, b) if a < b else (b, a)
                pair_cnt[key] += 1
    c4 = sum(v * (v - 1) // 2 for v in pair_cnt.values())
    return 8 * c4


def count_quad_prod(A_arr, N, spf):
    M = N // 2
    diag = cross = 0
    for t in range(0, M - 1):
        m, n = M - t, M + t
        if m < 2 or n >= N:
            continue
        fac = defaultdict(int)
        for x in (m, n):
            while x > 1:
                p = spf[x]
                fac[p] += 1
                x //= p
        Q = m * n
        divs = [1]
        for p, e in fac.items():
            cur = list(divs)
            pk = 1
            for _ in range(e):
                pk *= p
                for d in cur:
                    nd = d * pk
                    if nd < N:
                        divs.append(nd)
        for d in divs:
            q = Q // d
            if d <= q < N and A_arr[d] and A_arr[q]:
                if d == m and q == n:
                    diag += 1
                else:
                    cross += 1
    return diag, cross


def character_max(diff, limit, spf):
    """Enumerate the full finite unit-group dual, imprimitive characters included."""
    best = (0.0, 0, ())
    for q in range(3, limit + 1):
        parts = []
        for p, e in factorize(q, spf).items():
            modulus = p**e
            if p != 2:
                order = (p-1) * p**(e-1)
                g = next(a for a in range(2, modulus) if a % p and
                         all(pow(a, order//r, modulus) != 1 for r in factorize(order, spf)))
                parts.append((modulus, order, {pow(g, k, modulus): k for k in range(order)}))
            elif e >= 2:
                order = modulus // 4
                sign, powers = {}, {}
                for k in range(order):
                    u = pow(5, k, modulus)
                    sign[u], sign[modulus-u] = 0, 1
                    powers[u] = powers[modulus-u] = k
                parts.extend([(modulus, 2, sign), (modulus, order, powers)])
        units = [a for a in range(1, q) if math.gcd(a, q) == 1]
        coords = {a: tuple(table[a % m] for m, _, table in parts) for a in units}
        assert len(set(coords.values())) == len(units) == math.prod(k for _, k, _ in parts)
        counts = Counter()
        for x, weight in diff.items():
            counts[x % q] += weight
        orders = [k for _, k, _ in parts]
        for ks in product(*(range(k) for k in orders)):
            if not any(ks):
                continue
            s = sum(counts[a] * cmath.exp(2j * math.pi * sum(
                v*k/d for v, k, d in zip(coords[a], ks, orders))) for a in units)
            best = max(best, (abs(s), q, ks))
    return best


def verify_part1_sidon(spf, mu, lam, omega, is_p, adv_cache):
    t0 = time.perf_counter()
    print("=" * 78)
    print("PART 1: Multiplicative-Sidon Rigidity (W2.1-W2.3), Enemy E**(P2/P3) & A_del")
    print("=" * 78)

    # The unique large factor of each inserted product identifies that
    # generator in every factorization. Then recover the remaining primes.
    for N_ext, y, size, diff in ((40014, 7, 463, 930), (40014, 19, 224, 456),
                                  (40014, 50, 87, 189), (40014, 10, 463, 930),
                                  (60666, 11, 578, 1161), (200004, 12, 1712, 3429)):
        true = {p for p in range(2, N_ext) if is_p[p]}
        q0 = min(p for p in true if p > y)
        replaced = {p for p in true if p*p > N_ext and p*q0 < N_ext}
        composite = {q0*p for p in replaced}
        A = {p for p in true-replaced if p > y} | composite
        assert all(factorize(q0*p, spf) == {q0: 1, p: 1} and p not in A for p in replaced)
        assert len(true)-len(A) == sum(p <= y for p in true)
        assert len(A ^ true) == diff and len(composite) == size and min(spf[m] for m in A) > y
        if N_ext == 40014 and y != 10:
            arr = [int(x in A) for x in range(N_ext)]
            assert count_triples_and_eoff(arr, N_ext, eoff_cap=12000) == (0, 0, len(A))
        print(f"  [1A] A_ext N={N_ext} y={y} q0={q0} |C|={size} symdiff={diff} private-factor test passed")

    for N, expected in ((65536, (-435, -435)), (131072, (749, 749)), (200002, (-1171, -1170))):
        chi3 = (0, 1, -1)
        options = [(chi3[p%3], chi3[(N-p)%3]) for p in range(2, N//2+1) if is_p[p] and is_p[N-p]]
        lo, hi = sum(map(min, options)), sum(map(max, options))
        assert (lo, hi) == expected and lo*hi > 0 and min(abs(lo), abs(hi)) >= len(options)-2
        print(f"  [1A] A_del N={N} K={len(options)} all choices: deleted chi3 sum in [{lo},{hi}]")

    # Comparison on the three samples divisible by 3.
    for N, _ in [(40014, 7), (60666, 7), (200004, 11)]:
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        P_arr = [1 if is_p[x] else 0 for x in range(N)]
        pi_N = sum(P_arr)
        r_ord = sum(P_arr[m] * P_arr[N - m] for m in range(1, N))
        diag_P = 1 if is_p[N // 2] else 0

        # 7th Kill A_del(N)
        rng = random.Random(20261225 + 7 * N)
        A_del = list(P_arr)
        r_pairs = 0
        for p in range(2, N // 2 + 1):
            q = N - p
            if is_p[p] and is_p[q]:
                if p == q:
                    A_del[p] = 0
                else:
                    r_pairs += 1
                    if rng.random() < 0.5:
                        A_del[p] = 0
                    else:
                        A_del[q] = 0
        assert sum(A_del[m] * A_del[N - m] for m in range(1, N)) == 0
        assert pi_N - sum(A_del) == r_pairs + diag_P

        diff = {x: 1 for x in range(2, N) if P_arr[x] and not A_del[x]}
        mx, qmax, _ = character_max(diff, 47, spf)
        max_chi_ratio = mx / math.sqrt(N)
        expected = {40014: 1.178627928, 60666: 1.097285382, 200004: 1.905368046}
        assert abs(max_chi_ratio - expected[N]) < 1e-8

        # Only the selected upper-half subsets enter the collision counts.
        K_need = r_pairs + diag_P
        p_cut_3 = int(N ** (1.0 / 3.0))
        upper_P2 = [m for m in range(N // 2 + 1, N) if mu[m] != 0 and omega[m] == 2 and spf[m] > p_cut_3 and not is_p[N - m]]
        upper_P3 = [m for m in range(N // 2 + 1, N) if mu[m] != 0 and omega[m] == 3 and spf[m] > 7 and not is_p[N - m]]
        assert len(upper_P2) >= K_need
        assert len(upper_P3) == {40014: 279, 60666: 405, 200004: 1836}[N] < K_need
        eoff_P2_c4 = count_c4_eoff_upper_composites(upper_P2[:K_need], spf)
        A_P2_set = {p for p in range(2, N // 2 + 1) if is_p[p]} | set(upper_P2[:K_need])
        A_P3_set = {p for p in range(2, N // 2 + 1) if is_p[p]} | set(upper_P3[:K_need])
        # Every inserted squarefree P2 gives a retained prime-factor triple.
        assert all(spf[c] in A_P2_set and c//spf[c] in A_P2_set for c in upper_P2[:K_need])
        # Count shared-factor quadruples in this subset.
        def count_shared_factor_quads(C_sub, A_set):
            by_p = defaultdict(list)
            for c in C_sub:
                p = spf[c]
                q = c // p
                if q in A_set:
                    by_p[p].append((c, q))
                if p in A_set and is_p[q]:
                    by_p[q].append((c, p))
            quads = 0
            for lst in by_p.values():
                m_l = len(lst)
                if m_l >= 2:
                    quads += 4 * m_l * (m_l - 1)
            return quads

        q_P2 = count_shared_factor_quads(upper_P2[:K_need], A_P2_set) + eoff_P2_c4
        q_P3 = count_shared_factor_quads(upper_P3[:K_need], A_P3_set) + count_c4_eoff_upper_composites(upper_P3[:K_need], spf)
        assert q_P2 > 0 and q_P3 > 0

        cap = 10000
        tP, eoP, _ = count_triples_and_eoff(P_arr, N, eoff_cap=cap)
        tB, eoB, _ = count_triples_and_eoff(f_bool, N, eoff_cap=cap)
        tS, eoS, _ = count_triples_and_eoff(S_alpha, N, eoff_cap=cap)
        tD, eoD, _ = count_triples_and_eoff(A_del, N, eoff_cap=cap)
        wm_supp = [1 if (m >= 2 and is_p[N - m] and lam[m] == 1) else 0 for m in range(N)]
        _, eoW, _ = count_triples_and_eoff(wm_supp, N, eoff_cap=cap)
        assert tP == 0 and eoP == 0 and tD == 0 and eoD == 0
        assert tS > 0 and eoS > 0 and tB > 0 and eoB > 0 and eoW > 0
        if N == 40014:
            assert (sum(f_bool), tB, eoB) == (4201, 388, 30352)

        # f_flip^rand L^2 - L^1 == r_ord and weighted E_x excess
        l2_l1 = sum(x * x - x for x in f_flip)
        assert l2_l1 == r_ord - diag_P
        ex_excess = (2 * sum(x * x for x in f_flip) ** 2 - sum(x ** 4 for x in f_flip)) - (2 * pi_N * pi_N - pi_N)
        assert ex_excess > 0

        if N <= 60666:
            dp, cp = count_quad_prod(P_arr, N, spf)
            ds, cs = count_quad_prod(S_alpha, N, spf)
            db, cb = count_quad_prod(f_bool, N, spf)
            dd, cd = count_quad_prod(A_del, N, spf)
            assert dp == r_pairs + diag_P and cp == 0
            assert ds == 0 and cs > 0 and db == 0 and cb > 0 and dd == 0 and cd == 0
            qp_s = f"QuadProd(diag/cross): P={dp}/{cp}, S_a={ds}/{cs}, bool={db}/{cb}, A_del={dd}/{cd}"
        else:
            qp_s = "QuadProd verified at 40k/60k"

        print(f"  [1B] N={N:6d}: T_x[P/bool/Sa/Adel]={tP}/{tB}/{tS}/{tD} | E_x^off(<=10k)={eoP}/{eoB:,}/{eoS:,}/{eoD} | "
              f"P2 T_x>={K_need}, P3 available={len(upper_P3)}/{K_need}, subset E_x^off>={q_P2:,}/{q_P3:,} | "
              f"A_del max q<=47: {max_chi_ratio:.9f} at q={qmax} | {qp_s}")
    print(f"  Part 1 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# PART 2: Unified (theta, alpha) Boolean-GRH Phase Transition & 1/L Wall
# =============================================================================

def buchstab_omega(u):
    if u <= 2.0:
        return 1.0 / u
    if u <= 3.0:
        return (1.0 + math.log(u - 1.0)) / u
    steps = 4000
    a, b = 2.0, min(u - 1.0, 3.0)
    h = (b - a) / steps
    s = math.log(a - 1.0) / a + math.log(b - 1.0) / b
    for i in range(1, steps):
        t = a + i * h
        s += (4.0 if (i & 1) else 2.0) * (math.log(t - 1.0) / t)
    return (1.0 + math.log(u - 1.0) + s * (h / 3.0)) / u


def linear_sieve_C_lin(s):
    """Exact e^{-gamma} * s * F(s) for linear upper sieve: 2 for s<=3, 2 + 2*int_2^{s-1} log(v-1)/v dv on [3,5]."""
    if s <= 3.0:
        return 2.0
    steps = 4000
    a, b = 2.0, s - 1.0
    h = (b - a) / steps
    acc = math.log(a - 1.0) / a + math.log(b - 1.0) / b
    for i in range(1, steps):
        v = a + i * h
        acc += (4.0 if (i & 1) else 2.0) * (math.log(v - 1.0) / v)
    return 2.0 + 2.0 * (acc * h / 3.0)


def build_pair_coupled_boolean(N, z, spf, is_p, seed=20261225):
    R_z = [n for n in range(2, N - 1) if spf[n] > z and n != N // 2]
    R_set = set(R_z)
    pi_N = sum(1 for n in range(2, N) if is_p[n])
    alpha = pi_N / len(R_z)
    assert alpha < 0.5
    rng = random.Random(seed + N)
    f = [0] * N
    for m in range(1, N // 2):
        n = N - m
        im, in_ = (m in R_set), (n in R_set)
        if im and in_:
            u = rng.random()
            if u < alpha:
                f[m] = 1
            elif u < 2.0 * alpha:
                f[n] = 1
        elif im:
            if rng.random() < alpha:
                f[m] = 1
        elif in_:
            if rng.random() < alpha:
                f[n] = 1
    assert sum(f[m] * f[N - m] for m in range(1, N)) == 0
    return f, alpha, len(R_z), pi_N


def verify_part2_boolean_phase(spf, is_p, primes):
    t0 = time.perf_counter()
    print("=" * 78)
    print("PART 2: Unified (theta, alpha) Boolean-GRH Phase Transition & 1/L Minor-Arc Wall")
    print("=" * 78)

    # 2.1 Exact phase thresholds
    lo, hi = 3.0, 4.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if mid * buchstab_omega(mid) < 2.0:
            lo = mid
        else:
            hi = mid
    u_crit = 0.5 * (lo + hi)
    eta_crit = 1.0 / u_crit

    # Unconditional Selberg on D_z: theta = eta -> 0.4706201; theta = 1/2 -> 1/(1+e^{1/8}) = 0.4687906
    lo_s, hi_s = 0.35, 0.499999
    for _ in range(70):
        mid = 0.5 * (lo_s + hi_s)
        if (4.0 / mid) * math.log((1.0 - mid) / mid) > 1.0:
            lo_s = mid
        else:
            hi_s = mid
    eta_sel_diag = 0.5 * (lo_s + hi_s)
    eta_sel_half = 1.0 / (1.0 + math.exp(0.125))

    # Rich D_z unified GRH threshold (s = 1.0936 < 2 => exact C_lin = 2)
    u_grh = 1.0 + math.exp(3.0 - 2.0 * math.sqrt(2.0))
    eta_grh = 1.0 / u_grh

    # Linear-sieve correction at theta = 1 (s = u > 3 => C_lin(u) = e^{-gamma} u F(u) > 2)
    lo_e, hi_e = 3.0, 3.6
    for _ in range(60):
        mid = 0.5 * (lo_e + hi_e)
        al = 1.0 / (mid * buchstab_omega(mid))
        if 2.0 * al * (1.0 - al) * linear_sieve_C_lin(mid) < 1.0:
            lo_e = mid
        else:
            hi_e = mid
    u_eh_lin = 0.5 * (lo_e + hi_e)
    eta_eh_lin = 1.0 / u_eh_lin
    c_lin_ustar = linear_sieve_C_lin(u_crit)

    assert abs(u_crit - 3.56584662) < 1e-6 and abs(eta_crit - 0.28043831) < 1e-6
    assert abs(eta_sel_diag - 0.4706201) < 1e-6
    assert abs(eta_sel_half - 0.46879063) < 1e-6
    assert abs(eta_grh - 0.45721169) < 1e-6
    assert abs(eta_eh_lin - 0.31004609) < 1e-6 and c_lin_ustar > 2.11

    # Unified IP-28 T2 recovery & Circularity Metatheorem C4
    for theta, exp_t2 in ((Fraction(1, 4), Fraction(16, 15)),
                          (Fraction(1, 2), Fraction(8, 7)),
                          (Fraction(1, 1), Fraction(4, 3))):
        assert Fraction(4, 1) / (Fraction(4, 1) - theta) == exp_t2
    for th_num in range(1, 21):
        th = th_num / 20.0
        a_min = 0.5 * (1.0 + math.sqrt(1.0 - th))
        for step in range(1, 10):
            al = a_min + (1.0 - a_min) * (step / 10.0)
            assert 4.0 * (1.0 - al) / (th * al) > (1.0 - al * al) / (al * al)

    print(f"  [2A] Thresholds: alpha_*={eta_crit:.6f} | EH_lin(e^-g u F)={eta_eh_lin:.6f} (C_lin(u*)={c_lin_ustar:.4f}) | "
          f"GRH(rich D_z)={eta_grh:.6f} | Selberg(th=1/2)={eta_sel_half:.6f} | Selberg(th=eta)={eta_sel_diag:.6f}")

    # 2.2 Numerical DFT and Fejer smearing on three samples.
    for N, z, Q in ((1002, 2, 5), (2004, 3, 6), (4002, 3, 7)):
        f_pair, _, _, _ = build_pair_coupled_boolean(N, z, spf, is_p)
        pts_P = [n for n in range(1, N) if is_p[n]]
        pts_F = [n for n in range(1, N) if f_pair[n] == 1]
        r_P = sum(1 for m in range(2, N) if is_p[m] and is_p[N - m])
        w = [cmath.exp(2j * math.pi * k / N) for k in range(N)]
        S_P = [sum(w[(k * n) % N] for n in pts_P) for k in range(N)]
        S_F = [sum(w[(k * n) % N] for n in pts_F) for k in range(N)]
        for k_chk in (0, 1, 7, 19, N // 2):
            conv = sum(S_F[j] * S_F[(k_chk - j) % N] for j in range(N)) / N
            assert abs(conv - S_F[k_chk]) < 1e-8
        is_maj = [False] * N
        for q in range(1, Q + 1):
            for a_num in range(q):
                if math.gcd(a_num, q) == 1:
                    rad = min(1.0 / (2.0 * q * Q), Q / N)
                    k0 = round((a_num / q) * N) % N
                    dk = int(rad * N)
                    for d in range(-dk, dk + 1):
                        is_maj[(k0 + d) % N] = True
        meas_min = (N - sum(is_maj)) / N
        for S_arr, label, exp_r, sz in ((S_P, "TRUE", r_P, len(pts_P)), (S_F, f"PAIR_z={z}", 0, len(pts_F))):
            maj_L2 = min_L2 = min_L4 = min_L6 = maj_G = min_G = sup_min = 0.0
            for k in range(N):
                s = S_arr[k]
                a2 = s.real * s.real + s.imag * s.imag
                g = (s * s).real
                if is_maj[k]:
                    maj_L2 += a2
                    maj_G += g
                else:
                    min_L2 += a2
                    min_L4 += a2 * a2
                    min_L6 += a2 * a2 * a2
                    min_G += g
                    sup_min = max(sup_min, math.sqrt(a2))
            maj_L2 /= N; min_L2 /= N; min_L4 /= N; min_L6 /= N; maj_G /= N; min_G /= N
            assert abs((maj_L2 + min_L2) - sz) < 1e-6 and abs((maj_G + min_G) - exp_r) < 1e-6
            h_L4 = (min_G ** 2) / meas_min
            h_L6 = (abs(min_G) ** 3) / (meas_min ** 2)
            assert min_L4 >= h_L4 - 1e-6 and min_L6 >= h_L6 - 1e-6
            if label.startswith("PAIR"):
                H_fej = 4
                moll_val = sum((abs(sum(w[(j * k) % N] for j in range(H_fej))) ** 2 / H_fej) * (S_F[k] * S_F[k]).real for k in range(N)) / N
                assert abs(moll_val - {1002: 43, 2004: 59.5, 4002: 108}[N]) < 1e-7
                print(f"  [2B] DFT N={N:4d} {label}: G_maj={maj_G:6.2f}, G_min={min_G:+6.2f}, "
                      f"sup_min/sqrtN={sup_min/math.sqrt(N):.2f}, L4_slack={min_L4/h_L4:.1f}x, Fejer(H=4)={moll_val:.1f}>0")

    # 2.3 Character samples and an explicit failure of exact nearby equality.
    N_big, z_big = 50004, 11
    f_big, alpha_big, _, pi_big = build_pair_coupled_boolean(N_big, z_big, spf, is_p)
    for ell in primes:
        if ell > z_big:
            break
        assert sum(f_big[m] for m in range(ell, N_big, ell)) == 0
    max_ratio = 0.0
    for q in primes:
        if q == 2 or q > 100:
            continue
        sP = sum(legendre(n, q) for n in range(2, N_big) if is_p[n] and n % q != 0)
        sF = sum(legendre(n, q) for n in range(2, N_big) if f_big[n] == 1 and n % q != 0)
        max_ratio = max(max_ratio, abs(sF - sP) / (math.sqrt(N_big) * math.log(N_big)))
    assert abs(max_ratio - 0.0409177033) < 1e-9
    diff = {x: f_big[x]-is_p[x] for x in range(2, N_big) if f_big[x] != is_p[x]}
    mx, qmax, ks = character_max(diff, 100, spf)
    full = mx / (math.sqrt(N_big) * math.log(N_big))
    assert abs(full - 0.06983546858) < 1e-9 and qmax == 89 and ks in ((41,), (47,))
    def nearby(a):
        return sum(a[m] * a[N_big+2-m] for m in range(3, N_big))
    assert (nearby(is_p), nearby(f_big)) == (790, 796)
    print(f"  [2C] Pair(N={N_big}, z={z_big}, alpha={alpha_big:.4f}): |F|={sum(f_big)} (pi={pi_big}), "
          f"r=0, r(N+2) prime/pair=790/796, quadratic={max_ratio:.10f}, all q<=100={full:.11f} at q={qmax}")
    print(f"  Part 2 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# PART 3: Open Desk Problem L-sieve-parity-u4-beurling-capacity-obstruction
# =============================================================================

def compute_beurling_a_S(S_list, N):
    a = [0] * N
    a[1] = 1
    Q = math.isqrt(N - 1)
    small_g = [g for g in S_list if g <= Q]
    large_g = [g for g in S_list if g > Q]
    for g in small_g:
        for n in range(1, (N - 1) // g + 1):
            val = a[n]
            if val:
                a[n * g] += val
    a_small = a[:]
    for g in large_g:
        for k in range(1, (N - 1) // g + 1):
            val = a_small[k]
            if val:
                a[k * g] += val
    return a


def compute_W_R_table(R, spf):
    phi = [0] * (R + 1)
    mu2 = [0] * (R + 1)
    phi[1] = mu2[1] = 1
    for d in range(2, R + 1):
        p = spf[d]
        m = d // p
        if m % p == 0:
            mu2[d] = 0
            phi[d] = phi[m] * p
        else:
            mu2[d] = mu2[m]
            phi[d] = phi[m] * (p - 1)
    sqf_list = [(d, 1.0 / phi[d]) for d in range(2, R + 1) if mu2[d]]
    pen_omega = sum(len(prime_factors_distinct(d, spf)) * inv_p for d, inv_p in sqf_list)
    pen_one = sum(inv_p for _, inv_p in sqf_list)
    return sqf_list, pen_omega, pen_one


def eval_beurling_set(name, S_ind, N, is_p, spf, primes, sqf_list, pen_omega, pen_one):
    Q = math.isqrt(N - 1)
    P_set = [p for p in primes if p < N]
    S_list = [n for n in range(2, N) if S_ind[n] > 0]
    D = [p for p in P_set if S_ind[p] == 0]
    A = [n for n in range(2, N) if (not is_p[n]) and S_ind[n] > 0]
    D_set = set(D)

    r_S = sum(S_ind[m] * S_ind[N - m] for m in range(2, N - 1))
    r_P = sum(1 for p in P_set if is_p[N - p])
    H = (r_P + 1) // 2
    Delta0 = sum(S_ind[n] for n in range(2, N)) - len(P_set)

    A_mult = [0] * (Q + 1)
    for m in A:
        for d, _, _ in squarefree_divisors(m, spf, Q):
            if d > 1:
                A_mult[d] += 1
    W_Q_sum = 0.0
    for d, inv_phi in sqf_list:
        cnt = sum((-mg) * A_mult[g] for g, mg, _ in squarefree_divisors(d, spf) if g > 1)
        W_Q_sum += cnt * inv_phi
    W_Q_net = W_Q_sum - pen_omega - abs(Delta0) * pen_one

    q_primes = [q for q in primes if q <= Q]
    chi0_def_lhs = 0
    for q in q_primes:
        Dq0_gen = sum(is_p[n] - S_ind[n] for n in range(q, N, q) if is_p[n])
        Aq0_gen = sum(S_ind[n] for n in range(q, N, q) if not is_p[n])
        chi0_def_lhs += Aq0_gen - Dq0_gen

    is_bool = all(v in (0, 1) for v in S_ind)
    if is_bool:
        chi0_rhs = sum(1 for m in A for p in prime_factors_distinct(m, spf) if p <= Q) - sum(1 for p in D if p <= Q)
        assert chi0_def_lhs == chi0_rhs
        a_S = compute_beurling_a_S(S_list, N)
        M2 = sum((a_S[n] - 1) ** 2 for n in range(1, N))
        n_coll = sum(1 for n in range(1, N) if a_S[n] >= 2)
        max_aS = max(a_S)
        A_free = sum(1 for m in A if all(p not in D_set for p in prime_factors_distinct(m, spf)))
        D_cov = {p for m in A for p in prime_factors_distinct(m, spf) if p in D_set}
        Z_eff = min((spf[m] for m in A), default=Q) - 1 if A else 0
        pi_Z_alive = sum(1 for p in primes if p <= Z_eff and p not in D_set) if Z_eff >= 2 else 0
        assert M2 >= len(D) + A_free + len(D_cov) * pi_Z_alive
    else:
        M2 = n_coll = max_aS = -1
    pref_err_Q = abs(sum(S_ind[n] for n in range(2, Q + 1)) - len(q_primes))
    return dict(name=name, H=H, r_S=r_S, D_len=len(D), A_len=len(A), Delta0=Delta0,
                W_Q_sum=W_Q_sum, W_Q_net=W_Q_net, chi0_def=chi0_def_lhs, M2=M2,
                n_coll=n_coll, max_aS=max_aS, pref_err_Q=pref_err_Q)


def build_bal_hi_and_S_UF(N, is_p, spf, primes, Z_uf):
    Q = math.isqrt(N - 1)
    # BAL_HI
    bal_ind = [1 if (n >= 2 and is_p[n]) else 0 for n in range(N)]
    H_del = 0
    if is_p[N // 2]:
        bal_ind[N // 2] = 0
        H_del += 1
    for p in primes:
        if 2 * p >= N:
            break
        q = N - p
        if is_p[q]:
            bal_ind[q] = 0
            H_del += 1
    cands = [(spf[m], m) for m in range(3, N, 2) if (not is_p[m]) and m != N // 2 and bal_ind[N - m] == 0]
    cands.sort(reverse=True)
    added = 0
    for _, m in cands:
        if added >= H_del:
            break
        if bal_ind[N - m] == 0:
            bal_ind[m] = 1
            added += 1
    assert added == H_del

    # Conditional S_UF construction. Delete a prime midpoint as well.
    uf_ind = [1 if (n >= 2 and is_p[n]) else 0 for n in range(N)]
    if is_p[N // 2]:
        uf_ind[N // 2] = 0
    Y_band = N // Z_uf
    D_band = [p for p in primes if Q < p <= Y_band]
    for p in D_band:
        uf_ind[p] = 0
    for p in primes:
        if 2 * p >= N:
            break
        q = N - p
        if uf_ind[p] and uf_ind[q]:
            uf_ind[q] = 0
    tot_del = sum(1 for p in primes if p < N and uf_ind[p] == 0)
    p1_list = [p for p in primes if Z_uf < p <= Q]
    pool = []
    for p1 in p1_list:
        lim = (N - 1) // p1
        for p2 in D_band:
            if p2 > lim:
                break
            m = p1 * p2
            if m != N // 2 and uf_ind[N - m] == 0:
                pool.append(m)
    pool.sort(key=lambda m: spf[m], reverse=True)
    uf_added = []
    for m in pool:
        if len(uf_added) >= tot_del:
            break
        if uf_ind[N - m] == 0 and uf_ind[m] == 0:
            uf_ind[m] = 1
            uf_added.append(m)
    if len(uf_added) != tot_del:
        raise ValueError(f"insufficient compatible S_UF pool: {len(uf_added)} < {tot_del}")
    assert all(uf_ind[p] == 1 for p in primes if p <= Q)
    for m in uf_added:
        p1 = spf[m]
        p2 = m // p1
        assert is_p[p1] and is_p[p2] and 1 <= (1 - uf_ind[p1]) + (1 - uf_ind[p2])
    ex_off_N2 = count_c4_eoff_upper_composites(uf_added, spf)
    return bal_ind, uf_ind, len(D_band), ex_off_N2


def verify_part3_beurling(is_p, spf, primes):
    t0 = time.perf_counter()
    print("=" * 78)
    print("PART 3: Beurling L2 Capacity Phase Boundary (Theorems 1.1-1.3 & S_UF)")
    print("=" * 78)
    assert 199**4 > 40014 and not any(199 < p <= 200 for p in primes)
    try:
        build_bal_hi_and_S_UF(40014, is_p, spf, primes, 199)
    except ValueError as exc:
        assert "insufficient compatible S_UF pool: 0 <" in str(exc)
    else:
        raise AssertionError("empty inventory was accepted")
    assert is_p[1009] and 2 * 1009 == 2018
    assert sum(65536//84 < p < 65536 for p in primes) == 6405
    print("  [3A] N=40014 Z=199 empty pool rejected; N=2018 prime midpoint; prefix-only loss 6405 at N=65536")

    for N, Z_uf in ((40014, 23), (50004, 29), (60666, 29), (100004, 41), (200004, 53)):
        Q = math.isqrt(N - 1)
        sqf_list, pen_omega, pen_one = compute_W_R_table(Q, spf)
        bal_ind, uf_ind, d_band_len, ex_off_N2 = build_bal_hi_and_S_UF(N, is_p, spf, primes, Z_uf)
        # 7th Kill A_del^hi
        adel_ind = [1 if (n >= 2 and is_p[n]) else 0 for n in range(N)]
        if is_p[N // 2]:
            adel_ind[N // 2] = 0
        for p in primes:
            if 2 * p >= N:
                break
            if is_p[N - p]:
                adel_ind[N - p] = 0

        r_bal = eval_beurling_set("BAL_HI", bal_ind, N, is_p, spf, primes, sqf_list, pen_omega, pen_one)
        r_uf = eval_beurling_set("S_UF", uf_ind, N, is_p, spf, primes, sqf_list, pen_omega, pen_one)
        r_adel = eval_beurling_set("A_del_hi", adel_ind, N, is_p, spf, primes, sqf_list, pen_omega, pen_one)

        assert r_bal["r_S"] == 0 and r_bal["M2"] >= 2 * r_bal["H"] and r_bal["W_Q_net"] < 0.10 * r_bal["H"]
        assert r_uf["r_S"] == 0 and r_uf["Delta0"] == 0 and r_uf["n_coll"] == 0 and r_uf["max_aS"] == 1
        assert r_uf["pref_err_Q"] == 0 and r_uf["W_Q_net"] < 0.15 * r_uf["H"] and ex_off_N2 > 0
        assert r_adel["r_S"] == 0 and r_adel["n_coll"] == 0 and r_adel["W_Q_sum"] == 0.0
        assert r_adel["chi0_def"] == 0 and r_adel["M2"] == r_adel["D_len"]
        print(f"  [3A] N={N:6d} (Q={Q:3d}, H={r_bal['H']:4d}): "
              f"BAL_HI(W_net={r_bal['W_Q_net']:+.5f}, M2={r_bal['M2']:5d}, coll={r_bal['n_coll']:4d}) | "
              f"S_UF(Z={Z_uf}, W_net={r_uf['W_Q_net']:+.5f}, M2={r_uf['M2']:5d}, coll=0, prefQ=0, E_x^off>={ex_off_N2:,}) | "
              f"A_del^hi(M2={r_adel['M2']}=H, coll=0, chi0=0, W_net={r_adel['W_Q_net']:+.4f})")
    print(f"  Part 3 passed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# PART 4: 7-Route Anti-Template Primality-Witness Settlement & Theorem M
# =============================================================================

def compute_h_and_H_even(M):
    gcd = math.gcd
    h_prim = [0] * (M + 1)
    H12 = [0] * (M + 1)
    H12[M] = -1
    M2 = M * M
    n_arr = [M2 - t * t for t in range(M)]
    A_max = math.isqrt((4 * M2) // 3) + 1
    for a in range(1, A_max + 1):
        min_n = (3 * a * a + 3) // 4
        if min_n > M2:
            break
        t_max = min(M - 1, math.isqrt(M2 - min_n))
        buckets = [[] for _ in range(a)]
        for k in range(a // 2 + 1):
            buckets[(k * k) % a].append(k)
        for t in range(t_max + 1):
            nt = n_arr[t]
            ks = buckets[(-nt) % a]
            if not ks:
                continue
            for k in ks:
                c = (nt + k * k) // a
                if c < a:
                    continue
                b = 2 * k
                if b == 0 and a == c:
                    H12[t] += 6
                    if a == 1:
                        h_prim[t] += 1
                elif b == a and a == c:
                    H12[t] += 4
                    if a == 1:
                        h_prim[t] += 1
                else:
                    mult = 2 if (0 < b < a and a < c) else 1
                    H12[t] += 12 * mult
                    if gcd(gcd(a, b), c) == 1:
                        h_prim[t] += mult
    return h_prim, H12


def kh_closed_forms(M):
    n = M * M
    a = 0
    u = n
    while (u & 1) == 0:
        a += 1
        u >>= 1
    divs_n = divisors(n)
    sig_u = sum(divisors(u))
    lam_n = sum(min(d, n // d) for d in divs_n)
    lam_same = sum(min(d, n // d) for d in divs_n if (d & 1) == ((n // d) & 1))
    if a == 0:
        S_even = Fraction(4 * sig_u, 3) - lam_n
        S_op = Fraction(sig_u, 2)
    else:
        S_even = Fraction(2 * ((1 << a) - 1) * sig_u - lam_same)
        if M % 4 == 2:
            S_op = Fraction(8 * sig_u, 3)
        else:
            nh = (M // 2) ** 2
            lam_diff_h = sum(min(d, nh // d) for d in divisors(nh) if (d & 1) != ((nh // d) & 1))
            S_op = Fraction((1 << a) * sig_u - 2 * lam_diff_h)
    return S_even, S_op


def compute_f23_coeffs(limit):
    pent = []
    k = 0
    while True:
        e1 = k * (3 * k - 1) // 2
        if e1 >= limit:
            break
        sgn = -1 if (k & 1) else 1
        pent.append((e1, sgn))
        if k > 0:
            e2 = k * (3 * k + 1) // 2
            if e2 < limit:
                pent.append((e2, sgn))
        k += 1
    a_eta = [0] * (limit + 1)
    for e1, s1 in pent:
        for e2, s2 in pent:
            n = 1 + e1 + 23 * e2
            if n <= limit:
                a_eta[n] += s1 * s2

    rQ1 = [0] * (limit + 1)
    rQ2 = [0] * (limit + 1)
    for y in range(-math.isqrt(4 * limit // 23) - 1, math.isqrt(4 * limit // 23) + 2):
        rem = 4 * limit - 23 * y * y
        if rem < 0:
            continue
        dx = math.isqrt(rem)
        for x in range((-dx - y) // 2 - 1, (dx - y) // 2 + 2):
            v = x * x + x * y + 6 * y * y
            if 1 <= v <= limit:
                rQ1[v] += 1
    for y in range(-math.isqrt(8 * limit // 23) - 1, math.isqrt(8 * limit // 23) + 2):
        rem = 8 * limit - 23 * y * y
        if rem < 0:
            continue
        dx = math.isqrt(rem)
        for x in range((-dx - y) // 4 - 1, (dx - y) // 4 + 2):
            v = 2 * x * x + x * y + 3 * y * y
            if 1 <= v <= limit:
                rQ2[v] += 1
    for n in range(1, limit + 1):
        assert (rQ1[n] - rQ2[n]) % 2 == 0 and (rQ1[n] - rQ2[n]) // 2 == a_eta[n]
    return a_eta, rQ1, rQ2


def verify_part4_antitemplate(spf, mu, lam, omega, is_p, primes, adv_cache):
    t0 = time.perf_counter()
    print("=" * 78)
    print("PART 4: Seven finite primality-witness checks")
    print("=" * 78)

    # --- Route 1: Kronecker-Hurwitz & Gauss Genus 2-adic Valuation ---
    redei_checked = 0
    for N in (*range(2, 33, 2), 210, 400, 1002, 2004, 4002):
        M = N // 2
        h_ev, H12_ev = compute_h_and_H_even(M)
        re, rop = kh_closed_forms(M)
        S_ev = Fraction(H12_ev[0] + 2 * sum(H12_ev[1:]), 12)
        S_op = Fraction((H12_ev[0] if (M & 1) else 0) + 2 * sum(H12_ev[t] for t in range(1, M) if ((t ^ M) & 1)), 12)
        assert S_ev == re and S_op == rop
        if N <= 32:
            continue
        r_min_h = 2 if (N % 4 == 2) else 1
        r_min_H = 3 if (N % 8 == 4) else 2
        f_flip_s, _, _, _ = build_6_adversaries(N, is_p, lam, spf, 3)
        pp_hits = non_sqf_leak = p_ind_T = p_ind_fl = 0
        for m in range(3, N - 1, 2):
            n_v = N - m
            t = abs(M - m)
            Hv = Fraction(H12_ev[t], 12)
            hv = h_ev[t]
            if mu[m] != 0 and mu[n_v] != 0 and math.gcd(m, n_v) == 1:
                assert Hv.denominator == 1
                om = omega[m] + omega[n_v]
                ind = 1 if v2(hv) == r_min_h else 0
                assert ind == (1 if v2(Hv.numerator) == r_min_H else 0)
                if om > 2:
                    assert ind == 0
                if om == 2:
                    pp_hits += ind
                    if m < n_v:
                        redei_checked += 1
                        if N % 4 == 0:
                            q3 = m if (m % 4 == 3) else n_v
                            pred = (legendre(N, q3) == -1)
                        elif m % 4 == 1:
                            pred = ((m * n_v) % 8 == 5) and (legendre(m, n_v) == -1)
                        else:
                            pred = (m % 8 == 3) if legendre(-m, n_v) == 1 else (n_v % 8 == 3)
                        assert pred == (ind == 1)
                p_ind_T += is_p[m] * ind
                p_ind_fl += f_flip_s[m] * ind
            elif Hv.denominator == 1 and v2(Hv.numerator) <= r_min_H:
                non_sqf_leak += 1
        assert p_ind_T == p_ind_fl
        if N == 400:
            assert pp_hits == 0
        if N == 4002:
            assert (non_sqf_leak, pp_hits) == (170, 52)
    assert redei_checked == 234
    # Hecke T_{ell^2} mod-2 degeneracy (90 cases)
    def H12_single(D):
        if D == 0:
            return -1
        if D < 0 or (D % 4 not in (0, 3)):
            return 0
        tot = 0
        for a in range(1, math.isqrt(D // 3) + 1):
            for b in range(-a + 1, a + 1):
                if (D + b * b) % (4 * a) != 0:
                    continue
                c = (D + b * b) // (4 * a)
                if c < a or (a == c and b < 0):
                    continue
                tot += 6 if (b == 0 and a == c) else (4 if (a == b == c) else 12)
        return tot
    for ell in (3, 5, 7):
        for k in range(1, 31):
            D = 4 * k
            kr = 0 if (k % ell == 0) else legendre(-k, ell)
            lhs = H12_single(ell * ell * D) + kr * H12_single(D) + (ell * H12_single(D // (ell * ell)) if D % (ell * ell) == 0 else 0)
            assert lhs == (ell + 1) * H12_single(D) and (ell + 1) % 2 == 0
    print(f"  [4.1] KH M=1..16 and 5 targets exact, {redei_checked} Redei matches; N=400: 0/28, "
          "N=4002: 170 leaks vs 52 hits; 90 Hecke tests.")

    # --- Route 2: Weight-1 S_3 Level-23 Artin Cusp Form ---
    N_s3 = 20004
    a23, rQ1, rQ2 = compute_f23_coeffs(N_s3)
    leg23 = [0] + [legendre(x, 23) for x in range(1, 23)]
    J23 = [0] * (N_s3 + 1)
    J23[1] = 1
    for i in range(2, N_s3 + 1):
        p = spf[i]
        J23[i] = 0 if (p == 23 or leg23[p % 23] != 1) else J23[i // p]
    sqf_cnt = 0
    for m in range(2, N_s3 + 1):
        if mu[m] != 0 and m % 23 != 0:
            sqf_cnt += 1
            assert (1 if a23[m] % 3 == 2 else 0) == (J23[m] * (1 - mu[m])) // 2
    # Exact S_3 character-ring E_j[F_S3] = 9 - 3^j
    dist_p = [(0, Fraction(1, 2)), (-1, Fraction(1, 3)), (2, Fraction(1, 6))]
    cur = {1: Fraction(1)}
    for j in range(1, 5):
        nxt = {}
        for v, pr in cur.items():
            for vp, pp in dist_p:
                nxt[v * vp] = nxt.get(v * vp, Fraction(0)) + pr * pp
        cur = nxt
        assert sum((-v**4 + 3*v**3 + 6*v**2 - 8*v) * pr for v, pr in cur.items()) == 9 - 3**j
    for n, coeff in ((46, 1), (4002, -3)):
        assert sum(a23[m]*a23[n-m] for m in range(1, n)) == coeff
        assert all(a23[m]*a23[n-m] == 0 for m in range(1, n) if m % 23)
    print("  [4.2] eta product square at 46/4002: full 1/-3, units 0/0")
    f_fl20, f_bo20, _, _ = build_6_adversaries(20004, is_p, lam, spf, 7)
    z5_20 = int(20004 ** 0.2)
    h_T = h_wm = h_fl = h_bo = 0
    for m in range(20004 // 3 + 1, (2 * 20004 - 1) // 3 + 1):
        if mu[m] != 0 and m % 23 != 0 and spf[m] > z5_20 and a23[m] in (-1, 2):
            n = 20004 - m
            if is_p[n]:
                h_T += 1
                h_wm += 1 + lam[m]
            h_fl += f_fl20[n]
            h_bo += f_bo20[n]
    assert h_wm == 0 and h_T == 97 and h_fl > 80 and h_bo > 40
    print(f"  [4.2] Weight-1 S_3 f_23: dual-verified <=20004, mod-3 collapse {sqf_cnt}/{sqf_cnt}, E[F]=9-3^j, H_S3(20004) T/w-/fl/bo={h_T}/{h_wm}/{h_fl}/{h_bo}.")

    # --- Route 3: Artin Multiplicative Order (g-reflection-artin-order-gap) ---
    for N in (40014, 60666, 200004):
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        lo, hi = N // 3 + 1, (2 * N) // 3
        z5 = int(N ** 0.2)
        mask_all = [m for m in range(lo, hi) if (m & 1) and mu[m] != 0 and spf[m] > z5 and math.gcd(m, N) == 1]
        rho1 = {}
        ind1 = {}
        semi_3m4 = semi_pass = 0
        for m in mask_all:
            r1 = mult_order(-N, m, spf) / (m - 1)
            rho1[m] = r1
            ind1[m] = 1.0 if r1 > 0.5 else 0.0
            if not is_p[m]:
                assert r1 < 0.5
            if (m & 3) == 3 and (not is_p[m]):
                r2 = mult_order(-N * N, m, spf) / (m - 1)
                assert r2 < 0.25
                if omega[m] == 2:
                    semi_3m4 += 1
                    if pow((-N * N) % m, (m - 1) // 2, m) != 1:
                        semi_pass += 1
        assert semi_pass == semi_3m4
        res_i1 = eval_single_sided_6adv(N, ind1, mask_all, is_p, lam, f_flip, f_bool, S_alpha)
        assert res_i1[1] == 0.0 and res_i1[3] == 0.0 and res_i1[4] > 0.8 * res_i1[0] and res_i1[6] > 0.7 * res_i1[0]
        mask_set = set(mask_all)
        sym_mask = [m for m in mask_all if (N - m) in mask_set]
        sym_sq = {m: (rho1[m] - rho1[N - m]) ** 2 for m in sym_mask}
        res_sym = eval_single_sided_6adv(N, sym_sq, sym_mask, is_p, lam, f_flip, f_bool, S_alpha)
        assert abs(res_sym[4] - res_sym[0]) < 1e-10
        if N % 4 == 0:
            pp_c = [m for m in sym_mask if is_p[m] and is_p[N - m] and m < N - m]
            assert sum(1 for m in pp_c if rho1[m] > 0.5 and rho1[N - m] > 0.5) == 0
    # Prime-power loophole & cubic resonance N = 8000
    assert mult_order(-60666, 49, spf) / 48 > 0.5 and mult_order(-60666 * 60666, 343, spf) / 342 > 0.25
    pp_8000 = [m for m in range(8000 // 3 + 1, 16000 // 3) if is_p[m] and is_p[8000 - m]]
    assert sum(1 for m in pp_8000 if mult_order(-8000, m, spf) == m - 1) == 0
    assert sum(1 for m in pp_8000 if mult_order(-20, m, spf) == m - 1) > 0
    print("  [4.3] Artin order: 1/2 & 1/4 gaps verified, l=2 semiprime samples pass, N=200004 two-sided 0/792, prime powers and N=20^3 checked.")

    # --- Route 4: Split/Non-Split 2-Torus Fermat-Lucas (g-torus-orthogonal-fermat-lucas) ---
    N_sv, q1_sv, q2_sv = 2 * (3 ** 13), 829, 1657
    m_sv = q1_sv * q2_sv
    assert pow(N_sv, m_sv - 1, m_sv) == 1 and fib_mod(m_sv + 1, m_sv) == 73782
    for N in (40014, 60666, 200004):
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        fl_comp = 0
        w_fl = {}
        mask_fl = []
        lo, hi = N // 3 + 1, (2 * N) // 3
        for m in range(3, N, 2):
            if (m % 5) not in (2, 3) or math.gcd(m, N) != 1:
                continue
            p_fl = (pow(N, m - 1, m) == 1) and (fib_mod(m + 1, m) == 0)
            if is_p[m]:
                assert p_fl
            elif p_fl:
                fl_comp += 1
            if lo <= m < hi:
                mask_fl.append(m)
                w_fl[m] = 1.0 if p_fl else 0.0
        assert fl_comp == 0
        res = eval_single_sided_6adv(N, w_fl, mask_fl, is_p, lam, f_flip, f_bool, S_alpha)
        assert res[1] == 0.0 and res[3] == 0.0 and res[4] > 0.8 * res[0] and res[6] > 0.7 * res[0]
    for N_van in (40018, 200002):
        assert sum(1 for m in range(3, N_van // 2, 2) if (m % 5 in (2, 3)) and ((N_van - m) % 5 in (2, 3))) == 0
    print("  [4.4] 2-Torus Fermat-Lucas W_FL: no composite leaks in three tested ranges, SV-44 and mod-5 samples checked.")

    # --- Route 5: Binary Quadratic Norm Difference (g-normform-quad-annihilator) ---
    r4 = [0] * 200005
    for m in range(1, 200005, 2):
        res = 1
        x = m
        while x > 1:
            p = spf[x]
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            if (p & 3) == 1:
                res *= c + 1
            elif c & 1:
                res = 0
                break
        r4[m] = res
    checked_sqf = 0
    for m in range(3, 60666, 2):
        if mu[m] == 0:
            continue
        checked_sqf += 1
        rm = r4[m]
        fac = list(factorize(m, spf).keys())
        divs = [1]
        for q in fac:
            divs += [d * q for d in divs]
        bilin = sum(r4[d] * r4[m // d] for d in divs if 1 < d < m)
        assert abs((rm - 0.25 * rm * rm) - (0.5 * rm - 0.25 * bilin)) < 1e-12
    for N in (40014, 60666, 200004):
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        lo, hi = N // 3 + 1, (2 * N) // 3
        for u_inv in (4, 5):
            z = int(N ** (1.0 / u_inv))
            mask = [m for m in range(lo, hi) if (m & 1) and mu[m] != 0 and spf[m] > z and math.gcd(m, N) == 1]
            phi_v = {m: r4[m] - 0.25 * r4[m] * r4[m] for m in mask}
            rp = eval_single_sided_6adv(N, phi_v, mask, is_p, lam, f_flip, f_bool, S_alpha)
            assert (rp[1] == 0.0 and rp[3] == 0.0) if u_inv == 4 else (rp[1] <= 0.0 and rp[3] <= 0.0)
            assert rp[4] > 0.8 * rp[0] and rp[6] > 0.7 * rp[0]
    print(f"  [4.5] Binary norm diff Phi_-4: Bilinear Chen-switching identity {checked_sqf}/{checked_sqf} (0 err), w_-=w_evil<=0 & 6-adv verified.")

    # --- Route 6: Mod-3 Arithmetic Derivative & Order-3 f_{1,2}^(3) ---
    w_rot = cmath.exp(2j * math.pi / 3.0)
    w_rot2 = w_rot * w_rot
    f3 = [0j] * 200005
    f3[1] = 1.0 + 0j
    for i in range(2, 200005):
        p = spf[i]
        if p != 3 and f3[i // p] != 0j:
            f3[i] = f3[i // p] * (w_rot2 if (p % 3) == 1 else w_rot)
    for N in (40014, 60666, 200004):
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        lo, hi = N // 3 + 1, (2 * N) // 3
        z4 = int(N ** 0.25)
        mask4 = [m for m in range(lo, hi) if (m & 1) and (m % 3 == 2) and mu[m] != 0 and spf[m] > z4 and math.gcd(m, N) == 1]
        ind_F3 = {}
        for m in mask4:
            val = (1.0 / 3.0) + (2.0 / 3.0) * (w_rot2 * f3[m]).real
            assert abs(val - is_p[m]) < 1e-13
            ind_F3[m] = 1.0 if abs(val - 1.0) < 1e-9 else 0.0
        res_F3 = eval_single_sided_6adv(N, ind_F3, mask4, is_p, lam, f_flip, f_bool, S_alpha)
        assert res_F3[1] == 0.0 and res_F3[3] == 0.0 and res_F3[4] > 0.8 * res_F3[0] and res_F3[6] > 0.7 * res_F3[0]
        S_T = sum(f3[m] for m in mask4 if is_p[N - m])
        M_T = sum(1 for m in mask4 if is_p[N - m])
        S_wm = sum((1 + lam[m]) * f3[m] for m in mask4 if is_p[N - m])
        M_wm = sum(1 + lam[m] for m in mask4 if is_p[N - m])
        assert abs(abs(S_wm) / M_wm - 1.0) < 1e-13
        if N == 40014:
            assert abs(S_T) / M_T > 0.5  # True-prime counterexample 0.5182 > 0.5!
    print("  [4.6] Mod-3 arith derivative f_{1,2}^(3): exact X_N^(4) identity (<1e-13), N=40014 counterexample |S_T|/M>0.5, |S_w-|/M_w-==1.")

    # --- Route 7: Simultaneous Joint-Product Euler & Dual-Torus W_JointFL ---
    for N in (40014, 60666, 200004):
        M = N // 2
        f_flip, f_bool, S_alpha, _ = adv_cache[N]
        lo, hi = N // 3 + 1, (2 * N) // 3
        pp_tot = pp_jf = ps_jf = ss_jf = jf_adm = jk_tot = jk_ok = ps_carm = 0
        e2_1s_T = e2_1s_fl = jf_1s_T = jf_1s_fl = jf_1s_Sa = 0.0
        h0_main = 0.0
        by_omega = Counter()
        for m in range(3, M, 2):
            n = N - m
            if math.gcd(m, N) != 1:
                continue
            Q = m * n
            Em = (m - 1) * (n - 1)
            Ep = (m + 1) * (n + 1)
            h0_main += 2.0 / Q
            is_pp = bool(is_p[m] and is_p[n])
            is_ps = bool(is_p[m] ^ is_p[n])
            p2 = (pow(2, Em, Q) == 1)
            if is_pp:
                pp_tot += 1
                assert p2
            elif is_ps and p2:
                L_tot = math.lcm(carmichael_lambda(m, spf), carmichael_lambda(n, spf))
                is_c = (Em % L_tot == 0)
                c = n if is_p[m] else m
                lam_c = carmichael_lambda(c, spf)
                L_c = lam_c // math.gcd(lam_c, c - 1)
                by_omega[sum(factorize(c, spf).values()), int(is_c)] += 1
                jk_tot += 1
                if is_c == ((N - c - 1) % L_c == 0):
                    jk_ok += 1
                if is_c:
                    ps_carm += 1
            if p2:
                e2_1s_T += is_p[m] + is_p[n]
                e2_1s_fl += f_flip[m] + f_flip[n]
            if (m % 5 in (2, 3)) and (n % 5 in (2, 3)):
                if is_pp:
                    jf_adm += 1
                p_jf = p2 and (fib_mod(Ep, Q) == 0)
                if is_pp:
                    assert p_jf
                    pp_jf += 1
                elif p_jf:
                    if is_ps:
                        ps_jf += 1
                    else:
                        ss_jf += 1
                if p_jf:
                    jf_1s_T += is_p[m] + is_p[n]
                    jf_1s_fl += f_flip[m] + f_flip[n]
                    jf_1s_Sa += S_alpha[m] + S_alpha[n]
        assert jk_ok == jk_tot and ps_carm > 50
        assert pp_jf == jf_adm and ps_jf == 0 and ss_jf == 0
        assert e2_1s_T == e2_1s_fl and jf_1s_T == jf_1s_fl and jf_1s_Sa > 0.35 * jf_1s_T
        assert h0_main < 2e-4
        if N == 200004:
            assert (jk_tot, ps_carm) == (254, 132)
            assert by_omega == {(2, 0): 66, (2, 1): 70, (3, 0): 52, (3, 1): 52, (4, 0): 4, (4, 1): 10}
            print("  [4.7] N=200004 PS all-base/base-2=132/254, Omega 2/3/4: 70/136, 52/104, 10/14")
    print("  [4.7] Joint-Korselt and dual-torus sample checks passed on off-diagonal pairs.")
    print(f"  Part 4 passed in {time.perf_counter() - t0:.2f}s.\n")


def main():
    t0 = time.perf_counter()
    cpu0 = time.process_time()
    spf, mu, lam, omega, is_p, primes = sieve_tables(200010)
    adv_cache = {
        N: build_6_adversaries(N, is_p, lam, spf, Q_cut)
        for N, Q_cut in ((40014, 7), (60666, 7), (200004, 11))
    }
    verify_part1_sidon(spf, mu, lam, omega, is_p, adv_cache)
    verify_part2_boolean_phase(spf, is_p, primes)
    verify_part3_beurling(is_p, spf, primes)
    verify_part4_antitemplate(spf, mu, lam, omega, is_p, primes, adv_cache)
    dt = time.perf_counter() - t0
    cpu = time.process_time() - cpu0
    print(f"Runtime: CPU {cpu:.2f}s, wall {dt:.2f}s")
    assert cpu < 60.0, f"Exceeded 60s CPU budget: {cpu:.2f}s"
    print("=" * 78)
    print(f"Finite IP-34 checks passed in {dt:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
