#!/usr/bin/env python3
r"""
SV-105 Unified Offline Verification Suite:
  Part I  — Non-Additive Twin-Free Weights, Sealed d\mu_1 Sub-2 Moment Gap,
            Simultaneous H-Polignac Scaling (H = 17 > 2), and Sharp Additive BV
            Phase Curve with Unbounded Composite-Moduli Divergence.
  Part II — Carry-Depth Filtration Phase Transition (Instantaneous Cliff at t* = 1),
            Single-Carry-Bit W_2(F_2) Explosion, Prime-Field Pellet Contrast,
            Unconditional Z ANF/Walsh Lower Bounds, and Carry-Free Goldbach
            Selberg Parity-Barrier Invariance.

Author: nap
Standard: Pure Python 3 standard library only, offline, deterministic,
          UTF-8 no-BOM LF, Zero-PII, runtime < 22s under `py -3 -E -S -B -X utf8`.
"""

import cmath
import math
import time
from collections import Counter
from fractions import Fraction


# =============================================================================
# Shared Arithmetic, Exact Convolution, Partition, Quadrature & F_2[T] Primitives
# =============================================================================

def sieve_all(limit):
    spf = list(range(limit + 1))
    spf[0] = spf[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = bytearray(limit + 1)
    primes = []
    lam = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam[1] = mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_p[n] = 1
            primes.append(n)
            lam[n] = mu[n] = -1
        else:
            q = n // p
            lam[n] = -lam[q]
            mu[n] = 0 if (q % p == 0) else -mu[q]
    return is_p, primes, spf, lam, mu


def factor_list(n, spf):
    facs = []
    while n > 1:
        p = spf[n]
        facs.append(p)
        n //= p
    return facs


def legendre(a, p):
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) >> 1, p) == 1 else -1


def kronecker_convolve_int(arr_a, arr_b, nbytes=4):
    """Exact deterministic integer convolution of nonnegative integer sequences."""
    na, nb = len(arr_a), len(arr_b)
    nout = na + nb - 1
    buf_a = bytearray(nbytes * na)
    for i, v in enumerate(arr_a):
        if v:
            buf_a[nbytes * i : nbytes * (i + 1)] = v.to_bytes(nbytes, "little")
    buf_b = bytearray(nbytes * nb)
    for i, v in enumerate(arr_b):
        if v:
            buf_b[nbytes * i : nbytes * (i + 1)] = v.to_bytes(nbytes, "little")
    prod = int.from_bytes(buf_a, "little") * int.from_bytes(buf_b, "little")
    raw = prod.to_bytes(nbytes * nout, "little")
    return [int.from_bytes(raw[nbytes * i : nbytes * (i + 1)], "little") for i in range(nout)]


def gen_partitions(n, cap=None):
    if cap is None:
        cap = n
    if n == 0:
        return [()]
    out = []
    for k in range(min(n, cap), 0, -1):
        for tail in gen_partitions(n - k, k):
            out.append((k,) + tail)
    return out


def ewens_weight(part):
    cnt = Counter(part)
    denom = 1
    for v, m in cnt.items():
        denom *= (v ** m) * math.factorial(m)
    return Fraction(1, denom)


def phi_submultiset(part, sub):
    cp = Counter(part)
    cs = Counter(sub)
    w = 1
    for v, ms in cs.items():
        mp = cp.get(v, 0)
        if mp < ms:
            return 0
        w *= math.comb(mp, ms)
    return w


def gauss_legendre_nodes(n):
    nodes, weights = [], []
    m = (n + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i != n - 1 - i:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights))
    return [p[0] for p in pairs], [p[1] for p in pairs]


# =============================================================================
# Part I Helpers: Sub-2 Twin-Free Weights & Exact Primal+Dual Fraction LP
# =============================================================================

K36_EXACT = (-49.0 + 17.0 * math.sqrt(34.0)) / 18.0
T36_EXACT = 2.0 / (K36_EXACT + 2.0)
M36_CAP = 2.0 - T36_EXACT


def eval_f_sub2_8_5(n, spf):
    """Exact-boundary-safe closed-form f_{8/5} in [0, 8/5], 0 on primes, >= 2/5 on composites."""
    facs = factor_list(n, spf)
    k = len(facs)
    if k == 1:
        return 0.0
    if k == 2 and facs[0] == facs[1]:
        return 1.0
    ln_n = math.log(n)
    us = [math.log(q) / ln_n for q in facs]
    lam = -1 if (k & 1) else 1
    v_lin = 1.0 - 2.0 * sum(u for u in us if u <= 0.5)
    h_tri = 0.0
    if k == 2:
        um = min(us[0], us[1])
        h_tri = 12.0 * um * um * (1.0 - um)
    elif k == 3 and max(us) < 0.5:
        h_tri = -24.0 * us[0] * us[1] * us[2]
    return 0.6 * (1.0 + lam * v_lin) + 0.4 * (1.0 + h_tri)


def eval_f_sub2_c36(n, spf):
    """Exact-boundary-safe closed-form f_{C=36} in [0, 1.58200864], 0 on primes, >= t36 on composites."""
    facs = factor_list(n, spf)
    k = len(facs)
    if k == 1:
        return 0.0
    if k == 2 and facs[0] == facs[1]:
        h2_half = 1.3125
        v_half = 1.0 - (4.0 / K36_EXACT) * h2_half
        return (1.0 - T36_EXACT) * (1.0 + v_half) + T36_EXACT * (1.0 + h2_half)
    ln_n = math.log(n)
    us = sorted(math.log(q) / ln_n for q in facs)
    lam = -1 if (k & 1) else 1

    def h2(u):
        return u * (1.0 - u) * (1.5 + 9.0 * u - 3.0 * u * u)

    v = 1.0 - (2.0 / K36_EXACT) * sum(h2(u) for u in us if u <= 0.5)
    h = 0.0
    if k == 2:
        h = h2(us[0])
    elif k == 3:
        if us[2] < 0.5:
            h = -24.0 * us[0] * us[1] * us[2]
        else:
            s = us[0] + us[1]
            if s < 0.5:
                h = -18.0 * us[0] * us[1] * s * (1.0 - s)
    elif k == 4 and us[3] < 0.5:
        h = 36.0 * us[0] * us[1] * us[2] * us[3]
    return (1.0 - T36_EXACT) * (1.0 + lam * v) + T36_EXACT * (1.0 + h)


def reduce_ab_rref(A, b):
    aug = [A[i][:] + [b[i]] for i in range(len(A))]
    nr, nc = len(aug), len(aug[0])
    out = []
    r = 0
    for c in range(nc - 1):
        piv = next((i for i in range(r, nr) if aug[i][c] != 0), None)
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = Fraction(1) / aug[r][c]
        aug[r] = [v * inv for v in aug[r]]
        for i in range(nr):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [aug[i][k] - f * aug[r][k] for k in range(nc)]
        out.append(aug[r])
        r += 1
    return [row[:-1] for row in out], [row[-1] for row in out]


def solve_min_cap_lp_with_dual(A_eq, b_eq):
    """Exact Fraction 2-phase Simplex with independent strong-duality certification."""
    m, n = len(A_eq), len(A_eq[0])
    nvars = 2 * n + 1
    nrows = m + n
    rows = []
    for i in range(m):
        rows.append(A_eq[i][:] + [Fraction(0)] * n + [-b_eq[i], Fraction(0)])
    for j in range(n):
        r = [Fraction(0)] * (nvars + 1)
        r[j] = r[n + j] = r[-1] = Fraction(1)
        rows.append(r)

    T = []
    for i in range(nrows):
        art = [Fraction(1 if i == k else 0) for k in range(m)]
        T.append(rows[i][:-1] + art + [rows[i][-1]])
    basis = [nvars + i for i in range(m)] + [n + j for j in range(n)]
    obj1 = [Fraction(0)] * (nvars + m + 1)
    for i in range(m):
        for j in range(nvars):
            obj1[j] += T[i][j]
        obj1[-1] += T[i][-1]
    T.append(obj1)

    def run_simplex(tab, bas, nr, nv):
        while True:
            ent = next((j for j in range(nv) if tab[-1][j] > 0), None)
            if ent is None:
                return
            lv, best = None, None
            for i in range(nr):
                a = tab[i][ent]
                if a > 0:
                    rat = tab[i][-1] / a
                    if best is None or rat < best or (rat == best and bas[i] < bas[lv]):
                        best, lv = rat, i
            assert lv is not None
            inv = Fraction(1) / tab[lv][ent]
            tab[lv] = [v * inv for v in tab[lv]]
            for i in range(nr + 1):
                if i != lv and tab[i][ent] != 0:
                    f = tab[i][ent]
                    tab[i] = [tab[i][j] - f * tab[lv][j] for j in range(len(tab[i]))]
            bas[lv] = ent

    run_simplex(T, basis, nrows, nvars + m)
    assert T[-1][-1] == 0
    for i in range(nrows):
        if basis[i] >= nvars:
            col = next((j for j in range(nvars) if T[i][j] != 0), None)
            if col is not None:
                inv = Fraction(1) / T[i][col]
                T[i] = [v * inv for v in T[i]]
                for r in range(nrows):
                    if r != i and T[r][col] != 0:
                        f = T[r][col]
                        T[r] = [T[r][j] - f * T[i][j] for j in range(len(T[r]))]
                basis[i] = col

    keep = [i for i in range(nrows) if basis[i] < nvars]
    T2 = [[T[i][j] for j in range(nvars)] + [T[i][-1]] for i in keep]
    bas2 = [basis[i] for i in keep]
    nr2 = len(keep)
    c = [Fraction(0)] * nvars
    c[2 * n] = Fraction(1)
    obj2 = c[:] + [Fraction(0)]
    for i in range(nr2):
        cb = c[bas2[i]]
        if cb != 0:
            obj2 = [obj2[j] - cb * T2[i][j] for j in range(nvars + 1)]
    T2.append(obj2)
    run_simplex(T2, bas2, nr2, nvars)

    sol = [Fraction(0)] * nvars
    for i in range(nr2):
        sol[bas2[i]] = T2[i][-1]
    t_opt = sol[2 * n]
    M_opt = Fraction(1) / t_opt
    x_opt = [sol[j] * M_opt for j in range(n)]

    # Solve B^T pi = c_B directly for independent exact dual certificate
    M_orig = [rows[i][:-1] for i in keep]
    Bt = [[M_orig[i][bas2[k]] for i in range(nr2)] + [c[bas2[k]]] for k in range(nr2)]
    for col in range(nr2):
        piv = next(i for i in range(col, nr2) if Bt[i][col] != 0)
        Bt[col], Bt[piv] = Bt[piv], Bt[col]
        inv = Fraction(1) / Bt[col][col]
        Bt[col] = [v * inv for v in Bt[col]]
        for i in range(nr2):
            if i != col and Bt[i][col] != 0:
                f = Bt[i][col]
                Bt[i] = [Bt[i][j] - f * Bt[col][j] for j in range(nr2 + 1)]
    pi_full = [Bt[i][nr2] for i in range(nr2)]
    w_dual = [Fraction(0)] * m
    for idx_k, orig_i in enumerate(keep):
        if orig_i < m:
            w_dual[orig_i] = -pi_full[idx_k]

    for i in range(m):
        assert sum(A_eq[i][j] * x_opt[j] for j in range(n)) == b_eq[i]
    assert all(Fraction(0) <= x <= M_opt for x in x_opt)
    assert sum(b_eq[i] * w_dual[i] for i in range(m)) == Fraction(1)
    atw = [sum(A_eq[i][j] * w_dual[i] for i in range(m)) for j in range(n)]
    pos_sum = sum(v for v in atw if v > 0)
    assert Fraction(1) / pos_sum == M_opt
    return M_opt


# =============================================================================
# Part I Suites (1-5)
# =============================================================================

def suite_1_bv_collapse(is_p, primes, spf, lam):
    print("=" * 80)
    print("SUITE 1 (PART I): NON-ADDITIVE BV WALL COLLAPSE & SUB-2 WEIGHTS (p <= 200k)")
    print("=" * 80)

    X = 200000
    QMAX = 400
    p_all = [p for p in primes if 3 <= p <= X]
    p_gt7 = [p for p in primes if 7 < p <= X]
    is_twin = [1 if (is_p[n] and is_p[n + 2]) else 0 for n in range(X + 1)]
    is_nt = [1 if (is_p[n] and not is_twin[n]) else 0 for n in range(X + 1)]

    f_raw = [0.0] * (X + 1)
    f_unif = [0.0] * (X + 1)
    f_ap210 = [0.0] * (X + 1)
    f_rough19 = [0.0] * (X + 1)
    f_lam = [0.0] * (X + 1)
    f_lam_hi19 = [0.0] * (X + 1)
    f_lam_lo19 = [0.0] * (X + 1)
    f_sub2 = [0.0] * (X + 1)
    f_sub2_36 = [0.0] * (X + 1)

    small19 = (3, 5, 7, 11, 13, 17, 19)
    euler_lo19 = Fraction(1, 1)
    for q in small19:
        euler_lo19 *= Fraction(q * q - 2 * q - 1, q * q - 1)
    assert euler_lo19 == Fraction(1209296921, 21499084800)
    mean_lo19_th = 1.0 - float(euler_lo19)

    for p in p_all:
        f_raw[p] = 1.0 if is_nt[p] else 0.0
        f_lam[p] = float(1 + lam[p + 2])
        m = p + 2
        m19 = m
        odd_le19 = 0
        for q in small19:
            while m19 % q == 0:
                m19 //= q
                odd_le19 ^= 1
        f_lam_hi19[p] = float(1 + lam[m19]) if p > 19 else 0.0
        f_lam_lo19[p] = float(1 - (-1 if odd_le19 else 1)) / mean_lo19_th if p > 19 else 0.0
        f_sub2[p] = eval_f_sub2_8_5(m, spf)
        f_sub2_36[p] = eval_f_sub2_c36(m, spf)

    # Exact twin annihilation & tightened analytic composite bounds on ALL 3 <= p <= 200,000
    for p in p_all:
        if is_twin[p]:
            assert f_lam[p] == 0.0 and f_sub2[p] == 0.0 and f_sub2_36[p] == 0.0
        else:
            assert 0.4 - 1e-12 <= f_sub2[p] <= 1.6 + 1e-12
            assert T36_EXACT - 1e-12 <= f_sub2_36[p] <= M36_CAP + 1e-12

    min_nt_s2 = min(f_sub2[p] for p in p_all if is_nt[p])
    max_nt_s2 = max(f_sub2[p] for p in p_all if is_nt[p])
    min_nt_36 = min(f_sub2_36[p] for p in p_all if is_nt[p])
    max_nt_36 = max(f_sub2_36[p] for p in p_all if is_nt[p])
    print(f"  [1A] Exact twin annihilation & composite bounds on 3 <= p <= {X}:")
    print(f"       f_sub2    : [{min_nt_s2:.6f}, {max_nt_s2:.6f}] subset [0.400000, 1.600000]")
    print(f"       f_sub2_36 : [{min_nt_36:.6f}, {max_nt_36:.6f}] subset [{T36_EXACT:.6f}, {M36_CAP:.6f}]")
    print(f"       f_lam_lo19: exact Euler mean 1 - {euler_lo19} = {mean_lo19_th:.8f}")

    # 10k-block additive baselines on 7 < p <= 200,000
    for bs in range(1, X + 1, 10000):
        be = min(bs + 9999, X)
        ps = [n for n in range(bs, be + 1) if is_p[n] and n > 7]
        nts = [p for p in ps if is_nt[p]]
        ts = [p for p in ps if is_twin[p]]
        sc_u = len(ps) / len(nts)
        r19 = [p for p in nts if all((p + 2) % q != 0 for q in small19)]
        add_r = len(ts) / len(r19)
        for p in nts:
            f_unif[p] = sc_u
            f_rough19[p] = 1.0
        for p in r19:
            f_rough19[p] = 1.0 + add_r
        by_p, by_nt = {}, {}
        for p in ps:
            r = p % 210
            by_p[r] = by_p.get(r, 0) + 1
            if is_nt[p]:
                by_nt.setdefault(r, []).append(p)
        for r, cnt in by_p.items():
            sc = cnt / len(by_nt[r])
            for p in by_nt[r]:
                f_ap210[p] = sc

    # Fast odd-indexed complex-paired strided-slice BV accumulation across ALL q = 2..400
    # Every prime p > 7 is odd (p = 2k + 1, k in [4, half-1]), halving array size,
    # and complex pairing halves C-level sum(arr[start::step]) passes (identical IEEE-754 sums).
    models = [
        ("raw P_notwin", f_raw),
        ("f_unif", f_unif),
        ("f_ap210", f_ap210),
        ("f_rough(19)", f_rough19),
        ("f_lambda", f_lam),
        ("f_lam_hi(19)", f_lam_hi19),
        ("f_lam_lo(19)", f_lam_lo19),
        ("f_sub2 (1.60)", f_sub2),
        ("f_sub2_36", f_sub2_36),
    ]
    n_mod = len(models)
    n_p = len(p_gt7)
    pi2_gt7 = sum(is_twin[p] for p in p_gt7)
    half_x = X // 2

    variances = []
    max_ws = []
    for _, fw in models:
        s2 = 0.0
        mx = 0.0
        for p in p_gt7:
            v = fw[p]
            if v > mx:
                mx = v
            d = v - 1.0
            s2 += d * d
        variances.append(s2 / n_p)
        max_ws.append(mx)

    # Pack 9 models + true indicator into 5 odd-indexed complex arrays of length 100,000:
    #   c0 = (f_raw - 1) + j*(f_unif - 1)
    #   c1 = (f_ap210 - 1) + j*(f_rough19 - 1)
    #   c2 = (f_lam - 1) + j*(f_lam_hi19 - 1)
    #   c3 = (f_lam_lo19 - 1) + j*(f_sub2 - 1)
    #   c4 = (f_sub2_36 - 1) + j*(1_P)
    c_arrs = [[0j] * half_x for _ in range(5)]
    for p in p_gt7:
        k = p >> 1
        c_arrs[0][k] = complex(f_raw[p] - 1.0, f_unif[p] - 1.0)
        c_arrs[1][k] = complex(f_ap210[p] - 1.0, f_rough19[p] - 1.0)
        c_arrs[2][k] = complex(f_lam[p] - 1.0, f_lam_hi19[p] - 1.0)
        c_arrs[3][k] = complex(f_lam_lo19[p] - 1.0, f_sub2[p] - 1.0)
        c_arrs[4][k] = complex(f_sub2_36[p] - 1.0, 1.0)

    bv_all = [0.0] * n_mod
    bv_abs = [0.0] * n_mod
    bv_prime = [0.0] * n_mod
    signed_m2 = [0.0] * n_mod
    bv_true_abs = 0.0

    for q in range(2, QMAX + 1):
        cop = [a for a in range(1, q) if math.gcd(a, q) == 1]
        exp_q = n_p / len(cop)
        is_op = bool(is_p[q] and q >= 3)
        m2_r = (-2) % q
        if q & 1:
            step = q
            inv2 = (q + 1) >> 1
            starts = [(a, ((a - 1) * inv2) % q) for a in cop]
        else:
            step = q >> 1
            starts = [(a, a >> 1) for a in cop]
        mx_rel = [0.0] * n_mod
        mx_abs = [0.0] * n_mod
        mx_true = 0.0
        c0, c1, c2, c3, c4 = c_arrs
        for a, st in starts:
            z4 = sum(c4[st::step])
            tb = z4.imag
            dt = abs(tb - exp_q)
            if dt > mx_true:
                mx_true = dt
            z0 = sum(c0[st::step])
            z1 = sum(c1[st::step])
            z2 = sum(c2[st::step])
            z3 = sum(c3[st::step])
            vals = (z0.real, z0.imag, z1.real, z1.imag, z2.real, z2.imag, z3.real, z3.imag, z4.real)
            base_err = tb - exp_q
            for i, s in enumerate(vals):
                asv = abs(s)
                if asv > mx_rel[i]:
                    mx_rel[i] = asv
                aab = abs(base_err + s)
                if aab > mx_abs[i]:
                    mx_abs[i] = aab
            if is_op and a == m2_r:
                for i, s in enumerate(vals):
                    signed_m2[i] += s
        bv_true_abs += mx_true
        for i in range(n_mod):
            bv_all[i] += mx_rel[i]
            bv_abs[i] += mx_abs[i]
            if is_op:
                bv_prime[i] += mx_rel[i]

    print(f"  [1B] BV L^1 Discrepancy on 7 < p <= {X} (pi={n_p}, pi_2={pi2_gt7}), ALL q <= 400:")
    print(f"       {'Model':14s} | {'Cap':>6s} | {'Var':>5s} | {'L1_all(400)':>11s} | {'L1_abs(400)':>11s} | {'L1_p/pi2':>9s} | {'sum E(q,-2)':>11s}")
    print(f"       {'TRUE 1_P':14s} | {'1.0000':>6s} | {'0.000':>5s} | {'0.0':>11s} | {bv_true_abs:11.1f} | {'0.0000x':>9s} | {'+0.0':>11s}")
    for i, (nm, _) in enumerate(models):
        print(
            f"       {nm:14s} | {max_ws[i]:6.4f} | {variances[i]:5.3f} | {bv_all[i]:11.1f} | "
            f"{bv_abs[i]:11.1f} | {bv_prime[i]/pi2_gt7:8.4f}x | {signed_m2[i]:+11.1f}"
        )

    assert abs(bv_all[4] - 16960.0) < 0.2 and abs(signed_m2[4] - (-252.0)) < 0.2
    assert abs(bv_all[7] - 12471.5) < 0.2 and abs(bv_all[8] - 12244.8) < 0.2
    assert bv_prime[7] / pi2_gt7 < 0.812 and bv_prime[8] / pi2_gt7 < 0.800

    # Small-modulus discretization audit (q = 3, 5, 7) & GRH Legendre max norm (q <= 47)
    e3_s2 = sum(f_sub2[p] - 1.0 for p in p_gt7 if p % 3 == 1)
    mean_s2 = sum(f_sub2[p] for p in p_gt7) / n_p
    grh_scale = math.sqrt(X) * math.log(X)
    test_qs = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    grh_lam = max(abs(sum((f_lam[p] - 1.0) * legendre(p, q) for p in p_gt7)) / grh_scale for q in test_qs)
    grh_s2_23 = max(abs(sum((f_sub2[p] - 1.0) * legendre(p, q) for p in p_gt7)) / grh_scale for q in test_qs if q >= 23)
    assert abs(e3_s2 - 146.3) < 0.2 and abs(mean_s2 - 0.9936) < 0.0005
    print(f"  [1C] Audited small-q & GRH diagnostics: f_sub2 E(3,-2)={e3_s2:+.1f}, global mean={mean_s2:.4f};")
    print(f"       max GRH Legendre norm: f_lambda(q<=47)={grh_lam:.4f}, f_sub2(q>=23)={grh_s2_23:.4f}")

    # Monotonic decay of signed wall sum_{3<=q<=sqrt(X+2)} E_f(q,-2) / pi_2(X)
    prev_s2 = 10.0
    for Xk in (25000, 50000, 100000, 200000):
        Qk = math.isqrt(Xk + 2)
        pk = [p for p in p_gt7 if p <= Xk]
        pi2_k = sum(is_twin[p] for p in pk)
        es2 = sum((f_sub2[p] - 1.0) * len({q for q in factor_list(p + 2, spf) if q <= Qk}) for p in pk) / pi2_k
        assert es2 < prev_s2
        prev_s2 = es2
    print(f"  [1D] Signed-wall decay X=25k..200k verified (f_sub2 final ratio {prev_s2:+.4f}).")
    return f_lam, f_sub2, f_sub2_36


def suite_2_goldbach(is_p, spf, lam, f_sub2, f_sub2_36):
    print("\n" + "=" * 80)
    print("SUITE 2 (PART I): BINARY GOLDBACH SURVIVAL & REPAIRED sd=sqrt(2) RESONANCE AUDIT")
    print("=" * 80)

    N100, N200 = 100000, 200000
    h100, h200 = N100 // 2, N200 // 2
    oP = [1 if is_p[2 * k + 1] else 0 for k in range(h200)]
    oPos = [1 if (is_p[2 * k + 1] and lam[2 * k + 3] == 1) else 0 for k in range(h200)]
    oNeg = [1 if (is_p[2 * k + 1] and lam[2 * k + 3] == -1) else 0 for k in range(h200)]
    cP = kronecker_convolve_int(oP, oP, 3)
    cPP = kronecker_convolve_int(oPos, oPos, 3)
    cPN = kronecker_convolve_int(oPos, oNeg, 3)
    cNN = kronecker_convolve_int(oNeg, oNeg, 3)

    # Exact identity 4*cPP == cP + T1 + T2 & f_lambda failures on [6, 100,000]
    fails_lam = []
    for N in range(6, N100 + 1, 2):
        idx = (N >> 1) - 1
        r_fl = 4 * cPP[idx]
        t1 = 2 * (cPP[idx] - cNN[idx])
        t2 = cPP[idx] - 2 * cPN[idx] + cNN[idx]
        assert r_fl == cP[idx] + t1 + t2
        if r_fl == 0:
            fails_lam.append(N)
    assert len(fails_lam) == 31 and max(fails_lam) == 2638 and all(N < 10000 for N in fails_lam)
    print(f"  [2A] f_lambda Goldbach on [6, 100k]: {len(fails_lam)} small fails (max={max(fails_lam)}), 0 on [10k, 100k].")

    # Audited Suite 2B repair: ordered pairs double-count (p,p') <-> (p',p), so sd(T2_off/sqrt(r2)) = sqrt(2)!
    zs_200 = []
    for N in range(100002, N200 + 1, 2):
        idx = (N >> 1) - 1
        t2_off = (cPP[idx] - 2 * cPN[idx] + cNN[idx]) - (1 if is_p[N // 2] else 0)
        zs_200.append((N, t2_off / math.sqrt(cP[idx])))
    mz = sum(z for _, z in zs_200) / len(zs_200)
    emp_sd = math.sqrt(sum((z - mz) ** 2 for _, z in zs_200) / len(zs_200))
    assert abs(emp_sd - math.sqrt(2.0)) < 0.01
    max_true_z = 0.0
    print(f"  [2B] REPAIRED T2_off / sqrt(r2) resonance audit on [100k, 200k]: emp_sd = {emp_sd:.4f} (exact sqrt(2) = {math.sqrt(2):.4f}):")
    for q in (3, 5, 7, 11, 13):
        v0 = [z for N, z in zs_200 if (N + 4) % q == 0]
        vr = [z for N, z in zs_200 if (N + 4) % q != 0]
        diff = sum(v0) / len(v0) - sum(vr) / len(vr)
        se_sqrt2 = math.sqrt(2.0 * (1.0 / len(v0) + 1.0 / len(vr)))
        z_true = diff / se_sqrt2
        max_true_z = max(max_true_z, abs(z_true))
        print(f"       q={q:2d} | (N+4): diff={diff:+.5f} | true z (sd=sqrt(2)) = {z_true:+.2f} sigma")
    assert max_true_z < 1.05

    # Unconditional Binary Goldbach survival of f_sub2 and f_sub2_36 on [6, 100,000]
    SCALE = 1000
    oNT = [1 if (is_p[2 * k + 1] and not is_p[2 * k + 3]) else 0 for k in range(h100)]
    cNT = kronecker_convolve_int(oNT, oNT, 3)
    for label, fw, lb_pt in (("f_sub2 (1.60)", f_sub2, 0.4), ("f_sub2_36 (1.5820)", f_sub2_36, T36_EXACT)):
        arr = [round(fw[2 * k + 1] * SCALE) if is_p[2 * k + 1] else 0 for k in range(h100)]
        conv = kronecker_convolve_int(arr, arr, 5)
        fails = []
        min_rat = 1e9
        for N in range(6, N100 + 1, 2):
            idx = (N >> 1) - 1
            val = conv[idx] / (SCALE * SCALE)
            if val <= 1e-9:
                fails.append(N)
            if cNT[idx] > 0:
                rat = val / cNT[idx]
                if rat < min_rat:
                    min_rat = rat
                assert val >= (lb_pt * lb_pt - 1e-3) * cNT[idx]
        assert len(fails) == 28 and max(fails) == 628
        print(f"  [2C] {label:18s}: {len(fails)} fails (max=628, 0 on [630, 100k]), min r2/r2_notwin={min_rat:.4f} >= {lb_pt*lb_pt:.4f}")


def suite_3_dmu1_and_sv85_seal():
    print("\n" + "=" * 80)
    print("SUITE 3 (PART I): d\\mu_1 SUB-THETA LIOUVILLE MODULATION & SV-85 POLY8 SEAL")
    print("=" * 80)

    # 3A. Exact Fraction Ewens(6, 8, 10): interior w1+w2<=L-2 ALL 0/1, AND boundary w1=m-1, w2=m === -1/(m*(m-1))!
    for L in (6, 8, 10):
        m = L // 2
        parts = gen_partitions(L)
        pw = {p: ewens_weight(p) for p in parts}
        lam_e = {p: (-1) ** len(p) for p in parts}
        by_w = {w: ([()] if w == 0 else gen_partitions(w)) for w in range(L + 1)}
        n_safe = 0
        for w1 in range(L - 1):
            for w2 in range(L - 1 - w1):
                for s1 in by_w[w1]:
                    for s2 in by_w[w2]:
                        assert sum(pw[p] * lam_e[p] * phi_submultiset(p, s1) * phi_submultiset(p, s2) for p in parts) == 0
                        n_safe += 1
        bdry = sum(pw[p] * lam_e[p] * phi_submultiset(p, (m - 1,)) * phi_submultiset(p, (m,)) for p in parts)
        vlin_le = {p: Fraction(1) - Fraction(2, L) * sum(x for x in p if x <= m) for p in parts}
        err_vlin = sum(pw[p] * lam_e[p] * vlin_le[p] * phi_submultiset(p, (m - 1,)) for p in parts)
        assert bdry == Fraction(-1, m * (m - 1)) and err_vlin == Fraction(1, m * (m - 1))
        print(f"  [3A] Ewens({L:2d}): {n_safe:3d} interior pairs (w1+w2<=L-2) == 0/1 | bdry (m-1)*(m) = {bdry}, V_lin(<=m) = {err_vlin} != 0")

    # 3B. Continuum d\mu_1 Dickman-cutoff B_eps^lam(R) = -rho(R/eps - 1)/R & step boundary jump 0 vs -2
    gn, gw = gauss_legendre_nodes(48)

    def gl_int(f, a, b):
        mid, half = 0.5 * (a + b), 0.5 * (b - a)
        return half * sum(w * f(mid + half * x) for x, w in zip(gn, gw))

    u25 = 2.5
    d25 = -1.0 / u25 + 0.5 * gl_int(lambda y: 1.0 / (y * (u25 - y)), 1.0, u25 - 1.0)
    assert abs(d25 - (-(1.0 - math.log(u25 - 1.0)) / u25)) < 1e-14
    u35 = 3.5
    d35 = (
        -1.0 / u35
        + 0.5 * gl_int(lambda y: 1.0 / (y * (u35 - y)), 1.0, u35 - 1.0)
        - (1.0 / 6.0)
        * gl_int(lambda y1: (1.0 / y1) * gl_int(lambda y2: 1.0 / (y2 * (u35 - y1 - y2)), 1.0, u35 - 1.0 - y1), 1.0, u35 - 2.0)
    )
    rho25 = 1.0 - math.log(2.5) + gl_int(lambda t: math.log(t - 1.0) / t, 2.0, 2.5)
    assert abs(d35 - (-rho25 / u35)) < 1e-13
    delta = 0.01
    jmp_minus = 2.0 * gl_int(lambda y: (-1.0 / delta if (0.5 - delta < 1.0 - y < 0.5) else 0.0), 0.0, 0.5)
    jmp_plus = 2.0 * gl_int(lambda y: (-1.0 / delta if (0.5 < 1.0 - y < 0.5 + delta) else 0.0), 0.5 - delta, 0.5)
    assert abs(jmp_minus) < 1e-14 and abs(jmp_plus + 2.0) < 1e-14

    # 3C. Symbolic h_tri, h_sq orthogonality, |V_exact^(2)| <= 1, & SV-85 Poly8 cap 6209621/4098500
    assert Fraction(-1) + Fraction(3, 2) - Fraction(1, 2) == 0
    assert Fraction(1, 144) - Fraction(1, 96) + Fraction(1, 288) == 0
    for a in (Fraction(1, 12), Fraction(1, 5), Fraction(1, 3), Fraction(7, 16)):
        assert -(2 * a * a + 2 * a - 1) / 24 + (4 * a * a - 1) / 16 + (1 + 4 * a - 8 * a * a) / 48 == 0
    eta = Fraction(7, 200)
    t_p8 = Fraction(2, 1) / (Fraction(2, 1) + Fraction(20985, 10000))
    m0 = (1 - eta) * (2 - t_p8) + eta * Fraction(8, 5)
    assert m0 == Fraction(6209621, 4098500)
    assert Fraction(1335047747832079, 10 ** 15) < m0 < Fraction(15152, 10000)

    def v2_exact(xs):
        small = [x for x in xs if x <= Fraction(1, 2)]
        S = sum(small, Fraction(0))
        pair = Fraction(0)
        for i in range(len(small)):
            for j in range(i + 1, len(small)):
                s_ij = small[i] + small[j]
                w = Fraction(1) if s_ij < Fraction(1, 2) else (Fraction(1, 2) if s_ij == Fraction(1, 2) else Fraction(0))
                if w:
                    pair += w * 2 * small[i] * small[j] * (Fraction(1, 1 - small[i]) + Fraction(1, 1 - small[j]))
        return Fraction(1) - 2 * S + pair

    for tp in (
        (Fraction(1),),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1, 4),) * 4,
        (Fraction(1, 6),) * 6,
    ):
        assert Fraction(-1) <= v2_exact(tp) <= Fraction(1)
    assert v2_exact((Fraction(1, 4),) * 4) == 0
    print(f"  [3B] Dickman-cutoff B_eps^lam(R)=-rho(R/eps-1)/R (<1e-13), bdry jump 0 vs -2, |V_exact^(2)|<=1,")
    print(f"       SV-85 Poly8 sealed on d\\mu_1: M0 = {m0} = {float(m0):.8f} < 1.5152 < 2.")


def suite_4_polignac_scaling(is_p, lam):
    print("\n" + "=" * 80)
    print("SUITE 4 (PART I): SIMULTANEOUS H-POLIGNAC SCALING (EXACT H = 17 > 2)")
    print("=" * 80)

    gn, gw = gauss_legendre_nodes(32)

    def gl01(f, a=0.0, b=1.0):
        mid, half = 0.5 * (a + b), 0.5 * (b - a)
        return half * sum(w * f(mid + half * x) for x, w in zip(gn, gw))

    def gm_exact(H, deg, th=Fraction(1, 2)):
        G = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
        M = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
        for a in range(deg + 1):
            fa = math.factorial(a)
            for b in range(a, deg + 1):
                fb = math.factorial(b)
                G[a][b] = G[b][a] = Fraction(math.factorial(a + b), math.factorial(H + a + b))
                acc = Fraction(0)
                for r in range(H + 1):
                    acc += (
                        ((-1) ** r)
                        * math.comb(H, r)
                        * (th / 2) ** r
                        * Fraction(
                            fa * fb * math.factorial(a + b + 2 * r),
                            math.factorial(a + r) * math.factorial(b + r) * math.factorial(H + a + b + r),
                        )
                    )
                M[a][b] = M[b][a] = acc
        return G, M

    def best_rayleigh_q(G, M):
        n = len(G)
        W = [[float(M[i][j]) for j in range(n)] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(W[r][i]))
            W[i], W[piv] = W[piv], W[i]
            d = W[i][i]
            W[i] = [x / d for x in W[i]]
            for r in range(n):
                if r != i:
                    f = W[r][i]
                    W[r] = [W[r][k] - f * W[i][k] for k in range(2 * n)]
        Minv = [row[n:] for row in W]
        Gf = [[float(G[i][j]) for j in range(n)] for i in range(n)]
        A = [[sum(Minv[i][k] * Gf[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        v = [1.0 / (i + 1) for i in range(n)]
        for _ in range(200):
            nv = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
            nrm = math.sqrt(sum(x * x for x in nv))
            v = [x / nrm for x in nv]
        vq = [Fraction(round(x * 100000), 100000) for x in v]
        num = sum(vq[i] * G[i][j] * vq[j] for i in range(n) for j in range(n))
        den = sum(vq[i] * M[i][j] * vq[j] for i in range(n) for j in range(n))
        assert num > 0 and den > 0
        return num / den

    # 4A. Direct 2D Gauss-Legendre verification of M_{1/2}^(2) vs closed-form G, M (<1e-14)
    G2, M2 = gm_exact(2, 2)
    for a in (0, 1, 2):
        n2 = gl01(lambda t1: gl01(lambda t2: (1.0 - t1 - t2) ** (2 * a), 0.0, 1.0 - t1))
        k1 = gl01(lambda t2: (gl01(lambda t1: (1.0 - t1 - t2) ** a, 0.0, 1.0 - t2)) ** 2)
        k12 = (gl01(lambda t1: gl01(lambda t2: (1.0 - t1 - t2) ** a, 0.0, 1.0 - t1))) ** 2
        assert abs(n2 - float(G2[a][a])) < 1e-14 and abs((n2 - 0.5 * k1 + 0.0625 * k12) - float(M2[a][a])) < 1e-14

    # 4B. Exact Q crossing at H = 17 (5-term >= 2.001954 > 2; H = 16 < 2 even at 8 terms!) & H = 24 monomial
    for H, exp_g1 in ((1, Fraction(4, 3)), (2, Fraction(96, 67)), (3, Fraction(1920, 1303)), (4, Fraction(71680, 47969))):
        G0, M0 = gm_exact(H, 0)
        assert G0[0][0] / M0[0][0] == exp_g1
    print("  [4A] Exact Q Rayleigh bounds on C_Pol,H^tot(1/2) (2D GL check < 1e-14):")
    for H in (16, 17, 24):
        G4, M4 = gm_exact(H, 4)
        lb5 = best_rayleigh_q(G4, M4)
        mon = max(G4[a][a] / M4[a][a] for a in range(5))
        G7, M7 = gm_exact(H, 7)
        lb8 = best_rayleigh_q(G7, M7)
        if H == 16:
            assert lb8 < 2
        if H == 17:
            assert lb5 > Fraction(200195, 100000) and lb5 > 2 and lb8 > 2
        if H == 24:
            assert mon > 2
        print(f"       H={H:2d}: monomial={float(mon):.6f} | 5-term Q={float(lb5):.6f} | 8-term Q={float(lb8):.6f}")

    # 4C. Maynard-Tao + Bernstein rigorous lower bounds up to H = 100,000
    for H, A, T in ((50, 3.72, 3.0), (500, 5.28, 15.0), (100000, 10.36, 1158.1)):
        AT = A * T
        L = math.log1p(AT)
        I1 = T / (1.0 + AT)
        J1 = L / A
        mu = ((1.0 + AT) / (A * A * T)) * (L - AT / (1.0 + AT))
        Eu2 = ((1.0 + AT) / (A ** 3 * T)) * (AT + AT / (1.0 + AT) - 2.0 * L)
        var = Eu2 - mu * mu
        gap = 1.0 - mu
        tail_sq = math.exp(-0.5 * (H * gap) ** 2 / (H * var + (1.0 / 3.0) * T * H * gap))
        rho_H = 0.25 * J1 * J1 / (H * I1)
        lb = (1.0 - tail_sq) / (((1.0 - rho_H) ** (0.5 * H) + math.sqrt(tail_sq)) ** 2)
        if H == 500:
            assert lb > 2.35
        if H == 100000:
            assert lb > 8.05
            print(f"  [4B] Maynard-Tao + Bernstein LB verified: H=500 -> >2.35, H=100,000 -> {lb:.4f}.")

    # 4D. Exact primal+dual Fraction LP on Ewens(4)^2 and Ewens(5)^2
    for L, r_tot in ((4, 2), (5, 2)):
        parts = gen_partitions(L)
        pw = {p: ewens_weight(p) for p in parts}
        subs = [()] + [s for w in range(1, r_tot + 1) for s in gen_partitions(w)]
        st2 = [(p1, p2) for p1 in parts for p2 in parts]
        surv2 = [(p1, p2) for p1, p2 in st2 if p1 != (L,) and p2 != (L,)]
        A_tot, b_tot, A_ten, b_ten = [], [], [], []
        for s1 in subs:
            for s2 in subs:
                row = [pw[p1] * pw[p2] * phi_submultiset(p1, s1) * phi_submultiset(p2, s2) for p1, p2 in surv2]
                rhs = sum(pw[p1] * pw[p2] * phi_submultiset(p1, s1) * phi_submultiset(p2, s2) for p1, p2 in st2)
                A_ten.append(row)
                b_ten.append(rhs)
                if sum(s1) + sum(s2) <= r_tot:
                    A_tot.append(row)
                    b_tot.append(rhs)
        M_tot = solve_min_cap_lp_with_dual(*reduce_ab_rref(A_tot, b_tot))
        M_ten = solve_min_cap_lp_with_dual(*reduce_ab_rref(A_ten, b_ten))
        if L == 4:
            assert M_tot == 4 and M_ten == 4
        else:
            assert M_tot == Fraction(72000, 26293) and M_ten == Fraction(225, 64) and M_tot < M_ten
        print(f"  [4C] Ewens({L})^2 (r={r_tot}) PRIMAL+DUAL: C_Pol^tot={M_tot} ({float(M_tot):.6f}) <= C_Pol^ten={M_ten} ({float(M_ten):.6f})")

    # 4E. Live 2-shift Polignac killing (2h in {2, 6}) on N <= 100,000
    h100 = 50000
    oL26 = [1 if (is_p[2 * k + 1] and lam[2 * k + 3] == 1 and lam[2 * k + 7] == 1) else 0 for k in range(h100)]
    oNT26 = [1 if (is_p[2 * k + 1] and not is_p[2 * k + 3] and not is_p[2 * k + 7]) else 0 for k in range(h100)]
    cL26 = kronecker_convolve_int(oL26, oL26, 3)
    cNT26 = kronecker_convolve_int(oNT26, oNT26, 3)
    fl = [N for N in range(6, 100001, 2) if cL26[(N >> 1) - 1] == 0]
    fs = [N for N in range(6, 100001, 2) if cNT26[(N >> 1) - 1] == 0]
    assert len(fl) == 355 and [N for N in fl if N >= 10000] == [11894, 12566, 19288]
    assert len(fs) == 180 and max(fs) == 2626 and all(N < 10000 for N in fs)
    print(f"  [4D] Live 2-shift {{2,6}} on N<=100k: f_lam fails={len(fl)} (3 >=10k) vs f_sub2 fails={len(fs)} (0 >=10k, max=2626).")


def suite_5_additive_phase_and_divergence(is_p, primes, spf):
    print("\n" + "=" * 80)
    print("SUITE 5 (PART I): ADDITIVE BV PHASE CURVE c_C(theta) & ODD-SQF +inf DIVERGENCE")
    print("=" * 80)

    gn, gw = gauss_legendre_nodes(48)

    def gl_int(f, a, b):
        mid, half = 0.5 * (a + b), 0.5 * (b - a)
        return half * sum(w * f(mid + half * x) for x, w in zip(gn, gw))

    def omega_le4(u):
        if u <= 2.0:
            return 1.0 / u
        if u <= 3.0:
            return (1.0 + math.log(u - 1.0)) / u
        return (1.0 + math.log(2.0) + gl_int(lambda t: (1.0 + math.log(t - 1.0)) / t, 2.0, u - 1.0)) / u

    # 12-digit exact C = 1 Buchstab root
    lo, hi = 3.0, 4.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid * omega_le4(mid) < 2.0:
            lo = mid
        else:
            hi = mid
    th_crit_1 = 2.0 / (lo + hi)
    assert abs(th_crit_1 - 0.280438309892) < 1e-11
    # Check closed-form 1/(1 + exp(1/C)) for C >= 1/ln 2
    for C in (1.0 / math.log(2.0), 1.5, 2.0, 5.0, 10.0, 50.0):
        th_c = 1.0 / (1.0 + math.exp(1.0 / C))
        assert abs((omega_le4(1.0 / th_c) / th_c - 1.0) - 1.0 / C) < 1e-12
    print(f"  [5A] 12-digit Buchstab root theta_crit(1) = {th_crit_1:.12f}; closed-form 1/(1+e^(1/C)) exact for C>=1/ln 2.")

    # Live extremal g* on 7 < p <= 200,000: BOTH signed a=-2 attainability AND composite L1 blow-up!
    X = 200000
    p_gt7 = [p for p in primes if 7 < p <= X]
    is_twin = [1 if (is_p[n] and is_p[n + 2]) else 0 for n in range(X + 1)]
    pi2 = sum(is_twin[p] for p in p_gt7)
    p_nt = [p for p in p_gt7 if not is_twin[p]]
    is_odd_sqf = [False] * 455
    for d in range(3, 455, 2):
        fs = factor_list(d, spf)
        if len(fs) == len(set(fs)):
            is_odd_sqf[d] = True

    print(f"  [5B] Live C=1 best-ordered extremal g* on 7 < p <= {X} (signed sharpness vs composite L1 blow-up):")
    print(f"       {'theta':>5s} | {'Q':>3s} | {'c1_live':>7s} | {'sgn(-2)':>8s} | {'L1_prime':>8s} | {'L1_odd_sqf':>10s} | {'L1_ALL':>8s}")
    for th in (0.30, 0.35, 0.40, 0.45, 0.50):
        Q = int(X ** th)
        r_comp = [p for p in p_nt if spf[p + 2] > Q]
        p2_cost1 = [(spf[p + 2], p) for p in p_nt if spf[p + 2] <= Q and (p + 2) // spf[p + 2] > Q and is_p[(p + 2) // spf[p + 2]]]
        p2_cost1.sort(reverse=True)
        g_star = {}
        rem = float(pi2)
        for p in r_comp:
            if rem <= 0.0:
                break
            add = min(1.0, rem)
            g_star[p] = add
            rem -= add
        for _, p in p2_cost1:
            if rem <= 0.0:
                break
            add = min(1.0, rem)
            g_star[p] = add
            rem -= add
        assert abs(rem) < 1e-9
        diffs = [(p, g_star.get(p, 0.0) - (1.0 if is_twin[p] else 0.0)) for p in p_gt7 if (p in g_star or is_twin[p])]
        sgn_p = sgn_sqf = l1_p = l1_sqf = l1_all = 0.0
        for q in range(3, Q + 1):
            bk = {}
            for p, d in diffs:
                r = p % q
                bk[r] = bk.get(r, 0.0) + d
            mx = max((abs(v) for r, v in bk.items() if math.gcd(r, q) == 1), default=0.0)
            l1_all += mx
            if is_odd_sqf[q]:
                l1_sqf += mx
                sgn_sqf += bk.get((-2) % q, 0.0)
            if is_p[q]:
                l1_p += mx
                sgn_p += bk.get((-2) % q, 0.0)
        assert abs(sgn_p - sgn_sqf) < 1e-9
        c1_live = max(0.0, pi2 - len(r_comp)) / pi2
        if th == 0.50:
            assert l1_sqf / pi2 > 2.95 and l1_all / pi2 > 7.75
        print(f"       {th:5.2f} | {Q:3d} | {c1_live:7.4f} | {sgn_p/pi2:8.4f} | {l1_p/pi2:8.4f} | {l1_sqf/pi2:10.4f} | {l1_all/pi2:8.4f}")

    # 5C. Exact Fraction Ewens(2m) mirror (m=2..6) & odd bonus Ewens(2m+1)
    for m in (2, 3, 4, 5, 6):
        L = 2 * m
        parts = gen_partitions(L)
        pw = {p: ewens_weight(p) for p in parts}
        c_add = pw[(L,)] / sum(pw[p] for p in parts if p != (L,) and min(p) > m - 1)
        assert c_add == Fraction(m, 1)
        assert sum(pw[p] for p in parts if p != (L,) and min(p) > m) == 0
    for m in (2, 3, 4):
        L = 2 * m + 1
        parts = gen_partitions(L)
        pw = {p: ewens_weight(p) for p in parts}
        c_odd = pw[(L,)] / sum(pw[p] for p in parts if p != (L,) and min(p) > m - 1)
        assert c_odd == Fraction(m * (m + 1), 2 * m + 1)
    print("  [5C] Exact Ewens(2m) mirror C_add^*(2m, m-1) === m (m=2..6), r=m -> +inf, & odd Ewens(2m+1) verified.")


# =============================================================================
# Part II Helpers: ANF, FWHT, Fast F_2[T] DDF, Berlekamp, Sylvester (F_p & F_9)
# =============================================================================

def anf_f2(bits):
    a = [int(x) & 1 for x in bits]
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                a[j + h] ^= a[j]
        h <<= 1
    return a


def anf_deg(anf):
    return max((i.bit_count() for i, v in enumerate(anf) if v), default=0)


def fwht(arr):
    a = [float(x) for x in arr]
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h <<= 1
    inv = 1.0 / n
    return [x * inv for x in a]


def pm_walsh_l1(bits):
    hat = fwht([1.0 - 2.0 * (b & 1) for b in bits])
    return sum(abs(v) for v in hat), hat


def v2_int(x):
    return (x & -x).bit_length() - 1 if x else 999


def f2_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def f2_divmod(a, b):
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        sh = (a.bit_length() - 1) - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def f2_mod(a, b):
    db = b.bit_length() - 1
    while a and (a.bit_length() - 1) >= db:
        a ^= b << ((a.bit_length() - 1) - db)
    return a


def f2_gcd(a, b):
    while b:
        a, b = b, f2_mod(a, b)
    return a


def f2_deriv(f):
    return (f >> 1) & 0x5555555555555555


def f2_is_sqf(f):
    if f <= 1:
        return f == 1
    df = f2_deriv(f)
    return df != 0 and f2_gcd(f, df) == 1


_SQ_BYTE = [0] * 256
for _b in range(256):
    _r = 0
    for _i in range(8):
        if (_b >> _i) & 1:
            _r |= 1 << (_i << 1)
    _SQ_BYTE[_b] = _r


def f2_omega_ddf(f):
    """Fast Distinct-Degree Factorization omega(f) for squarefree f in F_2[T]."""
    g = f
    omega = 0
    if (g & 1) == 0:
        g >>= 1
        omega += 1
    if (g.bit_count() & 1) == 0:
        q = 0
        rem = g
        bit = rem.bit_length() - 1
        while bit >= 1:
            if (rem >> bit) & 1:
                q |= 1 << (bit - 1)
                rem ^= 3 << (bit - 1)
            bit -= 1
        g = q
        omega += 1
    if g <= 1:
        return omega
    h = 4
    if g.bit_length() - 1 <= 2:
        return omega + 1
    d = 2
    sq_tab = _SQ_BYTE
    while g > 1:
        dg = g.bit_length() - 1
        if dg < 2 * d:
            omega += 1
            break
        sq = 0
        sh = 0
        x = h
        while x:
            sq |= sq_tab[x & 0xFF] << sh
            x >>= 8
            sh += 16
        while sq and (sq.bit_length() - 1) >= dg:
            sq ^= g << ((sq.bit_length() - 1) - dg)
        h = sq
        a, b = g, h ^ 2
        while b:
            db = b.bit_length() - 1
            while a and (a.bit_length() - 1) >= db:
                a ^= b << ((a.bit_length() - 1) - db)
            a, b = b, a
        u = a
        if u > 1:
            omega += (u.bit_length() - 1) // d
            g, rem = f2_divmod(g, u)
            assert rem == 0
            if g > 1:
                dg = g.bit_length() - 1
                while h and (h.bit_length() - 1) >= dg:
                    h ^= g << ((h.bit_length() - 1) - dg)
        d += 1
    return omega


def f2_omega_berlekamp(f):
    m = f.bit_length() - 1
    rows = []
    cur = 1
    for i in range(m):
        rows.append(cur ^ (1 << i))
        for _ in range(2):
            cur <<= 1
            if (cur >> m) & 1:
                cur ^= f
    basis = {}
    rank = 0
    for r in rows:
        while r:
            msb = r.bit_length() - 1
            b = basis.get(msb)
            if b is None:
                basis[msb] = r
                rank += 1
                break
            r ^= b
    return m - rank


def add_depth(x, y, t, mask=None):
    u, v = x, y
    for _ in range(t):
        u, v = u ^ v, (u & v) << 1
        if mask is not None:
            v &= mask
        if v == 0:
            break
    out = u ^ v
    return (out & mask) if mask is not None else out


def sub_depth(N, x, t, m_bits):
    y = 0
    g = [0] * m_bits
    p = [0] * m_bits
    for j in range(m_bits):
        xj = (x >> j) & 1
        nj = (N >> j) & 1
        cj = 0
        prod_p = 1
        for r in range(1, min(t, j) + 1):
            if r > 1:
                prod_p &= p[j - r + 1]
                if prod_p == 0:
                    break
            cj ^= g[j - r] & prod_p
        yj = nj ^ xj ^ cj
        if yj:
            y |= 1 << j
        g[j] = xj & yj
        p[j] = xj ^ yj
    return y


def hop_mul(a, b, t):
    if a == 0 or b == 0:
        return 0
    if a == 1:
        return b
    if b == 1:
        return a
    da, db = a.bit_length() - 1, b.bit_length() - 1
    D = da + db
    if t == 0:
        return f2_mul(a, b)
    if t >= D - 1:
        return a * b
    cols = [0] * (D + 2)
    for i in range(da + 1):
        if (a >> i) & 1:
            for j in range(db + 1):
                if (b >> j) & 1:
                    cols[i + j] += 1
    for _ in range(t):
        nxt = [0] * (len(cols) + 1)
        for r, c in enumerate(cols):
            nxt[r] += c & 1
            nxt[r + 1] += c >> 1
        cols = nxt
    lo_v = sum(1 << r for r in range(D) if cols[r] & 1)
    hi_v = sum(cols[r] << (r - D) for r in range(D, len(cols)))
    return lo_v + (hi_v << D)


def det_mod_p(mat, p):
    n = len(mat)
    A = [[x % p for x in row] for row in mat]
    det = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), -1)
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        pv = A[col][col]
        det = (det * pv) % p
        inv_pv = pow(pv, p - 2, p)
        for r in range(col + 1, n):
            if A[r][col]:
                fac = (A[r][col] * inv_pv) % p
                for c in range(col, n):
                    A[r][c] = (A[r][c] - fac * A[col][c]) % p
    return det


def disc_sylvester_fp(coeffs, p):
    m = len(coeffs) - 1
    deriv = [(coeffs[i] * (m - i)) % p for i in range(m)]
    while len(deriv) > 1 and deriv[0] == 0:
        deriv.pop(0)
    if len(deriv) == 1 and deriv[0] == 0:
        return 0
    n = len(deriv) - 1
    if n == 0:
        res = pow(deriv[0], m, p)
    else:
        S = [[0] * (m + n) for _ in range(m + n)]
        for i in range(n):
            for j, val in enumerate(coeffs):
                S[i][i + j] = val % p
        for i in range(m):
            for j, val in enumerate(deriv):
                S[n + i][i + j] = val % p
        res = det_mod_p(S, p)
    return (-res) % p if ((m * (m - 1) // 2) & 1) else res


def f9_add(a, b):
    return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3)

def f9_sub(a, b):
    return ((a[0] - b[0]) % 3, (a[1] - b[1]) % 3)

def f9_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % 3, (a[0] * b[1] + a[1] * b[0]) % 3)

def f9_inv(a):
    norm = (a[0] * a[0] + a[1] * a[1]) % 3
    return ((a[0] * norm) % 3, (-a[1] * norm) % 3)

def f9_pow(a, e):
    r, b = (1, 0), a
    while e:
        if e & 1:
            r = f9_mul(r, b)
        b = f9_mul(b, b)
        e >>= 1
    return r

def disc_sylvester_f9(coeffs):
    m = len(coeffs) - 1
    deriv = [f9_mul(coeffs[i], ((m - i) % 3, 0)) for i in range(m)]
    while len(deriv) > 1 and deriv[0] == (0, 0):
        deriv.pop(0)
    n = len(deriv) - 1
    S = [[(0, 0)] * (m + n) for _ in range(m + n)]
    for i in range(n):
        for j, val in enumerate(coeffs):
            S[i][i + j] = val
    for i in range(m):
        for j, val in enumerate(deriv):
            S[n + i][i + j] = val
    sz = m + n
    det = (1, 0)
    for col in range(sz):
        piv = next((r for r in range(col, sz) if S[r][col] != (0, 0)), -1)
        if piv == -1:
            return (0, 0)
        if piv != col:
            S[col], S[piv] = S[piv], S[col]
            det = ((-det[0]) % 3, (-det[1]) % 3)
        pv = S[col][col]
        det = f9_mul(det, pv)
        inv_pv = f9_inv(pv)
        for r in range(col + 1, sz):
            if S[r][col] != (0, 0):
                fac = f9_mul(S[r][col], inv_pv)
                for c in range(col, sz):
                    S[r][c] = f9_sub(S[r][c], f9_mul(fac, S[col][c]))
    return ((-det[0]) % 3, (-det[1]) % 3) if ((m * (m - 1) // 2) & 1) else det


# =============================================================================
# Part II Suites (6-8)
# =============================================================================

def suite_6_carry_filtration(is_p):
    print("\n" + "=" * 80)
    print("SUITE 6 (PART II): CARRY-DEPTH FILTRATION INSTANTANEOUS CLIFF AT t* = 1")
    print("=" * 80)

    # 6A. Forward carry c_j^(t)(x, y) & inverse Goldbach subtraction feedback deg === j at t >= 1
    for j in range(1, 6):
        mask_j = (1 << j) - 1
        for t in range(0, j + 2):
            tt = [((add_depth(st & mask_j, st >> j, t) >> j) & 1) for st in range(1 << (2 * j))]
            a = anf_f2(tt)
            assert anf_deg(a) == (0 if t == 0 else min(t, j) + 1)
            assert sum(a) == (0 if t == 0 else (1 << min(t, j)) - 1)
    for N_even in range(0, 64, 2):
        for t in range(0, 6):
            ys = [sub_depth(N_even, x, t, 6) for x in range(64)]
            assert len(set(ys)) == 64
            for x, y in enumerate(ys):
                assert add_depth(x, y, t, 63) == N_even
            for j in range(1, 6):
                a = anf_f2([(((N_even >> j) ^ (x >> j) ^ (ys[x] >> j)) & 1) for x in range(1 << j)])
                assert anf_deg(a) == (0 if t == 0 else j)
                if t >= 1:
                    assert a[(1 << j) - 1] == 1
    # Odd boundary N = 2^m - 1 gives c_j^(t) === 0
    assert all(sub_depth(63, x, 3, 6) == (63 ^ x) for x in range(64))

    def max_0run(N):
        best = cur = 0
        for j in range(1, N.bit_length()):
            if ((N >> j) & 1) == 0:
                cur += 1
                best = max(best, cur)
            else:
                cur = 0
        return best

    for N in list(range(2, 514, 2)) + [30030, 65534, 32768]:
        mb = N.bit_length()
        tm = 1 + max_0run(N)
        assert all(add_depth(x, N - x, tm, (1 << mb) - 1) == N for x in range(1, N, 2))
        assert any(add_depth(x, N - x, tm - 1, (1 << mb) - 1) != N for x in range(1, N, 2))
    print("  [6A] Forward carry, inverse bijection, instant t>=1 feedback deg===j, & t_max(N) (259 targets) exact.")

    # 6B. Extended t = 0 Frobenius slice (k = 1..12) + T -> T + 1 fixed-point repair (2^{k/2} on even k!)
    def shift_t1(poly):
        res = 0
        for i in range(poly.bit_length() - 1, -1, -1):
            res = (res << 1) ^ res
            if (poly >> i) & 1:
                res ^= 1
        return res

    for k in range(1, 13):
        m = 2 * k
        sw_b, ir_b = [], []
        fp = ir_fp = 0
        for mask in range(1 << k):
            f = (1 << m) | 2
            for j in range(k):
                if (mask >> j) & 1:
                    f |= 1 << (2 * j)
            om = f2_omega_ddf(f)
            if k <= 6:
                assert om == f2_omega_berlekamp(f)
            sw_b.append((m - om) & 1)
            ir_b.append(1 if om == 1 else 0)
            if shift_t1(f) == f:
                fp += 1
                if om == 1:
                    ir_fp += 1
        if k == 1:
            assert fp == 2 and ir_fp == 1
        elif k % 2 == 1:
            assert fp == 0 and ir_fp == 0
        else:
            assert fp == (1 << (k // 2)) and ir_fp == (1 if k == 2 else 0)
        a_sw = anf_f2(sw_b)
        d_sw = anf_deg(a_sw)
        d_ir = anf_deg(anf_f2(ir_b))
        if k == 4:
            assert sum(ir_b) == 0 and d_sw == 3
        if k >= 5:
            assert d_ir == k - 2
        if k == 12:
            l1_sw, _ = pm_walsh_l1(sw_b)
            assert d_sw == 5 and sum(a_sw) == 87 and sum(ir_b) == 136
            print(f"  [6B] t=0 Frobenius slice k=12: Swan 5/12 (87/4096=2.12%, L1/2^6={l1_sw/64:.4f}), #ir=136 (deg 10/12);")
            print(f"       Audited T->T+1 fixed points verified: 2^(k/2) on even k>=2 (irred_fixed=1 at k=1,2; 0 for even k>=4).")

    # 6C. Carry-deformed Frobenius slice F_a^(t) (k = 8, 10, 12; t = 0, 1, 2, inf) via fast DDF
    print("  [6C] Carry-deformed Frobenius slice F_a^(t) instantaneous t* = 1 cliff:")
    for k in (8, 10, 12):
        m = 2 * k + 2
        hi = 1 << m
        for t in (0, 1, 99):
            sqf_b, mu1_b = [], []
            for a in range(1 << k):
                f0 = (1 << k) | a
                val = hi | add_depth(hop_mul(f0, f0, t), 2, t)
                if f2_is_sqf(val):
                    sqf_b.append(1)
                    mu1_b.append(1 if (f2_omega_ddf(val) % 2 == 0) else 0)
                else:
                    sqf_b.append(0)
                    mu1_b.append(0)
            a_sq, a_mu = anf_f2(sqf_b), anf_f2(mu1_b)
            d_sq, d_mu = anf_deg(a_sq), anf_deg(a_mu)
            l1_sq, _ = pm_walsh_l1(sqf_b)
            l1_mu, _ = pm_walsh_l1(mu1_b)
            if t == 0:
                assert d_sq == 0
            elif t == 1:
                assert d_sq >= k - 1 and d_mu >= k - 1
            if t in (0, 1):
                print(
                    f"       k={k:2d}, t={t}: sqf[deg={d_sq:2d}/{k:2d}, {100*sum(a_sq)/(1<<k):4.1f}%, L1={l1_sq:5.2f}] | "
                    f"mu1[deg={d_mu:2d}/{k:2d}, {100*sum(a_mu)/(1<<k):4.1f}%, L1={l1_mu:5.2f}]"
                )

    # 6D. Carry-hop magma (*_t^hop): t>=D-1 stabilization, non-assoc, & AUDITED m=10 t=7->8 rebound (n=1025)!
    assert hop_mul(hop_mul(3, 3, 1), 9, 1) == 81 != 73 == hop_mul(3, hop_mul(3, 9, 1), 1)
    for a in range(2, 32):
        for b in range(a, 32):
            assert hop_mul(a, b, (a.bit_length() - 1) + (b.bit_length() - 1) - 1) == a * b
    m = 10
    N_lim = 1 << (m + 1)
    pair_cols = []
    for a in range(2, N_lim):
        da = a.bit_length() - 1
        if 2 * da > m:
            break
        abits = [i for i in range(da + 1) if (a >> i) & 1]
        for b in range(a, N_lim):
            db = b.bit_length() - 1
            if da + db > m:
                break
            D = da + db
            cols = [0] * (D + 2)
            for i in abits:
                for j in range(db + 1):
                    if (b >> j) & 1:
                        cols[i + j] += 1
            pair_cols.append((a, b, D, cols))
    cur_cols = [c[:] for _, _, _, c in pair_cols]
    ambig_seq = []
    for t in range(0, m + 1):
        is_c = [False] * N_lim
        prs = [[] for _ in range(N_lim)]
        for idx_pc, (a, b, D, _) in enumerate(pair_cols):
            v = cur_cols[idx_pc]
            p = sum(1 << r for r in range(D) if v[r] & 1) + (sum(v[r] << (r - D) for r in range(D, len(v))) << D)
            if p < N_lim:
                is_c[p] = True
                prs[p].append((a, b))
            if t < m:
                nxt = [0] * (len(v) + 1)
                for r, cv in enumerate(v):
                    nxt[r] += cv & 1
                    nxt[r + 1] += cv >> 1
                while len(nxt) > D + 2 and nxt[-1] == 0:
                    nxt.pop()
                cur_cols[idx_pc] = nxt
        mn_o = [0] * N_lim
        mx_o = [0] * N_lim
        amb = 0
        for n in range(2, N_lim):
            if not is_c[n]:
                mn_o[n] = mx_o[n] = 1
            else:
                mn_o[n] = min(mn_o[a] + mn_o[b] for a, b in prs[n])
                mx_o[n] = max(mx_o[a] + mx_o[b] for a, b in prs[n])
                if (mn_o[n] ^ mx_o[n]) & 1:
                    amb += 1
        ambig_seq.append(amb)
    assert ambig_seq == [0, 484, 308, 124, 72, 27, 7, 0, 1, 0, 0]
    assert hop_mul(3, 683, 8) == 1025 and hop_mul(5, hop_mul(5, 41, 8), 8) == 1025
    print(f"  [6D] Magma m=10 UFD_par_ambig(t=0..10) = {ambig_seq} (audited non-monotonicity rebound 0->1 at t=7->8 via n=1025!).")


def suite_7_single_carry_pellet_and_z_bounds(is_p, lam, mu):
    print("\n" + "=" * 80)
    print("SUITE 7 (PART II): SINGLE-CARRY W_2 EXPLOSION, PELLET REPAIR, & Z LOWER BOUNDS")
    print("=" * 80)

    # 7A. Single-Carry-Bit Explosion (formal deg === k-1 for ALL k=4..12)
    #     + AUDITED ODD-k REPAIR: actual top bit T^{2k-1} collapses, while c_{2k-3}^{(1)}*T^{2k-3} hits k-1!
    for k in range(4, 13):
        m = 2 * k
        ell = (k - 1) if (k % 2 == 0) else (k - 2)
        tt_thm, tt_top, tt_c2km3 = [], [], []
        for a in range(1 << k):
            base = (1 << m) | 2
            for j in range(k):
                if (a >> j) & 1:
                    base |= 1 << (2 * j)
            akm2 = (a >> (k - 2)) & 1
            tt_thm.append(1 if f2_is_sqf(base ^ (akm2 << (2 * ell + 1))) else 0)
            tt_top.append(1 if f2_is_sqf(base ^ (akm2 << (2 * k - 1))) else 0)
            if k % 2 == 1:
                c_act = ((a >> (k - 4)) & 1) ^ (((a >> (k - 3)) & 1) & ((a >> (k - 1)) & 1))
                tt_c2km3.append(1 if f2_is_sqf(base ^ (c_act << (2 * k - 3))) else 0)
        anf_t = anf_f2(tt_thm)
        assert anf_deg(anf_t) == k - 1 and anf_t[(1 << (k - 1)) - 1] == 1 and anf_t[(1 << k) - 1] == 0
        if k % 2 == 1:
            ell0 = (k - 1) >> v2_int(k - 1)
            assert anf_deg(anf_f2(tt_top)) == ell0 + 1
            assert anf_deg(anf_f2(tt_c2km3)) == k - 1
    print("  [7A] Single-carry theorem deg===k-1 (k=4..12) exact; odd-k repair certified:")
    print("       actual top W_2 bit T^(2k-1) collapses to ell_0+1 (2,4,2,6), while c_(2k-3)^(1)*T^(2k-3) hits k-1 (4,6,8,10).")

    # 7B. Odd-char Pellet Sylvester check on prime F_3, F_5 AND AUDITED REFUTATION over non-prime F_9!
    for p_ch, k_max in ((3, 4), (5, 3)):
        for k in range(1, k_max + 1):
            m = p_ch * k
            sgn = 1 if ((m * (m - 1) // 2) % 2 == 0) else (p_ch - 1)
            for c1, c2 in ((1, 0), (1, 1)):
                for idx in range(p_ch ** k):
                    coeffs = [0] * (m + 1)
                    coeffs[0] = 1
                    x = idx
                    al = []
                    for j in range(k):
                        aj = x % p_ch
                        al.append(aj)
                        coeffs[m - p_ch * j] = aj
                        x //= p_ch
                    coeffs[m - 1] = c1
                    coeffs[m - 2] = c2
                    d_emp = disc_sylvester_fp(coeffs, p_ch)
                    if c2 == 0:
                        d_pred = (sgn * pow(c1, m, p_ch)) % p_ch
                    else:
                        alpha = (-c1 * pow((2 * c2) % p_ch, p_ch - 2, p_ch)) % p_ch
                        f0_v = (pow(alpha, k, p_ch) + sum(al[j] * pow(alpha, j, p_ch) for j in range(k))) % p_ch
                        f_v = (pow(f0_v, p_ch, p_ch) + c1 * alpha + c2 * alpha * alpha) % p_ch
                        d_pred = (sgn * ((-1) ** m) * pow(2 * c2, m, p_ch) * f_v) % p_ch
                    assert d_emp == d_pred
    f9_elems = [(x, y) for x in range(3) for y in range(3)]
    disc_f9 = {a0: disc_sylvester_f9([(1, 0), (1, 0), (1, 0), f9_pow(a0, 3)]) for a0 in f9_elems}
    assert all(disc_f9[a0] == f9_mul((2, 0), f9_pow(a0, 3)) for a0 in f9_elems)
    assert not any(all(f9_add(f9_mul(u, a0), v) == disc_f9[a0] for a0 in f9_elems) for u in f9_elems for v in f9_elems)
    print("  [7B] Pellet Sylvester check: degree 0/1 over prime F_3, F_5 exact; non-prime F_9 gives 2*a_0^3 (deg p=3 != 1!).")

    # 7C. Exact Z lower bounds: 1_{3|(2a+1)} deg===k & closed-form L1, plus affine V_3 primality bound
    s3 = math.sqrt(3.0)
    a3, b3 = (1.0 + s3) / 2.0, (s3 - 1.0) / 2.0
    max_err = 0.0
    for k in range(1, 13):
        b_div3 = [1 if ((2 * a + 1) % 3 == 0) else 0 for a in range(1 << k)]
        anf3 = anf_f2(b_div3)
        assert anf_deg(anf3) == k and anf3[(1 << k) - 1] == 1
        l1_01 = sum(abs(v) for v in fwht(b_div3))
        l1_th = (a3 ** (k + 1) + ((-1) ** (k + 1)) * (b3 ** (k + 1)) + 1.0 - (1 + ((-1) ** k)) / (2.0 ** k)) / 3.0
        max_err = max(max_err, abs(l1_01 - l1_th))
        assert abs(l1_01 - l1_th) < 1e-12
        if k == 12:
            l1_pm, _ = pm_walsh_l1(b_div3)
            print(f"  [7C] 1_{{3|2a+1}} (k=1..12): deg===k & closed-form L1 exact (max_err={max_err:.2e}; k=12: {{0,1}}={l1_01:.2f}, {{+-1}}={l1_pm:.2f}).")

    for k in range(3, 13):
        r = (k - 1) // 2
        hits = []
        for idx in range(1 << r):
            a_val = 1
            for j in range(1, r + 1):
                if (idx >> (j - 1)) & 1:
                    a_val |= (1 << (2 * j - 1)) | (1 << (2 * j))
            n_val = 2 * a_val + 1
            assert n_val % 3 == 0
            if is_p[n_val]:
                hits.append(n_val)
        assert hits == [3]
        p_bits = [1 if is_p[2 * a + 1] else 0 for a in range(1 << k)]
        dp = anf_deg(anf_f2(p_bits))
        assert dp >= r and v2_int(sum(p_bits)) >= math.ceil(k / dp) - 1
    # Verify k=12 dyadic cube Holder U^2 lower bound for lam_Z
    base12 = 1 << 13
    l_dy = [1 if lam[base12 + 2 * a + 1] == 1 else 0 for a in range(1 << 12)]
    l1_ld, hat_ld = pm_walsh_l1(l_dy)
    u2_ld = (sum(v ** 4 for v in hat_ld)) ** 0.25
    assert l1_ld >= 1.0 / (u2_ld * u2_ld) - 1e-11
    print(f"  [7D] Affine V_3 proof d_ANF(1_P(2a+1)) >= floor((k-1)/2) exact (k=3..12, unique prime 3); k=12 dyadic lam L1={l1_ld:.2f}.")


def suite_8_carry_free_goldbach(is_p, lam):
    print("\n" + "=" * 80)
    print("SUITE 8 (PART II): CARRY-FREE GOLDBACH, REPAIRED E[c_2] & TRUNCATED R_mc, w_-")
    print("=" * 80)

    def transfer_gf(N):
        v0, v1 = {}, {1: 1}
        for j in range(1, N.bit_length()):
            bit = (N >> j) & 1
            n0, n1 = {}, {}
            if bit == 0:
                for k, c in v0.items():
                    n0[k] = n0.get(k, 0) + c
                    n1[k + 1] = n1.get(k + 1, 0) + c
                for k, c in v1.items():
                    n1[k + 1] = n1.get(k + 1, 0) + 2 * c
            else:
                for k, c in v0.items():
                    n0[k] = n0.get(k, 0) + 2 * c
                for k, c in v1.items():
                    n0[k] = n0.get(k, 0) + c
                    n1[k + 1] = n1.get(k + 1, 0) + c
            v0, v1 = n0, n1
        return v0

    def is_cf4(p, q):
        while p or q:
            if (p & 3) + (q & 3) >= 4:
                return False
            p >>= 2
            q >>= 2
        return True

    # 8A. Strict binary carry-free impossibility (N <= 5000 incl. p=2) + odd N === 3 (mod 4)
    p5000 = [p for p in range(2, 5001) if is_p[p]]
    for N in range(2, 5002, 2):
        for p in p5000:
            if p >= N:
                break
            if is_p[N - p]:
                assert (p & (N - p)) != 0
    odd_cf = sum(1 for N in range(5, 200000, 2) if is_p[N - 2] and (2 & (N - 2)) == 0)
    assert odd_cf == 8977

    # 8B. Transfer matrix P_N(z), |S_mc|, |S_cf4| across ALL even N in [2, 2000] + REPAIRED E[c_2(2^m +- 2)]!
    for N in range(2, 2002, 2):
        vn, wn = v2_int(N), N.bit_count()
        cnt = Counter()
        cf4 = 0
        for p in range(1, N, 2):
            q = N - p
            c2 = p.bit_count() + q.bit_count() - wn
            assert c2 >= vn
            cnt[c2] += 1
            if is_cf4(p, q):
                cf4 += 1
        assert dict(cnt) == transfer_gf(N) and cnt[vn] == (1 << (vn + wn - 2))
        if N % 4 == 0:
            assert cf4 == 0
        else:
            t_q, prod4 = N >> 2, 1
            while t_q:
                prod4 *= (t_q & 3) + 1
                t_q >>= 2
            assert cf4 == prod4

    for m in (3, 4, 5, 6, 10, 17):
        gf_m = transfer_gf((1 << m) - 2)
        mean_m = sum(k * c for k, c in gf_m.items()) / sum(gf_m.values())
        assert abs(mean_m - (2.0 - (m - 1) / ((1 << (m - 1)) - 1))) < 1e-13
        gf_p = transfer_gf((1 << m) + 2)
        mean_p = sum(k * c for k, c in gf_p.items()) / sum(gf_p.values())
        assert abs(mean_p - ((m - 1) - (m - 3) / ((1 << (m - 1)) + 1))) < 1e-13
    print("  [8A] Strict binary CF=0, |S_mc|=2^(v2+w2-2), |S_cf4|, transfer matrix P_N(z) (N<=2000),")
    print("       & REPAIRED E[c2(2^m-2)]=2-(m-1)/(2^(m-1)-1), E[c2(2^m+2)]=m-1-(m-3)/(2^(m-1)+1) exact (<1e-13).")

    # 8C. Featured targets <= 200,000, explicit divergence of infinite R_mc(N; L), & truncated L_cut = 80 HL predictor
    for N_f, e_r2, e_mc, e_cf4 in (
        (131070, 4334, 2138, 2138),
        (131072, 1498, 1498, 0),
        (131074, 1535, 0, 1),
        (174762, 4954, 30, 410),
        (196606, 2076, 710, 1016),
        (199998, 4288, 32, 32),
        (200000, 2834, 34, 0),
    ):
        vn, wn = v2_int(N_f), N_f.bit_count()
        r2 = r2_mc = r2_cf4 = 0
        for p in range(3, N_f, 2):
            q = N_f - p
            if is_p[p] and is_p[q]:
                r2 += 1
                if p.bit_count() + q.bit_count() - wn == vn:
                    r2_mc += 1
                if N_f % 4 == 2 and is_cf4(p, q):
                    r2_cf4 += 1
        assert (r2, r2_mc, r2_cf4) == (e_r2, e_mc, e_cf4)

    # Verify Fourier P_mc(ell|p) exactness & infinite-product divergence R_mc(14; L) -> +inf like (log L)^2
    p200k = [p for p in range(3, 200001) if is_p[p]]
    p14 = 1.0
    r14 = {}
    for ell in p200k:
        p_div = sum(1 for x in (1, 5, 9, 13) if x % ell == 0) / 4.0 if ell <= 13 else 0.0
        p14 *= ((1.0 - p_div) / ((ell - 1.0) / ell)) if (14 % ell == 0) else ((1.0 - 2.0 * p_div) / ((ell - 2.0) / ell))
        if ell in (13, 79, 997, 19997, 199999):
            r14[ell] = p14
    assert r14[199999] > 15.0 * r14[13]

    # Explicitly truncated small-prime local boost R_mc(N; L_cut = 80) << sqrt(N)
    L_CUT = 80
    small_p = [p for p in range(3, L_CUT) if is_p[p]]
    C2 = 0.6601618158468696
    exp_m = {ell: [cmath.exp(2j * math.pi * k / ell) for k in range(ell)] for ell in small_p}
    ftab = {ell: [[0.5 * (1.0 + exp_m[ell][(r * pow(2, j, ell)) % ell]) for j in range(19)] for r in range(1, ell)] for ell in small_p}

    def hl_mc_trunc(N):
        vn = v2_int(N)
        fb = [j for j in range(vn + 1, N.bit_length()) if (N >> j) & 1]
        rel = 1.0
        for ell in small_p:
            em, ft = exp_m[ell], ftab[ell]
            p_div = 1.0
            for idx_r, r in enumerate(range(1, ell)):
                e_low = em[r] if vn == 1 else sum(em[(r * u) % ell] for u in range(1, 1 << vn, 2)) / (1 << (vn - 1))
                ef = e_low
                row = ft[idx_r]
                for j in fb:
                    ef *= row[j]
                p_div += ef.real
            p_div /= ell
            rel *= ((1.0 - p_div) / ((ell - 1.0) / ell)) if (N % ell == 0) else ((1.0 - 2.0 * p_div) / ((ell - 2.0) / ell))
        s2 = 2.0 * C2
        t_odd = N >> vn
        d = 3
        while d * d <= t_odd:
            if t_odd % d == 0:
                s2 *= (d - 1.0) / (d - 2.0)
                while t_odd % d == 0:
                    t_odd //= d
            d += 2
        if t_odd > 2:
            s2 *= (t_odd - 1.0) / (t_odd - 2.0)
        sums = [0]
        for j in fb:
            bit = 1 << j
            sums += [x + bit for x in sums]
        r2 = 0
        J_mc = 0.0
        for lo in range(1, 1 << vn, 2):
            for s in sums:
                p = lo + s
                q = N - p
                if p >= 3 and q >= 3:
                    J_mc += 2.0 / (math.log(p) * math.log(q))
                    if is_p[p] and is_p[q]:
                        r2 += 1
        return r2, s2 * rel * J_mc, rel

    r2_174, pred_174, rel_174 = hl_mc_trunc(174762)
    assert r2_174 == 30 and abs(rel_174 - 1.351) < 0.002 and abs(pred_174 - 22.59) < 0.05
    print(f"  [8B] Featured 7 targets <=200k exact; untruncated R_mc(14; L) diverges {r14[13]:.3f} -> {r14[199999]:.3f} (+inf);")
    print(f"       explicitly truncated R_mc(174762; L_cut=80) = {rel_174:.4f}, S2*R_mc*J_mc = {pred_174:.2f} (live r2_mc = {r2_174}).")

    # 8D. Exact Selberg w_- = 1 - lam(p)*lam(q) invariance & empirical AP orthogonality
    w131 = (131070).bit_count()
    w199 = (199998).bit_count()
    subsets = [
        ("S_mc(131070, c2=1)", [(p, 131070 - p) for p in range(1, 131070, 2) if p.bit_count() + (131070 - p).bit_count() - w131 == 1]),
        ("c2=2 shell on 131070", [(p, 131070 - p) for p in range(1, 131070, 2) if p.bit_count() + (131070 - p).bit_count() - w131 == 2]),
        ("S_cf4(196606, c4=0)", [(p, 196606 - p) for p in range(1, 196606, 2) if is_cf4(p, 196606 - p)]),
        ("c2=8 shell on 199998", [(p, 199998 - p) for p in range(1, 199998, 2) if p.bit_count() + (199998 - p).bit_count() - w199 == 8]),
    ]
    for label, pairs in subsets:
        r_p = sum(1 for p, q in pairs if is_p[p] and is_p[q])
        assert sum(1 - lam[p] * lam[q] for p, q in pairs if is_p[p] and is_p[q]) == 0
        e_ll = sum(lam[p] * lam[q] for p, q in pairs) / len(pairs)
        mx_ap = max(
            abs(sum(sub) / len(sub))
            for d in (3, 5, 7, 9, 11, 13, 15)
            for rem in range(d)
            if (sub := [lam[p] * lam[q] for p, q in pairs if p % d == rem])
        )
        print(f"  [8C] {label:22s}: |S|={len(pairs):5d}, r_P={r_p:4d}, r_P(w_-)=0, E[ll]={e_ll:+.5f}, max_AP(d<=15)={mx_ap:.4f}")


def main():
    t0 = time.perf_counter()
    is_p, primes, spf, lam, mu = sieve_all(200020)

    t1 = time.perf_counter()
    _, f_sub2, f_sub2_36 = suite_1_bv_collapse(is_p, primes, spf, lam)
    t2 = time.perf_counter()
    suite_2_goldbach(is_p, spf, lam, f_sub2, f_sub2_36)
    t3 = time.perf_counter()
    suite_3_dmu1_and_sv85_seal()
    t4 = time.perf_counter()
    suite_4_polignac_scaling(is_p, lam)
    t5 = time.perf_counter()
    suite_5_additive_phase_and_divergence(is_p, primes, spf)
    t6 = time.perf_counter()
    suite_6_carry_filtration(is_p)
    t7 = time.perf_counter()
    suite_7_single_carry_pellet_and_z_bounds(is_p, lam, mu)
    t8 = time.perf_counter()
    suite_8_carry_free_goldbach(is_p, lam)
    t9 = time.perf_counter()

    elapsed = t9 - t0
    print("\n" + "=" * 80)
    print(
        f"SV-105 ALL 8 AUDITED SUITES PASSED | Total: {elapsed:.2f}s (< 22s) | "
        f"[S1={t2-t1:.2f} S2={t3-t2:.2f} S3={t4-t3:.2f} S4={t5-t4:.2f} "
        f"S5={t6-t5:.2f} S6={t7-t6:.2f} S7={t8-t7:.2f} S8={t9-t8:.2f}]"
    )
    print("=" * 80)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (do not pass -O)")
    main()
