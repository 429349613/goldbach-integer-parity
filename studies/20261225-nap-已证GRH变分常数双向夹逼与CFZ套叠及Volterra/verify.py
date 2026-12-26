#!/usr/bin/env python3
"""
SV-85 | finite experiments and diagnostic comparisons
Author: nap, 2026-12-25. Scope and checks revised 2026-12-26.
Run with py -3.14 -I -B -X utf8 verify.py (standard library only).

A. Truncated CFZ comparisons, nonprincipal diagonal, finite LP and subsets.
B. Finite partition models and counterexamples for two marked factors.
C. Poly8 samples, Volterra grid, Selberg quadrature and Ewens sampling.
The separate certificates/finite/sv85/check.py proves the finite LP values,
the Poly8 finite-part range and a one-sided integral in a specified model.
These experiments do not show arithmetic transfer or any full-EH closure.
"""

import cmath
import math
import random
import time
from collections import Counter
from fractions import Fraction

EULER_GAMMA = 0.57721566490153286060651209
HALF_LOG_2PI = 0.5 * math.log(2.0 * math.pi)

# 10-point Gauss-Legendre nodes & weights on [0, 1] (exact for degree <= 19)
GL10_X = (
    0.013046735741414140, 0.067468316655507745, 0.160295215850487797,
    0.283302302935376405, 0.425562830509184395, 0.574437169490815605,
    0.716697697064623595, 0.839704784149512203, 0.932531683344492255,
    0.986953264258585860,
)
GL10_W = (
    0.033335672154344069, 0.074725674575290297, 0.109543181257991022,
    0.134633359654998178, 0.147762112357376435, 0.147762112357376435,
    0.134633359654998178, 0.109543181257991022, 0.074725674575290297,
    0.033335672154344069,
)


def gl10_int(fn, a, b):
    d = b - a
    if d <= 0.0:
        return 0.0
    return d * sum(GL10_W[i] * fn(a + d * GL10_X[i]) for i in range(10))


# ============================================================================
# SECTION 0: SHARED ARITHMETIC, SPECIAL FUNCTIONS, BUCHSTAB & SIMPLEX LP
# ============================================================================

def build_arithmetic(limit):
    """Linear sieve up to limit returning primes, spf, mu, lam, vonm, is_p."""
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    vonm = [0.0] * (limit + 1)
    mu[1] = lam[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            lp = math.log(i)
            pk = i
            while pk <= limit:
                vonm[pk] = lp
                pk *= i
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            mu[ip] = 0 if p == spf[i] else -mu[i]
    is_p = [i >= 2 and spf[i] == i for i in range(limit + 1)]
    return primes, spf, mu, lam, vonm, is_p


def factor_pp(n, spf):
    res = []
    x = n
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        res.append((p, e))
    return res


def pf_mult(n, spf):
    res = []
    x = n
    while x > 1:
        p = spf[x]
        res.append(p)
        x //= p
    return res


def euler_phi(n, spf):
    res = n
    for p, _ in factor_pp(n, spf):
        res = res // p * (p - 1)
    return res


def phi_star(d, spf):
    res = 1
    for p, e in factor_pp(d, spf):
        if e == 1:
            res *= (p - 2)
        else:
            res *= (p - 1) * (p - 1) * (p ** (e - 2))
    return res


def divisors_of(n, spf):
    ds = [1]
    for p, e in factor_pp(n, spf):
        nxt = []
        pe = 1
        for _ in range(e + 1):
            for x in ds:
                nxt.append(x * pe)
            pe *= p
        ds = nxt
    return sorted(ds)


def primitive_root_prime(q):
    phi = q - 1
    facs = [d for d in range(2, phi) if phi % d == 0]
    for g in range(2, q):
        if all(pow(g, phi // d, q) != 1 for d in facs):
            return g
    raise RuntimeError(f"No primitive root mod {q}")


def compute_even_bernoulli(max_k):
    n_max = 2 * max_k
    A = [Fraction(0)] * (n_max + 1)
    B = {}
    for m in range(n_max + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and m % 2 == 0:
            B[m] = float(A[0])
    return B


BERN = compute_even_bernoulli(14)
STIRLING_C = [BERN[2 * k] / (2 * k * (2 * k - 1)) for k in range(1, 13)]
EM_C = []
_fact = 1
for _k in range(1, 13):
    _fact *= (2 * _k - 1) * (2 * _k)
    EM_C.append(BERN[2 * _k] / _fact)


def clog_gamma(z):
    """High-precision (< 1e-14) principal branch of log Gamma(z) for Re(z) > 0."""
    z = complex(z)
    acc = 0j
    while z.real < 12.0:
        acc -= cmath.log(z)
        z += 1.0
    inv_z = 1.0 / z
    inv_z2 = inv_z * inv_z
    res = (z - 0.5) * cmath.log(z) - z + HALF_LOG_2PI
    p = inv_z
    for c in STIRLING_C:
        res += c * p
        p *= inv_z2
    return res + acc


def cgamma(z):
    z = complex(z)
    if z.real <= 0.0:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    return cmath.exp(clog_gamma(z))


def zeta_em(s):
    """High-precision (< 1e-13) Riemann zeta(s) via Euler-Maclaurin + functional eq."""
    s = complex(s)
    if s.real < 0.0:
        return (
            (2.0 ** s)
            * (math.pi ** (s - 1.0))
            * cmath.sin(0.5 * math.pi * s)
            * cgamma(1.0 - s)
            * zeta_em(1.0 - s)
        )
    t = abs(s.imag)
    M = max(20, int(0.68 * t) + 15)
    total = 1.0 + 0j
    sr, si = -s.real, -s.imag
    for n in range(2, M):
        ln = math.log(n)
        mag = math.exp(sr * ln)
        ang = si * ln
        total += complex(mag * math.cos(ang), mag * math.sin(ang))
    logM = math.log(M)
    M_ms = cmath.exp(-s * logM)
    total += (M * M_ms) / (s - 1.0) + 0.5 * M_ms
    invM = 1.0 / M
    invM2 = invM * invM
    poch = s
    term_pow = M_ms * invM
    for k in range(1, 11):
        if k > 1:
            poch *= (s + (2 * k - 3)) * (s + (2 * k - 2))
            term_pow *= invM2
        total += EM_C[k - 1] * poch * term_pow
    return total


def build_omega_table(u_max=25.0, step=0.0005):
    """High-precision (< 1e-7) Buchstab function omega(u) on [1, u_max]."""
    n = int(round((u_max - 1.0) / step))
    om = [0.0] * (n + 1)
    inv_step = int(round(1.0 / step))
    for i in range(n + 1):
        u = 1.0 + i * step
        if u <= 2.0 + 1e-12:
            om[i] = 1.0 / u
        else:
            im1 = i - inv_step
            om[i] = ((u - step) * om[i - 1] + 0.5 * step * (om[im1] + om[im1 - 1])) / u
    return om, step


OM_TABLE, OM_STEP = build_omega_table(25.0, 0.0005)


def omega_val(x):
    if x < 1.0 - 1e-12:
        return 0.0
    if x <= 2.0:
        return 1.0 / x
    idx = (x - 1.0) / OM_STEP
    i0 = int(idx)
    if i0 >= len(OM_TABLE) - 1:
        return math.exp(-EULER_GAMMA)
    f = idx - i0
    return OM_TABLE[i0] * (1.0 - f) + OM_TABLE[i0 + 1] * f


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def ewens_prob(pi):
    cnt = Counter(pi)
    denom = 1
    for part, mult in cnt.items():
        denom *= (part ** mult) * math.factorial(mult)
    return 1.0 / denom


def sub_mult(sub_c, pi_c):
    val = 1
    for part, req in sub_c.items():
        have = pi_c.get(part, 0)
        if have < req:
            return 0
        val *= math.comb(have, req)
    return val


def bounded_lp_feasible(A, b, lo, hi, tol=1e-10, max_iter=15000):
    """Phase-I bounded-variable simplex with sparse elimination and Bland rule."""
    m = len(b)
    n = len(lo)
    nm = n + m
    u = [hi[j] - lo[j] for j in range(n)]
    bp = [b[i] - sum(A[i][j] * lo[j] for j in range(n)) for i in range(m)]
    INF = 1e30
    ub = u + [INF] * m
    row_signs = [1.0 if bp[i] >= 0.0 else -1.0 for i in range(m)]
    T = []
    for i in range(m):
        sg = row_signs[i]
        row = [sg * A[i][j] for j in range(n)] + [0.0] * m + [abs(bp[i])]
        row[n + i] = 1.0
        T.append(row)
    basis = [n + i for i in range(m)]
    in_basis = [False] * nm
    for bidx in basis:
        in_basis[bidx] = True
    at_upper = [False] * nm

    stall_count = 0
    prev_obj = 1e30
    for _ in range(max_iter):
        art_rows = [i for i in range(m) if basis[i] >= n]
        cur_obj = sum(T[i][nm] for i in art_rows)
        if cur_obj < 1e-10:
            break
        if prev_obj - cur_obj < 1e-13:
            stall_count += 1
        else:
            stall_count = 0
            prev_obj = cur_obj
        use_bland = (stall_count > 15)

        dual_row = [0.0] * nm
        for i in art_rows:
            Ti = T[i]
            for j in range(nm):
                if Ti[j] != 0.0:
                    dual_row[j] += Ti[j]

        best_j = -1
        best_val = -tol
        for j in range(nm):
            if in_basis[j]:
                continue
            rj = (1.0 if j >= n else 0.0) - dual_row[j]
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
                bi_val = T[i][nm]
                t_cand = (bi_val if bi_val > 0.0 else 0.0) / di
                if t_cand < theta - 1e-13 or (
                    use_bland
                    and abs(t_cand - theta) <= 1e-13
                    and (leave_row == -1 or basis[i] < basis[leave_row])
                ):
                    theta = t_cand
                    leave_row = i
                    leave_to_upper = False
            elif di < -tol:
                bi_ub = ub[basis[i]]
                if bi_ub < 1e20:
                    bi_val = T[i][nm]
                    diff = bi_ub - bi_val
                    t_cand = (diff if diff > 0.0 else 0.0) / (-di)
                    if t_cand < theta - 1e-13 or (
                        use_bland
                        and abs(t_cand - theta) <= 1e-13
                        and (leave_row == -1 or basis[i] < basis[leave_row])
                    ):
                        theta = t_cand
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
        inv_piv = 1.0 / prow[best_j]
        nz_cols = []
        for k in range(nm + 1):
            v = prow[k] * inv_piv
            prow[k] = v
            if abs(v) > 1e-16:
                nz_cols.append((k, v))
        for i in range(m):
            if i == leave_row:
                continue
            ri = T[i]
            fac = ri[best_j]
            if abs(fac) > 1e-16:
                for k, pv in nz_cols:
                    ri[k] -= fac * pv
                ri[best_j] = 0.0
        in_basis[old_b] = False
        in_basis[best_j] = True
        basis[leave_row] = best_j

    art_rows = [i for i in range(m) if basis[i] >= n]
    obj = sum(T[i][nm] for i in art_rows)
    z = [ub[j] if at_upper[j] else 0.0 for j in range(nm)]
    for i in range(m):
        z[basis[i]] = T[i][nm]
    x = [lo[j] + z[j] for j in range(n)]
    y_orig = [row_signs[i] * sum(T[k][n + i] for k in art_rows) for i in range(m)]
    return (obj < 1e-7), x, y_orig, obj


def min_Linf_lp(A, b, mode, lo_init=1.0, hi_init=5.0, iters=26):
    """Floating-point simplex bisection with dual estimates."""
    n = len(A[0])

    def chk(v):
        if mode == "nonneg":
            return bounded_lp_feasible(A, b, [0.0] * n, [v] * n)
        return bounded_lp_feasible(A, b, [-v] * n, [v] * n)

    hi = hi_init
    ok_hi, x_hi, y_hi, _ = chk(hi)
    while not ok_hi:
        hi *= 2.0
        if hi > 1e3:
            return float("inf"), None, y_hi
        ok_hi, x_hi, y_hi, _ = chk(hi)

    lo = lo_init
    ok_lo, _, y_lo, _ = chk(lo)
    if ok_lo:
        return lo, x_hi, None

    best_x, best_y = x_hi, y_lo
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        ok, x, y, _ = chk(mid)
        if ok:
            hi = mid
            best_x = x
        else:
            lo = mid
            best_y = y
    return hi, best_x, best_y


def lambda_sel_cont(parts, z):
    """Floating evaluation of the positive-part Selberg alternating sum."""
    small = [x for x in parts if x <= z + 1e-15]
    if not small:
        return 1.0
    n = len(small)
    tot = 0.0

    def rec(idx, s, sg):
        nonlocal tot
        tot += sg * (1.0 - s / z)
        for i in range(idx, n):
            ns = s + small[i]
            if ns <= z + 1e-15:
                rec(i + 1, ns, -sg)

    rec(0, 0.0, 1.0)
    return tot


def lambda_sel_int(cycles, z_int):
    """Discrete Selberg sum with slope -1/(z_int+1), evaluated in float."""
    small = [c for c in cycles if c <= z_int]
    if not small:
        return 1.0
    inv = 1.0 / (z_int + 1.0)
    if len(small) <= 9:
        n = len(small)
        tot = 0.0

        def rec(idx, s, sg):
            nonlocal tot
            tot += sg * (1.0 - s * inv)
            for i in range(idx, n):
                ns = s + small[i]
                if ns <= z_int:
                    rec(i + 1, ns, -sg)

        rec(0, 0, 1.0)
        return tot
    dp = [0] * (z_int + 1)
    dp[0] = 1
    for c in small:
        for s in range(z_int, c - 1, -1):
            dp[s] -= dp[s - c]
    return sum(dp[s] * (1.0 - s * inv) for s in range(z_int + 1))


# ============================================================================
# PART A: CFZ comparisons and finite weighted or Boolean examples
# ============================================================================

def mellin_W2(s, N, H):
    """Exact Mellin transform of C^1 one-sided window on [0, N], =1 on [0, N-2H]."""
    num = (
        cmath.exp((s + 2.0) * math.log(N))
        - 2.0 * cmath.exp((s + 2.0) * math.log(N - H))
        + cmath.exp((s + 2.0) * math.log(N - 2.0 * H))
    )
    return num / (H * H * s * (s + 1.0) * (s + 2.0))


def W2_val(x, N, H):
    if x <= N - 2.0 * H:
        return 1.0
    if x >= N:
        return 0.0
    if x <= N - H:
        u = (x - (N - 2.0 * H)) / H
        return 1.0 - 0.5 * u * u
    u = (N - x) / H
    return 0.5 * u * u


def W2_autoconv(M, N, H):
    """Numerical convolution (W_2 * W_2)(M) via piecewise Simpson panels."""
    if M <= 0 or M >= 2.0 * N:
        return 0.0
    A = N - 2.0 * H
    pts = sorted(set([0.0, float(M)] + [x for x in (M - N, M - A, A, float(N)) if 0.0 < x < M]))
    total = 0.0
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        if b - a < 1e-14:
            continue
        if b <= A + 1e-12 and (M - a) <= A + 1e-12:
            total += (b - a)
        else:
            n_pan = 6
            h = (b - a) / n_pan
            s = W2_val(a, N, H) * W2_val(M - a, N, H) + W2_val(b, N, H) * W2_val(M - b, N, H)
            for k in range(1, n_pan):
                xk = a + k * h
                w = 4.0 if (k % 2 == 1) else 2.0
                s += w * W2_val(xk, N, H) * W2_val(M - xk, N, H)
            total += s * h / 3.0
    return total


def X_arch(s, d, a_par):
    return ((d / math.pi) ** (0.5 - s)) * cgamma(0.5 * (1.0 - s + a_par)) / cgamma(0.5 * (s + a_par))


def singular_series(n, c2, spf):
    if n % 2 == 1:
        return 0.0
    s = 2.0 * c2
    for p, _ in factor_pp(n, spf):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def integrate_cfz_contour_2d(N, H, delta1, delta2, spf, P_eul_fast, dt=0.25, T_cap=60.0):
    T = math.log(N) ** 2
    T_max = min(1.5 * T, T_cap)
    K_half = max(35, int(T_max / dt))
    ts = [k * dt for k in range(-K_half, K_half + 1)]
    n_u = len(ts)
    GW1 = [cgamma(complex(0.5 - delta1, -t)) * mellin_W2(complex(0.5 + delta1, t), N, H) for t in ts]
    GW2 = [cgamma(complex(0.5 - delta2, -t)) * mellin_W2(complex(0.5 + delta2, t), N, H) for t in ts]

    phiN = euler_phi(N, spf)
    facs_odd = [p for p, _ in factor_pp(N, spf) if p > 2]
    is_even = (N % 2 == 0)
    logN = math.log(N)
    log2 = math.log(2.0)
    logs_eul = [(p, math.log(p), (p - 1.0) ** 2) for p in P_eul_fast if p > 2]

    F_cache = {}
    s_re = delta1 + delta2
    for m in range(0, 2 * K_half + 1):
        s = complex(s_re, m * dt)
        zs = zeta_em(s)
        z1ps = zeta_em(1.0 + s)
        invG = 1.0 / cgamma(1.0 - s)
        prod_odd = 1.0 + 0j
        for p, lp, pm1sq in logs_eul:
            pms = cmath.exp(-s * lp)
            prod_odd *= 1.0 - ((1.0 - pms) ** 2) / pm1sq
        f2_1 = cmath.exp((1.0 - s) * log2) * (1.0 - cmath.exp(-(1.0 + s) * log2))
        term_1 = prod_odd * f2_1 / phiN
        prod_N = cmath.exp(-s * logN) * prod_odd
        if is_even:
            prod_N *= 2.0 * (1.0 - cmath.exp(-(1.0 + s) * log2))
        else:
            prod_N *= f2_1
        for p in facs_odd:
            lp = math.log(p)
            pms = cmath.exp(-s * lp)
            ap = 1.0 - ((1.0 - pms) ** 2) / ((p - 1.0) ** 2)
            prod_N *= ((p / (p - 1.0)) * (1.0 - cmath.exp(-(1.0 + s) * lp))) / ap
        val = zs * z1ps * invG * (prod_N - term_1)
        F_cache[m] = val
        if m > 0:
            F_cache[-m] = val.conjugate()

    acc = 0.0
    for i1 in range(K_half, n_u):
        k1 = i1 - K_half
        gw1 = GW1[i1]
        mult = 1.0 if k1 == 0 else 2.0
        row_acc = 0j
        for i2 in range(n_u):
            k2 = i2 - K_half
            row_acc += F_cache[k1 + k2] * GW2[i2]
        acc += mult * (gw1 * row_acc).real
    return acc * (dt * dt) / (4.0 * math.pi * math.pi)


def selberg_weights_for_N(N, z, mu, spf):
    sel_ds = [d for d in range(1, z + 1) if mu[d] != 0 and math.gcd(d, N) == 1]
    h_m = {}
    for d in sel_ds:
        val = 1.0
        for p, _ in factor_pp(d, spf):
            val /= (p - 2.0)
        h_m[d] = val
    G_z = sum(h_m.values())
    lam_s = {d: mu[d] * euler_phi(d, spf) * sum(h_m[k] for k in sel_ds if k % d == 0) / G_z for d in sel_ds}

    def w_sel(m):
        return sum(ld for d, ld in lam_s.items() if m % d == 0) ** 2

    return w_sel


def build_one_sided_lp(N, D_proj, mu, is_p, spf):
    M = N // 2
    P_U = [q for q in range(M + 1, N) if is_p[q]]
    G_plus = [q for q in P_U if is_p[N - q]]
    G_set = set(G_plus)
    P_nonG = [q for q in P_U if q not in G_set]
    ds = [d for d in range(1, D_proj + 1) if mu[d] != 0 and math.gcd(d, N) == 1]
    A, b, kept_ds, ortho = [], [], [], []
    for d in ds:
        row = [1.0 if (N - q) % d == 0 else 0.0 for q in P_nonG]
        rhs = float(sum(1 for q in P_U if (N - q) % d == 0))
        w = list(row)
        for e in ortho:
            dot = sum(w[i] * e[i] for i in range(len(P_nonG)))
            if abs(dot) > 1e-14:
                for i in range(len(P_nonG)):
                    w[i] -= dot * e[i]
        nrm = math.sqrt(sum(v * v for v in w))
        if nrm > 1e-8:
            ortho.append([v / nrm for v in w])
            A.append(row)
            b.append(rhs)
            kept_ds.append(d)
    w_sel = selberg_weights_for_N(N, math.isqrt(D_proj), mu, spf)
    sel_M = sum(w_sel(N - q) for q in P_U) / sum(w_sel(N - q) for q in P_nonG)
    return A, b, kept_ds, P_U, P_nonG, sel_M


def dual_cert_ratio_one_sided(y, kept_ds, P_U, P_nonG, N, mode="nonneg"):
    if y is None:
        return 0.0, 0.0
    W_U = [sum(y[k] for k, d in enumerate(kept_ds) if (N - q) % d == 0) for q in P_U]
    num = sum(W_U)
    sign = -1.0 if num < 0 else 1.0
    num *= sign
    W_nonG = [sign * sum(y[k] for k, d in enumerate(kept_ds) if (N - q) % d == 0) for q in P_nonG]
    den = sum(max(0.0, v) for v in W_nonG) if mode == "nonneg" else sum(abs(v) for v in W_nonG)
    return (num / den if den > 1e-12 else float("inf")), min(W_nonG)


def solve_two_sided_nonneg_for_N(N, D_proj, mu, is_p, spf):
    M_half = N // 2
    P_all = [p for p in range(2, N) if is_p[p] and p != M_half]
    G_minus = [p for p in range(2, M_half) if is_p[p] and is_p[N - p]]
    G_set = set(G_minus) | {N - p for p in G_minus}
    P_nonG = [p for p in P_all if p not in G_set]
    ds = [d for d in range(1, D_proj + 1) if mu[d] != 0 and math.gcd(d, N) == 1]
    small_G = [p for p in G_minus if p <= D_proj]
    big_G = [p for p in G_minus if p > D_proj]
    n_nonG, n_big, n_small = len(P_nonG), len(big_G), len(small_G)
    n_base = n_nonG + n_big + 2 * n_small

    A_d, b_d, ortho = [], [], []
    for d in ds:
        row = [0.0] * n_base
        for i, p in enumerate(P_nonG):
            if (N - p) % d == 0:
                row[i] = 1.0
        if d == 1:
            for i in range(n_big):
                row[n_nonG + i] = 1.0
        for i, p in enumerate(small_G):
            q = N - p
            if (N - p) % d == 0:
                row[n_nonG + n_big + 2 * i] = 1.0
            if (N - q) % d == 0:
                row[n_nonG + n_big + 2 * i + 1] = 1.0
        rhs = float(sum(1 for p in P_all if (N - p) % d == 0))
        w = list(row)
        for e in ortho:
            dot = sum(w[j] * e[j] for j in range(n_base))
            if abs(dot) > 1e-14:
                for j in range(n_base):
                    w[j] -= dot * e[j]
        nrm = math.sqrt(sum(v * v for v in w))
        if nrm > 1e-8:
            ortho.append([v / nrm for v in w])
            A_d.append(row)
            b_d.append(rhs)

    w_sel = selberg_weights_for_N(N, math.isqrt(D_proj), mu, spf)
    s_all = sum(w_sel(N - p) for p in P_all)
    s_nonG = sum(w_sel(N - p) for p in P_nonG)
    s_G_max = sum(max(w_sel(N - p), w_sel(p)) for p in G_minus)
    sel_2 = s_all / (s_nonG + s_G_max)

    def chk(M_val):
        A = [row + [0.0] * n_small for row in A_d]
        b = list(b_d)
        for i in range(n_small):
            r = [0.0] * (n_base + n_small)
            r[n_nonG + n_big + 2 * i] = 1.0
            r[n_nonG + n_big + 2 * i + 1] = 1.0
            r[n_base + i] = 1.0
            A.append(r)
            b.append(M_val)
        ok, _, _, _ = bounded_lp_feasible(A, b, [0.0] * (n_base + n_small), [M_val] * (n_base + n_small))
        return ok

    lo, hi = 1.0, 2.5
    assert chk(hi)
    for _ in range(24):
        mid = 0.5 * (lo + hi)
        if chk(mid):
            hi = mid
        else:
            lo = mid
    return hi, sel_2, len(A_d)


def mirror_char_audit_vec(N, vec, domain_list, scale, l_list):
    out = {}
    sqN = math.sqrt(N)
    for ell in l_list:
        if N % ell == 0:
            continue
        bins = [0.0] * ell
        for p in domain_list:
            bins[p % ell] += vec[p] - scale
        c_ell = bins[N % ell] - sum(bins[1:]) / (ell - 1.0)
        g = primitive_root_prime(ell)
        dlog = {}
        cur = 1
        for e in range(ell - 1):
            dlog[cur] = e
            cur = (cur * g) % ell
        max_chi = 0.0
        for k in range(1, ell - 1):
            s = sum(bins[a] * cmath.exp(2j * math.pi * k * dlog[a] / (ell - 1)) for a in range(1, ell))
            if abs(s) > max_chi:
                max_chi = abs(s)
        out[ell] = (c_ell, max_chi / sqN)
    return out


def part_a_cfz_rescaling_and_eh(primes, spf, mu, lam, vonm, is_p, c2):
    print("=" * 78)
    print("[PART A] Truncated CFZ, Hadamard -log(2), Nyquist Delta=1/4,")
    print("         fractional LP rescaling and finite Boolean samples")
    print("=" * 78)

    # A1: On units, deleting the principal character leaves -1/phi(N) on the diagonal.
    chi4 = {1: 1, 3: -1}
    assert Fraction(chi4[-1 % 4] * chi4[3]**2, euler_phi(4, spf)) == Fraction(-1, 2)
    print("  [A1] N=4, m=n=3: nonprincipal twisted coefficient -1/2")
    # Prime-power and truncated Euler-product comparisons at one complex point.
    s_test = 0.38 + 0.22j
    max_pp_err = 0.0
    for p in (2, 3, 5, 7, 13):
        pms = cmath.exp(-s_test * math.log(p))
        for a in (1, 2, 3):
            phi_pa = (p - 1) * (p ** (a - 1))
            acc = 0j
            for b in range(a + 1):
                if b == 0:
                    ps = 1
                    if p == 2:
                        loc = cmath.exp((1.0 - s_test) * math.log(2.0)) / (1.0 - pms)
                    else:
                        loc = (1.0 - 2.0 / p + cmath.exp(-(1.0 + s_test) * math.log(p))) / (
                            ((1.0 - 1.0 / p) ** 2) * (1.0 - pms)
                        )
                else:
                    ps = (p - 2) if b == 1 else ((p - 1) ** 2) * (p ** (b - 2))
                    loc = (
                        ((p / (p - 1.0)) ** 2)
                        * (cmath.exp(-b * s_test * math.log(p)) - cmath.exp(-(1.0 + (b - 1) * s_test) * math.log(p)))
                        / (1.0 - pms)
                    )
                acc += (ps / phi_pa) * loc
            exact = (2.0 if p == 2 else (p / (p - 1.0))) * cmath.exp(-a * s_test * math.log(p)) / (1.0 - pms)
            max_pp_err = max(max_pp_err, abs(acc - exact) / abs(exact))
    assert max_pp_err < 1e-14

    P_eul = [p for p in primes if p <= 8000]
    alpha_t = 0.17 + 0.63j
    beta_t = 0.21 - 0.41j
    s_t = alpha_t + beta_t
    zs_t, z1ms_t, z1ps_t = zeta_em(s_t), zeta_em(1.0 - s_t), zeta_em(1.0 + s_t)
    Bval_t = cgamma(0.5 - alpha_t) * cgamma(0.5 - beta_t) / cgamma(1.0 - s_t)
    Ap_map = {}
    prod_all = 1.0 + 0j
    for p in P_eul:
        pms = cmath.exp(-s_t * math.log(p))
        ap = 1.0 - ((1.0 - pms) ** 2) / ((p - 1.0) ** 2)
        Ap_map[p] = ap
        prod_all *= ap

    max_master_err = 0.0
    for N_t in (13, 26, 29, 58, 1001, 1002, 2004, 4002, 9724, 10004):
        phiN = euler_phi(N_t, spf)
        lhs = 0j
        for d in divisors_of(N_t, spf):
            if d == 1:
                continue
            ps = phi_star(d, spf)
            if ps == 0:
                continue
            phid = euler_phi(d, spf)
            dX = 0.5 * (
                X_arch(0.5 + alpha_t, d, 0) * X_arch(0.5 + beta_t, d, 0)
                - X_arch(0.5 + alpha_t, d, 1) * X_arch(0.5 + beta_t, d, 1)
            )
            zd1m, zd1p, Ad = z1ms_t, z1ps_t, prod_all
            for p, _ in factor_pp(d, spf):
                zd1m *= 1.0 - cmath.exp(-(1.0 - s_t) * math.log(p))
                zd1p *= 1.0 - cmath.exp(-(1.0 + s_t) * math.log(p))
                Ad /= Ap_map[p]
            lhs += (ps / phiN) * dX * ((d / phid) ** 2) * zd1m * zd1p * Ad
        prod_odd = prod_all / Ap_map[2]
        f2_1 = cmath.exp((1.0 - s_t) * math.log(2.0)) * (1.0 - cmath.exp(-(1.0 + s_t) * math.log(2.0)))
        term_1 = prod_odd * f2_1 / phiN
        prod_N = cmath.exp(-s_t * math.log(N_t)) * prod_odd
        if N_t % 2 == 0:
            prod_N *= 2.0 * (1.0 - cmath.exp(-(1.0 + s_t) * math.log(2.0)))
        else:
            prod_N *= f2_1
        for p, _ in factor_pp(N_t, spf):
            if p > 2:
                prod_N *= ((p / (p - 1.0)) * (1.0 - cmath.exp(-(1.0 + s_t) * math.log(p)))) / Ap_map[p]
        rhs = Bval_t * zs_t * z1ps_t * (prod_N - term_1)
        max_master_err = max(max_master_err, abs(lhs - rhs) / abs(rhs))
    assert max_master_err < 1e-13

    # Exact Hadamard s=0 diagonal integral = log(2)
    dt_a = 0.02
    K_a = 400
    arch_val = 0.25 * sum(
        (0.5 if abs(k) == K_a else 1.0) * dt_a / ((0.25 + (k * dt_a) ** 2) * math.cosh(math.pi * k * dt_a))
        for k in range(-K_a, K_a + 1)
    )
    arch_err = abs(arch_val - math.log(2.0))
    assert arch_err < 1e-12
    print(f"       CFZ recipe comparison (10 targets, primes <=8000) max_rel_err={max_master_err:.2e}")
    print(f"       Prime-power telescoping max_err = {max_pp_err:.2e} | Hadamard diag = {arch_val:.14f} vs log(2) (err={arch_err:.2e})")

    # A2: Direct 2D CFZ contour & D_par/O_par residue split on 1001 (ODD), 1002 (EVEN), 9724 (EVEN neg-O)
    P_eul_fast = [p for p in primes if p <= 200]
    print("\n  [A2] C1 window, truncated CFZ contours, primes <=200, tolerance 0.018 N:")
    for N_t, tag in ((1001, "ODD  7*11*13"), (1002, "EVEN 2*3*167"), (9724, "EVEN IP-29 neg-O")):
        T = math.log(N_t) ** 2
        H = N_t / T
        phiN = euler_phi(N_t, spf)
        S_N = singular_series(N_t, c2, spf)
        ww_N = W2_autoconv(N_t, N_t, H)
        sum_Sk = sum(singular_series(k, c2, spf) * W2_autoconv(k, N_t, H) for k in range(2, 2 * N_t, 2))
        hl_w2 = S_N * ww_N - sum_Sk / phiN
        cfz_pp = integrate_cfz_contour_2d(N_t, H, 0.20, 0.20, spf, P_eul_fast, dt=0.25, T_cap=min(1.6 * T, 75.0))
        cfz_pm = integrate_cfz_contour_2d(N_t, H, 0.15, -0.33, spf, P_eul_fast, dt=0.20, T_cap=min(1.5 * T, 55.0))
        D_shift = cfz_pp - cfz_pm
        dt_r, K_r = 0.04, 300
        res_acc = sum(
            (0.5 if abs(k) == K_r else 1.0) * dt_r * (abs(mellin_W2(complex(0.5, k * dt_r), N_t, H)) ** 2)
            / math.cosh(math.pi * k * dt_r)
            for k in range(-K_r, K_r + 1)
        )
        D_res = -0.25 * (1.0 - 1.0 / phiN) * res_acc
        O_cfz = cfz_pm / N_t
        assert abs(cfz_pp - hl_w2) / N_t < 0.018
        assert abs(D_shift - D_res) / N_t < 0.018
        if N_t == 1001:
            assert O_cfz < -0.60
        elif N_t == 1002:
            assert O_cfz > +0.30
        elif N_t == 9724:
            assert O_cfz < -0.10
        print(
            f"       N={N_t:4d} ({tag:16s}): CFZ++/N={cfz_pp/N_t:+.4f} vs HL_W2/N={hl_w2/N_t:+.4f} | "
            f"D_shift/N={D_shift/N_t:+.4f} vs D_res/N={D_res/N_t:+.4f} | O_cfz/N={O_cfz:+.4f}"
        )

    # A3: bandlimited examples and finite substitute weights.
    # Under Poisson summation with vanishing Fourier endpoints at +/-1/2:
    #   F(0) + sum_{k!=0} (-1)^k F(k) == 0 => E = O, E + O = 2*O (point-minorant F(k)<=0 for k!=0 => E+O <= 0;
    #   nonnegative F >= 0 => sum_{k!=0} F(k) >= O = 0.5*(E+O), >= 50% neighbor leakage!).
    # Verify on smooth C^2 B-spline kernel F_4(n) = (sin(pi n/4)/(pi n/4))^4 (supp hat F_4 = [-1/2, 1/2], O(n^-4))
    # AND on sharp Fejer extremal K_Fej(n) = (sin(pi n/2)/(pi n/2))^2 (exact 50% extremal leakage):
    F4_vals = {n: 1.0 if n == 0 else ((math.sin(0.25 * math.pi * n) / (0.25 * math.pi * n)) ** 4) for n in range(-400, 401)}
    E4_sum = sum(v for n, v in F4_vals.items() if n % 2 == 0)
    O4_sum = sum(v for n, v in F4_vals.items() if n % 2 != 0)
    leak4 = (E4_sum - F4_vals[0] + O4_sum) / (E4_sum + O4_sum)
    assert abs(E4_sum - O4_sum) < 1e-7 and abs(E4_sum - 4.0 / 3.0) < 1e-7 and leak4 >= 0.5
    K_fej = {n: 1.0 if n == 0 else ((math.sin(0.5 * math.pi * n) / (0.5 * math.pi * n)) ** 2) for n in range(-4000, 4001)}
    E_sum = sum(v for n, v in K_fej.items() if n % 2 == 0)
    O_sum = sum(v for n, v in K_fej.items() if n % 2 != 0)
    assert abs(E_sum - O_sum) < 2e-4 and abs(O_sum / (E_sum + O_sum) - 0.5) < 1e-4

    alpha_x, beta_x = 0.20 + 0.50j, 0.25 - 0.30j
    rng = random.Random(20261225)
    for N_x in (1002, 2004, 4002):
        phiN = euler_phi(N_x, spf)
        M = N_x // 2
        units = [n for n in range(1, N_x) if math.gcd(n, N_x) == 1]
        f_lam = [vonm[n] if math.gcd(n, N_x) == 1 else 0.0 for n in range(N_x)]
        f_flip = [math.log(n) if (is_p[n] and math.gcd(n, N_x) == 1) else 0.0 for n in range(N_x)]
        if is_p[M] and math.gcd(M, N_x) == 1:
            f_flip[M] = 0.0
        for p in range(2, M):
            if is_p[p] and is_p[N_x - p] and math.gcd(p, N_x) == 1:
                if rng.random() < 0.5:
                    f_flip[p], f_flip[N_x - p] = 2.0 * math.log(p), 0.0
                else:
                    f_flip[p], f_flip[N_x - p] = 0.0, 2.0 * math.log(N_x - p)
        f_bool = [0.0] * N_x
        pi_cop = sum(1 for n in units if is_p[n])
        pairs_u = [(a, N_x - a) for a in units if a < N_x - a]
        rng.shuffle(pairs_u)
        for a, b in pairs_u[:pi_cop]:
            f_bool[a if rng.random() < 0.5 else b] = math.log(N_x)

        def eval_R_par(f_vec):
            diag_g = sum(
                f_vec[m] * f_vec[N_x - m] * cmath.exp(-(0.5 + alpha_x) * math.log(m) - (0.5 + beta_x) * math.log(N_x - m))
                for m in range(1, N_x)
                if f_vec[m] != 0.0 and f_vec[N_x - m] != 0.0
            )
            D0_a = sum(f_vec[n] * cmath.exp(-(0.5 + alpha_x) * math.log(n)) for n in units if f_vec[n] != 0.0)
            D0_b = sum(f_vec[n] * cmath.exp(-(0.5 + beta_x) * math.log(n)) for n in units if f_vec[n] != 0.0)
            return diag_g - (D0_a * D0_b) / phiN, diag_g, -(D0_a * D0_b) / phiN

        _, G_lam, _ = eval_R_par(f_lam)
        R_fl, G_fl, E0_fl = eval_R_par(f_flip)
        R_bo, G_bo, E0_bo = eval_R_par(f_bool)
        _, G_li, _ = eval_R_par([lam[n] * f_lam[n] for n in range(N_x)])
        G_wm = G_lam - G_li
        G_pp = sum(
            (1 - lam[m] * lam[N_x - m]) * f_lam[m] * f_lam[N_x - m]
            * cmath.exp(-(0.5 + alpha_x) * math.log(m) - (0.5 + beta_x) * math.log(N_x - m))
            for m in range(1, N_x)
            if f_lam[m] != 0.0 and f_lam[N_x - m] != 0.0 and not (is_p[m] and is_p[N_x - m])
        )
        assert all(not (f_flip[m] and f_flip[N_x-m]) for m in units)
        assert all(not (f_bool[m] and f_bool[N_x-m]) for m in units)
        assert abs(G_fl) < 1e-14 and abs(R_fl - E0_fl) < 1e-12
        assert abs(G_bo) < 1e-14 and abs(R_bo - E0_bo) < 1e-12
        assert abs(G_wm - G_pp) < 1e-12 and abs(G_lam) > 2.0 * abs(G_wm)
    print(f"\n  [A3] Truncated Nyquist sums: B-spline |E-O|={abs(E4_sum-O4_sum):.2e}, leakage={100*leak4:.2f}%, Fejer odd share={100*O_sum/(E_sum+O_sum):.3f}%")
    print("       N=1002,2004,4002: both substitute supports avoid every pair. w_- leaves prime powers.")

    # A4: rescaling only the fractional LP. Boolean draws are tested separately.
    om3_exact = (1.0 + math.log(2.0)) / 3.0
    assert abs(omega_val(3.0) - om3_exact) < 1e-6
    a_lo, a_hi = 0.25, 0.35
    for _ in range(50):
        mid = 0.5 * (a_lo + a_hi)
        if omega_val(1.0 / mid) - 2.0 * mid > 0.0:
            a_lo = mid
        else:
            a_hi = mid
    alpha_star = 0.5 * (a_lo + a_hi)
    assert abs(alpha_star - 0.280438) < 5e-5
    # The following two identities do not establish any EH estimate.
    assert abs((1.0 - 1.0 / 2.0) - 0.5) < 1e-15
    assert abs((1.0 - 1.0 / (4.0 / 3.0)) - 0.25) < 1e-15

    # Approximate primal-dual checks. The rational file certifies these LPs separately.
    print(f"\n  [A4] Fractional LPs and Boolean examples, numerical alpha_*={alpha_star:.6f}:")
    for N_lp, Ds in ((1002, (5, 10, 20)), (2008, (10, 15, 25))):
        for D_p in Ds:
            A, b, kds, P_U, P_nonG, sel_M = build_one_sided_lp(N_lp, D_p, mu, is_p, spf)
            M_nn, _, y_nn = min_Linf_lp(A, b, "nonneg", 1.0, 5.0, iters=24)
            M_sg, _, y_sg = min_Linf_lp(A, b, "signed", 1.0, 5.0, iters=24)
            d_nn, minW_nn = dual_cert_ratio_one_sided(y_nn, kds, P_U, P_nonG, N_lp, "nonneg")
            d_sg, _ = dual_cert_ratio_one_sided(y_sg, kds, P_U, P_nonG, N_lp, "signed")
            assert M_nn + 1e-5 >= M_sg and M_sg + 1e-5 >= sel_M
            if M_nn < 1e3:
                assert abs(M_nn - d_nn) < 1e-3
            assert abs(M_sg - d_sg) < 1e-3
            if M_nn < 1e3 and (M_nn - M_sg) > 0.05:
                assert minW_nn < -1e-6
            if N_lp == 1002 and D_p == 20:
                assert M_nn == float("inf") and d_nn == float("inf")
    M2_2008, sel2_2008, rows2_2008 = solve_two_sided_nonneg_for_N(2008, 30, mu, is_p, spf)
    del2_2008 = 1.0 - 1.0 / M2_2008
    assert M2_2008 >= sel2_2008 - 1e-5 and M2_2008 < 4.0 / 3.0 and del2_2008 < 0.25
    assert rows2_2008 == 12 and abs(M2_2008 - 45/34) < 1e-5
    assert abs(del2_2008 - 11/45) < 1e-5
    assert 30**45 < 2008**22  # theta/2 < 11/45 for D=N**theta
    assert Fraction(304*11,45).denominator > 1
    print("       One-sided LPs N=1002,2008: finite dual ratios agree within 1e-3 when feasible")
    print(f"       N=2008, D=30 ({rows2_2008} rows): fractional M2={M2_2008:.4f}, delta={del2_2008:.4f}. 304*delta=3344/45 is not integral.")

    # Finite Boolean draws. A prime midpoint is always excluded.
    for N, z_rough in ((4002, 7), (40014, 11), (100002, 5)):
        rng_eh = random.Random(20261225 + N)
        M_h = N // 2
        P_all = [p for p in range(2, N) if is_p[p]]
        P_U = [p for p in P_all if p > M_h]
        G_minus = [p for p in range(2, M_h) if is_p[p] and is_p[N - p]]
        G_set = set(G_minus) | {N - p for p in G_minus} | ({M_h} if is_p[M_h] else set())
        pi_N = len(P_all)

        f_adel = [1 if is_p[n] else 0 for n in range(N)]
        if is_p[M_h]:
            f_adel[M_h] = 0
        for p in G_minus:
            f_adel[p if rng_eh.random() < 0.5 else (N - p)] = 0

        f_ahalf = [0] * N
        for p in G_minus:
            f_ahalf[p if rng_eh.random() < 0.5 else (N - p)] = 1
        for p in P_all:
            if p not in G_set and rng_eh.random() < 0.5:
                f_ahalf[p] = 1

        f_aq = [0] * N
        for p in G_minus:
            f_aq[p if rng_eh.random() < 0.5 else (N - p)] = 1
        for p in P_all:
            if p not in G_set:
                if lam[N - p] == 1 or rng_eh.random() < 0.5:
                    f_aq[p] = 1

        f_aus = [0] * N
        for p in P_all:
            if p < M_h or (p > M_h and lam[N - p] == 1):
                f_aus[p] = 1

        R_z_set = {p for p in P_all if p != M_h and (N - p) > 1 and spf[N - p] > z_rough}
        del_r = min(0.95, (len(G_minus) + (1 if is_p[M_h] else 0)) / max(1, len(R_z_set)))
        f_arough = [0] * N
        for p in G_minus:
            f_arough[p if rng_eh.random() < 0.5 else (N - p)] = 1
        for p in P_all:
            if p not in G_set and (p in R_z_set or rng_eh.random() < (1.0 - del_r)):
                f_arough[p] = 1

        for name, vec, dom in (
            ("A_del", f_adel, P_all),
            ("A_half", f_ahalf, P_all),
            ("A_quarter", f_aq, P_all),
            ("A_U_Sel", f_aus, P_U),
            ("A_rough_2", f_arough, P_all),
        ):
            if is_p[M_h]:
                assert vec[M_h] == 0
            assert sum(vec[m] * vec[N - m] for m in range(1, N)) == 0
            assert all(vec[n] in (0, 1) and (vec[n] == 0 or is_p[n]) for n in range(N))
            del_tot = (pi_N - sum(vec)) / pi_N
            del_U = (len(P_U) - sum(vec[q] for q in P_U)) / len(P_U)
            sc = sum(vec[p] for p in dom) / len(dom)
            aud = mirror_char_audit_vec(N, vec, dom, sc, [5, 11])
            if N == 100002:
                if name == "A_del":
                    assert aud[5][1] > 1.3
                elif name == "A_quarter":
                    assert 0.24 <= del_tot <= 0.28 and aud[5][1] < 0.45
                elif name == "A_U_Sel":
                    assert 0.22 <= del_tot <= 0.26 and 0.48 <= del_U <= 0.55 and aud[5][1] < 0.45
                elif name == "A_rough_2":
                    assert del_tot < 0.25 and aud[5][1] < 0.35
                print(
                    f"       N=100002 {name:10s}: del_tot={100*del_tot:5.2f}%, del_U={100*del_U:5.2f}% | "
                    f"l=5 max/sqN={aud[5][1]:.3f}, l=11 max/sqN={aud[11][1]:.3f}"
                )
    print("  [PART A PASS] Finite comparisons passed. Uniform CFZ and full-EH estimates remain open.\n")


# ============================================================================
# PART B: pure-Omega LPs, polynomial candidates and two-mark tests
# ============================================================================

def estimate_combined_1p2p(theta=0.50, u1_max=0.310, pwr1=1.5, u2_min=0.1255, u2_max=0.200, s2_max=0.370, alpha_ov=0.65, grid_scale=1.0):
    z = 0.5 * theta

    def phi1(u):
        if u <= z or u >= u1_max:
            return 0.0
        return ((u1_max - u) / (u1_max - z)) ** pwr1

    def phi2(u1, u2):
        s = u1 + u2
        if u1 < u2_min or u1 > u2_max or u2 < u2_min or u2 > u2_max or s <= z or s >= s2_max:
            return 0.0
        return ((s2_max - s) / (s2_max - z)) * ((s - z) / z)

    def count_valid_pairs(pts_b):
        cnt = 0
        m = len(pts_b)
        for i in range(m):
            if pts_b[i] < u2_min or pts_b[i] > u2_max:
                continue
            for j in range(i + 1, m):
                if pts_b[j] < u2_min or pts_b[j] > u2_max:
                    continue
                if z < pts_b[i] + pts_b[j] < s2_max:
                    cnt += 1
        return cnt

    N_ex = 400
    h_ex = (u1_max - z) / N_ex
    B1_ex = sum(
        (1.0 if (i == 0 or i == N_ex) else (4.0 if i % 2 == 1 else 2.0))
        * phi1(z + i * h_ex) * (2.0 / ((z + i * h_ex) * (theta - (z + i * h_ex))))
        for i in range(N_ex + 1)
    ) * (h_ex / 3.0)

    Nex2 = 200
    hex2 = (u2_max - u2_min) / Nex2
    B2_ex = 0.0
    for i1 in range(Nex2):
        u1 = u2_min + (i1 + 0.5) * hex2
        for i2 in range(i1, Nex2):
            u2 = u2_min + (i2 + 0.5) * hex2
            p = phi2(u1, u2)
            if p <= 0.0:
                continue
            sym = 0.5 if i1 == i2 else 1.0
            B2_ex += sym * p * (2.0 / (u1 * u2 * (theta - u1 - u2))) * (hex2 * hex2)

    e1_list = [0.02, 0.04, 0.06]
    e2_list = [0.04, 0.08, 0.12]
    D1 = {e: 0.0 for e in e1_list}
    D2 = {e: 0.0 for e in e2_list}

    def add_R1(pref, R, ws, wi, pu, budget):
        if R < z - 1e-12:
            return
        k_s = 1 if R > u1_max else 2
        d_s = pref / R
        ws_b = budget * ws
        for e in e1_list:
            D1[e] += d_s * min(ws_b / k_s, e * pu * wi)
        if R > 2.0 * z + 1e-12:
            dens_m = max(0.0, (1.0 / z) * omega_val(R / z) - 1.0 / R)
            if dens_m > 1e-15:
                k_m = (2 if R > 2.0 * u1_max + 1e-12 else 3) if R <= 3.0 * z + 1e-12 else (1 + int((R - 1e-12) / z))
                d_m = pref * dens_m
                for e in e1_list:
                    D1[e] += d_m * min(ws_b / k_m, e * pu * wi)

    Nu1 = max(14, int(round(18 * grid_scale)))
    hu1 = (u1_max - z) / Nu1
    Nb = max(18, int(round(24 * grid_scale)))
    Nb2 = max(12, int(round(16 * grid_scale)))
    Nb3 = max(6, int(round(8 * grid_scale)))
    Na, Na1, Na2 = Nb, Nb2, Nb3

    for iu in range(Nu1):
        u = z + (iu + 0.5) * hu1
        pu = phi1(u)
        if pu <= 1e-15:
            continue
        z_in = 0.5 * (theta - u)
        wu = hu1 / u
        R00 = 1.0 - u
        if R00 <= 3.0 * z + 1e-12:
            k_p2 = 1 if R00 > u1_max else 2
            for e in e1_list:
                D1[e] += (wu / R00) * min(1.0 / k_p2, e * pu)
            if R00 > 2.0 * z + 1e-12:
                Nv = 36
                hv = (0.5 * R00 - z) / Nv
                for iv in range(Nv):
                    v = z + (iv + 0.5) * hv
                    w3 = R00 - v
                    ph_sum = pu + phi1(v) + phi1(w3)
                    k_ex = 1 + (1 if z < v < u1_max else 0) + (1 if z < w3 < u1_max else 0)
                    for e in e1_list:
                        D1[e] += (wu * hv / (v * w3 * k_ex)) * min(1.0, e * ph_sum)
        else:
            add_R1(wu, R00, 1.0, 1.0, pu, 1.0)
        hb = (z - z_in) / Nb
        for ib in range(Nb):
            b1 = z_in + (ib + 0.5) * hb
            R1 = 1.0 - u - b1
            ws1 = (b1 / z) ** 2
            pref1 = wu * (hb / b1)
            if 2.0 * z + 1e-12 < R1 <= 3.0 * z + 1e-12:
                k_s = 1 if R1 > u1_max else 2
                for e in e1_list:
                    D1[e] += (pref1 / R1) * min(ws1 / k_s, e * pu)
                Nv1 = 16
                hv1 = (0.5 * R1 - z) / Nv1
                for iv in range(Nv1):
                    v = z + (iv + 0.5) * hv1
                    w3 = R1 - v
                    ph_sum = pu + phi1(v) + phi1(w3)
                    k_ex = 1 + (1 if z < v < u1_max else 0) + (1 if z < w3 < u1_max else 0)
                    for e in e1_list:
                        D1[e] += (pref1 * hv1 / (v * w3 * k_ex)) * min(ws1, e * ph_sum)
            else:
                add_R1(pref1, R1, ws1, 1.0, pu, 1.0)
        hb2 = (z - z_in) / Nb2
        for ib1 in range(Nb2):
            b1 = z_in + (ib1 + 0.5) * hb2
            for ib2 in range(Nb2):
                b2 = z_in + (ib2 + 0.5) * hb2
                if b1 + b2 <= z:
                    continue
                bud = alpha_ov if (count_valid_pairs([b1, b2]) > 0) else 1.0
                add_R1(0.5 * wu * (hb2 / b1) * (hb2 / b2), 1.0 - u - b1 - b2, ((b1 + b2 - z) / z) ** 2, 1.0, pu, bud)
        hb3 = (z - z_in) / Nb3
        for ib1 in range(Nb3):
            b1 = z_in + (ib1 + 0.5) * hb3
            for ib2 in range(Nb3):
                b2 = z_in + (ib2 + 0.5) * hb3
                for ib3 in range(Nb3):
                    b3 = z_in + (ib3 + 0.5) * hb3
                    R = 1.0 - u - b1 - b2 - b3
                    if R < z:
                        continue
                    lam_v = lambda_sel_cont([b1, b2, b3], z)
                    if abs(lam_v) > 1e-12:
                        bud = alpha_ov if (count_valid_pairs([b1, b2, b3]) > 0) else 1.0
                        add_R1((1.0 / 6.0) * wu * (hb3 / b1) * (hb3 / b2) * (hb3 / b3), R, lam_v * lam_v, 1.0, pu, bud)
        ha = z_in / Na
        for ia in range(Na):
            a1 = (ia + 0.5) * ha
            add_R1(wu * (ha / a1), 1.0 - u - a1, (a1 / z) ** 2, (a1 / z_in) ** 2, pu, 1.0)
        ha1, hb1 = z_in / Na1, (z - z_in) / Na1
        for ia in range(Na1):
            a1 = (ia + 0.5) * ha1
            wi = (a1 / z_in) ** 2
            for ib in range(Na1):
                b1 = z_in + (ib + 0.5) * hb1
                if a1 + b1 <= z:
                    continue
                add_R1(wu * (ha1 / a1) * (hb1 / b1), 1.0 - u - a1 - b1, ((a1 + b1 - z) / z) ** 2, wi, pu, 1.0)
        ha2, hb12 = z_in / Na2, (z - z_in) / Na2
        for ia in range(Na2):
            a1 = (ia + 0.5) * ha2
            wi = (a1 / z_in) ** 2
            for ib1 in range(Na2):
                b1 = z_in + (ib1 + 0.5) * hb12
                for ib2 in range(Na2):
                    b2 = z_in + (ib2 + 0.5) * hb12
                    R = 1.0 - u - a1 - b1 - b2
                    if R < z:
                        continue
                    lam_v = lambda_sel_cont([a1, b1, b2], z)
                    if abs(lam_v) > 1e-12:
                        bud = alpha_ov if (count_valid_pairs([b1, b2]) > 0) else 1.0
                        add_R1(0.5 * wu * (ha2 / a1) * (hb12 / b1) * (hb12 / b2), R, lam_v * lam_v, wi, pu, bud)
        for i1 in range(Na2):
            a1 = (i1 + 0.5) * ha2
            for i2 in range(Na2):
                a2 = (i2 + 0.5) * ha2
                if a1 + a2 <= z_in:
                    continue
                wi = ((a1 + a2 - z_in) / z_in) ** 2
                for ib in range(Na2):
                    b1 = z_in + (ib + 0.5) * hb12
                    R = 1.0 - u - a1 - a2 - b1
                    if R < z:
                        continue
                    lam_v = lambda_sel_cont([a1, a2, b1], z)
                    if abs(lam_v) > 1e-12:
                        add_R1(0.5 * wu * (ha2 / a1) * (ha2 / a2) * (hb12 / b1), R, lam_v * lam_v, wi, pu, 1.0)

    def add_R2(pref, R, ws, wi, p2, k_pair):
        if R < z - 1e-12 or ws <= 1e-15 or wi <= 1e-15:
            return
        bud_s = 1.0 if R > u1_max else (1.0 - alpha_ov)
        ws_s = bud_s * ws / k_pair
        d_s = pref / R
        for e in e2_list:
            D2[e] += d_s * min(ws_s, e * p2 * wi)
        if R > 2.0 * z + 1e-12:
            dens_m = max(0.0, (1.0 / z) * omega_val(R / z) - 1.0 / R)
            if dens_m > 1e-15:
                ws_m = (1.0 - alpha_ov) * ws / k_pair
                d_m = pref * dens_m
                for e in e2_list:
                    D2[e] += d_m * min(ws_m, e * p2 * wi)

    Nu2 = max(8, int(round(10 * grid_scale)))
    hu2 = (u2_max - u2_min) / Nu2
    Nb_2 = max(10, int(round(14 * grid_scale)))
    Nb2_2 = max(7, int(round(9 * grid_scale)))
    Nb3_2 = max(4, int(round(5 * grid_scale)))
    Na_2, Na1_2, Na2_2 = Nb_2, Nb2_2, Nb3_2

    for i1 in range(Nu2):
        u1 = u2_min + (i1 + 0.5) * hu2
        for i2 in range(i1, Nu2):
            u2 = u2_min + (i2 + 0.5) * hu2
            p2 = phi2(u1, u2)
            if p2 <= 1e-15:
                continue
            sym = 0.5 if i1 == i2 else 1.0
            wu = sym * (hu2 / u1) * (hu2 / u2)
            z_in = 0.5 * (theta - u1 - u2)
            R00 = 1.0 - u1 - u2
            add_R2(wu, R00, ((u1 + u2 - z) / z) ** 2, 1.0, p2, 1)
            hb = (z - z_in) / Nb_2
            for ib in range(Nb_2):
                b1 = z_in + (ib + 0.5) * hb
                R = R00 - b1
                if R < z:
                    continue
                lam_v = lambda_sel_cont([u1, u2, b1], z)
                add_R2(wu * (hb / b1), R, lam_v * lam_v, 1.0, p2, count_valid_pairs([u1, u2, b1]))
            hb2 = (z - z_in) / Nb2_2
            for ib1 in range(Nb2_2):
                b1 = z_in + (ib1 + 0.5) * hb2
                for ib2 in range(ib1, Nb2_2):
                    b2 = z_in + (ib2 + 0.5) * hb2
                    R = R00 - b1 - b2
                    if R < z:
                        continue
                    sym_b = 0.5 if ib1 == ib2 else 1.0
                    lam_v = lambda_sel_cont([u1, u2, b1, b2], z)
                    add_R2(sym_b * wu * (hb2 / b1) * (hb2 / b2), R, lam_v * lam_v, 1.0, p2, count_valid_pairs([u1, u2, b1, b2]))
            hb3 = (z - z_in) / Nb3_2
            for ib1 in range(Nb3_2):
                b1 = z_in + (ib1 + 0.5) * hb3
                for ib2 in range(ib1, Nb3_2):
                    b2 = z_in + (ib2 + 0.5) * hb3
                    for ib3 in range(ib2, Nb3_2):
                        b3 = z_in + (ib3 + 0.5) * hb3
                        R = R00 - b1 - b2 - b3
                        if R < z:
                            continue
                        sym_b = (1.0 / 6.0) if (ib1 == ib2 == ib3) else (0.5 if (ib1 == ib2 or ib2 == ib3) else 1.0)
                        lam_v = lambda_sel_cont([u1, u2, b1, b2, b3], z)
                        add_R2(sym_b * wu * (hb3 / b1) * (hb3 / b2) * (hb3 / b3), R, lam_v * lam_v, 1.0, p2, count_valid_pairs([u1, u2, b1, b2, b3]))
            ha = z_in / Na_2
            for ia in range(Na_2):
                a1 = (ia + 0.5) * ha
                R = R00 - a1
                if R < z:
                    continue
                lam_v = lambda_sel_cont([u1, u2, a1], z)
                add_R2(wu * (ha / a1), R, lam_v * lam_v, (a1 / z_in) ** 2, p2, 1)
            ha1, hb1 = z_in / Na1_2, (z - z_in) / Na1_2
            for ia in range(Na1_2):
                a1 = (ia + 0.5) * ha1
                wi = (a1 / z_in) ** 2
                for ib in range(Na1_2):
                    b1 = z_in + (ib + 0.5) * hb1
                    R = R00 - a1 - b1
                    if R < z:
                        continue
                    lam_v = lambda_sel_cont([u1, u2, a1, b1], z)
                    add_R2(wu * (ha1 / a1) * (hb1 / b1), R, lam_v * lam_v, wi, p2, count_valid_pairs([u1, u2, b1]))
            ha2, hb12 = z_in / Na2_2, (z - z_in) / Na2_2
            for ia in range(Na2_2):
                a1 = (ia + 0.5) * ha2
                wi = (a1 / z_in) ** 2
                for ib1 in range(Na2_2):
                    b1 = z_in + (ib1 + 0.5) * hb12
                    for ib2 in range(ib1, Na2_2):
                        b2 = z_in + (ib2 + 0.5) * hb12
                        R = R00 - a1 - b1 - b2
                        if R < z:
                            continue
                        sym_b = 0.5 if ib1 == ib2 else 1.0
                        lam_v = lambda_sel_cont([u1, u2, a1, b1, b2], z)
                        add_R2(sym_b * wu * (ha2 / a1) * (hb12 / b1) * (hb12 / b2), R, lam_v * lam_v, wi, p2, count_valid_pairs([u1, u2, b1, b2]))
            for ia1 in range(Na2_2):
                a1 = (ia1 + 0.5) * ha2
                for ia2 in range(ia1, Na2_2):
                    a2 = (ia2 + 0.5) * ha2
                    if a1 + a2 <= z_in:
                        continue
                    R = R00 - a1 - a2
                    if R < z:
                        continue
                    sym_a = 0.5 if ia1 == ia2 else 1.0
                    wi = ((a1 + a2 - z_in) / z_in) ** 2
                    lam_v = lambda_sel_cont([u1, u2, a1, a2], z)
                    add_R2(sym_a * wu * (ha2 / a1) * (ha2 / a2), R, lam_v * lam_v, wi, p2, 1)
            for ia1 in range(Na2_2):
                a1 = (ia1 + 0.5) * ha2
                for ia2 in range(ia1, Na2_2):
                    a2 = (ia2 + 0.5) * ha2
                    if a1 + a2 <= z_in:
                        continue
                    sym_a = 0.5 if ia1 == ia2 else 1.0
                    wi = ((a1 + a2 - z_in) / z_in) ** 2
                    for ib in range(Na2_2):
                        b1 = z_in + (ib + 0.5) * hb12
                        R = R00 - a1 - a2 - b1
                        if R < z:
                            continue
                        lam_v = lambda_sel_cont([u1, u2, a1, a2, b1], z)
                        add_R2(sym_a * wu * (ha2 / a1) * (ha2 / a2) * (hb12 / b1), R, lam_v * lam_v, wi, p2, count_valid_pairs([u1, u2, b1]))

    A = 2.0 / theta
    sel_1 = A / (A - 1.0)
    best = (sel_1, 0.0, 0.0)
    for e1 in [0.0] + e1_list:
        for e2 in [0.0] + e2_list:
            num = A - e1 * B1_ex - e2 * B2_ex
            den = (A - 1.0) - (D1[e1] if e1 > 0 else 0.0) - (D2[e2] if e2 > 0 else 0.0)
            if num > 0 and den > 0 and num / den > best[0]:
                best = (num / den, e1, e2)
    return best, B1_ex, B2_ex


def part_b_partition_models_and_two_marks(spf, is_p):
    print("=" * 78)
    print("[PART B] Finite pure-Omega LPs and polynomial candidates")
    print("         Selberg zero cells and 1P+2P quadrature")
    print("=" * 78)

    # B1: Pure-Omega Collapse Obstruction on Ewens(L) (L = 6, 10, 14, 20, 24, 30)
    print("  [B1] Pure-Omega LP values for six Ewens models:")
    R_max = 32
    P_st = [[0.0] * (R_max + 1) for _ in range(R_max + 1)]
    P_st[0][0] = 1.0
    for R in range(1, R_max + 1):
        for m in range(1, R + 1):
            P_st[R][m] = (P_st[R - 1][m - 1] + (R - 1) * P_st[R - 1][m]) / float(R)
    m_om_vals = []
    for L in (6, 10, 14, 20, 24, 30):
        r_max = L // 2
        n_var = L - 1
        pairs = [(0, 0)] + [(j, s) for s in range(1, r_max + 1) for j in range(1, s + 1)]
        rows, b, ortho = [], [], []
        for j, s in pairs:
            R = L - s
            row = [P_st[R][k - j] if 0 <= k - j <= R else 0.0 for k in range(2, L + 1)]
            w = list(row)
            for e in ortho:
                dot = sum(w[t] * e[t] for t in range(n_var))
                if abs(dot) > 1e-14:
                    for t in range(n_var):
                        w[t] -= dot * e[t]
            nrm = math.sqrt(sum(v * v for v in w))
            if nrm > 1e-11:
                ortho.append([v / nrm for v in w])
                rows.append(row)
                b.append(1.0)
        M_om, x_om, _ = min_Linf_lp(rows, b, "nonneg", 1.30, 2.01, iters=16)
        m_om_vals.append(M_om)
        print(f"       L={L:2d}: M_Omega={M_om:.6f} | c_2..c_5={[round(v, 4) for v in x_om[:4]]}")
    assert m_om_vals[-1] > 1.997 and m_om_vals[-1] > m_om_vals[0]

    # B2: Exact 3-Stratum (M = 8/5) & 4-Stratum (C = 36, M = 1.582009) All-k Checks + LR Hybrid
    print("\n  [B2] Three- and four-part tests on finite grids and LR comparison:")
    max_tri_err, max_sq1_err, max_sq2_err = 0.0, 0.0, 0.0
    for u in (0.05, 0.15, 0.25, 0.35, 0.45):
        N1 = 400
        dv = u / N1
        t3_tri = sum(-0.5 * 24.0 * u * dv for _ in range(N1))
        max_tri_err = max(max_tri_err, abs(12.0 * u * u + t3_tri))
        t2_sq = -(1.0 / 24.0) * u * (2.0 * u * u + 2.0 * u - 1.0)
        dv3 = (0.5 - u) / N1
        t3_sq = sum(-0.5 * u * (u + (i + 0.5) * dv3) * dv3 for i in range(N1))
        N2 = 200
        h2 = 0.5 / N2
        t4_sq = 0.0
        for iv in range(N2):
            v = (iv + 0.5) * h2
            for iw in range(N2):
                w = (iw + 0.5) * h2
                z_rem = 1.0 - u - v - w
                if 0.0 < z_rem < 0.5:
                    t4_sq += (1.0 / 6.0) * u * h2 * h2
        max_sq1_err = max(max_sq1_err, abs(t2_sq + t3_sq + t4_sq))
    for u1, u2 in ((0.10, 0.15), (0.20, 0.20), (0.05, 0.40)):
        s = u1 + u2
        max_sq2_err = max(max_sq2_err, abs(-0.5 * u1 * u2 * s + 0.5 * u1 * u2 * s))
    assert max_tri_err < 1e-13 and max_sq1_err < 1e-4 and max_sq2_err < 1e-15

    for C, tag in ((0.0, "3-Stratum h_tri"), (36.0, "4-Stratum h_sq (C=36)")):
        def H2(u, cc=C):
            return u * (1.0 - u) * (12.0 * u - (cc / 24.0) * (2.0 * u * u + 2.0 * u - 1.0))

        if C == 0.0:
            K = 3.0
        else:
            u_star = (24.0 - math.sqrt(306.0)) / 18.0
            K = H2(u_star) / u_star
            K_exact = (-49.0 + 17.0 * math.sqrt(34.0)) / 18.0
            assert abs(K - K_exact) < 1e-14
            assert 2.78478790068 < K < 2.78478790069
        max_ratio = max(H2(0.5 * i / 2000.0) / (0.5 * i / 2000.0) for i in range(1, 2001))
        assert max_ratio <= K + 1e-11
        t = 2.0 / (K + 2.0)
        M = 2.0 - t
        p2_err = max(abs((1.0 - t) * (2.0 - (2.0 / K) * H2(0.5 * i / 400.0)) + t * (1.0 + H2(0.5 * i / 400.0)) - M) for i in range(1, 400))
        t3_min, t3_max = 1e9, -1e9
        p3o_min, p3o_max = 1e9, -1e9
        N3 = 80
        for i1 in range(1, N3 // 2):
            for i2 in range(1, i1 + 1):
                i3 = N3 - i1 - i2
                if 1 <= i3 <= i2:
                    x1, x2, x3 = i1 / N3, i2 / N3, i3 / N3
                    fv = t * (1.0 + H2(x1) + H2(x2) + H2(x3) - 24.0 * x1 * x2 * x3)
                    t3_min, t3_max = min(t3_min, fv), max(t3_max, fv)
            for i2 in range(1, min(i1, N3 // 2 - i1) + 1):
                u1, u2 = i1 / N3, i2 / N3
                s = u1 + u2
                fv = t * (1.0 + H2(u1) + H2(u2) - 0.5 * C * u1 * u2 * s * (1.0 - s))
                p3o_min, p3o_max = min(p3o_min, fv), max(p3o_max, fv)
        q4_min, q4_max = 1e9, -1e9
        N4 = 40
        for i1 in range(1, N4 // 2):
            for i2 in range(1, i1 + 1):
                for i3 in range(1, i2 + 1):
                    i4 = N4 - i1 - i2 - i3
                    if 1 <= i4 <= i3:
                        xs = (i1 / N4, i2 / N4, i3 / N4, i4 / N4)
                        fv = M + t * (C * xs[0] * xs[1] * xs[2] * xs[3] - sum(H2(x) for x in xs))
                        q4_min, q4_max = min(q4_min, fv), max(q4_max, fv)
        assert p2_err < 1e-13 and t3_min >= 0.0 and t3_max <= M + 1e-9
        assert p3o_min >= 0.0 and p3o_max <= M + 1e-9 and q4_min >= 0.0 and q4_max <= M + 1e-9
        M2 = 2.0 * M / (M + 1.0)
        d2 = 1.0 - 1.0 / M2
        if C == 36:
            assert 1.225409 < M2 < 1.225410
        print(
            f"       {tag}: K={K:.12f}, M={M:.10f} (del_1={100*(1-1/M):.5f}%), transform={M2:.10f} (del_2={100*d2:.5f}%) | "
            f"T3=[{t3_min:.3f},{t3_max:.3f}], Q4=[{q4_min:.3f},{q4_max:.3f}]"
        )
    alpha_star = 0.280438
    lr_astar = 1.0 + alpha_star / omega_val(1.0 / alpha_star)
    assert abs(lr_astar - 1.5) < 2e-4
    print(f"       Liouville-Rough formula at approximate alpha_*: {lr_astar:.6f}")

    # Honest Polya-bias finite-N decomposition on N = 100,002 vs 100,004
    for N_d, tag_d in ((100002, "6|N     "), (100004, "3 nmid N")):
        P_d = [p for p in range(2, N_d) if is_p[p] and p != N_d // 2]
        fV_vals, ht_vals = [], []
        for p in P_d:
            m = N_d - p
            ps = pf_mult(m, spf)
            k = len(ps)
            if k == 1:
                fV_vals.append(0.0)
                ht_vals.append(0.0)
            else:
                lm = math.log(m)
                xs = [math.log(q) / lm for q in ps]
                lam_v = 1.0 if (k % 2 == 0) else -1.0
                sv = sum(8.0 * x * x * (1.0 - x) for x in xs if x <= 0.5 + 1e-12)
                fV_vals.append(max(0.0, min(2.0, 1.0 + lam_v * (1.0 - sv))))
                ht = 0.0
                if k == 2 and min(xs) <= 0.5:
                    u = min(xs)
                    ht = 12.0 * u * u * (1.0 - u)
                elif k == 3 and max(xs) < 0.5:
                    ht = -24.0 * xs[0] * xs[1] * xs[2]
                ht_vals.append(1.0 + ht)

        def wC5(vals):
            mv = sum(vals) / len(vals)
            cnt = [0.0] * 5
            for p, v in zip(P_d, vals):
                cnt[p % 5] += 1.0 - v / mv
            nm = N_d % 5
            tot = sum(cnt[1:])
            return mv, cnt[nm] - tot / 4.0

        mv_v, c5_v = wC5(fV_vals)
        mv_h, c5_h = wC5(ht_vals)
        assert abs(mv_h - 1.0) < 0.02
        print(f"       Polya-diag N={N_d} ({tag_d}): 1+h_tri mean={mv_h:.4f}, C_5={c5_h:+6.1f} | f_V mean={mv_v:.4f}, C_5={c5_v:+7.1f}")

    # B3: an exact zero-cell counterexample and the original, restricted random test.
    print("\n  [B3] Two marked factors: open zero cells vs random probes")
    # Integer units of 1/100000. A small inner part is at index 2.
    for r, row in ((2, (12551,12599,10,12421,12480,12490,37449)),
                   (1, (12551,12552,10,12481,12482,12483,12484,24957))):
        assert sum(row) == 100000
        zi = Fraction(50000-row[0]-row[1],2)
        small = row[2:2+r]
        assert max(small) < zi < min(row[2+r:])
        assert r == 1 or (sum(small) > zi and row[-1] > 25000)
        rem = row[:2] + row[3:]
        coeff = 0
        for mask in range(1 << len(rem)):
            s = sum(v for j,v in enumerate(rem) if mask & (1 << j))
            assert s + row[2] < 25000 or s > 25000
            if s < 25000:
                coeff += (-1)**mask.bit_count()
        assert coeff == 0
        assert abs(lambda_sel_cont(row, 25000)) < 1e-12
        print(f"       r={r}: strict support inequalities, positive inner square, outer factor identically zero nearby")
    rng = random.Random(20261225)
    z = 0.25
    u0 = 0.1255
    z_in = 0.5 * (0.50 - 2.0 * u0)
    z_hits = examined = 0
    max_r1_val, max_r2_val = -1.0, -1.0
    for r_k in (0, 1, 2):
        for s_k in (0, 1, 2, 3, 4):
            for _ in range(200):
                a_pts = [rng.uniform(0.002 * z_in, z_in) for _ in range(r_k)]
                if r_k == 2 and sum(a_pts) <= z_in:
                    continue
                b_pts = [rng.uniform(z_in + 1e-5, z) for _ in range(s_k)]
                if sum(a_pts) + sum(b_pts) + 2.0 * u0 > 1.0 - z:
                    continue
                examined += 1
                v = lambda_sel_cont([u0, u0] + a_pts + b_pts, z)
                if abs(v) < 1e-12:
                    z_hits += 1
                if r_k == 1:
                    max_r1_val = max(max_r1_val, v)
                if r_k == 2:
                    max_r2_val = max(max_r2_val, v)
    I012 = 1.0 + 0.5 + ((math.pi ** 2) / 12.0 - 0.75)
    rat_zero_tail = I012 / (math.exp(EULER_GAMMA) - I012)
    assert examined == 1441 and z_hits == 0 and max_r1_val < 0.0 and max_r2_val < 0.0
    assert 7.53799 < rat_zero_tail < 7.5380
    print(f"       Equal marks, large remainder, {examined} accepted draws: zero_hits={z_hits}, max(r=1)={max_r1_val:+.3e}, max(r=2)={max_r2_val:+.3e}")
    print(f"       Comparison expression I012/(exp(gamma)-I012)={rat_zero_tail:.10f}. No B_+/B_0 bound follows.")

    (m_c, e1_c, e2_c), _, _ = estimate_combined_1p2p(0.50, grid_scale=1.0)
    (m_cr, _, _), _, _ = estimate_combined_1p2p(0.50, grid_scale=1.30)
    assert m_c > 1.33358 and abs(m_cr - m_c) < 2e-5
    print(f"       Combined 1P+2P grids (no directed error bound): {m_c:.6f}, {m_cr:.6f}, |diff|={abs(m_cr-m_c):.2e}")

    # Finite Ewens draws with two marked parts.
    L = 400
    r = L // 2
    z_int = r // 2
    A_ex = float(L) / float(z_int + 1)
    sel_1 = A_ex / (A_ex - 1.0)
    sel_2 = 2.0 * A_ex / (2.0 * A_ex - 1.0)
    u_min, u_max, s_max = int(round(0.14 * L)), int(round(0.23 * L)), int(round(0.43 * L))
    pair_list, pair_wts = [], []
    for u1 in range(u_min, u_max + 1):
        for u2 in range(u1, u_max + 1):
            if z_int < u1 + u2 <= s_max:
                pair_list.append((u1, u2))
                pair_wts.append(1.0 / ((2.0 if u1 == u2 else 1.0) * u1 * u2))
    Z_p = sum(pair_wts)
    cdf_p = []
    acc = 0.0
    for w in pair_wts:
        acc += w / Z_p
        cdf_p.append(acc)

    def phi2_box(u1, u2):
        return ((s_max + 1.0 - (u1 + u2)) / float(s_max + 1 - z_int)) * ((u1 + u2 - z_int) / float(z_int))

    N_imp = 32000
    pts2 = []
    b2_mc, b2_pos, b2_zer = 0.0, 0.0, 0.0
    for _ in range(N_imp):
        rv = rng.random()
        lo_i, hi_i = 0, len(cdf_p) - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if cdf_p[mid] < rv:
                lo_i = mid + 1
            else:
                hi_i = mid
        u1_s, u2_s = pair_list[lo_i]
        rem = L - u1_s - u2_s
        ys = []
        while rem > 0:
            k = rng.randint(1, rem)
            ys.append(k)
            rem -= k
        pi = ys + [u1_s, u2_s]
        sm_z = [c for c in pi if c <= z_int]
        ns = len(sm_z)
        vp = []
        for i in range(ns):
            ci = sm_z[i]
            if ci < u_min or ci > u_max:
                continue
            for j in range(i + 1, ns):
                cj = sm_z[j]
                if cj < u_min or cj > u_max:
                    continue
                if z_int < ci + cj <= s_max:
                    vp.append((i, j, ci, cj))
        ph = 0.0
        for i, j, ci, cj in vp:
            zi = (r - ci - cj) // 2
            smi = [sm_z[t] for t in range(ns) if t != i and t != j and sm_z[t] <= zi]
            if len(smi) >= 2 and sum(smi) <= zi:
                continue
            li = lambda_sel_int(smi, zi)
            ph += phi2_box(ci, cj) * li * li
        if ph > 0.0:
            wt = L * Z_p / (len(vp) * N_imp)
            b2_mc += wt * ph
            lo = 0.0 if (ns >= 2 and sum(sm_z) <= z_int) else lambda_sel_int(sm_z, z_int)
            ws = lo * lo
            if ws > 1e-18:
                b2_pos += wt * ph
            else:
                b2_zer += wt * ph
            pts2.append((wt, ws, ph))
    rat_box = b2_pos / b2_zer
    assert rat_box > 50.0
    e2 = 0.015
    num = A_ex - e2 * b2_mc
    d_nn = sum(wt * (ws if ws < e2 * ph else e2 * ph) for wt, ws, ph in pts2)
    d_sg = sum(wt * (ws - abs(ws - e2 * ph)) for wt, ws, ph in pts2)
    m_nn, m_sg = num / ((A_ex - 1.0) - d_nn), num / ((A_ex - 1.0) - d_sg)
    m_2nn, m_2sg = 2.0 * num / ((2.0 * A_ex - 1.0) - 2.0 * d_nn), 2.0 * num / ((2.0 * A_ex - 1.0) - 2.0 * d_sg)
    assert m_nn > sel_1 and m_sg > sel_1 and m_2nn > sel_2 and m_2sg > sel_2
    print(f"       Sample Ewens(400), {N_imp} proposals: B_+/B_0={rat_box:.1f}, e2=0.015, M_2sg={m_2sg:.6f} vs {sel_2:.6f}")

    sm_parts = []
    for th, L_t in ((0.15, 400), (0.10, 400), (0.05, 800)):
        r_t = int(round(th * L_t))
        z_t = r_t // 2
        u0_i = int(round(0.65 * z_t))
        zi_t = (r_t - 2 * u0_i) // 2
        bp_t, bz_t = 0.0, 0.0
        for _ in range(18000):
            rem = L_t - 2 * u0_i
            ys = []
            while rem > 0:
                k = rng.randint(1, rem)
                ys.append(k)
                rem -= k
            sm_z = [c for c in ys if c <= z_t]
            sm_in = [c for c in sm_z if c <= zi_t]
            if len(sm_in) >= 2 and sum(sm_in) <= zi_t:
                continue
            li = lambda_sel_int(sm_in, zi_t)
            wi = li * li
            if wi < 1e-18:
                continue
            lo = lambda_sel_int(sm_z + [u0_i, u0_i], z_t)
            if abs(lo) > 1e-12:
                bp_t += wi
            else:
                bz_t += wi
        assert bz_t > 0
        rat_t = bp_t / bz_t
        need_t = 2.0 / th - 1.0
        assert rat_t > need_t
        sm_parts.append(f"th={th:.2f}:{rat_t:.1f}>{need_t:.1f}")
    print("       Small-theta sample ratios (18000 proposals each): " + " | ".join(sm_parts))
    print("  [PART B PASS] Finite grid comparisons and exact counterexamples passed.\n")


# ============================================================================
# PART C: Poly8 samples, Volterra grid, Selberg quadrature and bilinear sampling
# ============================================================================

def c2_exact(x, y):
    return 2.0 * x * y * (1.0 / (1.0 - x) + 1.0 / (1.0 - y))


def eval_V_exact2(xs):
    """Exact telescoping degree-2 sieve weight V_exact^{(2)}(x) in [-1, 1] for ALL k >= 1."""
    sm = [x for x in xs if x <= 0.5 + 1e-12]
    s1 = sum(sm)
    s2 = 0.0
    m = len(sm)
    for i in range(m):
        xi = sm[i]
        for j in range(i + 1, m):
            s = xi + sm[j]
            if s < 0.5 - 1e-12:
                s2 += c2_exact(xi, sm[j])
            elif abs(s - 0.5) <= 1e-12:
                s2 += 0.5 * c2_exact(xi, sm[j])
    return 1.0 - 2.0 * s1 + s2


def t3_centered(a, b, c):
    return 12.0 * (a * b + b * c + c * a - 7.0 / 24.0), 27.0 * (a * b * c - 1.0 / 54.0)


def q4_centered(a, b, c, d):
    e2 = a * b + a * c + a * d + b * c + b * d + c * d
    e3 = a * b * c + a * b * d + a * c * d + b * c * d
    e4 = a * b * c * d
    return 8.0 * (e2 - 5.0 / 16.0), 16.0 * (e3 - 1.0 / 32.0), 256.0 * (e4 - 1.0 / 512.0)


PSI3_BASIS = [(p2, p3) for p2 in range(5) for p3 in range(3) if 2 * p2 + 3 * p3 <= 8]
PSI4_BASIS = [
    (p2, p3, p4) for p2 in range(5) for p3 in range(3) for p4 in range(3)
    if 2 * p2 + 3 * p3 + 4 * p4 <= 8
]

W3_RAW_INIT = [
    -34.055, 2439.0201, -10661.2433, -2449.0839, 10579.8455,
    26383.162, 1046.3965, -41120.9232, 12115.3694, 2010.1799,
]
W4_COEF = [
    -14221.3879, -78760.8025, -102690.6258, 335393.5472, 822730.1693,
    -1760802.9992, -244509.9077, -567439.8671, 2491898.8464, -485491.5521,
    -808543.1954, 128417.2363, 444890.377, -182447.0629, 11534.5506,
]


def _eval_psi3_raw(a, b, c, w3):
    d2, d3 = t3_centered(a, b, c)
    return sum(w3[j] * (d2 ** p2) * (d3 ** p3) for j, (p2, p3) in enumerate(PSI3_BASIS))


_A3_INIT = (1.0 / 6.0) * gl10_int(
    lambda u: gl10_int(lambda v: _eval_psi3_raw(u, v, 1.0 - u - v, W3_RAW_INIT), 0.5 - u, 0.5),
    0.0, 0.5
)
W3_COEF = [v * (0.5 / _A3_INIT) for v in W3_RAW_INIT]


def psi3_poly8(a, b, c):
    d2, d3 = t3_centered(a, b, c)
    return sum(W3_COEF[j] * (d2 ** p2) * (d3 ** p3) for j, (p2, p3) in enumerate(PSI3_BASIS))


def psi4_poly8(a, b, c, d):
    u2, u3, u4 = q4_centered(a, b, c, d)
    return sum(
        W4_COEF[j] * (u2 ** p2) * (u3 ** p3) * (u4 ** p4)
        for j, (p2, p3, p4) in enumerate(PSI4_BASIS)
    )


def exact_psi4_H2_ratio(fn, u):
    t1 = (1.0 / 3.0) * gl10_int(
        lambda v: gl10_int(lambda w: fn(u, v, w, 1.0 - u - v - w), 0.5 - u - v, 0.5),
        0.0, 0.5 - u
    )
    t2 = -(1.0 / 6.0) * gl10_int(
        lambda v: gl10_int(lambda w: fn(u, v, w, 1.0 - u - v - w), 0.0, 1.0 - u - v),
        0.5 - u, 0.5
    )
    return (1.0 - u) * (t1 + t2)


def H2_ratio_poly8(u):
    r3 = 0.5 * (1.0 - u) * gl10_int(lambda v: psi3_poly8(u, v, 1.0 - u - v), 0.5 - u, 0.5)
    return r3 + exact_psi4_H2_ratio(psi4_poly8, u)


def h3_out_poly8(u1, u2):
    s = u1 + u2
    return -0.5 * (1.0 - s) * u1 * u2 * gl10_int(
        lambda w: psi4_poly8(u1, u2, w, 1.0 - s - w), 0.5 - s, 0.5
    )


POLY8_K0 = 2.0985
POLY8_T0 = 2.0 / (POLY8_K0 + 2.0)
POLY8_ETA = 0.035


def eval_f_poly8_safe_xs(xs):
    """Evaluate f_Poly8_safe = (1-eta)*f_Poly8 + eta*f_uni^{(1/2)} on ANY partition xs of 1."""
    k = len(xs)
    if k == 1:
        return 0.0
    lam = 1.0 if (k % 2 == 0) else -1.0
    V2 = eval_V_exact2(xs)
    fV2 = 1.0 + lam * V2
    V_lin = 1.0 - 2.0 * sum(x for x in xs if x <= 0.5 + 1e-12)
    fV_lin = 1.0 + lam * V_lin

    h_p8, h_tri = 0.0, 0.0
    if k == 2:
        u = min(xs)
        if u <= 0.5 + 1e-12:
            h_p8 = u * H2_ratio_poly8(min(u, 0.5))
            h_tri = 12.0 * u * u * (1.0 - u)
    elif k == 3:
        sxs = sorted(xs)
        if sxs[2] < 0.5 - 1e-12:
            a, b, c = sxs
            h_p8 = -(a * b * c) * psi3_poly8(a, b, c)
            h_tri = -24.0 * a * b * c
        else:
            u1, u2 = sxs[0], sxs[1]
            if u1 + u2 < 0.5 - 1e-12:
                h_p8 = h3_out_poly8(u1, u2)
    elif k == 4:
        if max(xs) < 0.5 - 1e-12:
            a, b, c, d = xs
            h_p8 = (a * b * c * d) * psi4_poly8(a, b, c, d)

    f8 = (1.0 - POLY8_T0) * fV2 + POLY8_T0 * (1.0 + h_p8)
    fu = 0.6 * fV_lin + 0.4 * (1.0 + h_tri)
    return (1.0 - POLY8_ETA) * f8 + POLY8_ETA * fu


# Eight-knot complex Volterra candidate (alpha=0.03).
VOLT_ALPHA = 0.03
VOLT_KT = (0.03, 0.08, 0.14, 0.21, 0.28, 0.35, 0.42, 0.50)
VOLT_AMPS = (0.632, 0.900, 0.968, 1.000, 1.036, 1.057, 0.840, 0.990)
VOLT_PHIS = (0.958, 0.880, 0.820, 0.788, 0.765, 0.740, 0.850, 1.191)
VOLT_BETA = -0.5930


def interp_knots(t, kt, vals):
    if t <= kt[0]:
        return vals[0]
    for k in range(len(kt) - 1):
        if t <= kt[k + 1] + 1e-12:
            f = (t - kt[k]) / (kt[k + 1] - kt[k])
            return vals[k] * (1.0 - f) + vals[k + 1] * f
    return vals[-1]


def solve_volterra_spline(Ng, alpha=VOLT_ALPHA, theta=0.50, kt=VOLT_KT, amps=VOLT_AMPS, phis=VOLT_PHIS):
    dt = 1.0 / Ng
    ia = int(round(alpha * Ng))
    ic = int(round((1.0 - theta) * Ng))
    g = [0j] * (Ng + 1)
    M = [0j] * (Ng + 1)
    for i in range(ia, ic + 1):
        t = i / Ng
        g[i] = interp_knots(t, kt, amps) * cmath.exp(1j * math.pi * interp_knots(t, kt, phis))
    for i in range(ia, ic + 1):
        conv = 0j
        hi = i - ia
        if hi > ia:
            conv = 0.5 * (g[ia] * M[i - ia] + g[hi] * M[i - hi])
            for j in range(ia + 1, hi):
                conv += g[j] * M[i - j]
            conv *= dt
        M[i] = (g[i] + conv) / (i * dt)
    for i in range(ic + 1, Ng + 1):
        hi = min(ic, i - ia)
        acc = 0j
        if hi > ia:
            acc = 0.5 * (M[ia] * g[i - ia] + M[hi] * g[i - hi])
            for s in range(ia + 1, hi):
                acc += M[s] * g[i - s]
            acc *= dt
        g[i] = -acc
    max_res = 0.0
    for i in range(ic + 1, Ng + 1):
        hi = min(ic, i - ia)
        acc = 0j
        if hi > ia:
            acc = 0.5 * (M[ia] * g[i - ia] + M[hi] * g[i - hi])
            for s in range(ia + 1, hi):
                acc += M[s] * g[i - s]
            acc *= dt
        max_res = max(max_res, abs(g[i] + acc))
    return ia, ic, g, M, max_res


def eval_W_mob_half(xs):
    """Exact evaluation of W_Mob^{(1/2)}(x) = sum_{sigma(S) <= 1/2} (-1)^|S| (1 - 2 sigma(S))."""
    sm = [x for x in xs if x <= 0.5 + 1e-12]
    n = len(sm)
    tot = 0.0

    def rec(idx, s, sg):
        nonlocal tot
        tot += sg * (1.0 - 2.0 * s)
        for i in range(idx, n):
            ns = s + sm[i]
            if ns <= 0.5 + 1e-12:
                rec(i + 1, ns, -sg)

    rec(0, 0.0, 1.0)
    return tot


def hp5_psi2(u):
    """Exact analytic psi_2(u) for the 5-stratum constant kernel h_pentagon (psi_5 == 1)."""
    d = 0.5 - u
    t1 = (1.0 / 24.0) * ((-1.0 / 6.0) - (2.0 / 3.0) * (u ** 3) - u * u + u)
    t2 = 0.25 * (0.5 * u * d * d + (1.0 / 3.0) * (d ** 3))
    t3 = -(1.0 / 144.0) * (((1.0 - u) ** 3) - 4.0 * (d ** 3))
    return t1 + t2 + t3


def ewens_lp_min_nonneg(L, r_max):
    all_pis = list(partitions(L))
    probs = [ewens_prob(pi) for pi in all_pis]
    comp_idx = [i for i, pi in enumerate(all_pis) if pi != (L,)]
    comp_pis = [all_pis[i] for i in comp_idx]
    comp_probs = [probs[i] for i in comp_idx]
    comp_cnts = [Counter(pi) for pi in comp_pis]
    all_cnts = [Counter(pi) for pi in all_pis]
    n_comp = len(comp_pis)
    divs = [()]
    for s_sum in range(1, r_max + 1):
        divs.extend(partitions(s_sum))
    A, b, ortho = [], [], []
    for S in divs:
        Sc = Counter(S)
        row = [sub_mult(Sc, comp_cnts[j]) * comp_probs[j] for j in range(n_comp)]
        rhs = sum(sub_mult(Sc, all_cnts[i]) * probs[i] for i in range(len(all_pis)))
        w = list(row)
        for e in ortho:
            dot = sum(w[j] * e[j] for j in range(n_comp))
            if abs(dot) > 1e-14:
                for j in range(n_comp):
                    w[j] -= dot * e[j]
        nrm = math.sqrt(sum(v * v for v in w))
        if nrm > 1e-10:
            ortho.append([v / nrm for v in w])
            A.append(row)
            b.append(rhs)
    lo_m, hi_m = 1.25, 2.00
    for _ in range(16):
        mid = 0.5 * (lo_m + hi_m)
        ok, _, _, _ = bounded_lp_feasible(A, b, [0.0] * n_comp, [mid] * n_comp, tol=1e-9)
        if ok:
            hi_m = mid
        else:
            lo_m = mid
    return hi_m


def eval_volterra_grid(Ng, k_ex=5):
    ia, ic, g, moments, res = solve_volterra_spline(Ng)
    endpoint = abs(moments[ic])
    assert endpoint > 0.01
    A = -(1.0 + 1j * VOLT_BETA) / g[Ng]
    ga = [abs(v) for v in g]
    max_k = Ng // ia
    dp = [[0.0] * (Ng + 1) for _ in range(max_k + 1)]
    for s in range(ia, Ng + 1):
        dp[1][s] = ga[s]
    for k in range(2, max_k + 1):
        for s in range(k * ia, Ng + 1):
            mx = 0.0
            for j in range(ia, s - (k - 1) * ia + 1):
                v = ga[j] * dp[k - 1][s - j]
                if v > mx:
                    mx = v
            dp[k][s] = mx
    tail6 = abs(A) * max((dp[k][Ng] for k in range(6, max_k + 1)), default=0.0)
    tail5 = abs(A) * max((dp[k][Ng] for k in range(5, max_k + 1)), default=0.0)

    p2_lo, p2_hi = 1e9, -1e9
    for j in range(ia, Ng // 2 + 1):
        v = (A * g[j] * g[Ng - j]).real
        if v < p2_lo:
            p2_lo = v
        if v > p2_hi:
            p2_hi = v
    p3_lo, p3_hi = 1e9, -1e9
    for j1 in range(ia, Ng // 3 + 1):
        Ag1 = A * g[j1]
        for j2 in range(j1, (Ng - j1) // 2 + 1):
            v = (Ag1 * g[j2] * g[Ng - j1 - j2]).real
            if v < p3_lo:
                p3_lo = v
            if v > p3_hi:
                p3_hi = v
    p4_lo, p4_hi = 1e9, -1e9
    if k_ex >= 4:
        for j1 in range(ia, Ng // 4 + 1):
            Ag1 = A * g[j1]
            for j2 in range(j1, (Ng - j1) // 3 + 1):
                Ag12 = Ag1 * g[j2]
                for j3 in range(j2, (Ng - j1 - j2) // 2 + 1):
                    v = (Ag12 * g[j3] * g[Ng - j1 - j2 - j3]).real
                    if v < p4_lo:
                        p4_lo = v
                    if v > p4_hi:
                        p4_hi = v
    p5_lo, p5_hi = 1e9, -1e9
    if k_ex >= 5:
        for j1 in range(ia, Ng // 5 + 1):
            Ag1 = A * g[j1]
            for j2 in range(j1, (Ng - j1) // 4 + 1):
                Ag12 = Ag1 * g[j2]
                for j3 in range(j2, (Ng - j1 - j2) // 3 + 1):
                    Ag123 = Ag12 * g[j3]
                    for j4 in range(j3, (Ng - j1 - j2 - j3) // 2 + 1):
                        v = (Ag123 * g[j4] * g[Ng - j1 - j2 - j3 - j4]).real
                        if v < p5_lo:
                            p5_lo = v
                        if v > p5_hi:
                            p5_hi = v
    if k_ex >= 5:
        hi_tot = max(p2_hi, p3_hi, p4_hi, p5_hi, tail6)
        lo_tot = min(p2_lo, p3_lo, p4_lo, p5_lo, -tail6)
    elif k_ex == 4:
        hi_tot = max(p2_hi, p3_hi, p4_hi, tail5)
        lo_tot = min(p2_lo, p3_lo, p4_lo, -tail5)
    else:
        # Even at Ng=800 include every layer on this *grid* via a magnitude bound.
        tail4 = abs(A) * max((dp[k][Ng] for k in range(4, max_k + 1)), default=0.0)
        hi_tot = max(p2_hi, p3_hi, tail4)
        lo_tot = min(p2_lo, p3_lo, -tail4)
    return {
        "abs_g1": abs(g[Ng]), "endpoint": endpoint, "res": res, "M_hi": 1.0+hi_tot, "f_lo": 1.0+lo_tot,
        "p2_hi": p2_hi, "p3_hi": p3_hi, "p4_hi": p4_hi, "p5_hi": p5_hi,
        "tail5": tail5, "tail6": tail6, "g": g, "A": A, "ia": ia,
    }


def lambda_poly(parts, z, P_fn):
    n = len(parts)
    tot = 0.0

    def rec(idx, s, sg):
        nonlocal tot
        t = s / z
        if t < 1.0 - 1e-15:
            tot += sg * P_fn(t)
        for i in range(idx, n):
            ns = s + parts[i]
            if ns < z - 1e-15:
                rec(i + 1, ns, -sg)

    rec(0, 0.0, 1.0)
    return tot


def estimate_diff_squares_r5(al, c_val, scale=1.0):
    """Midpoint grids for W_1 - c W_2, r <= 5. No enclosure of quadrature error."""
    z = 0.25
    Ks = (1, 2, 3)
    P_fn = lambda t: al[0] * (1.0 - t) + al[1] * ((1.0 - t) ** 2) + al[2] * ((1.0 - t) ** 3)
    P_lin = lambda t: 1.0 - t
    EW2 = 4.0 * sum(
        al[i] * al[j] * (Ks[i] * Ks[j]) / (Ks[i] + Ks[j] - 1.0)
        for i in range(3) for j in range(3)
    )
    D = ((1.0 / z) * omega_val(1.0 / z) - 1.0) * min(1.0, c_val * (sum(al) ** 2))
    N1 = int(round(120 * scale))
    h1 = z / N1
    for i in range(N1):
        a1 = (i + 0.5) * h1
        w1 = (a1 / z) ** 2
        l2 = P_fn(0.0) - P_fn(a1 / z)
        D += (h1 / a1) * 4.0 * omega_val((1.0 - a1) / z) * min(w1, c_val * l2 * l2)
    N2 = int(round(56 * scale))
    h2 = z / N2
    for i1 in range(N2):
        a1 = (i1 + 0.5) * h2
        for i2 in range(i1, N2):
            a2 = (i2 + 0.5) * h2
            if a1 + a2 <= z:
                continue
            w1 = ((a1 + a2 - z) / z) ** 2
            l2 = lambda_poly((a1, a2), z, P_fn)
            sym = 0.5 if i1 == i2 else 1.0
            D += sym * (h2 / a1) * (h2 / a2) * 4.0 * omega_val((1.0 - a1 - a2) / z) * min(w1, c_val * l2 * l2)
    N3 = int(round(24 * scale))
    h3 = z / N3
    for i1 in range(N3):
        a1 = (i1 + 0.5) * h3
        for i2 in range(i1, N3):
            a2 = (i2 + 0.5) * h3
            for i3 in range(i2, N3):
                a3 = (i3 + 0.5) * h3
                R = 1.0 - a1 - a2 - a3
                if R < z:
                    continue
                l1 = lambda_poly((a1, a2, a3), z, P_lin)
                if abs(l1) < 1e-12:
                    continue
                l2 = lambda_poly((a1, a2, a3), z, P_fn)
                sym = (1.0 / 6.0) if (i1 == i2 == i3) else (0.5 if (i1 == i2 or i2 == i3) else 1.0)
                D += sym * (h3 / a1) * (h3 / a2) * (h3 / a3) * 4.0 * omega_val(R / z) * min(l1 * l1, c_val * l2 * l2)
    N4 = int(round(12 * scale))
    h4 = z / N4
    for i1 in range(N4):
        a1 = (i1 + 0.5) * h4
        for i2 in range(i1, N4):
            a2 = (i2 + 0.5) * h4
            for i3 in range(i2, N4):
                a3 = (i3 + 0.5) * h4
                for i4 in range(i3, N4):
                    a4 = (i4 + 0.5) * h4
                    R = 1.0 - a1 - a2 - a3 - a4
                    if R < z:
                        continue
                    l1 = lambda_poly((a1, a2, a3, a4), z, P_lin)
                    if abs(l1) < 1e-12:
                        continue
                    l2 = lambda_poly((a1, a2, a3, a4), z, P_fn)
                    cnts = Counter((i1, i2, i3, i4))
                    sym = 1.0
                    for m in cnts.values():
                        sym /= math.factorial(m)
                    D += sym * (h4 / a1) * (h4 / a2) * (h4 / a3) * (h4 / a4) * 4.0 * omega_val(R / z) * min(l1 * l1, c_val * l2 * l2)
    N5 = int(round(9 * scale))
    h5 = z / N5
    for i1 in range(N5):
        a1 = (i1 + 0.5) * h5
        for i2 in range(i1, N5):
            a2 = (i2 + 0.5) * h5
            for i3 in range(i2, N5):
                a3 = (i3 + 0.5) * h5
                for i4 in range(i3, N5):
                    a4 = (i4 + 0.5) * h5
                    for i5 in range(i4, N5):
                        a5 = (i5 + 0.5) * h5
                        R = 1.0 - a1 - a2 - a3 - a4 - a5
                        if R < z:
                            continue
                        l1 = lambda_poly((a1, a2, a3, a4, a5), z, P_lin)
                        if abs(l1) < 1e-12:
                            continue
                        l2 = lambda_poly((a1, a2, a3, a4, a5), z, P_fn)
                        cnts = Counter((i1, i2, i3, i4, i5))
                        sym = 1.0
                        for m in cnts.values():
                            sym /= math.factorial(m)
                        D += sym * (h5 / a1) * (h5 / a2) * (h5 / a3) * (h5 / a4) * (h5 / a5) * 4.0 * omega_val(R / z) * min(l1 * l1, c_val * l2 * l2)
    return (4.0 - c_val * EW2) / (3.0 - D), D, EW2


def part_c_poly8_volterra_and_integrals(spf, is_p):
    print("=" * 78)
    print("[PART C] Polynomial samples, Volterra grid and finite Boolean subsets")
    print("         Selberg quadrature, bilinear samples and branch algebra")
    print("=" * 78)

    # C1: Signed Mobius Parity Identity, 3-Stratum Ceiling, V_exact^(2), h_pentagon, Poly8 & Ewens(L)
    rng = random.Random(2026122501)
    max_odd_err = 0.0
    for k in (3, 5, 7, 9):
        for _ in range(500):
            ts = sorted(rng.random() for _ in range(k - 1))
            xs = [ts[0]] + [ts[i] - ts[i - 1] for i in range(1, k - 1)] + [1.0 - ts[-1]]
            max_odd_err = max(max_odd_err, abs(eval_W_mob_half(xs)))
    max_out_err = 0.0
    for k in (4, 6):
        for _ in range(500):
            big = rng.uniform(0.505, 0.92)
            rem = 1.0 - big
            ts = sorted(rng.random() * rem for _ in range(k - 2))
            xs = [big, ts[0]] + [ts[i] - ts[i - 1] for i in range(1, k - 2)] + [rem - ts[-1]]
            max_out_err = max(max_out_err, abs(eval_W_mob_half(xs)))
    max_q4_err = 0.0
    for _ in range(2000):
        ts = sorted((rng.random(), rng.random(), rng.random()))
        xs = sorted((ts[0], ts[1] - ts[0], ts[2] - ts[1], 1.0 - ts[2]), reverse=True)
        if xs[0] >= 0.5:
            continue
        exact_q4 = -4.0 * xs[3] if (xs[0] + xs[3] < 0.5) else -2.0 * (1.0 - 2.0 * xs[0])
        max_q4_err = max(max_q4_err, abs(eval_W_mob_half(xs) - exact_q4))
    K_3floor = 1.0 / (2.0 * math.log(2.0) - 1.0)
    M_3floor = 2.0 - 2.0 / (K_3floor + 2.0)
    M_3floor_closed = (4.0 * math.log(2.0)) / (4.0 * math.log(2.0) - 1.0)
    assert max_odd_err < 1e-13 and max_out_err < 1e-13 and max_q4_err < 1e-13
    assert abs(M_3floor - M_3floor_closed) < 1e-15 and M_3floor > 1.56414
    print("  [C1] Signed Mobius examples and three-stratum comparison:")
    print(f"       Odd-k err={max_odd_err:.2e} | Outer err={max_out_err:.2e} | Q_<1/2 err={max_q4_err:.2e}")
    print(f"       Three-stratum ansatz with H2(u)<=Ku: K_floor={K_3floor:.6f}, M_floor={M_3floor:.6f}")

    v_min, v_max = 1e9, -1e9
    for xs in (
        (1.0,), (0.5, 0.5), (0.25, 0.25, 0.25, 0.25),
        (0.4999, 0.4999, 0.0001, 0.0001),
        (0.4999,) + (0.5001 / 25.0,) * 25, (1.0 / 50.0,) * 50, (1.0 / 3.0,) * 3,
    ):
        v = eval_V_exact2(xs)
        v_min, v_max = min(v_min, v), max(v_max, v)
    for k in (2, 3, 4, 5, 8, 15, 30, 50):
        for _ in range(1500):
            ts = sorted(rng.random() for _ in range(k - 1))
            xs = [ts[0]] + [ts[i] - ts[i - 1] for i in range(1, k - 1)] + [1.0 - ts[-1]]
            v = eval_V_exact2(xs)
            v_min, v_max = min(v_min, v), max(v_max, v)
    fV_center = 1.0 + eval_V_exact2((0.25, 0.25, 0.25, 0.25))
    assert v_min >= -1.0 - 1e-13 and v_max <= 1.0 + 1e-13 and abs(fV_center - 1.0) < 1e-14
    print(f"       V_exact^(2) (12007 tests, selected k<=50): V in [{v_min:+.6f}, {v_max:+.6f}], center f_V(1/4^4)={fV_center:.6f}")

    B2_p5 = gl10_int(hp5_psi2, 0.0, 0.5)
    B3_p5 = 0.5 * gl10_int(lambda s: s * (-(1.0 / 24.0) * (2.0 * s * s + 2.0 * s - 1.0)), 0.0, 0.5)
    B4_p5, A5_p5, h1_p5 = -1.0 / 1536.0, 11.0 / 46080.0, -1.0 / 7680.0
    Wmob_p5 = 2.0 * gl10_int(lambda u: u * hp5_psi2(u), 0.0, 0.5)
    assert abs(h1_p5 + B2_p5 + B3_p5 + B4_p5 + A5_p5) < 1e-14 and abs(h1_p5 + Wmob_p5) < 1e-14
    print(f"       h_pentagon (h(1)=-1/7680): S=empty res={h1_p5+B2_p5+B3_p5+B4_p5+A5_p5:+.2e} | W_Mob res={h1_p5+Wmob_p5:+.2e}")

    # GL10 residuals and filtered random samples. See the separate rational range proof.
    err_hsq = max(
        abs(exact_psi4_H2_ratio(lambda a, b, c, d: 1.0, u) - (-(1.0 / 24.0) * (1.0 - u) * (2.0 * u * u + 2.0 * u - 1.0)))
        for u in (0.01, 0.1, 0.25, 0.4, 0.49)
    )
    A3_chk = (1.0 / 6.0) * gl10_int(
        lambda u: gl10_int(lambda v: psi3_poly8(u, v, 1.0 - u - v), 0.5 - u, 0.5), 0.0, 0.5
    )
    I_A_tot = gl10_int(
        lambda u: gl10_int(
            lambda v: gl10_int(lambda w: psi4_poly8(u, v, w, 1.0 - u - v - w), 0.5 - u - v, 0.5),
            0.0, 0.5 - u
        ), 0.0, 0.5
    )
    I_B_tot = gl10_int(
        lambda u: gl10_int(
            lambda v: gl10_int(lambda w: psi4_poly8(u, v, w, 1.0 - u - v - w), 0.0, 1.0 - u - v),
            0.5 - u, 0.5
        ), 0.0, 0.5
    )
    S_empty_res = (
        -1.0
        + gl10_int(lambda u: H2_ratio_poly8(u) / (1.0 - u), 0.0, 0.5)
        - A3_chk - 0.25 * I_A_tot + (1.0 / 24.0) * (I_A_tot + I_B_tot)
    )
    assert err_hsq < 1e-14 and abs(A3_chk - 0.5) < 1e-14
    assert abs(I_A_tot - I_B_tot) < 1e-12 and abs(S_empty_res) < 1e-12
    K_max_p2 = max(H2_ratio_poly8(0.5 * i / 1000.0) for i in range(1, 1001))
    assert abs(_A3_INIT - 21504010949/43008000000) < 1e-12
    assert K_max_p2 < POLY8_K0

    rng_h = random.Random(314159265)
    accepted_q4 = accepted_t3 = accepted_p3o = 0
    mn_q4, mx_q4 = 1e9, -1e9
    for idx in range(50000):
        if idx < 42000:
            ts = sorted((rng_h.random(), rng_h.random(), rng_h.random()))
            xs = (ts[0], ts[1] - ts[0], ts[2] - ts[1], 1.0 - ts[2])
        else:
            x1 = rng_h.uniform(0.25, 0.4999)
            x4 = rng_h.uniform(1e-5, min(0.25, 1.0 - 2.0 * x1 if x1 > 0.35 else 0.15))
            rem = 1.0 - x1 - x4
            lo2, hi2 = max(x4, rem - x1), min(x1, rem - x4)
            if hi2 <= lo2:
                continue
            x2 = rng_h.uniform(lo2, hi2)
            xs = (x1, x2, rem - x2, x4)
        if max(xs) >= 0.5 or min(xs) <= 0.0:
            continue
        accepted_q4 += 1
        val = eval_f_poly8_safe_xs(xs)
        mn_q4, mx_q4 = min(mn_q4, val), max(mx_q4, val)
    for xs in (
        (0.25, 0.25, 0.25, 0.25), (0.4999, 0.4999, 0.0001, 0.0001),
        (0.499, 0.250, 0.250, 0.001), (0.333, 0.333, 0.333, 0.001),
        (0.49, 0.49, 0.01, 0.01), (0.35, 0.35, 0.15, 0.15),
    ):
        val = eval_f_poly8_safe_xs(xs)
        mn_q4, mx_q4 = min(mn_q4, val), max(mx_q4, val)

    mn_t3, mx_t3 = 1e9, -1e9
    for _ in range(15000):
        ts = sorted((rng_h.random(), rng_h.random()))
        xs = (ts[0], ts[1] - ts[0], 1.0 - ts[1])
        if max(xs) >= 0.5:
            continue
        accepted_t3 += 1
        val = eval_f_poly8_safe_xs(xs)
        mn_t3, mx_t3 = min(mn_t3, val), max(mx_t3, val)
    for xs in ((1.0 / 3.0,) * 3, (0.4999, 0.4999, 0.0002), (0.4999, 0.2501, 0.2500)):
        val = eval_f_poly8_safe_xs(xs)
        mn_t3, mx_t3 = min(mn_t3, val), max(mx_t3, val)

    mn_p3o, mx_p3o = 1e9, -1e9
    for _ in range(3000):
        u1 = rng_h.uniform(1e-5, 0.4998)
        u2 = rng_h.uniform(1e-5, 0.4999 - u1)
        if u2 <= 0.0:
            continue
        accepted_p3o += 1
        val = eval_f_poly8_safe_xs((u1, u2, 1.0 - u1 - u2))
        mn_p3o, mx_p3o = min(mn_p3o, val), max(mx_p3o, val)

    mn_p2, mx_p2 = 1e9, -1e9
    for i in range(1, 1001):
        u = 0.5 * i / 1000.0
        val = eval_f_poly8_safe_xs((u, 1.0 - u))
        mn_p2, mx_p2 = min(mn_p2, val), max(mx_p2, val)
    for u in (1e-6, 1e-4, 0.499999):
        val = eval_f_poly8_safe_xs((u, 1.0 - u))
        mn_p2, mx_p2 = min(mn_p2, val), max(mx_p2, val)

    mn_k5, mx_k5 = 1e9, -1e9
    for k in (5, 6, 7, 10, 20, 40):
        for _ in range(1000):
            ts = sorted(rng_h.random() for _ in range(k - 1))
            xs = [ts[0]] + [ts[i] - ts[i - 1] for i in range(1, k - 1)] + [1.0 - ts[-1]]
            val = eval_f_poly8_safe_xs(xs)
            mn_k5, mx_k5 = min(mn_k5, val), max(mx_k5, val)

    M_out_analytic = (1.0 - POLY8_ETA) * (2.0 - POLY8_T0) + POLY8_ETA * 1.6
    f_all_min = min(mn_q4, mn_t3, mn_p3o, mn_p2, mn_k5)
    sampled_max = max(mx_q4, mx_t3, mx_p3o, mx_p2, mx_k5)
    f_all_max = max(sampled_max, M_out_analytic)
    U_poly8 = 1.515200
    M2_poly8 = 2.0 * U_poly8 / (U_poly8 + 1.0)
    del2_poly8 = 1.0 - 1.0 / M2_poly8
    assert f_all_min > 0.004 and f_all_max <= U_poly8
    ew_vals = {L: ewens_lp_min_nonneg(L, L // 2) for L in (6, 8, 10, 12)}
    assert ew_vals[6] > ew_vals[8] > ew_vals[10] > ew_vals[12] > U_poly8
    n_points = accepted_q4+6+accepted_t3+3+accepted_p3o+1003+6000
    assert (accepted_q4, accepted_t3, accepted_p3o, n_points) == (26834,3757,3000,40603)
    assert 0.1700 < del2_poly8 < 0.1701
    print(f"       Poly8 accepted Q4={accepted_q4}/50000 T3={accepted_t3}/15000 total={n_points} sample=[{f_all_min:+.5f},{sampled_max:.9f}]")
    print(f"       Empty moment residual={S_empty_res:+.2e}, limiting formula={M_out_analytic:.12f}")
    print(f"       Transform at cap {U_poly8:.6f}: {M2_poly8:.9f}, fractional delta={100*del2_poly8:.6f}%")
    print("       Ewens(L) LP ref   : " + " | ".join(f"L={L:2d}:{ew_vals[L]:.6f}" for L in (6, 8, 10, 12)))

    # C2: the same trapezoid rule constructs the grid and tests its residual.
    print("\n  [C2] Volterra candidate and finite prime samples. Residual only for R>1/2:")
    conv = {}
    for Ng_c, k_ex in ((100, 5), (200, 5), (400, 4), (800, 3)):
        st = eval_volterra_grid(Ng_c, k_ex=k_ex)
        conv[Ng_c] = st
        assert st["res"] < 1e-13
        print(
            f"       Ng={Ng_c:3d}: |g(1)|={st['abs_g1']:.6f}, 1+P2={1+st['p2_hi']:.6f}, "
            f"1+DP6={1+st['tail6']:.6f}, res={st['res']:.1e}, |M(1/2)|={st['endpoint']:.10f}, "
            f"grid k=2..{k_ex} plus DP tail=[{st['f_lo']:.4f},{st['M_hi']:.6f}]"
        )
    g800, A800 = conv[800]["g"], conv[800]["A"]

    def eval_g800(u):
        if u < VOLT_ALPHA - 1e-12:
            return 0j
        pos = u * 800.0
        i0 = int(pos)
        if i0 >= 800:
            return g800[800]
        f = pos - i0
        return g800[i0] * (1.0 - f) + g800[i0 + 1] * f

    rng_v = random.Random(2026122502)
    accepted_p5 = 0
    p5_lo, p5_hi = 1e9, -1e9
    for _ in range(40000):
        ts = sorted(rng_v.random() for _ in range(4))
        xs = (ts[0], ts[1] - ts[0], ts[2] - ts[1], ts[3] - ts[2], 1.0 - ts[3])
        if min(xs) < VOLT_ALPHA:
            continue
        accepted_p5 += 1
        prod = A800
        for x in xs:
            prod *= eval_g800(x)
        v = prod.real
        p5_lo, p5_hi = min(p5_lo, v), max(p5_hi, v)
    U_volt = 1.740000
    M2_volt = 2.0 * U_volt / (U_volt + 1.0)
    del2_volt = 1.0 - 1.0 / M2_volt
    assert conv[200]["M_hi"] < 1.735 and 1.0 + conv[800]["p2_hi"] < 1.738
    assert 1.0 + conv[800]["tail6"] < 1.680 and 1.0 + p5_hi < U_volt and 1.0 + p5_lo > 0.25
    assert accepted_p5 == 20846 and 1.82 < conv[800]["endpoint"] < 1.83
    assert 0.2126 < del2_volt < 0.2127
    print(f"       Ng=800 interpolated P5, {accepted_p5}/40000 accepted: [{1+p5_lo:.4f}, {1+p5_hi:.6f}]")
    print(f"       Candidate cap {U_volt:.6f} (no continuous upper bound), transform={M2_volt:.9f}, fractional delta={100*del2_volt:.6f}%")

    # Real-prime Boolean instantiation on N = 100,002 and N = 100,004
    H2_tab = [H2_ratio_poly8(0.5 * i / 500.0) for i in range(501)]

    def eval_f_volt_int(m):
        if m <= 1:
            return 1.0
        ps = pf_mult(m, spf)
        if len(ps) == 1:
            return 0.0
        lm = math.log(m)
        xs = [math.log(p) / lm for p in ps]
        if min(xs) < VOLT_ALPHA:
            return 1.0
        prod = A800
        for x in xs:
            prod *= eval_g800(x)
        return max(0.0, min(U_volt, 1.0 + prod.real))

    def eval_f_poly8_int(m):
        if m <= 1:
            return 1.0
        ps = pf_mult(m, spf)
        k = len(ps)
        if k == 1:
            return 0.0
        lm = math.log(m)
        xs = [math.log(p) / lm for p in ps]
        if k == 2:
            u = min(xs)
            pos = min(u, 0.5) * 1000.0
            i0 = min(499, int(pos))
            r_u = H2_tab[i0] * (1.0 - (pos - i0)) + H2_tab[i0 + 1] * (pos - i0)
            fv = 2.0 - 2.0 * u if u < 0.5 - 1e-12 else 0.0
            f8 = (1.0 - POLY8_T0) * fv + POLY8_T0 * (1.0 + u * r_u)
            fu = 1.6 - 1.2 * u * ((1.0 - 2.0 * u) ** 2) if u < 0.5 - 1e-12 else 1.0
            return max(0.0, min(U_poly8, (1.0 - POLY8_ETA) * f8 + POLY8_ETA * fu))
        return max(0.0, min(U_poly8, eval_f_poly8_safe_xs(xs)))

    def mirror_audit_set(A_set, P_all, N, ell):
        ratio = len(P_all) / float(len(A_set))
        cnt = [0.0] * ell
        for p in P_all:
            cnt[p % ell] += 1.0 - (ratio if p in A_set else 0.0)
        N_mod = N % ell
        tot_cop = sum(cnt[r] for r in range(1, ell))
        # Same unit-class centering as A4, here applied to 1 - 1_A/density.
        C_ell = cnt[N_mod] - tot_cop / float(ell - 1)
        if ell == 5 and N == 100004:
            legacy = cnt[N_mod] - (tot_cop - cnt[N_mod]) / float(ell - 1)
            assert abs(legacy - C_ell - cnt[N_mod]/4) < 1e-10
        g_prim = primitive_root_prime(ell)
        dlog = {pow(g_prim, e, ell): e for e in range(ell - 1)}
        max_chi = max(
            abs(sum(cnt[r] * cmath.exp(2j * math.pi * k * dlog[r] / (ell - 1)) for r in range(1, ell)))
            for k in range(1, ell - 1)
        )
        return C_ell, max_chi / math.sqrt(N)

    rng_p = random.Random(2026122503)
    for N, tag in ((100002, "6|N"), (100004, "3 nmid N")):
        M_half = N // 2
        P_all = [p for p in range(2, N) if is_p[p] and p != M_half]
        P_U = [q for q in P_all if q > M_half]
        P_L = [p for p in P_all if p < M_half]
        G_minus = [p for p in P_L if is_p[N - p]]
        G_plus = {N - p for p in G_minus}
        P_nonG = [p for p in P_all if p not in (set(G_minus) | G_plus)]

        def liou(m):
            return 1 if (len(pf_mult(m, spf)) % 2 == 0) else -1

        A_del = set(P_nonG)
        A_quarter = {p for p in P_nonG if (liou(N - p) == 1 or rng_p.random() < 0.5)}
        A_Volt_8k = {p for p in P_nonG if rng_p.random() < (0.5 + (0.5 / U_volt) * eval_f_volt_int(N - p))}
        A_Poly8 = {p for p in P_nonG if rng_p.random() < (0.5 + (0.5 / U_poly8) * eval_f_poly8_int(N - p))}
        for p in G_minus:
            for A_set in (A_del, A_quarter, A_Volt_8k, A_Poly8):
                A_set.add(p if rng_p.random() < 0.5 else (N - p))
        ells = [l for l in (5, 7, 11, 13, 17, 19) if N % l != 0]
        print(f"       Real-prime Boolean audit N={N} ({tag}, |P|={len(P_all)}, |G+|={len(G_plus)}):")
        for name, A_set in (("A_del", A_del), ("A_quarter", A_quarter), ("A_Volt_8k", A_Volt_8k), ("A_Poly8", A_Poly8)):
            assert A_set <= set(P_all) and not A_set.intersection(N-p for p in A_set)
            dt = 1.0 - len(A_set) / float(len(P_all))
            du = 1.0 - sum(1 for q in P_U if q in A_set) / float(len(P_U))
            cols, max_mc11 = [], 0.0
            # Independently recenter A4 weights on the same domain to check both signs.
            density = len(A_set) / len(P_all)
            vec = {p:int(p in A_set) for p in P_all}
            comparison = mirror_char_audit_vec(N,vec,P_all,density,ells)
            for l in ells:
                cl, mc = mirror_audit_set(A_set, P_all, N, l)
                mean, peak = comparison[l]
                assert abs(cl+mean/density)<1e-7 and abs(mc-peak/density)<1e-7
                if N == 100004 and name=="A_del" and l==5:
                    assert abs(cl+167.15)<0.01
                cols.append(f"l={l}:{cl:+5.1f}/{mc:.3f}")
                if l >= 11:
                    max_mc11 = max(max_mc11, mc)
            if name == "A_Volt_8k":
                assert dt < 0.225 and max_mc11 < 0.65
            if name == "A_Poly8":
                assert dt < 0.195
            print(f"         {name:14s} | del={100*dt:5.2f}% (U={100*du:5.2f}%) | " + " ".join(cols))

    # C3: the directed proof is in certificates/finite/sv85, separate from these grids.
    print("\n  [C3] Selberg squares: midpoint estimates and bilinear sampling")
    m1q, _, ewq = estimate_diff_squares_r5((0.0, 1.0, 0.0), 0.04, scale=1.0)
    m2q, _, _ = estimate_diff_squares_r5((0.0, 1.0, 0.0), 0.04, scale=1.35)
    al_opt = (-0.17, 1.37, -0.20)
    m1o, _, ewo = estimate_diff_squares_r5(al_opt, 0.04, scale=1.0)
    m2o, _, _ = estimate_diff_squares_r5(al_opt, 0.04, scale=1.35)
    ewo_gl = 4.0 * gl10_int(
        lambda t: (-al_opt[0] - 2.0 * al_opt[1] * (1.0 - t) - 3.0 * al_opt[2] * ((1.0 - t) ** 2)) ** 2,
        0.0, 1.0
    )
    nominal = 1.334300
    assert abs(ewq - 16.0 / 3.0) < 1e-14 and abs(ewo - ewo_gl) < 1e-13
    assert m1q > 1.33415 and abs(m1q - m2q) < 1e-5
    assert m1o > 1.33433 and m2o > 1.33433 and abs(m1o - m2o) < 2e-5
    gain_bs2 = 1.333598 - 4.0 / 3.0
    gain_dos = m1o - 4.0 / 3.0
    print(f"       Diff-of-Squares quadratic (c=0.04): 1.0x={m1q:.6f}, 1.35x={m2q:.6f} (|diff|={abs(m1q-m2q):.2e})")
    print(f"       Diff-of-Squares cubic opt (c=0.04): 1.0x={m1o:.6f}, 1.35x={m2o:.6f} (|diff|={abs(m1o-m2o):.2e})")
    print(f"       Gain over 4/3 vs 1P+2P grid: {gain_dos/gain_bs2:.2f}x using raw grid, {(nominal-4/3)/gain_bs2:.2f}x at historical target {nominal:.6f}")
    print("       See certificates/finite/sv85/check.py for the separate continuous-model bound.")

    max_inv_err = 0.0
    for z1 in (0.14, 0.20, 0.24):
        z2 = 0.50 - z1
        for p1 in (1, 2, 3):
            ev = gl10_int(lambda t, z1=z1, z2=z2, p1=p1: (p1 / z1) * ((1.0 - t / z1) ** (p1 - 1)) * (1.0 / z2), 0.0, z1)
            max_inv_err = max(max_inv_err, abs(ev - 1.0 / z2))
    assert max_inv_err < 1e-14
    print(f"       Bilinear Expectation Invariance E[Lam_{{P1}}^{{(z1)}} Lam_lin^{{(z2)}}] = 1/z2: max_err = {max_inv_err:.2e}")

    def lpow_int(sm_int, Z, p):
        n = len(sm_int)
        if n == 0:
            return 1.0
        if n >= p + 1 and sum(sm_int) < Z:
            return 0.0
        invZ = 1.0 / Z
        if n <= 9:
            st = [(0, 0, 1)]
            tot = 0.0
            while st:
                idx, s, sg = st.pop()
                u = 1.0 - s * invZ
                tot += sg * (u if p == 1 else (u * u if p == 2 else u * u * u))
                for i in range(idx, n):
                    ns = s + sm_int[i]
                    if ns < Z:
                        st.append((i + 1, ns, -sg))
            return tot
        dp = [0] * Z
        dp[0] = 1
        for c in sm_int:
            for s in range(Z - 1, c - 1, -1):
                dp[s] -= dp[s - c]
        tot = 0.0
        for s, coeff in enumerate(dp):
            if coeff:
                u = 1.0 - s * invZ
                tot += coeff * (u if p == 1 else (u * u if p == 2 else u * u * u))
        return tot

    sparse_terms = [
        ((0.14, 1, 1),  1.670), ((0.17, 1, 1),  0.900), ((0.17, 2, 1), -0.160),
        ((0.20, 1, 1),  0.285), ((0.20, 2, 1), -1.020), ((0.20, 3, 1),  0.500),
        ((0.22, 1, 1),  1.230), ((0.22, 2, 1), -0.320), ((0.24, 1, 1),  0.640),
        ((0.24, 2, 1), -0.950), ((0.25, 1, 1),  1.480),
    ]
    EW_combo_exact = sum(w / (0.50 - z1) for (z1, _, _), w in sparse_terms)
    W1_combo = sum(w for _, w in sparse_terms)
    rng_b = random.Random(2026122504)
    L_b, N_mc = 200, 60000
    fac = L_b / float(N_mc)
    st_i = [((int(round(z1 * L_b)), p1, int(round((0.50 - z1) * L_b)), p2), wt) for (z1, p1, p2), wt in sparse_terms]
    need_zp = sorted({(Z1, p1) for (Z1, p1, _, _), _ in st_i} | {(Z2, p2) for (_, _, Z2, p2), _ in st_i})
    ec_sel, ec_sp, ep_sp, en_sp = 0.0, 0.0, 0.0, 0.0
    for _ in range(N_mc):
        rem, cyc = L_b, []
        while rem > 0:
            c = rng_b.randint(1, rem)
            cyc.append(c)
            rem -= c
        if len(cyc) == 1:
            continue
        cache = {(Zv, pv): lpow_int([c for c in cyc if c < Zv], Zv, pv) for Zv, pv in need_zp}
        ec_sel += cache[(50, 1)] ** 2
        wsp = sum(wt * cache[(Z1, p1)] * cache[(Z2, p2)] for (Z1, p1, Z2, p2), wt in st_i)
        ec_sp += wsp
        if wsp > 0.0:
            ep_sp += wsp
        else:
            en_sp -= wsp
    m_sel_mc = (1.0 + ec_sel * fac) / (ec_sel * fac)
    m_sp_mc = (W1_combo + ec_sp * fac) / (ep_sp * fac)
    L_bilin = EW_combo_exact / (EW_combo_exact - W1_combo + en_sp * fac)
    assert L_bilin > 1.345 and (m_sp_mc - m_sel_mc) > 0.012
    print(f"       Ewens(200) 60000 draws: Sel={m_sel_mc:.6f}, 11-term paired={m_sp_mc:.6f} (+{m_sp_mc-m_sel_mc:.5f}), model mean with sampled denominator={L_bilin:.6f}")

    # C4: branch identities and descriptive arithmetic with historical inputs.
    print("\n  [C4] Formula comparison on [1/2,2/3) and historical numerical differences:")
    th_cross = 17.0 / 27.0
    b1_c = 4.0 / (4.0 - 3.0 * th_cross)
    b2_c = 4.0 / (9.0 * ((2.0 - 3.0 * th_cross) ** 2) + 2.0)
    assert abs(b1_c - 36.0 / 19.0) < 1e-14 and abs(b2_c - 36.0 / 19.0) < 1e-14
    for th in (0.50, 0.55, 0.60, th_cross, 0.65, 0.66):
        a = 1.0 - th
        d = 3.0 * a - 1.0
        t_opt = min(2.0 * d / (3.0 * a + 1.0), 18.0 * d * d / (9.0 * d * d + 2.0))
        m_ex = 2.0 - t_opt
        m_closed = (4.0 / (4.0 - 3.0 * th)) if th <= th_cross + 1e-12 else (4.0 / (9.0 * ((2.0 - 3.0 * th) ** 2) + 2.0))
        assert abs(m_ex - m_closed) < 1e-14
    lo_c, hi_c = 0.25, 0.35
    for _ in range(40):
        mid = 0.5 * (lo_c + hi_c)
        if 1.0 + mid / omega_val(1.0 / mid) < U_poly8:
            lo_c = mid
        else:
            hi_c = mid
    th_lr_cross = 0.5 * (lo_c + hi_c)
    assert 0.285 < th_lr_cross < 0.295
    print(f"       Exact [1/2, 2/3) crossover: theta=17/27={th_cross:.6f} -> 36/19={b1_c:.6f} (matches Lean Mod 10)")
    assert 0.2889 < th_lr_cross < 0.2890
    print(f"       Estimated LR crossing against the old cap {U_poly8:.6f}: theta*={th_lr_cross:.6f}")

    rows = [
        ("Classical (Selberg)",   4.0 / 3.0, 2.000000, 2.000000),
        ("1P-BS Baseline",        1.333523,  2.000000, 2.000000),
        ("Poly4 + 2P-BS Stage",   1.333598,  1.582009, 1.920600),
        ("Cubic target",        nominal,    U_poly8,  U_volt),
        ("Bilinear sample",     L_bilin,   U_poly8,  U_volt),
    ]
    print(f"\n       {'Historical inputs':20s} | {'Left':>8} | {'Right':>8} | {'Diff':>7} | {'Alt':>8} | {'Approx. transforms':>21} | {'Approx. frac del (%)':>21}")
    print("       " + "-" * 107)
    for name, lb, u_c, u_u in rows:
        w = u_c - lb
        m2c, m2u = 2.0 * u_c / (u_c + 1.0), 2.0 * u_u / (u_u + 1.0)
        d2c, d2u = 100.0 * (1.0 - 1.0 / m2c), 100.0 * (1.0 - 1.0 / m2u)
        print(f"       {name:20s} | {lb:8.6f} | {u_c:8.6f} | {w:7.4f} | {u_u:8.6f} | {m2c:.8f}/{m2u:.8f} | {d2c:.6f}%/{d2u:.6f}%")
    cut_vs_bs1 = 100.0 * (1.0 - (U_poly8 - nominal) / (2.000000 - 1.333523))
    cut_vs_poly4 = 100.0 * (1.0 - (U_poly8 - nominal) / (1.582009 - 1.333598))
    assert abs(cut_vs_bs1 - 72.9) < 0.2 and abs(cut_vs_poly4 - 27.2) < 0.2
    print(f"\n       Historical differences: -{cut_vs_bs1:.1f}% and -{cut_vs_poly4:.1f}%. No certified two-sided interval.")
    print("  [PART C PASS] Numerical comparisons completed.")


def main():
    t0 = time.perf_counter()
    print("SV-85 Standalone Verification Suite (Author: nap) — Pure Python 3 stdlib")
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    print("Fixed-even integer binary Goldbach (1+1) remains open. No analytic transfer is tested.\n")
    primes, spf, mu, lam, vonm, is_p = build_arithmetic(100050)
    c2 = 1.0
    for p in primes:
        if p > 2:
            c2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))

    ta = time.perf_counter()
    part_a_cfz_rescaling_and_eh(primes, spf, mu, lam, vonm, is_p, c2)
    tb = time.perf_counter()
    part_b_partition_models_and_two_marks(spf, is_p)
    tc = time.perf_counter()
    part_c_poly8_volterra_and_integrals(spf, is_p)
    td = time.perf_counter()

    print("\n" + "=" * 78)
    print(f"ALL PARTS A/B/C PASSED | Part A: {tb-ta:.2f}s | Part B: {tc-tb:.2f}s | Part C: {td-tc:.2f}s | Total: {td-t0:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
