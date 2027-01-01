"""SV-124 Atom I (Dirichlet-GRH & Multiplicative Enemies) vs. M5 Centered Variance.

Author: nap
Pure Python 3 stdlib, deterministic, offline, Zero-PII, zero timing assertions.
Run: py -3 -E -S -B -X utf8 verify.py
"""
from fractions import Fraction
from math import cos, fsum, gcd, isqrt, log, pi, sin, sqrt, sumprod
import hashlib


# ---------------------------------------------------------------------------
# 1. Arithmetic Sieve & Number-Theoretic Helpers (up to 40,000)
# ---------------------------------------------------------------------------
def build_sieve(limit):
    lpf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if lpf[p] == p:
            for k in range(p * p, limit + 1, p):
                if lpf[k] == k:
                    lpf[k] = p
    mu = [0] * (limit + 1)
    liouv = [0] * (limit + 1)
    tot = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    von = [0.0] * (limit + 1)
    mu[1] = liouv[1] = tot[1] = 1
    for n in range(2, limit + 1):
        p = lpf[n]
        q = n // p
        liouv[n] = -liouv[q]
        if q % p == 0:
            mu[n] = 0
            tot[n] = tot[q] * p
            omega[n] = omega[q]
        else:
            mu[n] = -mu[q]
            tot[n] = tot[q] * (p - 1)
            omega[n] = omega[q] + 1
    primes = [p for p in range(2, limit + 1) if lpf[p] == p]
    pset = frozenset(primes)
    for p in primes:
        lp = log(p)
        pk = p
        while pk <= limit:
            von[pk] = lp
            pk *= p
    return lpf, mu, liouv, tot, omega, von, primes, pset


LIMIT = 40000
LPF, MU, LIOUV, TOT, OMEGA, VON, PRIMES, PSET = build_sieve(LIMIT)

_LEG_TAB = {}


def leg_table(p):
    tab = _LEG_TAB.get(p)
    if tab is None:
        tab = [-1] * p
        tab[0] = 0
        for x in range(1, (p + 1) // 2):
            tab[(x * x) % p] = 1
        _LEG_TAB[p] = tab
    return tab


def leg(a, p):
    return leg_table(p)[a % p]


def chi_neg4(n):
    return 0 if (n & 1) == 0 else (1 if (n & 3) == 1 else -1)


def find_prim_root(p):
    order = p - 1
    factors = set()
    x = order
    while x > 1:
        f = LPF[x]
        factors.add(f)
        x //= f
    for g in range(2, p):
        if all(pow(g, order // f, p) != 1 for f in factors):
            return g
    raise RuntimeError(f"no primitive root for {p}")


def det_sign(p, seed=777):
    h = hashlib.sha256(f"hostile-audit:{seed}:{p}".encode("ascii")).digest()
    return 1 if (h[0] & 1) else -1


def build_atom1_triples(N, E_list, z=2):
    triples = []
    for E in E_list:
        if N % E == 0:
            continue
        a_lo = (N // 3 + E) // E
        a_hi = ((N - 1) // 2) // E
        for A in range(max(E + 1, a_lo), a_hi + 1):
            if MU[A] == 0 or LPF[A] <= E:
                continue
            x = E * A
            if not (N / 3.0 < x < N / 2.0):
                continue
            C = N - x
            if C <= 1 or MU[C] == 0 or LPF[C] <= z or gcd(x, C) != 1:
                continue
            triples.append((E, A, C))
    return triples


def all_coprime_mult_defects(seq, N):
    """Exact check over ALL unordered coprime splits n = d * m (1 < d < m, gcd(d, m) = 1) + P_2 L^1 defect."""
    bad_n = 0
    bad_pairs = 0
    p2_cnt = 0
    p2_l1 = 0.0
    half = N // 2
    for n in range(2, N):
        if n > half and MU[n] != 0 and OMEGA[n] == 2:
            p1 = LPF[n]
            p2 = n // p1
            p2_cnt += 1
            p2_l1 += abs(seq[n] - seq[p1] * seq[p2])
        ppows = []
        x = n
        while x > 1:
            p = LPF[x]
            pk = 1
            while x % p == 0:
                x //= p
                pk *= p
            ppows.append(pk)
        k = len(ppows)
        if k < 2:
            continue
        broken = False
        sn = seq[n]
        for mask in range(1, 1 << (k - 1)):
            d = 1
            for i in range(k - 1):
                if (mask >> i) & 1:
                    d *= ppows[i]
            if sn != seq[d] * seq[n // d]:
                broken = True
                bad_pairs += 1
        if broken:
            bad_n += 1
    return bad_n, bad_pairs, (p2_l1 / p2_cnt if p2_cnt else 0.0)


def max_partial_sum_leg(seq, r, N):
    tab = leg_table(r)
    s = 0.0
    best = 0.0
    rem = 0
    for n in range(1, N):
        rem += 1
        if rem == r:
            rem = 0
        v = tab[rem]
        if v:
            s += seq[n] * v
            a = -s if s < 0.0 else s
            if a > best:
                best = a
    return best


def build_rmf_sqf(N, seed=777):
    half = N // 2
    ap = {p: det_sign(p, seed) for p in PRIMES if p <= half}
    a = [0] * N
    a[1] = 1
    for n in range(2, N):
        if MU[n] == 0:
            continue
        p = LPF[n]
        if p > half and n == p:
            continue
        a[n] = a[n // p] * ap[p]
    for p in PRIMES:
        if half < p < N:
            m = N - p
            a[p] = -a[m] if a[m] != 0 else det_sign(p, seed)
    return a


def build_rmf_greedy(N, B_triples, seed=777):
    max_ea_p = 2
    for E, A, _ in B_triples:
        x = E * A
        while x > 1:
            p = LPF[x]
            if p > max_ea_p:
                max_ea_p = p
            x //= p
    tau = max(max_ea_p, isqrt(N))
    ap = {p: det_sign(p, seed) for p in PRIMES if p <= tau}
    ab = [0] * N
    ab[1] = 1
    for n in range(2, N):
        if MU[n] != 0 and LPF[n] <= tau and ab[n // LPF[n]] != 0:
            ab[n] = ab[n // LPF[n]] * ap[LPF[n]]
    votes = {}
    for E, A, C in B_triples:
        rem = C
        big_p = 1
        while rem > 1:
            p = LPF[rem]
            if p > tau:
                big_p = p
            rem //= p
        if big_p > tau:
            cof = C // big_p
            if ab[E * A] != 0 and ab[cof] != 0:
                votes[big_p] = votes.get(big_p, 0) + ab[E * A] * ab[cof]
    for p in PRIMES:
        if tau < p < N:
            v = votes.get(p, 0)
            ap[p] = -1 if v > 0 else (1 if v < 0 else det_sign(p, seed))
    a = [0] * N
    a[1] = 1
    for n in range(2, N):
        if MU[n] != 0:
            p = LPF[n]
            a[n] = a[n // p] * ap[p]
    return a, tau


# ---------------------------------------------------------------------------
# 2. Exact Mod-q DFT via Mixed-Radix Cooley-Tukey FFT (Pure Stdlib)
# ---------------------------------------------------------------------------
_DFT_TRIG = {}


def dft_1d(vals):
    """Exact mixed-radix Cooley-Tukey DFT for composite lengths (e.g. 1018=2*509, 2002=2*7*11*13)."""
    n = len(vals)
    if n <= 1:
        return [complex(v) for v in vals]
    fac = n
    for f in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % f == 0:
            fac = f
            break
    if fac < n:
        m = n // fac
        sub = [dft_1d(vals[r::fac]) for r in range(fac)]
        out = [0j] * n
        tw_base = -2.0 * pi / n
        if fac == 2:
            s0, s1 = sub[0], sub[1]
            tw = _DFT_TRIG.get(("tw2", n))
            if tw is None:
                tw = [complex(cos(tw_base * j), sin(tw_base * j)) for j in range(m)]
                _DFT_TRIG[("tw2", n)] = tw
            for j in range(m):
                w = tw[j] * s1[j]
                out[j] = s0[j] + w
                out[j + m] = s0[j] - w
            return out
        w_f = _DFT_TRIG.get(("wf", fac))
        if w_f is None:
            w_f = [[complex(cos(-2.0 * pi * a * b / fac), sin(-2.0 * pi * a * b / fac)) for b in range(fac)] for a in range(fac)]
            _DFT_TRIG[("wf", fac)] = w_f
        for j in range(m):
            t_vec = [sub[r][j] * complex(cos(tw_base * j * r), sin(tw_base * j * r)) for r in range(fac)]
            for a in range(fac):
                wf_a = w_f[a]
                acc = 0j
                for r in range(fac):
                    acc += t_vec[r] * wf_a[r]
                out[j + a * m] = acc
        return out
    # Cached real-DFT trig rows for prime factor (max 509 here)
    trig = _DFT_TRIG.get(("prime", n))
    if trig is None:
        cos_t = [cos(-2.0 * pi * t / n) for t in range(n)]
        sin_t = [sin(-2.0 * pi * t / n) for t in range(n)]
        half = n // 2
        ck_rows = [[cos_t[(k * e) % n] for e in range(n)] for k in range(1, half + 1)]
        sk_rows = [[sin_t[(k * e) % n] for e in range(n)] for k in range(1, half + 1)]
        trig = (half, ck_rows, sk_rows)
        _DFT_TRIG[("prime", n)] = trig
    half, ck_rows, sk_rows = trig
    vr = [v.real if isinstance(v, complex) else float(v) for v in vals]
    vi = [v.imag if isinstance(v, complex) else 0.0 for v in vals]
    is_real = all(x == 0.0 for x in vi)
    out = [0j] * n
    out[0] = complex(fsum(vr), fsum(vi))
    if is_real:
        for idx in range(half):
            k = idx + 1
            re = sumprod(vr, ck_rows[idx])
            im = sumprod(vr, sk_rows[idx])
            out[k] = complex(re, im)
            if k < n - k:
                out[n - k] = complex(re, -im)
    else:
        for idx in range(half):
            k = idx + 1
            ck, sk = ck_rows[idx], sk_rows[idx]
            r1 = sumprod(vr, ck)
            r2 = sumprod(vi, sk)
            i1 = sumprod(vr, sk)
            i2 = sumprod(vi, ck)
            out[k] = complex(r1 - r2, i1 + i2)
            if k < n - k:
                out[n - k] = complex(r1 + r2, -i1 + i2)
    return out


def analyze_mod_q_exact(q, vecs_dict, pair_defs):
    """Exact evaluation across ALL q-1 characters mod q via exact mixed-radix FFT."""
    m_ord = q - 1
    half = m_ord // 2
    specs = {name: dft_1d(vec) for name, vec in vecs_dict.items()}
    max_abs = {}
    max_even = {}
    rms_fft = {}
    for name, sp in specs.items():
        amps = [abs(z) for z in sp]
        max_abs[name] = max(amps)
        max_even[name] = max(amps[k] for k in range(0, m_ord, 2))
        rms_fft[name] = sqrt(fsum(a * a for a in amps) / m_ord)
    pair_tot = {}
    pair_chiq = {}
    for pname, (n1, n2) in pair_defs.items():
        s1, s2 = specs[n1], specs[n2]
        tot = 0.0
        for k in range(m_ord):
            sgn = -1.0 if (k & 1) else 1.0
            tr = sgn * (s1[k].real * s2[k].real + s1[k].imag * s2[k].imag)
            tot += tr
            if k == half:
                pair_chiq[pname] = tr / m_ord
        pair_tot[pname] = tot / m_ord
    return max_abs, max_even, rms_fft, pair_tot, pair_chiq


# ---------------------------------------------------------------------------
# 3. Fast Orthonormalization (Gram-Cholesky) & Exact Primal-Dual QP Solvers
# ---------------------------------------------------------------------------
def orthonormalize_gram(rows, rhs, tol=1e-9):
    m = len(rows)
    if m == 0:
        return [], [], []
    G = [[0.0] * m for _ in range(m)]
    for i in range(m):
        ri = rows[i]
        for j in range(i + 1):
            val = sumprod(ri, rows[j])
            G[i][j] = val
            G[j][i] = val
    kept = []
    L_rows = []
    L_inv = []
    c = []
    for i in range(m):
        r = len(kept)
        y = [0.0] * r
        for k in range(r):
            y[k] = (G[i][kept[k]] - sumprod(L_rows[k][:k], y[:k])) / L_rows[k][k]
        diag = G[i][i] - sumprod(y, y)
        if diag > tol * max(1.0, G[i][i]):
            sd = sqrt(diag)
            inv_row = [0.0] * (r + 1)
            for k in range(r):
                inv_row[k] = -sumprod(y[k:], [L_inv[t][k] for t in range(k, r)]) / sd
            inv_row[r] = 1.0 / sd
            L_rows.append(y + [sd])
            L_inv.append(inv_row)
            kept.append(i)
            c.append((rhs[i] - sumprod(y, c)) / sd)
        else:
            resid = rhs[i] - sumprod(y, c)
            if abs(resid) > 1e-5 * max(1.0, abs(rhs[i])):
                raise ValueError(f"Inconsistent equality system at row {i}: resid={resid}")
    r = len(kept)
    A_kept_T = [list(col) for col in zip(*(rows[idx] for idx in kept))]
    Q_T = [[sumprod(L_inv[k], col[: k + 1]) for k in range(r)] for col in A_kept_T]
    Q = [list(row) for row in zip(*Q_T)]
    return Q, Q_T, c


def add_one_row_ortho(Q, Q_T, c, row, rhs, tol=1e-10):
    v = list(row)
    bv = float(rhs)
    for _ in range(2):
        dots = [sumprod(v, q) for q in Q]
        v = [vj - sumprod(dots, qcj) for vj, qcj in zip(v, Q_T)]
        bv -= sumprod(dots, c)
    nrm = sqrt(sumprod(v, v))
    if nrm <= tol:
        return Q, Q_T, c
    inv = 1.0 / nrm
    qn = [vj * inv for vj in v]
    return Q + [qn], [col + [qj] for col, qj in zip(Q_T, qn)], c + [bv * inv]


def proj_affine(x, Q, Q_T, c):
    if not Q:
        return list(x)
    r = [sumprod(qi, x) - ci for qi, ci in zip(Q, c)]
    return [xj - sumprod(r, qcj) for xj, qcj in zip(x, Q_T)]


def fista_feasible(x0, Q, Q_T, c, lo, hi, max_iter=500, tol=1e-10):
    """Adaptive-restart FISTA on 0.5*||Q x - c||^2 over [lo, hi] (Lipschitz L=1 since Q Q^T = I)."""
    x = [lj if xj < lj else (hj if xj > hj else xj) for xj, lj, hj in zip(x0, lo, hi)]
    y = list(x)
    tk = 1.0
    for it in range(max_iter):
        r = [sumprod(qi, y) - ci for qi, ci in zip(Q, c)]
        xn = [lj if (val := yj - sumprod(r, qcj)) < lj else (hj if val > hj else val)
              for yj, qcj, lj, hj in zip(y, Q_T, lo, hi)]
        if it % 10 == 9:
            err = max((abs(sumprod(qi, xn) - ci) for qi, ci in zip(Q, c)), default=0.0)
            if err < tol:
                return xn, err
        if sumprod([yj - xnj for yj, xnj in zip(y, xn)], [xnj - xj for xnj, xj in zip(xn, x)]) > 0.0:
            tk = 1.0
            y = list(xn)
        else:
            tn = 0.5 * (1.0 + sqrt(1.0 + 4.0 * tk * tk))
            b = (tk - 1.0) / tn
            y = [xnj + b * (xnj - xj) for xnj, xj in zip(xn, x)]
            tk = tn
        x = xn
    err = max((abs(sumprod(qi, x) - ci) for qi, ci in zip(Q, c)), default=0.0)
    return x, err


def solve_linear_gauss(A, b, reg=1e-9):
    m = len(b)
    if m == 0:
        return []
    M = [A[i][:] + [b[i]] for i in range(m)]
    for i in range(m):
        M[i][i] += reg
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        if abs(d) < 1e-18:
            continue
        inv_d = 1.0 / d
        row_c = M[col]
        for r in range(col + 1, m):
            f = M[r][col] * inv_d
            if f:
                row_r = M[r]
                for k in range(col, m + 1):
                    row_r[k] -= f * row_c[k]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        d = M[i][i]
        s = M[i][m] - sumprod(M[i][i + 1 : m], x[i + 1 : m])
        x[i] = s / d if abs(d) > 1e-18 else 0.0
    return x


def solve_single_eq_qp_fista(n, L_rows, L_rhs, a_row, b_rhs, lo, hi, w0, iters=80, compute_lb=True):
    """Exact FISTA + warm-started safeguarded Newton-bisection + zero-reg Golden-Section weak duality."""
    nrm = sqrt(sumprod(a_row, a_row))
    q0 = [aj / nrm for aj in a_row]
    c0 = b_rhs / nrm

    Lr_i = [[j for j, _ in r] for r in L_rows]
    Lr_v = [[v for _, v in r] for r in L_rows]
    ci = [[] for _ in range(n)]
    cv = [[] for _ in range(n)]
    for ri, r in enumerate(L_rows):
        for j, v in r:
            ci[j].append(ri)
            cv[j].append(v)

    def Lv(x):
        return [sumprod(vs, [x[j] for j in idxs]) for idxs, vs in zip(Lr_i, Lr_v)]

    def LTv(y):
        return [sumprod(vs, [y[i] for i in idxs]) if idxs else 0.0 for idxs, vs in zip(ci, cv)]

    v = [1.0 / sqrt(n)] * n
    lip = 1.0
    for _ in range(10):
        g = LTv(Lv(v))
        nm = sqrt(sumprod(g, g))
        if nm < 1e-15:
            break
        lip = nm
        v = [xj / nm for xj in g]
    step = 1.0 / lip
    active = [(j, q0[j], lo[j], hi[j]) for j in range(n) if hi[j] > lo[j] and q0[j] != 0.0]
    t_hint = [0.0]

    def proj_box_eq(y):
        def resid_and_slope(t):
            s = -c0
            sl = 0.0
            for j, qj, lj, hj in active:
                val = y[j] - t * qj
                if val < lj:
                    s += qj * lj
                elif val > hj:
                    s += qj * hj
                else:
                    s += qj * val
                    sl -= qj * qj
            return s, sl

        t = t_hint[0]
        r_val, sl = resid_and_slope(t)
        if abs(r_val) >= 1e-13:
            if r_val > 0.0:
                lo_t = t
                step_b = max(1.0, abs(r_val / sl) if sl < -1e-15 else 1.0)
                hi_t = t + step_b
                while resid_and_slope(hi_t)[0] > 0.0:
                    lo_t = hi_t
                    step_b *= 4.0
                    hi_t = lo_t + step_b
            else:
                hi_t = t
                step_b = max(1.0, abs(r_val / sl) if sl < -1e-15 else 1.0)
                lo_t = t - step_b
                while resid_and_slope(lo_t)[0] < 0.0:
                    hi_t = lo_t
                    step_b *= 4.0
                    lo_t = hi_t - step_b
            if sl < -1e-15:
                t_cand = t - r_val / sl
                t = t_cand if lo_t < t_cand < hi_t else 0.5 * (lo_t + hi_t)
            else:
                t = 0.5 * (lo_t + hi_t)
            for _ in range(30):
                r_val, sl = resid_and_slope(t)
                if abs(r_val) < 1e-13:
                    break
                if r_val > 0.0:
                    lo_t = t
                else:
                    hi_t = t
                if sl < -1e-15:
                    t_new = t - r_val / sl
                    if lo_t < t_new < hi_t:
                        t = t_new
                        continue
                t = 0.5 * (lo_t + hi_t)
        t_hint[0] = t
        return [lo[j] if (yj := y[j] - t * q0[j]) < lo[j] else (hi[j] if yj > hi[j] else yj) for j in range(n)]

    x = proj_box_eq(w0)
    y_acc = list(x)
    t_k = 1.0
    for _ in range(iters):
        res = [a - b for a, b in zip(Lv(y_acc), L_rhs)]
        grad = LTv(res)
        x_new = proj_box_eq([yj - step * gj for yj, gj in zip(y_acc, grad)])
        t_new = 0.5 * (1.0 + sqrt(1.0 + 4.0 * t_k * t_k))
        beta = (t_k - 1.0) / t_new
        y_acc = [xn + beta * (xn - xo) for xn, xo in zip(x_new, x)]
        x = x_new
        t_k = t_new

    res = [a - b for a, b in zip(Lv(x), L_rhs)]
    obj = sumprod(res, res)
    eq_err = abs(sumprod(a_row, x) - b_rhs)
    if not compute_lb:
        return x, obj, eq_err, 0.0

    gu = LTv(res)
    const_t = 0.5 * obj - sumprod(gu, x)

    def dual_val(yv):
        return 2.0 * (const_t + yv * b_rhs + fsum(
            (gj - yv * aj) * (lj if (gj - yv * aj) >= 0.0 else hj)
            for gj, aj, lj, hj in zip(gu, a_row, lo, hi)
        ))

    free = [j for j in range(n) if lo[j] + 1e-6 < x[j] < hi[j] - 1e-6]
    if free:
        y_est = fsum(a_row[j] * gu[j] for j in free) / max(1e-12, fsum(a_row[j] * a_row[j] for j in free))
    else:
        y_est = sumprod(a_row, gu) / max(1e-12, sumprod(a_row, a_row))
    span = max(1.0, abs(y_est) * 0.6)
    al, br = y_est - span, y_est + span
    phi_g = (sqrt(5.0) - 1.0) / 2.0
    for _ in range(45):
        c1 = br - phi_g * (br - al)
        c2 = al + phi_g * (br - al)
        if dual_val(c1) < dual_val(c2):
            al = c1
        else:
            br = c2
    lb = max(dual_val(y_est), dual_val(0.5 * (al + br)))
    assert lb <= obj + 1e-6, f"Weak duality error: lb={lb} > obj={obj}"
    return x, obj, eq_err, lb


def solve_multi_eq_qp(n, L_rows, L_rhs, Q, Q_T, c, lo, hi, w0, iters=50, dyk_it=180, compute_lb=True):
    Lr_i = [[j for j, _ in r] for r in L_rows]
    Lr_v = [[v for _, v in r] for r in L_rows]
    ci = [[] for _ in range(n)]
    cv = [[] for _ in range(n)]
    for ri, r in enumerate(L_rows):
        for j, v in r:
            ci[j].append(ri)
            cv[j].append(v)

    def Lv(x):
        return [sumprod(vs, [x[j] for j in idxs]) for idxs, vs in zip(Lr_i, Lr_v)]

    def LTv(y):
        return [sumprod(vs, [y[i] for i in idxs]) if idxs else 0.0 for idxs, vs in zip(ci, cv)]

    v = [1.0 / sqrt(n)] * n
    lip = 1.0
    for _ in range(10):
        g = LTv(Lv(v))
        nm = sqrt(sumprod(g, g))
        if nm < 1e-15:
            break
        lip = nm
        v = [xj / nm for xj in g]
    rho = 0.22 * lip
    step = 0.95 / (lip + rho)
    w = proj_affine(w0, Q, Q_T, c)
    z = [lj if wj < lj else (hj if wj > hj else wj) for wj, lj, hj in zip(w, lo, hi)]
    u = [wj - zj for wj, zj in zip(w, z)]

    for _ in range(iters):
        res = [a - b for a, b in zip(Lv(w), L_rhs)]
        g = LTv(res)
        cand = [wj - step * (gj + rho * (wj - zj + uj)) for wj, gj, zj, uj in zip(w, g, z, u)]
        w = proj_affine(cand, Q, Q_T, c)
        w_rel = [1.6 * wj - 0.6 * zj for wj, zj in zip(w, z)]
        z_new = [lj if (wr + uj) < lj else (hj if (wr + uj) > hj else (wr + uj))
                 for wr, uj, lj, hj in zip(w_rel, u, lo, hi)]
        u = [uj + wr - zj for uj, wr, zj in zip(u, w_rel, z_new)]
        z = z_new

    w_opt, eq_q = fista_feasible(z, Q, Q_T, c, lo, hi, max_iter=dyk_it, tol=5e-10)
    res = [a - b for a, b in zip(Lv(w_opt), L_rhs)]
    obj = sumprod(res, res)
    if not compute_lb:
        return w_opt, obj, eq_q, 0.0

    gu = LTv(res)
    m = len(Q)
    free = [j for j in range(n) if lo[j] + 1e-7 < w_opt[j] < hi[j] - 1e-7]
    if free and m > 0:
        QF = [[Q[i][j] for j in free] for i in range(m)]
        gF = [gu[j] for j in free]
        A_k = [[0.0] * m for _ in range(m)]
        b_k = [sumprod(QF[i], gF) for i in range(m)]
        for i in range(m):
            for k in range(i + 1):
                val = sumprod(QF[i], QF[k])
                A_k[i][k] = val
                A_k[k][i] = val
        yd = solve_linear_gauss(A_k, b_k, reg=1e-9)
    else:
        yd = [sumprod(qi, gu) for qi in Q]

    const_t = 0.5 * obj - sumprod(gu, w_opt)

    def dval(yv):
        s_vec = [gj - sumprod(yv, qcj) for gj, qcj in zip(gu, Q_T)] if m else list(gu)
        bm = fsum(sj * (lj if sj >= 0.0 else hj) for sj, lj, hj in zip(s_vec, lo, hi))
        return 2.0 * (const_t + sumprod(yv, c) + bm), s_vec

    best_lb, sv = dval(yd)
    for _ in range(18):
        wb = [lj if sj >= 0.0 else hj for sj, lj, hj in zip(sv, lo, hi)]
        sg = [ci_ - sumprod(qi, wb) for qi, ci_ in zip(Q, c)]
        n2 = sumprod(sg, sg)
        if n2 < 1e-18:
            break
        gap = max(1e-9, obj - best_lb)
        alpha = 0.5 * gap / (2.0 * n2)
        yd = [yi + alpha * sgi for yi, sgi in zip(yd, sg)]
        lv, sv = dval(yd)
        if lv > best_lb:
            best_lb = lv
    assert best_lb <= obj + 1e-6, f"Weak duality error: lb={best_lb} > obj={obj}"
    return w_opt, obj, eq_q, best_lb


# ---------------------------------------------------------------------------
# 4. Exact M5 Evaluator
# ---------------------------------------------------------------------------
_M5_BASE_CACHE = {}


def eval_M5(N, U, Y, W_fn, W0, w_pair=None, lam_ovr=None, mu_ovr=None):
    von = VON[:N] if lam_ovr is None else lam_ovr
    mu_a = MU[:N] if mu_ovr is None else mu_ovr
    band = range(Y + 1, (N - 1) // (U + 1) + 1)
    use_cache = (lam_ovr is None and mu_ovr is None)
    key = (N, U, Y)
    if use_cache and key in _M5_BASE_CACHE:
        aU, T, C, g, br_base, cost = _M5_BASE_CACHE[key]
    else:
        aU = [0] * N
        for d in range(1, min(U, N - 1) + 1):
            md = mu_a[d]
            if md:
                for m in range(d, N, d):
                    aU[m] += md
        T = [0.0] * N
        for r in band:
            vr = von[r]
            if vr != 0.0:
                for m in range(U + 1, (N - 1) // r + 1):
                    am = aU[m]
                    if am:
                        T[m * r] -= am * vr
        C = [von[x] - T[x] for x in range(N)]
        g = [von[x] + C[x] for x in range(N)]
        d_cop = [(d, MU[d]) for d in range(1, U + 1) if MU[d] != 0 and gcd(d, N) == 1]
        br_base = [2.0 * N * fsum(md / TOT[d * r] for d, md in d_cop) if gcd(r, N) == 1 else 0.0 for r in band]
        cost = fsum((von[r] ** 2) / r for r in band)
        if use_cache:
            _M5_BASE_CACHE[key] = (aU, T, C, g, br_base, cost)

    is_const_W = (W_fn is None)
    if w_pair is None:
        if is_const_W:
            G_LL = sumprod(von[1:N], von[N - 1 : 0 : -1])
            G_CC = sumprod(C[1:N], C[N - 1 : 0 : -1])
        else:
            w_arr = [0.0] + [W_fn(x / N) for x in range(1, N)]
            G_LL = fsum(w_arr[x] * von[x] * von[N - x] for x in range(1, N))
            G_CC = fsum(w_arr[x] * C[x] * C[N - x] for x in range(1, N))
    else:
        wp_arr = w_pair if isinstance(w_pair, list) else [0.0] + [w_pair(x, N - x) for x in range(1, N)]
        if is_const_W:
            G_LL = fsum(wp_arr[x] * von[x] * von[N - x] for x in range(1, N))
            G_CC = fsum(wp_arr[x] * C[x] * C[N - x] for x in range(1, N))
        else:
            w_arr = [0.0] + [W_fn(x / N) for x in range(1, N)]
            G_LL = fsum(wp_arr[x] * w_arr[x] * von[x] * von[N - x] for x in range(1, N))
            G_CC = fsum(wp_arr[x] * w_arr[x] * C[x] * C[N - x] for x in range(1, N))

    bias = 0.0
    res = 0.0
    V = 0.0
    V_diag = 0.0
    L1_off = 0.0
    rows = []
    for r, br0 in zip(band, br_base):
        Ig = 0.0
        dr = 0.0
        l1 = 0.0
        lim = (N - 1) // r + 1
        if w_pair is None and is_const_W:
            for m in range(U + 1, lim):
                am = aU[m]
                if am:
                    term = am * g[N - m * r]
                    Ig += term
                    dr += term * term
                    l1 += -term if term < 0.0 else term
        elif is_const_W:
            for m in range(U + 1, lim):
                am = aU[m]
                if am:
                    x = m * r
                    term = am * wp_arr[x] * g[N - x]
                    Ig += term
                    dr += term * term
                    l1 += -term if term < 0.0 else term
        else:
            for m in range(U + 1, lim):
                am = aU[m]
                if am:
                    x = m * r
                    y = N - x
                    term = am * w_arr[x] * (1.0 if w_pair is None else wp_arr[x]) * g[y]
                    Ig += term
                    dr += term * term
                    l1 += -term if term < 0.0 else term
        br = W0 * br0
        rows.append((r, Ig, br))
        vr = von[r]
        if vr != 0.0:
            bias -= vr * br
            res -= vr * (Ig - br)
        diff = Ig - br
        V += r * diff * diff
        V_diag += r * dr
        L1_off += r * max(0.0, l1 * l1 - dr)
    id_err = abs((G_CC + bias + res) - G_LL)
    sc = (N / log(N)) ** 2
    main = G_CC + bias
    cs_fl = (main * main) / cost if cost > 0 else 0.0
    return {
        "G_LL": G_LL, "G_CC": G_CC, "bias": bias, "main": main, "res": res,
        "id_err": id_err, "V": V, "V_diag": V_diag, "V_off_c": V - V_diag,
        "L1_off": L1_off, "cost": cost, "sc": sc, "V_sc": V / sc,
        "cs_fl": cs_fl, "cs_sc": cs_fl / sc, "rows": rows,
        "aU": aU, "C": C, "g": g, "T": T,
    }


# ---------------------------------------------------------------------------
# SUITE 1 & 2: TARGET A (SV-124 Atom I Mod-q DFT, Enemies, Bivariate Reopt)
# ---------------------------------------------------------------------------
def suite_1_and_2_target_A():
    print("=========================================================================")
    print("SUITE 1 & 2 — TARGET A: SV-124 ATOM I (GRH, MULTIPLICATIVE ENEMIES, REOPT)")
    print("=========================================================================")
    small_r = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

    # --- Bivariate Reopt (Gram-Cholesky + Adaptive-Restart FISTA) on 2038, 4006, 4096, 2310 ---
    reopt_res = {}
    for N, M_cap, fista_max in [(2038, 3.0, 200), (4006, 3.0, 200), (4096, 3.0, 200), (2310, 80.0, 300)]:
        pairs = [(x, N - x) for x in range(1, N // 2 + 1)]
        mv = len(pairs)
        pidx = {}
        for j, (x, y) in enumerate(pairs):
            pidx[x] = j
            pidx[y] = j
        is_pp = [x in PSET and y in PSET for x, y in pairs]
        lo = [0.0] * mv
        hi = [0.0 if is_pp[j] else M_cap for j in range(mv)]

        # Symmetric odd-character vanishing (q = 3 mod 4)
        if N % 2 == 0 and (N // 2) in PSET and (N // 2) % 4 == 3:
            q = N // 2
            for wt in (
                [0.0 if is_pp[j] else 1.0 for j in range(mv)],
                [1.0 - LIOUV[x] * LIOUV[y] for x, y in pairs],
                [(1.0 + (1.0 if x in PSET else 0.0) * LIOUV[y]) * (1.0 + LIOUV[x] * (1.0 if y in PSET else 0.0)) for x, y in pairs],
            ):
                assert abs(fsum(wt[j] * (leg(x, q) + (0 if x == y else leg(y, q))) for j, (x, y) in enumerate(pairs))) == 0.0
            s_pdel = fsum((-1.0 if is_pp[j] else 0.0) * ((1 if x in PSET else 0) * leg(x, q) + (0 if x == y else (1 if y in PSET else 0) * leg(y, q)))
                          for j, (x, y) in enumerate(pairs))
            assert abs(s_pdel) == 0.0

        # Exact static w_evil mu-marginal identity
        w_ev = [(1.0 + (1.0 if x in PSET else 0.0) * LIOUV[y]) * (1.0 + LIOUV[x] * (1.0 if y in PSET else 0.0)) for x, y in pairs]
        w_mn = [1.0 - LIOUV[x] * LIOUV[y] for x, y in pairs]
        lhs_mu = fsum((w_ev[pidx[m]] - 1.0) * MU[m] for m in range(1, N))
        rhs_mu = sum(MU[N - p] ** 2 - LIOUV[N - p] for p in PRIMES if p < N) - sum(1 for p in PRIMES if p < N and (N - p) in PSET)
        assert abs(lhs_mu - rhs_mu) == 0.0
        mn_mu = fsum((w_mn[pidx[m]] - 1.0) * MU[m] for m in range(1, N))

        E_list = [13, 17, 19] if N == 2310 else [p for p in PRIMES if 3 <= p <= isqrt(isqrt(N)) + 4 and N % p != 0]
        B = build_atom1_triples(N, E_list, z=2)
        phi1 = fsum((fsum(MU[A] * MU[C] for e2, A, C in B if e2 == E) ** 2) / E for E in E_list)
        rows = [[1.0 if x == y else 2.0 for x, y in pairs]]
        rhs = [fsum(rows[0])]
        r_pm = [(1.0 if x in PSET else 0.0) + (0.0 if x == y else (1.0 if y in PSET else 0.0)) for x, y in pairs]
        rows.append(r_pm)
        rhs.append(fsum(r_pm))
        for d in range(2, isqrt(N) + 1):
            rd = [(1.0 if x % d == 0 else 0.0) + (0.0 if x == y else (1.0 if y % d == 0 else 0.0)) for x, y in pairs]
            rows.append(rd)
            rhs.append(fsum(rd))
        chars = [chi_neg4] + [lambda n, r=r: leg(n, r) for r in [3, 5, 7, 11, 13, 17, 19]]
        if N % 2 == 0 and (N // 2) in PSET:
            q = N // 2
            chars.append(lambda n, q=q: leg(n, q))
        for cfn in chars:
            for ffn in (lambda n: 1.0, lambda n: float(MU[n]), lambda n: 1.0 if n in PSET else 0.0):
                rc = [ffn(x) * cfn(x) + (0.0 if x == y else ffn(y) * cfn(y)) for x, y in pairs]
                rows.append(rc)
                rhs.append(fsum(rc))
        r_mu0 = [float(MU[x]) + (0.0 if x == y else float(MU[y])) for x, y in pairs]
        rows.append(r_mu0)
        rhs.append(fsum(r_mu0))
        for E in E_list:
            ra = [0.0] * mv
            for e2, A, C in B:
                if e2 == E:
                    ra[pidx[E * A]] += MU[A] * MU[C]
            rows.append(ra)
            rhs.append(0.0)
        Q, Q_T, c = orthonormalize_gram(rows, rhs)
        w_del = [0.0 if is_pp[j] else 1.0 for j in range(mv)]
        w_opt, eq_e = fista_feasible(w_del, Q, Q_T, c, lo, hi, max_iter=fista_max, tol=1e-10)
        orig_err = max(abs(sumprod(r, w_opt) - b) for r, b in zip(rows, rhs))
        phi_opt = fsum((fsum(w_opt[pidx[E * A]] * MU[A] * MU[C] for e2, A, C in B if e2 == E) ** 2) / E for E in E_list)
        assert eq_e < 1e-9 and orig_err < 1e-7 and phi_opt < 1e-18
        reopt_res[N] = (M_cap, len(Q), phi1, lhs_mu, mn_mu, phi_opt, eq_e, w_opt, pidx, E_list, B)

    # --- Suite 1.1: Univariate Comparison on 2038, 2026, 4006, 20014, 4096, 2310 ---
    print("\n[1.1] Exact Mod-q DFT (2.1), Unconditioned chi_q_share, a_half & 100%-Mult RMF:")
    reopt_dft_summary = {}
    for N in (2038, 2026, 4006, 20014):
        q = N // 2
        sqN = sqrt(N)
        P7 = N ** (1.0 / 7.0)
        E_strict = [p for p in PRIMES if P7 < p <= 2.0 * P7 and N % p != 0]
        E_wide = [p for p in PRIMES if 3 <= p <= isqrt(isqrt(N)) + 4 and N % p != 0]
        B_s = build_atom1_triples(N, E_strict, z=2)
        B_w = build_atom1_triples(N, E_wide, z=2)
        P_s = sum(1 for _, _, C in B_s if C in PSET)
        P_w = sum(1 for _, _, C in B_w if C in PSET)

        a_mu = MU[:N]
        a_q = [MU[n] * MU[n] * leg(n, q) for n in range(N)]
        a_full = [0] + [-MU[N - n] for n in range(1, N)]
        a_half = [0] + [MU[n] if n < q else (0 if n == q else -MU[N - n]) for n in range(1, N)]
        a_sqf = build_rmf_sqf(N, seed=777)
        a_gr, tau = build_rmf_greedy(N, B_w, seed=777)

        assert sum(a_full[E * A] * a_full[C] for E, A, C in B_w) == sum(MU[E * A] * MU[C] for E, A, C in B_w)
        assert sum(a_half[E * A] * a_half[C] for E, A, C in B_w) == -len(B_w)
        assert sum(a_half[E] * a_half[A] * a_half[C] for E, A, C in B_w) == -len(B_w)
        assert sum(a_half[1:N]) == 0
        if q % 4 == 1:
            assert sum(a_q[E * A] * a_q[C] for E, A, C in B_w) == len(B_w)
            assert sum(a_half[n] * leg(n, q) for n in range(1, N)) == 0

        print(f"\n  N={N} (q={q}, q%4={q%4}): |B_s|={len(B_s)} P_s={P_s}; |B_w|={len(B_w)} P_w={P_w} (tau={tau})")
        for name, seq in [("mu", a_mu), ("a_q", a_q), ("a_full", a_full),
                          ("a_half", a_half), ("a_rmf_sqf", a_sqf), ("a_rmf_gr", a_gr)]:
            Ts = sum(seq[E * A] * seq[C] for E, A, C in B_s)
            Tw = sum(seq[E * A] * seq[C] for E, A, C in B_w)
            Ttri = sum(seq[E] * seq[A] * seq[C] for E, A, C in B_w)
            s0 = sum(seq[1:N]) / sqN
            sq = sum(seq[n] * leg(n, q) for n in range(1, N)) / sqN
            mp_sm = max(max_partial_sum_leg(seq, r, N) for r in small_r) / sqN
            bad_n, bad_pairs, p2_def = all_coprime_mult_defects(seq, N)
            if name in ("mu", "a_q", "a_rmf_sqf", "a_rmf_gr"):
                assert bad_n == 0 and bad_pairs == 0 and p2_def == 0.0
            if name in ("a_rmf_sqf", "a_rmf_gr"):
                assert abs(Tw) / P_w > 0.5
            extra = ""
            if name == "a_half":
                mp_q = max_partial_sum_leg(seq, q, N) / sqN
                extra = f" mp_q={mp_q:.2f}"
            print(f"    {name:9s}: strict T/P={Ts/P_s:+6.3f} | wide T/P={Tw/P_w:+6.3f} (tri={Ttri:+4d}) | "
                  f"chi0={s0:+5.2f} chiq={sq:+6.2f} mp_sm={mp_sm:4.2f}{extra} | P2={p2_def:.3f} bad_n={bad_n}({bad_pairs}p)")

        if N in (2038, 4006):
            X_uncond = set()
            for E in E_wide:
                for A in range(max(E + 1, (N // 3 + E) // E), ((N - 1) // 2) // E + 1):
                    if MU[A] != 0 and LPF[A] > E and N / 3.0 < E * A < N / 2.0:
                        x = E * A
                        assert x != q and (x & 1) == 1 and LPF[x] == E
                        X_uncond.add(x)
            Y_uncond = {C for C in range(q + 1, (4 * q) // 3 + 2)
                        if C < N and MU[C] != 0 and LPF[C] > 2 and N / 3.0 < N - C < N / 2.0}
            cong = [(x, y) for x in X_uncond for y in Y_uncond if (x + y) % q == 0]
            assert all(x + y == 2 * q and gcd(x, y) == 1 for x, y in cong) and len(cong) == len(B_w)

            m_ord = q - 1
            g = find_prim_root(q)
            dlog = [-1] * q
            v = 1
            for e in range(m_ord):
                dlog[v] = e
                v = (v * g) % q

            def to_vec(seq, subset=None):
                vec = [0.0] * m_ord
                if subset is None:
                    for n in range(1, N):
                        r = n % q
                        if r:
                            vec[dlog[r]] += seq[n]
                else:
                    for n in subset:
                        vec[dlog[n % q]] += seq[n]
                return vec

            w_opt, pidx = reopt_res[N][7], reopt_res[N][8]
            vecs = {
                "aq_X": to_vec(a_q, X_uncond), "aq_Y": to_vec(a_q, Y_uncond),
                "mu_X": to_vec(a_mu, X_uncond), "mu_Y": to_vec(a_mu, Y_uncond),
                "ah_X": to_vec(a_half, X_uncond), "ah_Y": to_vec(a_half, Y_uncond),
                "mu_full": to_vec(a_mu), "aq_full": to_vec(a_q),
                "ah_full": to_vec(a_half), "sqf_full": to_vec(a_sqf), "gr_full": to_vec(a_gr),
            }
            rms_closed = {}
            for fname, ffn in [("1", lambda n: 1.0), ("mu", lambda n: float(MU[n])), ("1P", lambda n: 1.0 if n in PSET else 0.0)]:
                u = [0.0] + [(w_opt[pidx[m]] - 1.0) * ffn(m) for m in range(1, N)]
                rms_closed[fname] = sqrt(fsum((u[r] + u[r + q]) ** 2 for r in range(1, q))) / sqN
                vecs[f"reopt_{fname}"] = to_vec(u)

            mx_abs, mx_even, rms_fft, ptot, pchiq = analyze_mod_q_exact(
                q, vecs,
                pair_defs={"aq": ("aq_X", "aq_Y"), "mu": ("mu_X", "mu_Y"), "ah": ("ah_X", "ah_Y")},
            )
            T_aq = sum(a_q[E * A] * a_q[C] for E, A, C in B_w)
            T_mu = sum(MU[E * A] * MU[C] for E, A, C in B_w)
            assert abs(ptot["aq"] - T_aq) < 1e-11 and abs(ptot["mu"] - T_mu) < 1e-11
            assert abs(ptot["ah"] - (-len(B_w))) < 1e-11 and mx_even["ah_full"] < 1e-11
            print(f"    [ALL {m_ord} chi mod {q} EXACT DFT] |X_uncond|={len(X_uncond)}, |Y|={len(Y_uncond)}, 0 boundary leaks:")
            print(f"      a_q   : max|hat|/sqN={mx_abs['aq_full']/sqN:6.3f}, TRUE chi_q_share={pchiq['aq']:+7.3f} ({100*pchiq['aq']/T_aq:.1f}%), err={abs(ptot['aq']-T_aq):.1e}")
            print(f"      mu    : max|hat|/sqN={mx_abs['mu_full']/sqN:6.3f}, chi_q_share={pchiq['mu']:+7.3f}, err={abs(ptot['mu']-T_mu):.1e}")
            print(f"      a_half: max|hat|/sqN={mx_abs['ah_full']/sqN:6.3f}, max|even|={mx_even['ah_full']:.1e}, chi_q_share={pchiq['ah']:+7.3f}")
            print(f"      rmf   : sqf max/sqN={mx_abs['sqf_full']/sqN:5.3f}, greedy max/sqN={mx_abs['gr_full']/sqN:5.3f}")

            reopt_parts = []
            for fname in ("1", "mu", "1P"):
                r_fft = rms_fft[f"reopt_{fname}"] / sqN
                r_cls = rms_closed[fname]
                m_all = mx_abs[f"reopt_{fname}"] / sqN
                assert abs(r_fft - r_cls) < 1e-11
                assert r_cls <= 0.35 and m_all <= (1.20 if N == 2038 else 1.15)
                reopt_parts.append(f"{fname}:rms={r_cls:.4f}/max={m_all:.2f}")
            reopt_dft_summary[N] = ", ".join(reopt_parts)

    # Additional centers 4096 & 2310
    print("\n  [Additional Centers 4096 & P_5#=2310 + 5 Odd Controls]:")
    for N, E_list in [(4096, [3, 5, 7, 11]), (2310, [13, 17, 19])]:
        if N == 2310:
            P7 = N ** (1.0 / 7.0)
            assert [p for p in PRIMES if P7 < p <= 2.0 * P7 and N % p != 0] == []
        B = build_atom1_triples(N, E_list, z=2)
        P_c = sum(1 for _, _, C in B if C in PSET)
        a_sqf = build_rmf_sqf(N, seed=777)
        a_gr, _ = build_rmf_greedy(N, B, seed=777)
        assert all_coprime_mult_defects(a_sqf, N)[:2] == (0, 0)
        assert all_coprime_mult_defects(a_gr, N)[:2] == (0, 0)
        T_mu = sum(MU[E * A] * MU[C] for E, A, C in B)
        T_sqf = sum(a_sqf[E * A] * a_sqf[C] for E, A, C in B)
        T_gr = sum(a_gr[E * A] * a_gr[C] for E, A, C in B)
        assert abs(T_gr) / P_c > 0.5
        mp_sm = max(max_partial_sum_leg(a_gr, r, N) for r in small_r) / sqrt(N)
        print(f"    N={N:4d}: |B|={len(B):3d} P={P_c:2d} | T_mu/P={T_mu/P_c:+.3f}, sqf T/P={T_sqf/P_c:+.3f}, "
              f"greedy T/P={T_gr/P_c:+.3f} (ALL_cop_def=0, mp_sm={mp_sm:.2f})")

    for N_odd, exp_rp in {95: 0, 121: 0, 1001: 0, 1019: 0, 105: 2}.items():
        assert sum(1 for p in PRIMES if p < N_odd and (N_odd - p) in PSET) == exp_rp
        assert len(build_atom1_triples(N_odd, [p for p in PRIMES if 3 <= p <= 19], z=2)) == 0
    print("    5 Odd Controls {95, 121, 1001, 1019, 105}: exact r_P={0,0,0,0,2}, Atom I support EMPTY.")

    # --- Suite 1.2: Refutation of Fixed-kappa Greedy Semiprime Gain + Mertens Rigidity & (2q/11, q/2) ---
    print("\n[1.2] Fixed-kappa Semiprime Refutation & Mertens-Extreme Rigidity / (2q/11, q/2) Trap:")
    N_k = 20014
    P7_k = N_k ** (1.0 / 7.0)
    E_k = [p for p in PRIMES if P7_k < p <= 2.0 * P7_k and N_k % p != 0]
    z_k = int(N_k ** 0.20)
    B_k = build_atom1_triples(N_k, E_k, z=z_k)
    tau_k = isqrt(N_k)
    for _, A, _ in B_k:
        x = A
        while x > 1:
            p = LPF[x]
            if p > tau_k:
                tau_k = p
            x //= p
    semi_above = 0
    for _, _, C in B_k:
        if C not in PSET:
            rem, big_p = C, 1
            while rem > 1:
                p = LPF[rem]
                if p > big_p:
                    big_p = p
                rem //= p
            if big_p > tau_k:
                semi_above += 1
    assert semi_above == 0
    print(f"  kappa=0.20 > 1/7 check (N={N_k}, z={z_k}, tau={tau_k}): |B_kappa|={len(B_k)}, |B_semi(p>tau)|={semi_above} (EMPTY!)")

    mert = [0] * 30
    for k in range(1, 30):
        mert[k] = mert[k - 1] + MU[k]
    for N in (2038, 4006):
        q = N // 2
        a_fix = list(MU[:N])
        for p in PRIMES:
            if q < p < N:
                a_fix[p] = -MU[N - p] if MU[N - p] != 0 else -1
        shift = sum(abs(a_fix[p] - MU[p]) for p in PRIMES if q < p < N)
        mdiff = sum(a_fix[1:N]) - sum(MU[1:N])
        assert shift == mdiff
        narrow_cnt = sum(1 for p in PRIMES if (2 * q) // 5 < p < q // 2)
        assert 2 * narrow_cnt < mdiff
        rem_diff = mdiff
        flips = []
        for p in PRIMES:
            if (2 * q) // 11 < p < q // 2:
                mk = mert[(N - 1) // p]
                if mk < 0 and rem_diff >= -2 * mk:
                    flips.append(p)
                    rem_diff += 2 * mk
        ap_w = {p: -1 for p in PRIMES if p < N}
        for p in PRIMES:
            if q < p < N:
                ap_w[p] = a_fix[p]
        for p in flips:
            ap_w[p] = 1
        a_w = [0] * N
        a_w[1] = 1
        for n in range(2, N):
            if MU[n] != 0:
                a_w[n] = a_w[n // LPF[n]] * ap_w[LPF[n]]
        print(f"  N={N}: Rigidity exact ({shift}=={mdiff}); (2q/5,q/2) only {narrow_cnt} primes < {mdiff//2} needed; "
              f"(2q/11,q/2) ({len(flips)} flips) gives M_end={sum(a_w[1:N]):+d}, M(q/2)={sum(a_w[1:q//2+1]):+d}")

    # --- Suite 2: Bivariate Reopt Summary + Synthetic Parseval Cross-Term Proof ---
    print("\n[2.1] Bivariate Reopt (DIV+PM+GRH_BANK+chi_q) & True ALL-chi_q Parseval RMS + Uniform MAX:")
    q_s = 1019
    u_s = [0.0] + [1.0 if m != q_s else 0.0 for m in range(1, 2 * q_s)]
    true_syn = sqrt(fsum((u_s[r] + u_s[r + q_s]) ** 2 for r in range(1, q_s)))
    no_cross = sqrt(fsum(u_s[m] ** 2 for m in range(1, 2 * q_s) if m != q_s))
    assert abs(true_syn / no_cross - sqrt(2.0)) < 1e-12
    print(f"  Parseval cross-term sanity check (u(r)=u(r+q)=1, q={q_s}): ratio={true_syn/no_cross:.6f} == sqrt(2)")
    for N in (2038, 4006, 4096, 2310):
        M_cap, rk, phi1, lhs_mu, mn_mu, phi_opt, eq_e, w_opt, _, _, _ = reopt_res[N]
        extra = f" | ALL-chi_q({reopt_dft_summary[N]})" if N in reopt_dft_summary else ""
        print(f"  N={N:4d} (M={int(M_cap):2d}, rank={rk:2d}, Phi1={phi1:5.2f}): w_evil_mu={lhs_mu:+.0f}(EXACT), w_-_mu={mn_mu:+.1f} | "
              f"Phi*={phi_opt:.2e}, eq={eq_e:.1e}, maxw={max(w_opt):.2f}{extra}")


# ---------------------------------------------------------------------------
# SUITE 3, 4, 5, 6: TARGET B (M5 Baseline, Adversaries, Reopt Wall, Dictionary)
# ---------------------------------------------------------------------------
def suite_3_to_6_target_B():
    print("\n=========================================================================")
    print("SUITE 3–6 — TARGET B: M5 CENTERED VARIANCE, REOPT WALL & ANALYTIC DICTIONARY")
    print("=========================================================================")
    W1 = (None, 1.0, "W=1")
    Wsm = (lambda t: 30.0 * t * t * (1.0 - t) * (1.0 - t), 1.0, "W_sm")

    # --- Suite 3: Exact Polarization, B(n) Fraction Anchors, U-Scaling, 5 Odd Controls ---
    print("\n[3.1] Exact Polarization, B(n) Fraction Anchors, 2310 Jump, U-Scaling & 5 Odd Controls:")

    def b_norm(N, U, r):
        return Fraction(0) if gcd(r, N) != 1 else sum(
            (Fraction(MU[d] * TOT[r], TOT[d * r]) for d in range(1, U + 1) if gcd(d, N) == 1), Fraction(0)
        )

    assert [b_norm(4096, 7, r) for r in (73, 81, 72)] == [Fraction(1, 12), Fraction(1, 4), Fraction(0)]
    assert b_norm(2310, 5, 73) == Fraction(1, 1) and b_norm(2310, 13, 73) == Fraction(11, 12)
    print("  Fraction B(n) anchors OK: 4096(U=7)={1/12, 1/4, 0}; 2310(U=5)=1/1 -> (U=13)=11/12.")

    for Wf, W0, wname in (W1, Wsm):
        print(f"  Window {wname}:")
        for N, U, Y in [(2038, 5, 50), (2310, 5, 55), (2310, 13, 55), (4096, 7, 70), (16384, 11, 160)]:
            r = eval_M5(N, U, Y, Wf, W0)
            assert r["id_err"] < 1e-9 and abs(r["res"]) <= sqrt(r["V"] * r["cost"]) + 1e-9
            print(f"    N={N:5d} (U={U:2d},Y={Y:3d}): G_LL={r['G_LL']:7.1f} G_CC={r['G_CC']:7.1f} main={r['main']:7.1f} | "
                  f"V/sc={r['V_sc']:6.2f} (diag={r['V_diag']/r['sc']:6.2f}, off_c={r['V_off_c']/r['sc']:+6.2f}, CS_fl={r['cs_sc']:6.2f})")

    u_line = []
    for U in (5, 7, 11, 17, 25):
        r = eval_M5(16384, U, 160, W1[0], W1[1])
        assert r["id_err"] < 1e-9
        u_line.append(f"U={U}:{r['V_sc']:.2f}(diag={r['V_diag']/r['sc']:.2f})")
    print("  16384 U-scaling (W=1): " + ", ".join(u_line))

    for N_odd in (95, 121, 1001, 1019, 105):
        for r_o in (7, 13):
            if gcd(r_o, N_odd) == 1:
                for d_o in (1, 3, 5):
                    if gcd(d_o, N_odd) == 1:
                        assert Fraction(MU[d_o], TOT[d_o * r_o]) + Fraction(MU[2 * d_o], TOT[2 * d_o * r_o]) == 0
        U = 4 if N_odd < 500 else 6
        Y = max(5, int(N_odd ** 0.52))
        for Wf, W0, _ in (W1, Wsm):
            ro = eval_M5(N_odd, U, Y, Wf, W0)
            assert ro["id_err"] < 1e-9 and ro["main"] < sqrt(ro["V"] * ro["cost"])
    print("  5 Odd Controls {95, 121, 1001, 1019, 105}: exact d<->2d pairing & 0 false positives (W=1 & W_sm).")

    # --- Suite 4: Five Adversaries & Exact 3-Term Cancellation for w_evil ---
    print("\n[4.1] M5 Five Adversaries, Exact 3-Term w_evil Cancellation, Gauge Invariance & Siegel:")
    for N, U, Y in [(2038, 5, 50), (2310, 5, 55), (2310, 13, 55), (4096, 7, 70), (16384, 11, 160), (39998, 25, 100)]:
        w_del = [0.0] + [0.0 if (x in PSET and (N - x) in PSET) else 1.0 for x in range(1, N)]
        w_min = [0.0] + [1.0 - LIOUV[x] * LIOUV[N - x] for x in range(1, N)]
        w_ev = [0.0] + [(1.0 + (1.0 if x in PSET else 0.0) * LIOUV[N - x]) * (1.0 + LIOUV[x] * (1.0 if (N - x) in PSET else 0.0)) for x in range(1, N)]
        rt = eval_M5(N, U, Y, W1[0], W1[1])
        rd = eval_M5(N, U, Y, W1[0], W1[1], w_del)
        rm = eval_M5(N, U, Y, W1[0], W1[1], w_min)
        re = eval_M5(N, U, Y, W1[0], W1[1], w_ev)
        assert rt["id_err"] < 1e-9 and rd["id_err"] < 1e-9 and rm["id_err"] < 1e-9 and re["id_err"] < 1e-9
        assert sum(1 for (_, a, _), (_, b, _) in zip(rt["rows"], rd["rows"]) if abs(a - b) > 1e-12) == 0
        assert abs(rd["V"] - rt["V"]) < 1e-10
        T_arr = rt["T"]
        t2a = 2.0 * fsum(VON[x] * LIOUV[N - x] * VON[N - x] for x in range(1, N) if x in PSET)
        t2b = -2.0 * fsum(VON[x] * LIOUV[N - x] * T_arr[N - x] for x in range(1, N) if x in PSET)
        t3 = fsum(VON[x] * VON[N - x] for x in range(1, N) if x in PSET and (N - x) in PSET)
        assert abs((rt["G_CC"] + t2a + t2b + t3) - re["G_CC"]) < 1e-7
        print(f"  N={N:5d} (U={U:2d},Y={Y:3d}): V1/sc={rt['V_sc']:5.2f}, w_del G_CC={rd['G_CC']:+8.1f} | "
              f"w_-={rm['V']/rt['V']:.2f}x, w_evil={re['V']/rt['V']:.2f}x (e/m={re['V']/rm['V']:.2f}x) | "
              f"G_CC(e)={rt['G_CC']:.0f}+t2a({t2a:+.0f})+t2b({t2b:+.0f})+t3({t3:+.0f})={re['G_CC']:.0f}")

    # Gauge invariance & Siegel inert primes on N = 2038 (both W=1 & W_sm)
    N_g, U_g, Y_g, q_g = 2038, 5, 50, 1019
    lam_sgl = [VON[x] * (1 - leg(x, q_g)) for x in range(N_g)]
    mu_aq = [MU[x] * MU[x] * leg(x, q_g) for x in range(N_g)]
    for Wf, W0, wname in (W1, Wsm):
        rt = eval_M5(N_g, U_g, Y_g, Wf, W0)
        aU, g = rt["aU"], rt["g"]
        g_err = max(
            abs(fsum(aU[m] * leg(m, q_g) * (1.0 if Wf is None else Wf((m * r) / N_g)) * g[N_g - m * r] * leg(N_g - m * r, q_g)
                     for m in range(U_g + 1, (N_g - 1) // r + 1) if aU[m])
                - leg(-1, q_g) * leg(r, q_g) * Ig)
            for r, Ig, _ in rt["rows"]
        )
        assert g_err < 1e-12
        rs1 = eval_M5(N_g, U_g, Y_g, Wf, W0, lam_ovr=lam_sgl)
        rs2 = eval_M5(N_g, U_g, Y_g, Wf, W0, lam_ovr=lam_sgl, mu_ovr=mu_aq)
        print(f"  [2038 {wname}] chi_q gauge_err={g_err:.1e} | Siegel Lam_Sgl={rs1['V']/rt['V']:.2f}x, Lam_Sgl+a_q={rs2['V']/rt['V']:.2f}x")

    # --- Suite 5: Exact CS Floor, M5 Dynamic Reopt Wall (Repaired 2310 U=5 M=80), & Universal ppow Loophole ---
    print("\n[5.1] Exact CS Floor (incl. Signed Weight), M5 Reopt Wall & Universal M>=sqrt(N) ppow Loophole:")
    rb_s = eval_M5(2038, 5, 50, W1[0], W1[1])
    C_s = rb_s["C"]
    raw_sgn = [0.0 if (VON[x] > 0 and VON[2038 - x] > 0) else (1.5 if (x % 3 == 1) else -0.5) for x in range(2038)]
    sym_sgn = [0.5 * (raw_sgn[x] + raw_sgn[2038 - x]) if 1 <= x < 2038 else 0.0 for x in range(2038)]
    sc_sgn = rb_s["G_CC"] / fsum(sym_sgn[x] * C_s[x] * C_s[2038 - x] for x in range(1, 2038))
    r_sgn = eval_M5(2038, 5, 50, W1[0], W1[1], w_pair=lambda x, y: sc_sgn * sym_sgn[x])
    assert abs(r_sgn["G_LL"]) < 1e-10 and abs(r_sgn["G_CC"] - rb_s["G_CC"]) < 1e-9 and r_sgn["V"] >= rb_s["cs_fl"] - 1e-9
    print(f"  Signed hostile weight on 2038: G_LL=0, G_CC exact, V/CS_fl={r_sgn['V']/rb_s['cs_fl']:.3f} >= 1.000 (CS floor EXACT)")

    div_cache = {}
    for N, U, Y, M_box in [(2038, 5, 50, 5.0), (2310, 5, 55, 80.0), (2310, 13, 55, 80.0), (4096, 7, 70, 5.0)]:
        rb = eval_M5(N, U, Y, W1[0], W1[1])
        aU, g, C = rb["aU"], rb["g"], rb["C"]
        pairs = [(x, N - x) for x in range(1, N // 2 + 1)]
        mv = len(pairs)
        pidx = {}
        for j, (x, y) in enumerate(pairs):
            pidx[x] = j
            pidx[y] = j
        is_pp = [x in PSET and y in PSET for x, y in pairs]
        is_ppow = [VON[x] > 0.0 and VON[y] > 0.0 for x, y in pairs]

        L_rows, L_rhs = [], []
        for r, _, br in rb["rows"]:
            sr = sqrt(r)
            acc = {}
            for m in range(U + 1, (N - 1) // r + 1):
                am = aU[m]
                if am and g[N - m * r] != 0.0:
                    j = pidx[m * r]
                    acc[j] = acc.get(j, 0.0) + sr * am * g[N - m * r]
            L_rows.append(list(acc.items()))
            L_rhs.append(sr * br)

        row_GCC = [0.0] * mv
        for x in range(1, N):
            row_GCC[pidx[x]] += C[x] * C[N - x]
        GCC_1 = fsum(row_GCC)
        lo = [0.0] * mv
        w0_ppow = [0.0 if is_ppow[j] else 1.0 for j in range(mv)]
        w0_p = [0.0 if is_pp[j] else 1.0 for j in range(mv)]

        hi_ppow = [0.0 if is_ppow[j] else M_box for j in range(mv)]
        w_go, V_go, eq_go, lb_go = solve_single_eq_qp_fista(mv, L_rows, L_rhs, row_GCC, GCC_1, lo, hi_ppow, w0_ppow, iters=80, compute_lb=True)
        assert eq_go < 1e-8 and lb_go >= rb["cs_fl"] - 1e-3
        print(f"  N={N:4d} (U={U:2d}, M={int(M_box):2d}): V1/sc={rb['V_sc']:6.2f}, CS_fl/sc={rb['cs_sc']:6.2f} | "
              f"GCC_ONLY(ppow=0): V*/sc={V_go/rb['sc']:6.2f} (LB={lb_go/rb['sc']:6.2f} = {lb_go/rb['cs_fl']:.2f}x CS, maxw={max(w_go):.2f})")

        # Universal M = 80 >= sqrt(N) prime-power loophole (p=0 ONLY)
        hi_p80 = [0.0 if is_pp[j] else 80.0 for j in range(mv)]
        w_p80, V_p80, eq_p80, _ = solve_single_eq_qp_fista(mv, L_rows, L_rhs, row_GCC, GCC_1, lo, hi_p80, w0_p, iters=80, compute_lb=False)
        gll_pp80 = fsum(w_p80[pidx[x]] * VON[x] * VON[N - x] for x in range(1, N))
        assert eq_p80 < 1e-8 and V_p80 < rb["V"]
        print(f"    Universal ppow loophole (M=80, p=0 ONLY): V*/sc={V_p80/rb['sc']:6.2f} ({V_p80/rb['V']:.2f}x V1 < 1!), G_LL_ppow={gll_pp80:.1f}")

        # Multi-constraint DIV+PM checks (NO_GCC escape, GCC+DIV+PM wall, bounded M=5 stability)
        if N in (2038, 4096) or (N == 2310 and U == 13):
            if N not in div_cache:
                mult = [1.0 if x == y else 2.0 for x, y in pairs]
                d_rows = [mult]
                d_rhs = [fsum(mult)]
                r_pm = [(1.0 if x in PSET else 0.0) + (0.0 if x == y else (1.0 if y in PSET else 0.0)) for x, y in pairs]
                d_rows.append(r_pm)
                d_rhs.append(fsum(r_pm))
                for d in range(2, isqrt(N) + 1):
                    rd = [(1.0 if x % d == 0 else 0.0) + (0.0 if x == y else (1.0 if y % d == 0 else 0.0)) for x, y in pairs]
                    d_rows.append(rd)
                    d_rhs.append(fsum(rd))
                div_cache[N] = orthonormalize_gram(d_rows, d_rhs)
            Q_d, QT_d, c_d = div_cache[N]
            hi_p = [0.0 if is_pp[j] else M_box for j in range(mv)]
            _, V_ng, eq_ng, _ = solve_multi_eq_qp(
                mv, L_rows, L_rhs, Q_d, QT_d, c_d, lo, hi_p, w0_p,
                iters=40 if N != 2310 else 65, dyk_it=120 if N != 2310 else 250, compute_lb=False,
            )
            assert eq_ng < 1e-8 and V_ng < 0.60 * rb["V"]
            Q_a, QT_a, c_a = add_one_row_ortho(Q_d, QT_d, c_d, row_GCC, GCC_1)
            _, V_all, eq_all, lb_all = solve_multi_eq_qp(
                mv, L_rows, L_rhs, Q_a, QT_a, c_a, lo, hi_ppow, w0_ppow,
                iters=45 if N != 2310 else 60, dyk_it=140 if N != 2310 else 250, compute_lb=True,
            )
            assert eq_all < 1e-8 and lb_all >= rb["cs_fl"] - 1e-2
            extra_bnd = ""
            if M_box <= 5.0:
                w_pb, V_pb, eq_pb, lb_pb = solve_multi_eq_qp(mv, L_rows, L_rhs, Q_a, QT_a, c_a, lo, hi_p, w0_p, iters=45, dyk_it=160, compute_lb=True)
                gll_pb = fsum(w_pb[pidx[x]] * VON[x] * VON[N - x] for x in range(1, N))
                assert eq_pb < 1e-8 and lb_pb >= rb["cs_fl"]
                extra_bnd = f" | M=5(p=0 ONLY) V*={V_pb/rb['sc']:.2f}(LB={lb_pb/rb['cs_fl']:.2f}x CS, ppow={gll_pb:.0f})"
            print(f"    DIV+PM Reopt: NO_GCC={V_ng/rb['sc']:.2f}({V_ng/rb['V']:.2f}x V1) | "
                  f"GCC+DIV+PM(ppow=0)={V_all/rb['sc']:.2f}(LB={lb_all/rb['cs_fl']:.2f}x CS){extra_bnd}")

    # --- Suite 6: Repaired Analytic Dictionary (DIT E[a_U^2]=Theta(1), M5 L^5 vs Atom I O_kappa(1) / L^2) ---
    print("\n[6.1] Repaired Analytic Dictionary (DIT E[a_U^2]=Theta(1), M5 L^5 vs Atom I):")
    dit_parts = []
    for U in (10, 100, 1000):
        aU = [0] * (LIMIT + 1)
        for d in range(1, U + 1):
            md = MU[d]
            if md:
                for m in range(d, LIMIT + 1, d):
                    aU[m] += md
        cnt = LIMIT - U
        m1 = fsum(abs(aU[m]) for m in range(U + 1, LIMIT + 1)) / cnt
        m2 = fsum(aU[m] * aU[m] for m in range(U + 1, LIMIT + 1)) / cnt
        assert 0.30 < m2 < 0.60
        dit_parts.append(f"U={U}:E|aU|={m1:.4f},E[aU^2]={m2:.4f}")
    print("  DIT check (Theta(1), NOT log U): " + " | ".join(dit_parts))

    for N, U, Y in [(2038, 5, 50), (4096, 7, 70), (16384, 11, 160), (39998, 14, 247)]:
        rm = eval_M5(N, U, Y, W1[0], W1[1])
        L = log(N)
        eT = fsum(abs(rm["T"][x]) for x in range(1, N)) / N
        E_nar = [p for p in PRIMES if 3 <= p <= isqrt(isqrt(N)) + 4 and N % p != 0]

        def atom1_c_outer(z_cut):
            by_C = {}
            C_full = set()
            P_hits = 0
            for J in E_nar:
                for C in range(max(J + 1, (N // 3 + J) // J), (2 * N // 3) // J + 1):
                    if MU[C] == 0 or LPF[C] <= J:
                        continue
                    A = N - J * C
                    if not (N / 3.0 < A < 2.0 * N / 3.0):
                        continue
                    C_full.add(C)
                    if MU[A] == 0 or LPF[A] <= z_cut or gcd(J * C, A) != 1:
                        continue
                    by_C.setdefault(C, []).append((J, A))
                    if A in PSET:
                        P_hits += 1
            nB = sum(len(v) for v in by_C.values())
            nC = len(by_C)
            l1 = fsum(len(v) * (len(v) - 1) for v in by_C.values())
            t_b = (nB * nB) / max(1, nC)
            t_p = (P_hits * P_hits) / max(1, len(C_full))
            return by_C, nB, nC, l1, t_b, t_p

        by_C2, nB2, _, l1_2, tb_2, tp_2 = atom1_c_outer(2)
        _, _, _, l1_k, _, tp_k = atom1_c_outer(max(2, int(N ** 0.15)))
        aq_chk = ""
        if N == 2038:
            q = N // 2
            a_q = [MU[n] * MU[n] * leg(n, q) for n in range(N)]
            v_aq = fsum((fsum(a_q[J] * a_q[A] for J, A in lst)) ** 2 for lst in by_C2.values())
            assert abs(v_aq - (nB2 + l1_2)) < 1e-9
            aq_chk = " (a_q sat=100%)"
        print(f"  N={N:5d} (L={L:5.2f}): M5 L1_off/targ={rm['L1_off']/rm['sc']:6.1f} (E|T|/L={eT/L:.3f}, asymp L^5) | "
              f"AtomI(z=2): L1/t_B={l1_2/tb_2:.2f}, L1/t_P={l1_2/tp_2:.2f} (grows ~L^2) | "
              f"AtomI(z=N^0.15): L1/t_P={l1_k/tp_k:.2f} (O_kappa(1)){aq_chk}")


def main():
    suite_1_and_2_target_A()
    suite_3_to_6_target_B()
    print("\nALL 6 SUITES PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
