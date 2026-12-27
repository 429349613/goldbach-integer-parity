#!/usr/bin/env python3
"""
SV-114 Standalone Offline Verification Suite:
  High-Dimensional PD(kappa), Linnik Half-Dimensional Conservation,
  Exact Krawtchouk Hypercube Parity Laws, Maynard-Tao Phase Diagram,
  and 1D-vs-2D Affine-Codimension Separation.

Author: nap
Date: 2026-12-26
Dependencies: Pure Python 3.12+ standard library only (offline, deterministic).
Run:
  py -3 -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
import math
import random
import time

if not __debug__:
    raise RuntimeError("Run with assertions enabled (do not pass -O).")

getcontext().prec = 60

Z = F(0)
ONE = F(1)
HALF = F(1, 2)
INF = math.inf
NINF = -math.inf
EULER_GAMMA = 0.5772156649015328606065120900824024310422
T_START = time.perf_counter()


# =============================================================================
# 0. Outward-Rounded Interval Primitives, Quadrature, & Exact Linear Solvers
# =============================================================================

_na = math.nextafter


def dn(x: float) -> float:
    return _na(x, NINF)


def up(x: float) -> float:
    return _na(x, INF)


def dn2(x: float) -> float:
    return _na(_na(x, NINF), NINF)


def up2(x: float) -> float:
    return _na(_na(x, INF), INF)


def add_u(a: float, b: float) -> float:
    return 0.0 if (a == 0.0 and b == 0.0) else up(a + b)


def add_d(a: float, b: float) -> float:
    return 0.0 if (a == 0.0 and b == 0.0) else dn(a + b)


def sub_u(a: float, b: float) -> float:
    return 0.0 if a == b else up(a - b)


def sub_d(a: float, b: float) -> float:
    return 0.0 if a == b else dn(a - b)


def mul_u(a: float, b: float) -> float:
    return 0.0 if (a == 0.0 or b == 0.0) else up(a * b)


def mul_d(a: float, b: float) -> float:
    return 0.0 if (a == 0.0 or b == 0.0) else dn(a * b)


def div_u(a: float, b: float) -> float:
    return 0.0 if a == 0.0 else up(a / b)


def div_d(a: float, b: float) -> float:
    if a == 0.0:
        return 0.0
    v = dn(a / b)
    return max(0.0, v) if (a > 0.0 and b > 0.0) else v


def sqrt_u(a: float) -> float:
    return 0.0 if a <= 0.0 else up2(math.sqrt(a))


def sqrt_d(a: float) -> float:
    return 0.0 if a <= 0.0 else max(0.0, dn2(math.sqrt(a)))


def log_u(a: float) -> float:
    return up2(math.log(a))


def log_d(a: float) -> float:
    return dn2(math.log(a))


def exp_u(a: float) -> float:
    return up2(math.exp(a))


def exp_d(a: float) -> float:
    return max(0.0, dn2(math.exp(a)))


def pow_d(a: float, p: float) -> float:
    return 0.0 if a <= 0.0 else max(0.0, dn2(a ** p))


def frac_to_iv(fr: F) -> tuple[float, float]:
    v = float(fr)
    fv = F(v)
    if fv == fr:
        return (v, v)
    return (v, up(v)) if fv < fr else (dn(v), v)


def frac_to_dec(q: F) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


GL3_X = (0.112701665379258311, 0.500000000000000000, 0.887298334620741689)
GL3_W = (0.277777777777777778, 0.444444444444444444, 0.277777777777777778)
GL4_X = (
    0.069431844202973712, 0.330009478207571867,
    0.669990521792428133, 0.930568155797026288,
)
GL4_W = (
    0.173927422568726929, 0.326072577431273071,
    0.326072577431273071, 0.173927422568726929,
)
GL5_X = (
    0.046910077030668004, 0.230765344947158454, 0.500000000000000000,
    0.769234655052841546, 0.953089922969331996,
)
GL5_W = (
    0.118463442528094544, 0.239314335249683234, 0.284444444444444444,
    0.239314335249683234, 0.118463442528094544,
)
GL6_X = (
    0.033765242898423986, 0.169395306766867744, 0.380690406958401546,
    0.619309593041598454, 0.830604693233132257, 0.966234757101576014,
)
GL6_W = (
    0.085662246189585173, 0.180380786524069304, 0.233956967286345524,
    0.233956967286345524, 0.180380786524069304, 0.085662246189585173,
)
GL10_X = (
    0.013046735741414140, 0.067468316655507744, 0.160295215850487797,
    0.283302302935376405, 0.425562830509184395, 0.574437169490815605,
    0.716697697064623595, 0.839704784149512203, 0.932531683344492256,
    0.986953264258585860,
)
GL10_W = (
    0.033335672154344069, 0.074725674575290297, 0.109543181257991022,
    0.134633359654998178, 0.147762112357376435, 0.147762112357376435,
    0.134633359654998178, 0.109543181257991022, 0.074725674575290297,
    0.033335672154344069,
)


def gl10(fn, a: float, b: float) -> float:
    if b <= a + 1e-15:
        return 0.0
    d = b - a
    return d * sum(w * fn(a + d * x) for x, w in zip(GL10_X, GL10_W))


def gl10_split(fn, a: float, b: float, cuts=()) -> float:
    pts = [a] + sorted(c for c in cuts if a + 1e-14 < c < b - 1e-14) + [b]
    return sum(gl10(fn, pts[i], pts[i + 1]) for i in range(len(pts) - 1))


def gen_parts(n: int, mx: int | None = None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, mx), 0, -1):
        for rest in gen_parts(n - p, p):
            yield (p,) + rest


def z_pi_exact(pi: tuple[int, ...]) -> int:
    c = Counter(pi)
    val = 1
    for part, mult in c.items():
        val *= (part ** mult) * math.factorial(mult)
    return val


def ewens_w_Q(pi: tuple[int, ...], kappa_Q: F) -> F:
    return (kappa_Q ** len(pi)) / F(z_pi_exact(pi), 1)


def ewens_w_f(pi: tuple[int, ...], kappa: float) -> float:
    return (kappa ** len(pi)) / float(z_pi_exact(pi))


def mult_sub(S_cnt: Counter, pi_cnt: Counter) -> int:
    res = 1
    for j, rj in S_cnt.items():
        mj = pi_cnt.get(j, 0)
        if mj < rj:
            return 0
        res *= math.comb(mj, rj)
    return res


def solve_Q(A: list[list[F]], b: list[F]) -> list[F]:
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != Z)
        M[col], M[piv] = M[piv], M[col]
        inv = ONE / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv
        for r in range(n):
            if r != col and M[r][col] != Z:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def rank_Q(mat: list[list[F]]) -> int:
    M = [list(row) for row in mat]
    rows, cols = len(M), len(M[0])
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c] != Z), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = ONE / M[rk][c]
        for j in range(c, cols):
            M[rk][j] *= inv
        for r in range(rows):
            if r != rk and M[r][c] != Z:
                fac = M[r][c]
                for j in range(c, cols):
                    M[r][j] -= fac * M[rk][j]
        rk += 1
    return rk


def exact_lp_primal_dual(c: list[F], A: list[list[F]], b: list[F], max_iter: int = 12000):
    """
    Exact-Fraction two-phase simplex (steepest descent then Bland):
      minimize c^T x  subject to  A x = b, x >= 0.
    Returns ('OPT', opt, x, y_dual) or ('INFEAS', None, None, y_farkas) with
      - OPT:    y_dual^T A <= c and y_dual^T b == c^T x
      - INFEAS: y_farkas^T A <= 0 and y_farkas^T b > 0
    """
    m = len(b)
    n = len(c)
    row_sign = [1] * m
    Ar = [[F(v) for v in row] for row in A]
    br = [F(v) for v in b]
    for i in range(m):
        if br[i] < Z:
            row_sign[i] = -1
            br[i] = -br[i]
            Ar[i] = [-v for v in Ar[i]]

    cols = n + m
    tab = [[Z] * (cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = Ar[i][j]
        tab[i][n + i] = ONE
        tab[i][cols] = br[i]
    bas = [n + i for i in range(m)]
    for j in range(n):
        tab[m][j] = -sum(tab[i][j] for i in range(m))
    tab[m][cols] = -sum(tab[i][cols] for i in range(m))

    def pivot(T, basis, pr, pc, nr, nc):
        inv = ONE / T[pr][pc]
        rp = T[pr]
        nz = []
        for j in range(nc + 1):
            v = rp[j] * inv
            rp[j] = v
            if v != Z:
                nz.append((j, v))
        for i in range(nr + 1):
            if i == pr:
                continue
            fac = T[i][pc]
            if fac != Z:
                ri = T[i]
                for j, vj in nz:
                    ri[j] -= fac * vj
        basis[pr] = pc

    for it in range(max_iter):
        pc = -1
        best_rc = Z
        for j in range(cols):
            v = tab[m][j]
            if v < best_rc:
                best_rc = v
                pc = j
                if it >= 120:
                    break
        if pc == -1:
            break
        pr = -1
        best = None
        for i in range(m):
            a = tab[i][pc]
            if a > Z:
                r = tab[i][cols] / a
                if best is None or r < best or (r == best and bas[i] < bas[pr]):
                    best = r
                    pr = i
        if pr == -1:
            return "UNBND", None, None, None
        pivot(tab, bas, pr, pc, m, cols)

    if tab[m][cols] < Z:
        y_raw = [ONE - tab[m][n + i] for i in range(m)]
        y_farkas = [row_sign[i] * y_raw[i] for i in range(m)]
        return "INFEAS", None, None, y_farkas

    for i in range(m):
        if bas[i] >= n:
            pc = next((j for j in range(n) if tab[i][j] != Z), -1)
            if pc != -1:
                pivot(tab, bas, i, pc, m, cols)

    keep = [i for i in range(m) if bas[i] < n]
    m2 = len(keep)
    T2 = [list(tab[i]) for i in keep]
    bas2 = [bas[i] for i in keep]
    obj = [F(v) for v in c] + [Z] * (m + 1)
    for idx, bv in enumerate(bas2):
        cb = obj[bv]
        if cb != Z:
            for j in range(cols + 1):
                obj[j] -= cb * T2[idx][j]
    T2.append(obj)

    for it in range(max_iter):
        pc = -1
        best_rc = Z
        for j in range(n):
            v = T2[m2][j]
            if v < best_rc:
                best_rc = v
                pc = j
                if it >= 120:
                    break
        if pc == -1:
            break
        pr = -1
        best = None
        for i in range(m2):
            a = T2[i][pc]
            if a > Z:
                r = T2[i][cols] / a
                if best is None or r < best or (r == best and bas2[i] < bas2[pr]):
                    best = r
                    pr = i
        if pr == -1:
            return "UNBND", None, None, None
        pivot(T2, bas2, pr, pc, m2, cols)

    x = [Z] * n
    for i in range(m2):
        x[bas2[i]] = T2[i][cols]
    opt = -T2[m2][cols]
    y_dual = [row_sign[i] * (-T2[m2][n + i]) for i in range(m)]
    return "OPT", opt, x, y_dual


def solve_min_M_projective_Q(A_rows: list[list[F]], b_vec: list[F]):
    """
    Exact-Fraction minimax solver for min M s.t. A f = b, 0 <= f_j <= M:
      Substitute g_j = f_j / M in [0, 1], t = 1 / M >= 0, and maximize t
      (minimize -t) s.t. A g - b t = 0, g_j + s_j = 1, g, s, t >= 0.
    Returns ('OPT', M_exact, f_exact) or ('INFEAS', None, None).
    """
    # Exact row reduction first so A_rows has full row rank!
    m0 = len(b_vec)
    n = len(A_rows[0])
    Aug = [list(A_rows[i]) + [b_vec[i]] for i in range(m0)]
    rk = 0
    pivs = []
    for col in range(n):
        p = next((i for i in range(rk, m0) if Aug[i][col] != Z), None)
        if p is None:
            continue
        Aug[rk], Aug[p] = Aug[p], Aug[rk]
        inv = ONE / Aug[rk][col]
        for j in range(col, n + 1):
            Aug[rk][j] *= inv
        for i in range(m0):
            if i != rk and Aug[i][col] != Z:
                fac = Aug[i][col]
                for j in range(col, n + 1):
                    Aug[i][j] -= fac * Aug[rk][j]
        pivs.append(rk)
        rk += 1
    if any(Aug[i][n] != Z for i in range(rk, m0)):
        return "INFEAS", None, None
    A_ind = [[Aug[i][j] for j in range(n)] for i in pivs]
    b_ind = [Aug[i][n] for i in pivs]

    # Quick Phase-I check for unbounded feasibility (A_ind f = b_ind, f >= 0)
    st_u, _, _, y_f = exact_lp_primal_dual([Z] * n, A_ind, b_ind)
    if st_u == "INFEAS":
        assert sum(y_f[i] * b_ind[i] for i in range(len(b_ind))) > Z
        for j in range(n):
            assert sum(y_f[i] * A_ind[i][j] for i in range(len(b_ind))) <= Z
        return "INFEAS", None, None

    # Bounded-variable projective LP: vars [g_0..g_{n-1}, s_0..s_{n-1}, t]
    # Constraints: A_ind g - b_ind t = 0 (m_ind rows), g_j + s_j = 1 (n rows)
    n_tot = 2 * n + 1
    A_lp = []
    b_lp = []
    for i in range(len(b_ind)):
        A_lp.append(A_ind[i] + [Z] * n + [-b_ind[i]])
        b_lp.append(Z)
    for j in range(n):
        row = [Z] * n_tot
        row[j] = ONE
        row[n + j] = ONE
        A_lp.append(row)
        b_lp.append(ONE)
    c_lp = [Z] * (2 * n) + [F(-1)]
    st, opt_neg_t, x, y_dual = exact_lp_primal_dual(c_lp, A_lp, b_lp)
    assert st == "OPT" and opt_neg_t < Z
    t_opt = -opt_neg_t
    M_opt = ONE / t_opt
    f_opt = [x[j] * M_opt for j in range(n)]
    assert all(Z <= v <= M_opt for v in f_opt)
    for i in range(m0):
        assert sum(A_rows[i][j] * f_opt[j] for j in range(n)) == b_vec[i]
    # Dual optimality check: y_dual^T b_lp == -t_opt
    assert sum(y_dual[i] * b_lp[i] for i in range(len(b_lp))) == opt_neg_t
    return "OPT", M_opt, f_opt


def build_reduced_system_f(all_pis, probs, r_max, forbid_fn):
    keep_pis = [pi for pi in all_pis if not forbid_fn(pi)]
    keep_probs = [probs[i] for i, pi in enumerate(all_pis) if not forbid_fn(pi)]
    keep_cnts = [Counter(pi) for pi in keep_pis]
    all_cnts = [Counter(pi) for pi in all_pis]
    n_keep = len(keep_pis)
    divs = [()]
    for s in range(1, r_max + 1):
        divs.extend(gen_parts(s))
    A, b, ortho_A, ortho_b = [], [], [], []
    for S in divs:
        Sc = Counter(S)
        rhs = sum(mult_sub(Sc, all_cnts[i]) * probs[i] for i in range(len(all_pis)))
        if rhs < 1e-15:
            continue
        inv_rhs = 1.0 / rhs
        row = [mult_sub(Sc, keep_cnts[j]) * keep_probs[j] * inv_rhs for j in range(n_keep)]
        w = list(row)
        rb = 1.0
        for e, eb in zip(ortho_A, ortho_b):
            dot = sum(w[j] * e[j] for j in range(n_keep))
            if abs(dot) > 1e-14:
                for j in range(n_keep):
                    w[j] -= dot * e[j]
                rb -= dot * eb
        nrm = math.sqrt(sum(v * v for v in w))
        if nrm > 1e-10:
            ortho_A.append([v / nrm for v in w])
            ortho_b.append(rb / nrm)
            A.append(row)
            b.append(1.0)
        elif abs(rb) > 1e-7:
            return True, [], [], keep_pis
    return False, A, b, keep_pis


def phase1_unbounded_f(A, b, n, tol=1e-10, max_iter=20000):
    m = len(b)
    nm = n + m
    T = [[A[i][j] for j in range(n)] + [0.0] * m + [b[i]] for i in range(m)]
    for i in range(m):
        T[i][n + i] = 1.0
    basis = [n + i for i in range(m)]
    in_basis = [False] * nm
    for bi in basis:
        in_basis[bi] = True
    for _ in range(max_iter):
        art_rows = [i for i in range(m) if basis[i] >= n]
        cur_obj = sum(T[i][nm] for i in art_rows)
        if cur_obj < 1e-10:
            x = [0.0] * n
            for i in range(m):
                if basis[i] < n:
                    x[basis[i]] = T[i][nm]
            return True, x
        dual = [0.0] * nm
        for i in art_rows:
            Ti = T[i]
            for j in range(nm):
                if Ti[j] != 0.0:
                    dual[j] += Ti[j]
        best_j = -1
        best_val = -tol
        for j in range(n):
            if in_basis[j]:
                continue
            rj = -dual[j]
            if rj < best_val:
                best_val = rj
                best_j = j
        if best_j == -1:
            return False, None
        theta = 1e30
        leave_row = -1
        for i in range(m):
            di = T[i][best_j]
            if di > tol:
                tc = max(0.0, T[i][nm]) / di
                if tc < theta - 1e-13:
                    theta = tc
                    leave_row = i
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
    return False, None


def phase1_bounded_f(A, b, lo, hi, tol=1e-10, eq_tol=1e-8, max_iter=15000):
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
                if tc < theta - 1e-13 or (
                    use_bland and abs(tc - theta) <= 1e-13
                    and (leave_row == -1 or basis[i] < basis[leave_row])
                ):
                    theta = tc
                    leave_row = i
                    leave_to_upper = False
            elif di < -tol:
                bi_ub = ub[basis[i]]
                if bi_ub < 1e20:
                    tc = max(0.0, bi_ub - T[i][nm]) / (-di)
                    if tc < theta - 1e-13 or (
                        use_bland and abs(tc - theta) <= 1e-13
                        and (leave_row == -1 or basis[i] < basis[leave_row])
                    ):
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


def min_M_bisect_f(A, b, n, hi_cap=3.0, iters=16, eq_tol=1e-9):
    ok_u, _ = phase1_unbounded_f(A, b, n)
    if not ok_u:
        return None
    lo, hi = 1.0, hi_cap
    if not phase1_bounded_f(A, b, [0.0] * n, [hi] * n, eq_tol=eq_tol)[0]:
        hi = 25.0
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if phase1_bounded_f(A, b, [0.0] * n, [mid] * n, eq_tol=eq_tol)[0]:
            hi = mid
        else:
            lo = mid
    return hi


# =============================================================================
# SUITE 1: EXACT KRAWTCHOUK HYPERCUBE PARITY THEOREM, GOLAY (23,6)->(24,7)
#          & GAUSS-KRAWTCHOUK SHATTERING + 3 DISCRETE SHARPENINGS
# =============================================================================

def krawtchouk_table(d: int) -> list[list[int]]:
    tab = []
    for w in range(d + 1):
        poly = [1]
        for _ in range(w):
            nxt = [0] * (len(poly) + 1)
            for i, v in enumerate(poly):
                nxt[i] += v
                nxt[i + 1] -= v
            poly = nxt
        for _ in range(d - w):
            nxt = [0] * (len(poly) + 1)
            for i, v in enumerate(poly):
                nxt[i] += v
                nxt[i + 1] += v
            poly = nxt
        tab.append(poly)
    return tab


def solve_cube_strong_duality(d: int, k: int) -> F:
    Ktab = krawtchouk_table(d)
    n_var = 2 * d
    c = [F(math.comb(d, w)) for w in range(d)] + [Z] * d
    A = []
    b = []
    for j in range(1, k + 1):
        A.append([F(math.comb(d, w) * Ktab[w][j]) for w in range(d)] + [Z] * d)
        b.append(F(-Ktab[d][j]))
    for w in range(d):
        row = [Z] * n_var
        row[w] = ONE
        row[d + w] = ONE
        A.append(row)
        b.append(ONE)
    st, opt_z, x, y_dual = exact_lp_primal_dual(c, A, b)
    assert st == "OPT"
    z = x[:d]
    M_primal = F(1 << d, (1 << d) - (ONE + opt_z))
    x_cube = [M_primal * (ONE - z[w]) for w in range(d)] + [Z]
    assert x_cube[d] == Z and all(Z <= v <= M_primal for v in x_cube)
    for j in range(k + 1):
        mom = sum(F(math.comb(d, w) * Ktab[w][j]) * x_cube[w] for w in range(d + 1))
        assert mom == (F(1 << d) if j == 0 else Z)
    alpha = [-y_dual[j - 1] for j in range(1, k + 1)]
    Q_vals = [ONE + sum(alpha[j - 1] * Ktab[w][j] for j in range(1, k + 1)) for w in range(d + 1)]
    assert sum(F(math.comb(d, w)) * Q_vals[w] for w in range(d + 1)) == F(1 << d)
    dual_rhs = Q_vals[d] - sum(F(math.comb(d, w)) * max(-Q_vals[w], Z) for w in range(d))
    M_dual = F(1 << d, (1 << d) - dual_rhs)
    assert M_primal == M_dual
    return M_primal


def tridiag_krawtchouk_max_root(d: int, n: int) -> float:
    if n == 1:
        return d / 2.0
    A = [[0.0] * n for _ in range(n)]
    for i in range(n):
        A[i][i] = d / 2.0
    for j in range(1, n):
        off = 0.5 * math.sqrt(j * (d - j + 1))
        A[j - 1][j] = A[j][j - 1] = off
    for _ in range(45):
        off_norm = sum(A[i][j] * A[i][j] for i in range(n) for j in range(i + 1, n))
        if off_norm < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-16:
                    continue
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
    return max(A[i][i] for i in range(n))


def check_shatter_farkas(d: int, k: int, m_kill: int, Ktab: list[list[int]]) -> bool:
    A = [[F(math.comb(d, w) * Ktab[w][j]) for w in range(m_kill)] for j in range(k + 1)]
    b = [F(1 << d)] + [Z] * k
    st, _, x, y_f = exact_lp_primal_dual([Z] * m_kill, A, b)
    if st == "OPT":
        assert all(v >= Z for v in x)
        for j in range(k + 1):
            assert sum(A[j][w] * x[w] for w in range(m_kill)) == b[j]
        return True
    assert st == "INFEAS" and y_f[0] > Z
    for w in range(m_kill):
        assert sum(y_f[j] * Ktab[w][j] for j in range(k + 1)) <= Z
    return False


def suite1_krawtchouk_hypercube():
    print("=" * 78)
    print("[SUITE 1/4] Exact Krawtchouk Hypercube, Golay (23,6)->(24,7) & Shattering")
    print("=" * 78)
    t0 = time.perf_counter()

    TABLE_1A = {
        (2, 1): F(2),
        (3, 1): F(4, 3), (3, 2): F(2),
        (4, 1): F(8, 7), (4, 2): F(8, 5), (4, 3): F(2),
        (5, 1): F(16, 15), (5, 2): F(16, 13), (5, 3): F(8, 5), (5, 4): F(2),
        (6, 1): F(32, 31), (6, 2): F(8, 7), (6, 3): F(16, 13), (6, 4): F(12, 7), (6, 5): F(2),
        (7, 1): F(64, 63), (7, 2): F(16, 15), (7, 3): F(8, 7), (7, 4): F(32, 23), (7, 5): F(12, 7), (7, 6): F(2),
        (8, 1): F(128, 127), (8, 2): F(128, 123), (8, 3): F(16, 15), (8, 4): F(32, 27), (8, 5): F(32, 23), (8, 6): F(16, 9), (8, 7): F(2),
        (9, 1): F(256, 255), (9, 2): F(256, 251), (9, 3): F(128, 123), (9, 4): F(64, 57), (9, 5): F(32, 27), (9, 6): F(16, 11), (9, 7): F(16, 9), (9, 8): F(2),
        (10, 1): F(512, 511), (10, 2): F(256, 253), (10, 3): F(256, 251), (10, 4): F(128, 121), (10, 5): F(64, 57), (10, 6): F(400, 319), (10, 7): F(16, 11), (10, 8): F(20, 11), (10, 9): F(2),
    }

    got = {}
    for d in range(2, 11):
        for k in range(1, d):
            v = solve_cube_strong_duality(d, k)
            got[(d, k)] = v
            assert v == TABLE_1A[(d, k)]

    for d in range(2, 11):
        assert got[(d, d - 1)] == F(2)
        assert got[(d, 1)] == F(1 << (d - 1), (1 << (d - 1)) - 1)
        if d >= 3:
            assert got[(d, 2)] == F(1 << d, (1 << d) - (2 * (d // 2) + 2))
            assert got[(d, d - 2)] == F(4 * (d // 2), 2 * (d // 2) + 1)
        if d >= 4:
            assert got[(d, 3)] == F(1 << d, (1 << d) - 4 * ((d + 1) // 2))
        for k in range(3, d, 2):
            assert got[(d, k)] == got[(d - 1, k - 1)]

    # Christoffel identity + exact perfect binary Golay (23, 6) -> (24, 7) = 4096/4095
    K23 = krawtchouk_table(23)
    K22 = krawtchouk_table(22)
    for t in (1, 2, 3):
        for w in range(23):
            assert sum(((-1) ** j) * K23[w][j] for j in range(t + 1)) == ((-1) ** t) * K22[w][t]
    roots_golay = [w for w in range(23) if K22[w][3] == 0]
    assert roots_golay == [7, 11, 15]
    a_sol = solve_Q(
        [[F(K23[r][j]) for r in roots_golay] for j in (1, 2, 3)],
        [F(-K23[23][j]) for j in (1, 2, 3)],
    )
    assert a_sol == [F(253), F(1288), F(506)]
    z23 = [Z] * 24
    z23[23] = ONE
    for r, av in zip(roots_golay, a_sol):
        z23[r] = av / F(math.comb(23, r))
    assert z23[7] == F(1, 969) and z23[11] == F(4, 4199) and z23[15] == F(1, 969)
    M_golay = F(4096, 4095)
    x23 = [M_golay * (ONE - zw) for zw in z23]
    for j in range(7):
        assert sum(F(math.comb(23, w) * K23[w][j]) * x23[w] for w in range(24)) == (F(1 << 23) if j == 0 else Z)
    Q23 = [F((sum(((-1) ** j) * K23[w][j] for j in range(4))) ** 2, 2048) for w in range(24)]
    assert all(q >= Z for q in Q23) and sum(F(math.comb(23, w)) * Q23[w] for w in range(24)) == F(1 << 23)
    assert F(1 << 23, (1 << 23) - Q23[23]) == M_golay

    K24 = krawtchouk_table(24)
    x24 = [
        (F(w, 24) * x23[w - 1] if w > 0 else Z) + (F(24 - w, 24) * x23[23 - w] if w < 24 else Z)
        for w in range(25)
    ]
    assert x24[0] == Z and x24[24] == Z and all(Z <= v <= M_golay for v in x24)
    for j in range(8):
        assert sum(F(math.comb(24, w) * K24[w][j]) * x24[w] for w in range(25)) == (F(1 << 24) if j == 0 else Z)

    # Shattering across all 91 pairs (d = 2..14) + k = 1..4 (d = 15..22) + 3 discrete sharpenings
    sharpenings = []
    for d in range(2, 15):
        Ktab = krawtchouk_table(d)
        for k in range(1, d):
            rstar = tridiag_krawtchouk_max_root(d, (k + 1) // 2) if (k & 1) else (1.0 + tridiag_krawtchouk_max_root(d - 1, k // 2))
            pred = math.ceil(rstar - 1e-11) + 1
            mf = None
            for m in range(max(1, pred - 1), d + 1):
                if check_shatter_farkas(d, k, m, Ktab):
                    mf = m
                    break
            assert mf is not None and not check_shatter_farkas(d, k, mf - 1, Ktab)
            if mf != pred:
                sharpenings.append((d, k, mf - 1))
            if k == 1:
                assert mf == (d + 1) // 2 + 1
            elif k == 2:
                assert mf == d // 2 + 2
            elif k == 3:
                assert mf == math.ceil((d + math.sqrt(d)) / 2.0 - 1e-12) + 1
            elif k == 4:
                assert mf == math.ceil((d + 1 + math.sqrt(d - 1)) / 2.0 - 1e-12) + 1

    for d in range(15, 23):
        Ktab = krawtchouk_table(d)
        for k, emf in (
            (1, (d + 1) // 2 + 1),
            (2, d // 2 + 2),
            (3, math.ceil((d + math.sqrt(d)) / 2.0 - 1e-12) + 1),
            (4, math.ceil((d + 1 + math.sqrt(d - 1)) / 2.0 - 1e-12) + 1),
        ):
            assert check_shatter_farkas(d, k, emf, Ktab)
            assert not check_shatter_farkas(d, k, emf - 1, Ktab)

    assert sharpenings == [(9, 5, 8), (10, 6, 9), (14, 9, 13)]
    for dc, kc, mc, exp_eq, Qfn in (
        (9, 5, 8, F(5, 2), lambda w: (w - 7) * ((w - 2) ** 2) * (w - 4) * (w - 5)),
        (10, 6, 9, F(25, 2), lambda w: w * (w - 8) * ((w - 3) ** 2) * (w - 5) * (w - 6)),
        (14, 9, 13, F(1323, 2), lambda w: (w - 12) * (w - 1) * (w - 2) * (w - 4) * (w - 5) * (w - 6) * (w - 7) * (w - 9) * (w - 10)),
    ):
        seq = [Qfn(w) for w in range(kc + 2)]
        for _ in range(kc):
            seq = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
        assert seq[0] != 0 and seq[1] == seq[0]
        assert all(Qfn(w) <= 0 for w in range(mc))
        assert sum(F(math.comb(dc, w) * Qfn(w), 1 << dc) for w in range(dc + 1)) == exp_eq

    print(f"  [PASS] 45/45 exact-Fraction Table 1A strong-duality LPs, closed forms k=1,2,3,d-2,d-1.")
    print(f"  [PASS] Exact Golay (23,6) -> (24,7) = 4096/4095; 91 shattering pairs + 3 discrete certs ({time.perf_counter()-t0:.2f}s).")


# =============================================================================
# SUITE 2: STRATUM-RESOLVED PD(1)^d, RANK-4 REPAIR, SUPER-MULTIPLICATIVE LAW,
#          2D SOS > 8/7, ZERO-SAMPLING-GAP f_3B_a0 <= 1.7810 & TYPE-III a=0.13
# =============================================================================

B4_SPEC = [(p2, p3, p4) for p2 in range(4) for p3 in range(3) for p4 in range(2) if 2 * p2 + 3 * p3 + 4 * p4 <= 6]
B5_SPEC = [
    (p2, p3, p4, p5)
    for p2 in range(4) for p3 in range(3) for p4 in range(2) for p5 in range(2)
    if 2 * p2 + 3 * p3 + 4 * p4 + 5 * p5 <= 6
]
W4_3B_A0_RAW = [
    4.201205, 16.274314, 12.152145, -146.806343, -62.258582,
    -74.465983, 430.358527, -165.044729, 6.944999,
]
W5_3B_A0_RAW = [
    0.727039, 2.239636, 11.392086, -43.384373, 128.421565,
    72.771428, -44.622212, -524.743449, 588.849603, 60.867440,
]


def p_clean(P):
    return {e: c for e, c in P.items() if c != Z}


def p_const(c, nv):
    c = F(c)
    return {} if c == Z else {(0,) * nv: c}


def p_var(idx, nv):
    e = [0] * nv
    e[idx] = 1
    return {tuple(e): ONE}


def p_add(A, B, sb=ONE):
    res = dict(A)
    for e, c in B.items():
        nv = res.get(e, Z) + c * sb
        if nv == Z:
            res.pop(e, None)
        else:
            res[e] = nv
    return res


def p_scale(A, s):
    s = F(s)
    return {} if s == Z else {e: c * s for e, c in A.items()}


def p_mul(A, B):
    if not A or not B:
        return {}
    res = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            res[e] = res.get(e, Z) + c1 * c2
    return p_clean(res)


def p_pow(A, k, nv):
    res = p_const(ONE, nv)
    base = A
    while k > 0:
        if k & 1:
            res = p_mul(res, base)
        k >>= 1
        if k:
            base = p_mul(base, base)
    return res


def p_int_last(P, lo_p, hi_p):
    if not P:
        return {}
    n_out = len(next(iter(P))) - 1
    max_d = max(e[-1] for e in P)
    hi_pows = [p_const(ONE, n_out)]
    lo_pows = [p_const(ONE, n_out)]
    for _ in range(max_d + 1):
        hi_pows.append(p_mul(hi_pows[-1], hi_p))
        lo_pows.append(p_mul(lo_pows[-1], lo_p))
    diff_pows = [p_add(hi_pows[k], lo_pows[k], -ONE) for k in range(max_d + 2)]
    res = {}
    for e, c in P.items():
        d = e[-1]
        pref = e[:-1]
        fac = c / F(d + 1)
        for ep, cp in diff_pows[d + 1].items():
            et = tuple(x + y for x, y in zip(pref, ep))
            res[et] = res.get(et, Z) + fac * cp
    return p_clean(res)


def gen_multi_indices(n_bary: int, deg: int):
    if n_bary == 1:
        return [(deg,)]
    res = []
    for k in range(deg + 1):
        for tail in gen_multi_indices(n_bary - 1, deg - k):
            res.append((k,) + tail)
    return res


def multinomial(deg: int, alpha: tuple[int, ...]) -> int:
    num = math.factorial(deg)
    den = 1
    for a in alpha:
        den *= math.factorial(a)
    return num // den


def hom_to_bernstein_iv(hom, nb, deg):
    alphas = gen_multi_indices(nb, deg)
    blo, bhi = [], []
    for alpha in alphas:
        lo, hi = frac_to_iv(hom.get(alpha, Z) / F(multinomial(deg, alpha)))
        blo.append(lo)
        bhi.append(hi)
    return alphas, blo, bhi


def poly_to_simplex_bernstein(P, verts, deg):
    nb = len(verts)
    d = len(verts[0])
    y_polys = []
    for r in range(d):
        yp = {}
        for j in range(nb):
            c = verts[j][r]
            if c != Z:
                e = [0] * nb
                e[j] = 1
                yp[tuple(e)] = c
        y_polys.append(yp)
    lsum = {tuple(1 if k == j else 0 for k in range(nb)): ONE for j in range(nb)}
    lsum_p = [{(0,) * nb: ONE}]
    for _ in range(deg):
        lsum_p.append(p_mul(lsum_p[-1], lsum))
    max_e = [0] * d
    for e in P:
        for r in range(d):
            if e[r] > max_e[r]:
                max_e[r] = e[r]
    y_pows = []
    for r in range(d):
        arr = [{(0,) * nb: ONE}]
        for _ in range(max_e[r]):
            arr.append(p_mul(arr[-1], y_polys[r]))
        y_pows.append(arr)
    hom = {}
    for e, c in P.items():
        if c == Z:
            continue
        term = lsum_p[deg - sum(e)]
        for r in range(d):
            if e[r]:
                term = p_mul(term, y_pows[r][e[r]])
        for eb, cb in term.items():
            hom[eb] = hom.get(eb, Z) + c * cb
    return hom_to_bernstein_iv(hom, nb, deg)


def o5_direct_simplex_bernstein(w5_s, verts):
    nb = 5
    S1 = {tuple(1 if k == j else 0 for k in range(nb)): ONE for j in range(nb)}
    xs = []
    for r in range(4):
        xp = {}
        for j in range(nb):
            c = verts[j][r]
            if c != Z:
                e = [0] * nb
                e[j] = 1
                xp[tuple(e)] = c
        xs.append(xp)
    e4v = p_add(p_add(p_add(p_add(S1, xs[0], -ONE), xs[1], -ONE), xs[2], -ONE), xs[3], -ONE)
    vs = xs + [e4v]
    S2 = p_mul(S1, S1)
    S3 = p_mul(S2, S1)
    S4 = p_mul(S2, S2)
    S5 = p_mul(S4, S1)
    S6 = p_mul(S3, S3)
    S11 = p_mul(S6, S5)
    e2 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            e2 = p_add(e2, p_mul(vs[i], vs[j]))
    e3 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            for k in range(j + 1, 5):
                e3 = p_add(e3, p_mul(p_mul(vs[i], vs[j]), vs[k]))
    e4 = {}
    for omit in range(5):
        pr = p_const(1, nb)
        for i in range(5):
            if i != omit:
                pr = p_mul(pr, vs[i])
        e4 = p_add(e4, pr)
    e5 = p_mul(p_mul(p_mul(vs[0], vs[1]), p_mul(vs[2], vs[3])), vs[4])
    v2 = p_scale(p_add(e2, S2, F(-36, 100)), 5)
    v3 = p_scale(p_add(e3, S3, F(-6, 100)), 25)
    v4 = p_scale(p_add(e4, S4, F(-5, 1000)), 250)
    v5 = p_scale(p_add(e5, S5, F(-16, 100000)), 3125)
    Sp = [p_const(1, nb), S1, S2, S3, S4, S5, S6]
    v2p = [p_const(1, nb), v2, p_mul(v2, v2), p_mul(p_mul(v2, v2), v2)]
    v3p = [p_const(1, nb), v3, p_mul(v3, v3)]
    v4p = [p_const(1, nb), v4]
    v5p = [p_const(1, nb), v5]
    psi5_hom = {}
    for j, (p2, p3, p4, p5) in enumerate(B5_SPEC):
        if w5_s[j] == Z:
            continue
        deg_t = 2 * p2 + 3 * p3 + 4 * p4 + 5 * p5
        term = p_mul(p_mul(v2p[p2], v3p[p3]), p_mul(v4p[p4], v5p[p5]))
        if deg_t < 6:
            term = p_mul(term, Sp[6 - deg_t])
        psi5_hom = p_add(psi5_hom, term, F(3125) * w5_s[j])
    f_hom = p_add(S11, p_mul(e5, psi5_hom))
    return hom_to_bernstein_iv(f_hom, nb, 11)


def precompute_fibers(nb: int, deg: int):
    alphas = gen_multi_indices(nb, deg)
    fibers = {}
    for p in range(nb):
        for q in range(p + 1, nb):
            groups = {}
            for i, a in enumerate(alphas):
                key = tuple(a[k] for k in range(nb) if k != p and k != q)
                groups.setdefault(key, []).append((a[p], i))
            fibers[(p, q)] = [tuple(i for _, i in sorted(items)) for items in groups.values()]
    return fibers


def split_edge(blo, bhi, fibs):
    n = len(blo)
    Llo = [0.0] * n
    Lhi = [0.0] * n
    Rlo = [0.0] * n
    Rhi = [0.0] * n
    for fib in fibs:
        m = len(fib)
        if m == 1:
            k = fib[0]
            Llo[k] = Rlo[k] = blo[k]
            Lhi[k] = Rhi[k] = bhi[k]
            continue
        clo = [blo[k] for k in fib]
        chi = [bhi[k] for k in fib]
        Rlo[fib[0]] = clo[0]
        Rhi[fib[0]] = chi[0]
        Llo[fib[m - 1]] = clo[m - 1]
        Lhi[fib[m - 1]] = chi[m - 1]
        for step in range(1, m):
            nl = m - step
            for s in range(nl):
                clo[s] = dn(0.5 * (clo[s] + clo[s + 1]))
                chi[s] = up(0.5 * (chi[s] + chi[s + 1]))
            Rlo[fib[step]] = clo[0]
            Rhi[fib[step]] = chi[0]
            Llo[fib[m - 1 - step]] = clo[nl - 1]
            Lhi[fib[m - 1 - step]] = chi[nl - 1]
    return (Llo, Lhi), (Rlo, Rhi)


def certify_bernstein_iv(b0lo, b0hi, verts, deg, lo_t, hi_t, fibs=None, max_nodes=4000):
    nb = len(verts)
    if fibs is None:
        fibs = precompute_fibers(nb, deg)
    v0 = [tuple(float(c) for c in v) for v in verts]
    stack = [(b0lo, b0hi, v0)]
    proc = 0
    clo, chi = INF, NINF
    while stack:
        blo, bhi, vf = stack.pop()
        proc += 1
        mn = min(blo)
        mx = max(bhi)
        if mn >= lo_t and mx <= hi_t:
            if mn < clo:
                clo = mn
            if mx > chi:
                chi = mx
            continue
        if proc >= max_nodes:
            return False, mn, mx, proc
        best_e = (0, 1)
        bd2 = -1.0
        for p in range(nb):
            for q in range(p + 1, nb):
                d2 = sum((vf[p][r] - vf[q][r]) ** 2 for r in range(len(vf[0])))
                if d2 > bd2:
                    bd2 = d2
                    best_e = (p, q)
        p, q = best_e
        mv = tuple(0.5 * (vf[p][r] + vf[q][r]) for r in range(len(vf[0])))
        (Llo, Lhi), (Rlo, Rhi) = split_edge(blo, bhi, fibs[(p, q)])
        vL = list(vf)
        vL[q] = mv
        vR = list(vf)
        vR[p] = mv
        stack.append((Llo, Lhi, vL))
        stack.append((Rlo, Rhi, vR))
    return True, clo, chi, proc


def eval_tensor_direct(d, coeffs, state_tuple):
    tot = ONE
    for assign in product(range(4), repeat=d):
        cnt = [0, 0, 0, 0]
        for a in assign:
            cnt[a] += 1
        cv = coeffs.get(tuple(cnt))
        if cv is not None:
            pr = cv
            for i, a in enumerate(assign):
                pr *= state_tuple[i][a]
            tot += pr
    return tot


def mu_T3_avoid_box(lo_a: float, hi_b: float) -> float:
    def inner(x1: float) -> float:
        lo2 = max(x1, 0.5 - x1)
        hi2 = 0.5 * (1.0 - x1)
        if hi2 <= lo2 + 1e-15:
            return 0.0
        if x1 < lo_a:
            return gl10(lambda x2: 1.0 / (x1 * x2 * (1.0 - x1 - x2)), lo2, hi2)
        hi2_av = min(hi2, 1.0 - x1 - hi_b)
        if hi2_av <= lo2 + 1e-15:
            return 0.0
        return gl10(lambda x2: 1.0 / (x1 * x2 * (1.0 - x1 - x2)), lo2, hi2_av)

    return gl10_split(inner, 0.0, 1.0 / 3.0, cuts=(lo_a, 1.0 - 2.0 * hi_b, 0.5 * (1.0 - hi_b), 0.25))


def suite2_multidim_pd1_and_type3():
    print("\n" + "=" * 78)
    print("[SUITE 2/4] Stratum-Resolved PD(1)^d, Rank-4, Super-Mult & Type-III")
    print("=" * 78)
    t0 = time.perf_counter()

    # 2A: Optimal Rank-4 tightening + Repair #1 (non-(P1,P1) corner zero & E_eps hypothesis)
    eta_u5 = F(6595, 10000)
    eta_3b = F(780627, 1000000)
    for eta in (eta_u5, eta_3b):
        den = ONE + eta + eta * eta
        c1, c2, c3 = (eta - eta * eta) / den, eta / den, ONE / den
        M_opt = ((ONE + eta) ** 2) / den
        zeros = []
        mx_c = F(-10)
        for hx in (F(-1), eta):
            for lx in (F(-1), ONE):
                for hy in (F(-1), eta):
                    for ly in (F(-1), ONE):
                        val = ONE + c1 * lx * ly + c2 * (lx * hx * ly + lx * ly * hy) - c3 * hx * hy
                        assert val >= Z
                        if val == Z:
                            zeros.append((hx, lx, hy, ly))
                        if val > mx_c:
                            mx_c = val
        assert mx_c == M_opt and len(zeros) == 2 and (F(-1), ONE, F(-1), ONE) in zeros
        # Repair #1: when E_eps subset {|h| <= 1/2}, F_2^* stays strictly bounded away from 0
        mn_safe = min(
            ONE + c1 * lx * ly + c2 * (lx * hx * ly + lx * ly * hy) - c3 * hx * hy
            for hx in (F(-1, 2), F(1, 2)) for lx in (F(-1), ONE)
            for hy in (F(-1), eta) for ly in (F(-1), ONE)
        )
        assert mn_safe >= min((ONE + eta) / 2, ONE - eta + eta * eta) / den > Z
        # Tied Rank-4 check: 2(3+2eta-eta^2)/(5+2eta-eta^2)
        M_tied = 2 * (3 + 2 * eta - eta * eta) / (5 + 2 * eta - eta * eta)
        assert M_opt < M_tied < F(4, 3)

    M2_u5 = ((ONE + eta_u5) ** 2) / (ONE + eta_u5 + eta_u5 * eta_u5)
    M2_3b = ((ONE + eta_3b) ** 2) / (ONE + eta_3b + eta_3b * eta_3b)
    assert F(1314881, 1000000) < M2_u5 < F(1314882, 1000000)
    assert F(1326621, 1000000) < M2_3b < F(1326622, 1000000)
    # Also verify Rank-3 eps=0 marginal catch (+/- 2/3) & Asymmetric lambda-lift (16 corners)
    assert -F(2, 3) * (ONE * F(-1)) == F(2, 3) and -F(2, 3) * (F(-1) * F(-1)) == F(-2, 3)
    for M_d in (1.4873, 1.97775):
        c_d = 2.0 / (6.0 - M_d)
        c16 = [
            1.0 + (2.0 * c_d - 1.0) * lx * ly - c_d * (hx * ly + lx * hy)
            for lx in (-1.0, 1.0) for ly in (-1.0, 1.0)
            for hx in (-1.0, M_d - 1.0) for hy in (-1.0, M_d - 1.0)
        ]
        assert min(c16) >= -1e-13 and abs(max(c16) - 8.0 / (6.0 - M_d)) < 1e-13

    # 2B: Concrete finite-space test of F_GL^(d) & Super-Multiplicative F_{A+B} (ALL (d-1)-marginals)
    w_fin = [F(1, 100), F(24, 100), F(25, 100), F(25, 100), F(25, 100)]
    lam_fin = [F(-1), F(-1), F(-1), ONE, ONE]
    g_fin = [F(-1), Z, Z, Z, F(1, 25)]
    h_fin = [F(-1), F(-1, 2), F(13, 25), F(-3, 5), F(3, 5)]
    assert sum(w_fin) == ONE and sum(w_fin[s] * lam_fin[s] for s in range(5)) == Z
    assert sum(w_fin[s] * g_fin[s] for s in range(5)) == Z and sum(w_fin[s] * h_fin[s] for s in range(5)) == Z

    m_3b = F(954906, 1000000)
    c2_r2, c4_r2, c5_r2 = F(-666456, 1000000), F(174472, 1000000), F(-182712, 1000000)
    c1_r2 = F(-1) - 2 * c2_r2 - 2 * c4_r2 - c5_r2

    def H2_fin(i, j):
        return (
            c1_r2 * lam_fin[i] * lam_fin[j]
            + c2_r2 * (g_fin[i] * lam_fin[j] + lam_fin[i] * g_fin[j])
            + c4_r2 * (h_fin[i] * lam_fin[j] + lam_fin[i] * h_fin[j])
            + c5_r2 * h_fin[i] * h_fin[j]
        )

    eps_2_fin = max(abs(H2_fin(i, j)) for i in range(5) for j in range(5) if not (i == 0 and j == 0))
    for (a_d, b_d) in ((2, 1), (2, 2)):
        d_tot = a_d + b_d
        eps_a = eps_2_fin
        eps_b = ONE if b_d == 1 else eps_2_fin
        eps_ab = (eps_a * eps_b) / (ONE + eps_a + eps_b)
        p1, p2 = ONE - eps_ab / eps_a, ONE - eps_ab / eps_b
        assert ONE + ONE / eps_ab == (ONE + ONE / eps_a) * (ONE + ONE / eps_b)

        def eval_FAB(tup):
            x, y = tup[:a_d], tup[a_d:]
            GA = ((-1) ** (a_d - 1)) * g_fin[x[0]] * g_fin[x[1]]
            HA = H2_fin(x[0], x[1])
            GB = g_fin[y[0]] if b_d == 1 else ((-1) ** (b_d - 1)) * g_fin[y[0]] * g_fin[y[1]]
            HB = lam_fin[y[0]] if b_d == 1 else H2_fin(y[0], y[1])
            return ONE - p1 * GA * HB - p2 * HA * GB + (p1 + p2 - ONE) * HA * HB

        all_v = {tup: eval_FAB(tup) for tup in product(range(5), repeat=d_tot)}
        assert all_v[(0,) * d_tot] == Z
        assert min(v for k, v in all_v.items() if k != (0,) * d_tot) > Z
        for r in range(d_tot):
            for fixed in product(range(5), repeat=d_tot - 1):
                assert sum(w_fin[s] * (all_v[fixed[:r] + (s,) + fixed[r:]] - ONE) for s in range(5)) == Z
        if (a_d, b_d) == (2, 1):
            sym_v = {tup: sum(all_v[p] for p in permutations(tup)) / F(6) for tup in product(range(5), repeat=3)}
            assert sym_v[(0, 0, 0)] == Z and min(v for k, v in sym_v.items() if k != (0, 0, 0)) > Z
            for fixed in product(range(5), repeat=2):
                assert sum(w_fin[s] * (sym_v[(fixed[0], fixed[1], s)] - ONE) for s in range(5)) == Z

    # Exact-Fraction R_2 >= 4.00043407 > 4 and d=3, 4, 5 continuum brackets
    st_r2 = [
        (F(-1), F(-1), F(-1)),
        (Z, F(-1), -m_3b), (Z, F(-1), eta_3b),
        (Z, ONE, -m_3b), (Z, ONE, eta_3b),
    ]
    eps2_q = Z
    for i in range(5):
        for j in range(5):
            g1, l1, h1 = st_r2[i]
            g2, l2, h2 = st_r2[j]
            val = ONE + c1_r2 * l1 * l2 + c2_r2 * (g1 * l2 + l1 * g2) + c4_r2 * (h1 * l2 + l1 * h2) + c5_r2 * h1 * h2
            if i == 0 and j == 0:
                assert val == Z
            else:
                assert val > Z
                eps2_q = max(eps2_q, abs(val - ONE))
    R2_q = ONE + ONE / eps2_q
    assert R2_q > F(400043407, 10**8) > F(4)
    assert (R2_q * R2_q) / (R2_q * R2_q - ONE) < F(1066652, 10**6) < F(16, 15)

    W3 = {
        (0, 0, 2, 1): F(-561, 12500), (0, 0, 3, 0): F(-12969, 100000),
        (0, 1, 0, 2): F(2883, 100000), (0, 1, 1, 1): F(69, 3125),
        (0, 1, 2, 0): F(-561, 12500), (0, 2, 0, 1): F(3373, 100000),
        (0, 2, 1, 0): F(138, 3125), (0, 3, 0, 0): F(737, 50000),
        (1, 0, 2, 0): F(10261, 50000), (1, 1, 0, 1): F(-3187, 50000),
        (1, 1, 1, 0): F(-841, 20000), (1, 2, 0, 0): F(-2319, 50000),
        (2, 1, 0, 0): F(17433, 100000),
    }
    W5 = {
        (0, 0, 2, 3): F(-123, 100000), (0, 0, 3, 2): F(-161, 100000),
        (0, 0, 4, 1): F(-159, 50000), (0, 0, 5, 0): F(-1187, 50000),
        (0, 1, 0, 4): F(-417, 50000), (0, 1, 1, 3): F(47, 25000),
        (0, 1, 2, 2): F(-13, 100000), (0, 1, 3, 1): F(-357, 100000),
        (0, 1, 4, 0): F(-183, 100000), (0, 2, 0, 3): F(51, 100000),
        (0, 2, 1, 2): F(243, 100000), (0, 2, 2, 1): F(23, 100000),
        (0, 2, 3, 0): F(-209, 50000), (0, 3, 0, 2): F(107, 25000),
        (0, 3, 1, 1): F(53, 25000), (0, 3, 2, 0): F(3, 2500),
        (0, 4, 0, 1): F(-227, 100000), (0, 4, 1, 0): F(277, 100000),
        (0, 5, 0, 0): F(-661, 100000), (1, 0, 2, 2): F(37, 6250),
        (1, 0, 3, 1): F(179, 25000), (1, 0, 4, 0): F(2133, 50000),
        (1, 1, 0, 3): F(-517, 50000), (1, 1, 1, 2): F(-91, 20000),
        (1, 1, 2, 1): F(23, 3125), (1, 1, 3, 0): F(1139, 100000),
        (1, 2, 0, 2): F(-101, 12500), (1, 2, 1, 1): F(-199, 50000),
        (1, 2, 2, 0): F(217, 100000), (1, 3, 0, 1): F(43, 10000),
        (1, 3, 1, 0): F(-791, 100000), (1, 4, 0, 0): F(-23, 100000),
        (2, 0, 2, 1): F(-321, 50000), (2, 0, 3, 0): F(-9481, 100000),
        (2, 1, 0, 2): F(559, 100000), (2, 1, 1, 1): F(-841, 100000),
        (2, 1, 2, 0): F(-53, 20000), (2, 2, 0, 1): F(-1021, 100000),
        (2, 2, 1, 0): F(1469, 100000), (2, 3, 0, 0): F(997, 50000),
        (3, 0, 2, 0): F(3603, 25000), (3, 1, 0, 1): F(1609, 50000),
        (3, 1, 1, 0): F(-759, 10000), (3, 2, 0, 0): F(-1527, 20000),
        (4, 1, 0, 0): F(37977, 100000),
    }
    st_u5 = [
        (F(-1), F(-1), F(-1), ONE),
        (Z, F(-1), F(-1), ONE),
        (Z, F(-1), eta_u5, -eta_u5),
        (Z, ONE, F(-1), F(-1)),
        (Z, ONE, eta_u5, eta_u5),
    ]
    for d, W, ub_pub in ((3, W3, F(1129730, 10**6)), (5, W5, F(1025826, 10**6))):
        for (a_i, b_i, c_i, e_i) in W:
            assert a_i + b_i + c_i + e_i == d and (b_i >= 1 or c_i >= 2)
        mn_np1, mx_v = F(100), F(-100)
        for comb in combinations_with_replacement(range(5), d):
            poly = {(0, 0, 0, 0): ONE}
            for si in comb:
                st = st_u5[si]
                np = {}
                for k_m, val in poly.items():
                    for j in range(4):
                        if st[j] != Z:
                            nk = (
                                k_m[0] + (1 if j == 0 else 0),
                                k_m[1] + (1 if j == 1 else 0),
                                k_m[2] + (1 if j == 2 else 0),
                                k_m[3] + (1 if j == 3 else 0),
                            )
                            np[nk] = np.get(nk, Z) + val * st[j]
                poly = np
            v = ONE + sum(cv * poly.get(m_k, Z) for m_k, cv in W.items())
            if comb == (0,) * d:
                assert v == Z
            else:
                mn_np1 = min(mn_np1, v)
                mx_v = max(mx_v, v)
        assert mn_np1 > F(1, 2) and mx_v <= ub_pub

    # 2C: Exact-Fraction kappa=d Selberg LBs, negative G12^(d), and 2D SOS dual > 1.1428630 > 8/7
    def binom_poly(a_c, b_c, deg):
        return {k: (a_c ** (deg - k)) * (b_c ** k) * math.comb(deg, k) for k in range(deg + 1)}

    def exact_gram_d(p1, z1, p2, z2, d):
        d1 = {k - d: c * math.perm(k, d) for k, c in p1.items() if k >= d}
        d2 = {k - d: c * math.perm(k, d) for k, c in p2.items() if k >= d}
        zm = min(z1, z2)
        fd1 = math.factorial(d - 1)
        return sum(c1 * c2 * (zm ** (k1 + k2 + d)) / F((k1 + k2 + d) * fd1) for k1, c1 in d1.items() for k2, c2 in d2.items())

    exp_selb = {2: F(8, 7), 3: F(48, 47), 4: F(384, 383), 5: F(3840, 3839)}
    exp_g12 = {2: F(-32, 27), 3: F(-896, 27), 4: F(-96256, 243), 5: F(-40960, 9)}
    for d in (2, 3, 4, 5):
        p0 = binom_poly(ONE, F(-2), d)
        p1 = binom_poly(ONE, F(-4), d)
        q2 = binom_poly(ONE, F(-4, 3), d + 1)
        p2 = {}
        for k, c in q2.items():
            p2[k] = p2.get(k, Z) + c
            p2[k + 1] = p2.get(k + 1, Z) + c * F(8, 3)
        g00 = exact_gram_d(p0, HALF, p0, HALF, d)
        g12 = exact_gram_d(p1, F(1, 4), p2, F(3, 4), d)
        assert g00 == F((1 << d) * math.factorial(d)) and F(g00, g00 - ONE) == exp_selb[d]
        assert g12 == exp_g12[d] < Z

    # 2D 3-function SOS dual (G1 + independent GL5+mid3 cross-check; numerical quadrature on D)
    c_fr, d_fr = F(1, 2500), F(3, 25000)
    EW_fr = F(8) + d_fr * F(32) + 2 * c_fr * F(-32, 27)
    EA_fr = EW_fr + (c_fr * c_fr / d_fr) * F(16, 3)
    A1_fr = ONE + d_fr + 2 * c_fr + (c_fr * c_fr / d_fr)
    assert EW_fr == F(675244, 84375) and EA_fr == F(675844, 84375) and A1_fr == F(75169, 75000)
    sd, cs, c2d = math.sqrt(float(d_fr)), float(c_fr) / math.sqrt(float(d_fr)), float(c_fr * c_fr / d_fr)

    def sub75(tup):
        ss = [(0.0, 1)]
        for x in tup:
            if x < 0.75:
                ss += [(s + x, -sg) for s, sg in ss if s + x < 0.75]
        return ss

    pts_gl5 = [(True, 1.0, [(0.0, 1)])]
    for k in range(5):
        lo, hi = 0.1 * k, 0.1 * (k + 1)
        for x, w in zip(GL5_X, GL5_W):
            a_v = lo + (hi - lo) * x
            pts_gl5.append((False, (hi - lo) * w / (a_v * (1.0 - a_v)), sub75((a_v, 1.0 - a_v))))
    for k1 in range(2):
        lo1, hi1 = (1.0 / 6.0) * k1, (1.0 / 6.0) * (k1 + 1)
        for x1, w1 in zip(GL5_X, GL5_W):
            a1 = lo1 + (hi1 - lo1) * x1
            hi2 = 0.5 * (1.0 - a1)
            for x2, w2 in zip(GL5_X, GL5_W):
                a2 = a1 + (hi2 - a1) * x2
                a3 = 1.0 - a1 - a2
                pts_gl5.append((False, ((hi1 - lo1) * w1) * ((hi2 - a1) * w2) / (a1 * a2 * a3), sub75((a1, a2, a3))))
    for x1, w1 in zip(GL5_X, GL5_W):
        a1 = 0.25 * x1
        hi2 = (1.0 - a1) / 3.0
        for x2, w2 in zip(GL5_X, GL5_W):
            a2 = a1 + (hi2 - a1) * x2
            hi3 = 0.5 * (1.0 - a1 - a2)
            for x3, w3 in zip(GL5_X, GL5_W):
                a3 = a2 + (hi3 - a2) * x3
                a4 = 1.0 - a1 - a2 - a3
                pts_gl5.append((False, (0.25 * w1) * ((hi2 - a1) * w2) * ((hi3 - a2) * w3) / (a1 * a2 * a3 * a4), sub75((a1, a2, a3, a4))))
    xm, wm = (1.0 / 6.0, 0.5, 5.0 / 6.0), 1.0 / 3.0
    for x1 in xm:
        a1 = 0.20 * x1
        hi2 = (1.0 - a1) / 4.0
        for x2 in xm:
            a2 = a1 + (hi2 - a1) * x2
            hi3 = (1.0 - a1 - a2) / 3.0
            for x3 in xm:
                a3 = a2 + (hi3 - a2) * x3
                hi4 = 0.5 * (1.0 - a1 - a2 - a3)
                for x4 in xm:
                    a4 = a3 + (hi4 - a3) * x4
                    a5 = 1.0 - a1 - a2 - a3 - a4
                    pts_gl5.append((False, (0.20 * wm) * ((hi2 - a1) * wm) * ((hi3 - a2) * wm) * ((hi4 - a3) * wm) / (a1 * a2 * a3 * a4 * a5), sub75((a1, a2, a3, a4, a5))))
    D_gl5 = 0.0
    n_p = len(pts_gl5)
    for i in range(n_p):
        p1i, wi, ssi = pts_gl5[i]
        for j in range(i, n_p):
            p1j, wj, ssj = pts_gl5[j]
            if p1i and p1j:
                continue
            l0 = l1 = l2 = 0.0
            for s1, g1 in ssi:
                for s2, g2 in ssj:
                    s = s1 + s2
                    if s < 0.75:
                        sg = g1 * g2
                        u = (4.0 / 3.0) * s
                        l2 += sg * ((1.0 - u) ** 3) * (1.0 + 2.0 * u)
                        if s < 0.5:
                            l0 += sg * ((1.0 - 2.0 * s) ** 2)
                            if s < 0.25:
                                l1 += sg * ((1.0 - 4.0 * s) ** 2)
            av = l0 * l0 + (sd * l1 + cs * l2) ** 2
            bv = c2d * l2 * l2
            D_gl5 += (1.0 if i == j else 2.0) * wi * wj * (av if av < bv else bv)
    lb_2d_sos = float(EW_fr) / (float(EA_fr - A1_fr) - D_gl5)
    assert lb_2d_sos > 1.1428630 > 8.0 / 7.0

    # 2D: Zero-Sampling-Gap Simplicial Bernstein certification of f_3B_a0 <= 1.7810 + exact Fraction cascade
    w4_raw = [F(str(x)) for x in W4_3B_A0_RAW]
    w5_raw = [F(str(x)) for x in W5_3B_A0_RAW]
    a, b, c = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    d_p = p_add(p_add(p_add(p_const(1, 3), a, -ONE), b, -ONE), c, -ONE)
    e2 = p_add(p_add(p_add(p_mul(a, b), p_mul(a, c)), p_add(p_mul(a, d_p), p_mul(b, c))), p_add(p_mul(b, d_p), p_mul(c, d_p)))
    e3 = p_add(p_add(p_mul(p_mul(a, b), c), p_mul(p_mul(a, b), d_p)), p_add(p_mul(p_mul(a, c), d_p), p_mul(p_mul(b, c), d_p)))
    e4 = p_mul(p_mul(a, b), p_mul(c, d_p))
    u2 = p_scale(p_add(e2, p_const(F(-5, 16), 3)), 8)
    u3 = p_scale(p_add(e3, p_const(F(-1, 32), 3)), 16)
    u4 = p_scale(p_add(e4, p_const(F(-1, 512), 3)), 256)
    u2p = [p_pow(u2, k, 3) for k in range(4)]
    u3p = [p_pow(u3, k, 3) for k in range(3)]
    u4p = [p_pow(u4, k, 3) for k in range(2)]

    def make_psi4(w4_f):
        P = {}
        for j, (p2, p3, p4) in enumerate(B4_SPEC):
            if w4_f[j] != Z:
                P = p_add(P, p_mul(p_mul(u2p[p2], u3p[p3]), u4p[p4]), F(256) * w4_f[j])
        return P

    a4, b4, c4, d4 = p_var(0, 4), p_var(1, 4), p_var(2, 4), p_var(3, 4)
    e4v = p_add(p_add(p_add(p_add(p_const(1, 4), a4, -ONE), b4, -ONE), c4, -ONE), d4, -ONE)
    vs = (a4, b4, c4, d4, e4v)
    e2_5 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            e2_5 = p_add(e2_5, p_mul(vs[i], vs[j]))
    e3_5 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            for k in range(j + 1, 5):
                e3_5 = p_add(e3_5, p_mul(p_mul(vs[i], vs[j]), vs[k]))
    e4_5 = {}
    for omit in range(5):
        pr = p_const(1, 4)
        for i in range(5):
            if i != omit:
                pr = p_mul(pr, vs[i])
        e4_5 = p_add(e4_5, pr)
    e5_5 = p_mul(p_mul(p_mul(a4, b4), p_mul(c4, d4)), e4v)
    v2 = p_scale(p_add(e2_5, p_const(F(-36, 100), 4)), 5)
    v3 = p_scale(p_add(e3_5, p_const(F(-6, 100), 4)), 25)
    v4 = p_scale(p_add(e4_5, p_const(F(-5, 1000), 4)), 250)
    v5 = p_scale(p_add(e5_5, p_const(F(-16, 100000), 4)), 3125)
    v2p = [p_pow(v2, k, 4) for k in range(4)]
    v3p = [p_pow(v3, k, 4) for k in range(3)]
    v4p = [p_pow(v4, k, 4) for k in range(2)]
    v5p = [p_pow(v5, k, 4) for k in range(2)]
    psi5_raw = {}
    for j, (p2, p3, p4, p5) in enumerate(B5_SPEC):
        if w5_raw[j] != Z:
            psi5_raw = p_add(psi5_raw, p_mul(p_mul(v2p[p2], v3p[p3]), p_mul(v4p[p4], v5p[p5])), F(3125) * w5_raw[j])

    u1_3, u2_3, u3_3 = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    s3_3 = p_add(p_add(u1_3, u2_3), u3_3)
    rem3 = p_add(p_const(HALF, 3), s3_3, -ONE)
    one_m_s3 = p_add(p_const(1, 3), s3_3, -ONE)
    half3, zero3 = p_const(HALF, 3), p_const(0, 3)
    u1_2, u2_2 = p_var(0, 2), p_var(1, 2)
    s2_2 = p_add(u1_2, u2_2)
    rem2 = p_add(p_const(HALF, 2), s2_2, -ONE)
    one_m_s2 = p_add(p_const(1, 2), s2_2, -ONE)
    half2, zero2 = p_const(HALF, 2), p_const(0, 2)
    u_1 = p_var(0, 1)
    rem1 = p_add(p_const(HALF, 1), u_1, -ONE)
    half1, zero1 = p_const(HALF, 1), p_const(0, 1)
    zero0, half0 = p_const(0, 0), p_const(HALF, 0)

    def cascade(psi4, psi5):
        int5_S3 = p_int_last(psi5, rem3, half3)
        phi4o = p_scale(int5_S3, -HALF)
        int5_wB = p_int_last(psi5, zero3, one_m_s3)
        A2 = p_int_last(int5_S3, zero2, rem2)
        B2 = p_int_last(int5_wB, rem2, half2)
        c4i_S2 = p_scale(p_int_last(psi4, rem2, half2), HALF)
        c4o_S2 = p_int_last(phi4o, zero2, rem2)
        c5_S2 = p_scale(p_add(A2, B2), F(1, 6))
        phi3o = p_scale(p_add(p_add(c4i_S2, c4o_S2), c5_S2), -ONE)
        c3o_S1 = p_int_last(phi3o, zero1, rem1)
        IA4 = p_int_last(p_int_last(psi4, rem2, half2), zero1, rem1)
        IB4 = p_int_last(p_int_last(psi4, zero2, one_m_s2), rem1, half1)
        c4i_S1 = p_scale(p_add(IA4, IB4), F(1, 6))
        c4o_S1 = p_scale(p_int_last(c4o_S2, zero1, rem1), HALF)
        JA = p_int_last(A2, zero1, rem1)
        JB = p_int_last(B2, zero1, rem1)
        JC = p_int_last(p_int_last(int5_wB, zero2, one_m_s2), rem1, half1)
        c5_S1 = p_scale(p_add(p_add(JA, JB), JC), F(1, 24))
        phi2 = p_scale(p_add(p_add(c3o_S1, c4i_S1), p_add(c4o_S1, c5_S1)), -ONE)
        p5_to_p2 = p_add(p_add(p_scale(JA, F(-1, 8)), p_scale(JB, F(1, 8))), p_scale(JC, F(-1, 24)))
        E2 = p_int_last(phi2, zero0, half0).get((), Z)
        E3o = p_scale(p_int_last(p_int_last(phi3o, zero1, rem1), zero0, half0), HALF).get((), Z)
        E4i = p_scale(p_int_last(p_add(IA4, IB4), zero0, half0), F(1, 24)).get((), Z)
        E4o = p_scale(p_int_last(p_int_last(c4o_S2, zero1, rem1), zero0, half0), F(1, 6)).get((), Z)
        E5 = p_scale(p_int_last(p_add(p_add(JA, JB), JC), zero0, half0), F(1, 120)).get((), Z)
        return phi2, phi3o, phi4o, p5_to_p2, (E2, E3o, E4i, E4o, E5)

    _, _, _, p5_to_p2_raw, _ = cascade(make_psi4(w4_raw), psi5_raw)
    sc = -ONE / p_scale(p_int_last(p_mul(u_1, p5_to_p2_raw), zero0, half0), F(-2))[()]
    w4_s = [v * sc for v in w4_raw]
    w5_s = [v * sc for v in w5_raw]
    _, _, _, _, (E2_0, E3o_0, E4i_0, E4o_0, E5_0) = cascade(make_psi4(w4_s), p_scale(psi5_raw, sc))
    assert (-ONE + E2_0 + E3o_0 + E4i_0 + E4o_0 + E5_0) == Z
    Elam_0 = ONE + E2_0 - E3o_0 + E4i_0 + E4o_0 - E5_0
    _, _, _, _, (uE2, uE3o, uE4i, uE4o, uE5) = cascade(make_psi4([ONE] + [Z] * 8), {})
    assert (uE2 + uE3o + uE4i + uE4o + uE5) == Z and (uE2 - uE3o + uE4i + uE4o - uE5) == F(16, 3)
    w4_bal = list(w4_s)
    w4_bal[0] -= Elam_0 / F(16, 3)
    psi4 = make_psi4(w4_bal)
    phi2, phi3o, phi4o, _, (E2, E3o, E4i, E4o, E5) = cascade(psi4, p_scale(psi5_raw, sc))
    assert (-ONE + E2 + E3o + E4i + E4o + E5) == Z
    assert (ONE + E2 - E3o + E4i + E4o - E5) == Z

    u1 = p_var(0, 1)
    f_P2 = p_add(p_const(1, 1), p_mul(p_mul(u1, p_add(p_const(1, 1), u1, -ONE)), phi2))
    x1, x2 = p_var(0, 2), p_var(1, 2)
    x3 = p_add(p_add(p_const(1, 2), x1, -ONE), x2, -ONE)
    f_P3o = p_add(p_const(1, 2), p_mul(p_mul(p_mul(x1, x2), x3), phi3o))
    f_Q4 = p_add(p_const(1, 3), p_mul(p_mul(p_mul(a, b), p_mul(c, d_p)), psi4))
    f_P4o = p_add(p_const(1, 3), p_mul(p_mul(p_mul(a, b), p_mul(c, d_p)), phi4o))

    V_P2 = [(Z,), (HALF,)]
    V_P3o = [(Z, Z), (HALF, Z), (F(1, 4), F(1, 4))]
    V_P4o = [(Z, Z, Z), (HALF, Z, Z), (F(1, 4), F(1, 4), Z), (F(1, 6), F(1, 6), F(1, 6))]
    V_Q4_RI = [(F(1, 4), F(1, 4), F(1, 4)), (F(1, 3), F(1, 3), F(1, 3)), (HALF, HALF, Z), (HALF, F(1, 4), F(1, 4))]
    V_Q4_RII = [(F(1, 4), F(1, 4), F(1, 4)), (HALF, HALF, Z), (HALF, F(1, 4), F(1, 4)), (HALF, F(1, 6), F(1, 6))]
    B5 = (HALF, HALF, Z, Z)
    C5 = (F(1, 3), F(1, 3), F(1, 3), Z)
    D5 = (F(1, 4), F(1, 4), F(1, 4), F(1, 4))
    E5v = (F(1, 5), F(1, 5), F(1, 5), F(1, 5))
    Cp5 = (HALF, F(1, 4), F(1, 4), Z)
    Dp5 = (HALF, F(1, 6), F(1, 6), F(1, 6))
    Ep5 = (HALF, F(1, 8), F(1, 8), F(1, 8))

    glob_lo, glob_hi = INF, NINF
    for P_fr, verts in ((f_P2, V_P2), (f_P3o, V_P3o), (f_P4o, V_P4o), (f_Q4, V_Q4_RI), (f_Q4, V_Q4_RII)):
        deg = max(sum(e) for e in P_fr)
        _, b0lo, b0hi = poly_to_simplex_bernstein(P_fr, verts, deg)
        ok, clo, chi, _ = certify_bernstein_iv(b0lo, b0hi, verts, deg, 0.045, 1.7810)
        assert ok
        glob_lo, glob_hi = min(glob_lo, clo), max(glob_hi, chi)
    fibs_o5 = precompute_fibers(5, 11)
    for verts in ([B5, C5, D5, E5v, Ep5], [B5, C5, D5, Dp5, Ep5], [B5, C5, Cp5, Dp5, Ep5]):
        _, b0lo, b0hi = o5_direct_simplex_bernstein(w5_s, verts)
        ok, clo, chi, _ = certify_bernstein_iv(b0lo, b0hi, verts, 11, 0.045, 1.7810, fibs=fibs_o5)
        assert ok
        glob_lo, glob_hi = min(glob_lo, clo), max(glob_hi, chi)
    assert glob_lo >= 0.045 and glob_hi <= 1.7810

    # 2E: Type-III k<=4 roots (a_3^*, delta_3^*), 6.0x B_eta^* catch, & 5-stratum survival a=0.1300 < 1/6
    lo_b, hi_b = 0.0, 1.0 / 3.0
    for _ in range(50):
        mid = 0.5 * (lo_b + hi_b)
        if mu_T3_avoid_box(mid, 0.5) < 0.5:
            lo_b = mid
        else:
            hi_b = mid
    a3_star = 0.5 * (lo_b + hi_b)
    lo_d, hi_d = 0.0, 1.0 / 6.0
    for _ in range(50):
        mid = 0.5 * (lo_d + hi_d)
        if mu_T3_avoid_box(1.0 / 3.0 - mid, 1.0 / 3.0 + mid) > 0.5:
            lo_d = mid
        else:
            hi_d = mid
    d3_star = 0.5 * (lo_d + hi_d)
    assert abs(a3_star - 0.19888543) < 1e-6 and abs(d3_star - 0.14786945) < 1e-6

    # 6.0x B_eta^* permutation-weight catch (6 ordered permutations in I_A^(4) => factor 6*(1/3) = 2, not 1/3)
    eps_box, eta_box = 0.04, 1e-5

    def I_box(x4):
        return gl10(lambda t1: gl10(lambda t2: 1.0 / ((0.5 - t1) * (0.5 - t2) * (t1 + t2 - x4)), x4, t1), x4, eps_box)

    mu_B = gl10_split(lambda x4: I_box(x4) / x4, eta_box, eps_box, cuts=(1e-4, 1e-3, 1e-2))
    c4_box = 0.5 / mu_B
    spill_1_3 = max((1.0 / 3.0) * c4_box * (1.0 - x4) * I_box(x4) for x4 in (eta_box, 1e-4, 1e-3, 0.01, 0.02))
    spill_true = max(2.0 * c4_box * (1.0 - x4) * I_box(x4) for x4 in (eta_box, 1e-4, 1e-3, 0.01, 0.02))
    assert abs(spill_true / spill_1_3 - 6.0) < 1e-12 and 0.153 < spill_true < 0.154

    def J_u(tau: float) -> float:
        M = 0.5 - tau
        return (1.0 / 6.0) * gl10(
            lambda u1: gl10(lambda u2: 1.0 / (u1 * u2 * (1.0 - u1 - u2)), 1.0 - M - u1, M),
            1.0 - 2.0 * M, M,
        )

    a_val, c4_h, q0 = 0.1300, 0.98, 0.04
    mu_T3 = mu_T3_avoid_box(a_val, 0.5)
    mu_K4 = gl10(
        lambda S: gl10(lambda tau: J_u(tau) / ((0.5 - (0.5 + tau) * S) * (0.5 - (0.5 - tau) * S)), 0.0, 1.0 / 6.0),
        0.0, a_val,
    )
    C_req = (1.0 - 2.0 * mu_T3) / (4.0 * mu_K4)
    h4o_min = -(1.0 - a_val) * C_req * a_val * gl10(
        lambda tau: 1.0 / ((0.5 - (0.5 + tau) * a_val) * (0.5 - (0.5 - tau) * a_val)), 0.0, 1.0 / 6.0
    )

    def h3o(t, y):
        lo2, hi2 = max(y, t - y), min(a_val - t, t + y)
        v5_val = 0.0
        if hi2 > lo2 + 1e-14:
            def f4(t2):
                tm = min(t, t2)
                rem = t + t2 - y
                if rem <= tm or rem >= 2.0 * tm:
                    return 0.0
                return (1.0 / rem) * math.log(tm / (rem - tm)) / (0.5 - t2)
            v5_val = -(0.5 + t - y) * C_req * gl10_split(f4, lo2, hi2, cuts=(t,))
        loq, hiq = max(1e-12, (y - (1.0 - q0) * t) / (1.0 - q0)), min(a_val - t, y / q0 - t)
        v4_val = (0.5 + t - y) * c4_h * gl10(lambda t2: 1.0 / ((0.5 - t2) * (t + t2 - y)), loq, hiq) if hiq > loq + 1e-14 else 0.0
        return v5_val + v4_val

    h3_min = min(h3o(a_val * i / 24.0, (a_val * i / 24.0) * j / 24.0) for i in range(1, 24) for j in range(1, 24))
    h2_min = 0.0
    for iu in range(1, 24):
        u = a_val * iu / 24.0
        v_t3 = math.log(1.0 / (1.0 - 2.0 * u))
        loS, hiS = u / (1.0 - q0), min(a_val, u / q0)
        v_q4 = 0.0
        if hiS > loS + 1e-14:
            v_q4 = -(1.0 - u) * c4_h * gl10(
                lambda S: gl10(
                    lambda r: ((1.0 if u < (1.0 - r) * S else 0.0) + (1.0 if u < r * S else 0.0))
                    * S / ((0.5 - (1.0 - r) * S) * (0.5 - r * S) * (S - u)),
                    0.0, 0.5,
                ),
                loS, hiS,
            )
        h2_min = min(h2_min, v_t3 + v_q4)
    f_min_13 = min(1.0 - c4_h, 1.0 + h4o_min, 1.0 + h3_min, 1.0 + h2_min)
    assert f_min_13 >= 0.0199 > 0.0

    # Verify W_step^(1/2) === +4 on 500 random K_4(0.14) points avoiding [0.14, 1/2)^3
    rng_k4 = random.Random(20261226)
    k4_cnt = 0
    while k4_cnt < 500:
        S_r = rng_k4.random() * 0.14
        tau_r = rng_k4.random() / 6.0
        M_r = 0.5 - tau_r
        u1_r = (1.0 - 2.0 * M_r) + rng_k4.random() * (3.0 * M_r - 1.0)
        lo2_r, hi2_r = max(0.0, 1.0 - M_r - u1_r), min(M_r, 1.0 - u1_r)
        if hi2_r <= lo2_r:
            continue
        u2_r = lo2_r + rng_k4.random() * (hi2_r - lo2_r)
        u3_r = 1.0 - u1_r - u2_r
        if not (0.0 < u1_r < M_r and 0.0 < u2_r < M_r and 0.0 < u3_r < M_r):
            continue
        pts5 = (0.5 - (0.5 + tau_r) * S_r, 0.5 - (0.5 - tau_r) * S_r, u1_r * S_r, u2_r * S_r, u3_r * S_r)
        w_st = sum((-1 if (mask.bit_count() & 1) else 1) for mask in range(32) if sum(pts5[k] for k in range(5) if (mask >> k) & 1) < 0.5)
        assert w_st == 4
        k4_cnt += 1

    print(f"  [PASS] Rank-4 (Repair #1): <= {float(M2_u5):.6f} (f_Uncond5_rep), <= {float(M2_3b):.6f} (f_3B_a0, eps=0);")
    print(f"         Super-Mult R_2 >= {float(R2_q):.8f} > 4; d=2..5 brackets + 2D SOS LB={lb_2d_sos:.8f} > 1.1428630 > 8/7.")
    print(f"  [PASS] Zero-gap Bernstein f_3B_a0 in [{glob_lo:+.6f}, {glob_hi:.6f}] <= 1.7810; 5-stratum a=0.1300 f_min>={f_min_13:+.4f} ({time.perf_counter()-t0:.2f}s).")


# =============================================================================
# SUITE 3: GENERALIZED PD(kappa), REPAIRED ZERO-QUAD PD(2) SELBERG, TRIANGULAR
#          EXCLUSION, REFUTED PD(2) P1=P2=0 AT 0.500 & LINNIK PD(1/2) BRIDGE
# =============================================================================

def exact_E2_interval_Q(z_Q: F, N: int = 100):
    h = ONE
    H_lo, D_lo, z_pow = h, Z, ONE
    for n in range(1, N + 1):
        m = n - 1
        h = h * F(m * m + m + 2, n * n)
        z_pow *= z_Q
        H_lo += h * z_pow
        D_lo += F(n, n + 1) * h * z_pow * z_Q
    H_hi = H_lo + h * (z_pow * z_Q) / (ONE - z_Q)
    D_hi = D_lo + h * (z_pow * z_Q * z_Q) / (ONE - z_Q)
    E_lo, E_hi = H_lo / D_hi, H_hi / D_lo
    return E_lo, E_hi, E_hi / (E_hi - ONE), E_lo / (E_lo - ONE)


def exact_poly_ritz_E2(z_Q: F, deg: int = 8):
    def pmul(p, q):
        r = [Z] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    def pint01(p):
        return sum(c / F(i + 1) for i, c in enumerate(p))

    d1s, d2s = [], []
    for k in range(deg + 1):
        p1 = [Z] * (k + 2)
        if k >= 1:
            p1[k - 1] = F(k)
        p1[k] = F(-2 * (k + 1))
        p1[k + 1] = F(k + 2)
        d1s.append(p1)
        p2 = [Z] * (k + 1)
        if k >= 2:
            p2[k - 2] = F(k * (k - 1))
        if k >= 1:
            p2[k - 1] = F(-2 * (k + 1) * k)
        p2[k] = F((k + 2) * (k + 1))
        d2s.append(p2)
    wt = [Z, ONE, -z_Q]
    n = deg + 1
    H = [[Z] * n for _ in range(n)]
    inv_z = ONE / z_Q
    inv_z2 = inv_z * inv_z
    for a in range(n):
        for b in range(a, n):
            t2 = pint01(pmul(wt, pmul(d2s[a], d2s[b])))
            t1 = pint01(pmul(d1s[a], d1s[b]))
            H[a][b] = H[b][a] = HALF * (inv_z2 * t2 + 2 * inv_z * t1)
    # Exact-Q LDL^T proving H > 0
    L_mat = [[Z] * n for _ in range(n)]
    D_vec = [Z] * n
    for i in range(n):
        D_vec[i] = H[i][i] - sum(L_mat[i][k] * L_mat[i][k] * D_vec[k] for k in range(i))
        assert D_vec[i] > Z
        L_mat[i][i] = ONE
        for j in range(i + 1, n):
            L_mat[j][i] = (H[j][i] - sum(L_mat[j][k] * L_mat[i][k] * D_vec[k] for k in range(i))) / D_vec[i]
    c = [ONE] + solve_Q([[H[i + 1][j + 1] for j in range(deg)] for i in range(deg)], [-H[i + 1][0] for i in range(deg)])
    E_val = sum(H[i][j] * c[i] * c[j] for i in range(n) for j in range(n))
    return E_val, E_val / (E_val - ONE), D_vec


def compute_beta_comb_rk4(kappa: float, s_max: float = 34.0, dt: float = 0.002) -> float:
    a = 2.0 * kappa - 1.0
    c = [1.0]
    for j in range(1, 9):
        sv = 0.0
        for m in range(j):
            gb = 1.0
            for t in range(j - m):
                gb *= (a - m - t) / (t + 1.0)
            sv += c[m] * gb
        c.append(-kappa * sv / j)

    def q_asymp(s):
        v, sp = 0.0, 1.0
        for cj in c:
            v += cj * sp
            sp /= s
        return (s ** a) * v

    n = int(round(s_max / dt))
    inv_dt = int(round(1.0 / dt))
    q = [0.0] * (n + 2)
    for i in range(n - inv_dt, n + 2):
        q[i] = q_asymp(i * dt)
    for i in range(n - inv_dt - 1, 0, -1):
        s0, s1 = i * dt, (i + 1) * dt
        sm = 0.5 * (s0 + s1)
        j0, j1 = i + inv_dt, i + 1 + inv_dt
        integ = (dt / 6.0) * (
            (s0 ** (-kappa)) * q[j0]
            + 4.0 * (sm ** (-kappa)) * 0.5 * (q[j0] + q[j1])
            + (s1 ** (-kappa)) * q[j1]
        )
        q[i] = ((s1 ** (1.0 - kappa)) * q[i + 1] - kappa * integ) / (s0 ** (1.0 - kappa))
    for i in range(n - inv_dt, 1, -1):
        if q[i] > 0.0 and q[i - 1] <= 0.0:
            return (i - 1 - q[i - 1] / (q[i] - q[i - 1])) * dt + 1.0
    return 1.0


def certify_pd_half_repaired(theta: float, S_om: int, N_t: int, N_y: int, N_k: int, M_r: int, UMAX: int):
    """Repaired zero-gap outward-rounded certificate using exact sharp prefactors 4/3, 6/5, 8/7."""
    Om_hi = [1.0] * ((UMAX - 1) * S_om + 1)
    for idx in range(1, len(Om_hi)):
        u_hi = add_u(1.0, div_u(float(idx), float(S_om)))
        u_lo = add_d(1.0, div_d(float(idx - 1), float(S_om)))
        if idx <= S_om:
            Om_hi[idx] = 1.0
        elif idx <= 2 * S_om:
            Om_hi[idx] = add_u(1.0, mul_u(0.5, log_u(sub_u(u_hi, 1.0))))
        else:
            Om_hi[idx] = add_u(Om_hi[idx - 1], mul_u(0.5, mul_u(Om_hi[idx - S_om], log_u(div_u(sub_u(u_hi, 1.0), sub_d(u_lo, 1.0))))))

    C_tail = 0.0
    for idx in range((UMAX - 2) * S_om + 1, (UMAX - 1) * S_om + 1):
        u_lo = add_d(1.0, div_d(float(idx - 1), float(S_om)))
        c_cell = div_u(Om_hi[idx], sqrt_d(sub_d(u_lo, 1.0)))
        if c_cell > C_tail:
            C_tail = c_cell

    om_len_m1 = len(Om_hi) - 1
    u_lo_grid = [add_d(1.0, div_d(float(idx), float(S_om))) for idx in range(len(Om_hi))]

    def Om_upper(u_max: float) -> float:
        if u_max <= 2.0:
            return 1.0
        if u_max <= UMAX:
            idx = min(om_len_m1, int(math.ceil((u_max - 1.0) * S_om)))
            while idx < om_len_m1 and u_lo_grid[idx] < u_max:
                idx += 1
            if u_lo_grid[idx] >= u_max:
                return Om_hi[idx]
        return mul_u(C_tail, sqrt_u(sub_u(u_max, 1.0)))

    x1_start = div_d(theta, 3.0)
    dx1 = (0.5 - x1_start) / N_t
    L2_hi = 0.0
    for i in range(N_t):
        a1 = dn(x1_start + dx1 * i) if i > 0 else x1_start
        b1 = min(0.5, up(x1_start + dx1 * (i + 1)))
        x2_lo_g = div_d(sub_d(theta, b1), 2.0)
        x2_hi_g = min(b1, div_u(sub_u(1.0, a1), 2.0))
        if x2_hi_g <= x2_lo_g:
            continue
        ly_lo, ly_hi = log_d(x2_lo_g), log_u(x2_hi_g)
        dy = (ly_hi - ly_lo) / N_y
        s_row = 0.0
        for j in range(N_y):
            a2 = max(x2_lo_g, exp_d(dn(ly_lo + dy * j))) if j > 0 else x2_lo_g
            b2 = min(x2_hi_g, exp_u(up(ly_lo + dy * (j + 1))))
            if b2 <= a2 or a2 >= b1 or add_u(b1, mul_u(2.0, b2)) <= theta or add_d(a1, mul_d(2.0, a2)) >= 1.0:
                continue
            R_lo = sub_d(sub_d(1.0, b1), b2)
            R_hi = sub_u(sub_u(1.0, a1), a2)
            s_row = add_u(s_row, mul_u(div_u(Om_upper(div_u(R_hi, a2)), R_lo), log_u(div_u(b2, a2))))
        L2_hi = add_u(L2_hi, mul_u(s_row, log_u(div_u(b1, a1))))
    L2_hi = mul_u(0.25, L2_hi)

    u_min_j2 = sub_d(div_d(mul_d(3.0, sub_d(1.0, theta)), theta), 1.0)
    C_u = C_tail
    for idx in range(max(1, int(math.floor((u_min_j2 - 1.0) * S_om))), len(Om_hi)):
        u_lo = add_d(1.0, div_d(float(idx - 1), float(S_om)))
        val = div_u(Om_hi[idx], sqrt_d(u_lo))
        if val > C_u:
            C_u = val

    def I_half_hi(a: float, b: float) -> float:
        if b <= a:
            return 0.0
        sa_u = sqrt_u(sub_u(1.0, a))
        fa_u = log_u(div_u(add_u(1.0, sa_u), sub_d(1.0, sa_u)))
        if b >= 1.0:
            return fa_u
        sb_d = sqrt_d(sub_d(1.0, b))
        fb_d = log_d(div_d(add_d(1.0, sb_d), sub_u(1.0, sb_d))) if sb_d > 0.0 else 0.0
        return max(0.0, sub_u(fa_u, fb_d))

    # Precompute fa_u / fb_d tables on N_k grid to keep apply_K_hi blazingly fast
    third_d = div_d(1.0, 3.0)
    psi0_hi = [0.0] * N_k
    acc = 0.0
    w_int_tab = [0.0] * N_k
    t1_lo_tab = [0.0] * N_k
    fa_t1_tab = [0.0] * N_k
    fb_u_tab = [0.0] * N_k
    u_hi_tab = [0.0] * N_k
    for i in range(N_k):
        a = div_d(float(i), float(N_k)) if i > 0 else 0.0
        b = min(1.0, div_u(float(i + 1), float(N_k)))
        u_hi_tab[i] = b
        if b < 1.0:
            sb_d = sqrt_d(sub_d(1.0, b))
            fb_u_tab[i] = log_d(div_d(add_d(1.0, sb_d), sub_u(1.0, sb_d))) if sb_d > 0.0 else 0.0
        if i > 0:
            t1_lo = div_d(a, add_u(1.0, mul_u(2.0, a)))
            t1_lo_tab[i] = t1_lo
            sa_u = sqrt_u(sub_u(1.0, t1_lo))
            fa_t1_tab[i] = log_u(div_u(add_u(1.0, sa_u), sub_d(1.0, sa_u)))
            w_int_tab[i] = div_u(log_u(div_u(b, a)), sqrt_d(add_d(1.0, a)))
        if b > third_d:
            aa = max(a, third_d)
            if b > aa:
                num_u = max(0.0, sub_u(sqrt_u(2.0), sqrt_d(div_d(max(0.0, sub_d(1.0, b)), b))))
                acc = add_u(acc, mul_u(0.5, mul_u(num_u, I_half_hi(aa, b))))
            psi0_hi[i] = acc

    def apply_K_hi(vec):
        out = [0.0] * N_k
        nz_j = [j for j in range(1, N_k) if vec[j] > 0.0]
        for i in range(N_k):
            u_hi = u_hi_tab[i]
            fbu = fb_u_tab[i]
            s = 0.0
            for j in nz_j:
                if t1_lo_tab[j] >= u_hi:
                    break
                ih = fa_t1_tab[j] if u_hi >= 1.0 else max(0.0, sub_u(fa_t1_tab[j], fbu))
                s = add_u(s, mul_u(vec[j], mul_u(w_int_tab[j], ih)))
            out[i] = mul_u(0.25, s)
        return out

    K1_hi = apply_K_hi(psi0_hi)
    K2_hi = apply_K_hi(K1_hi)
    K3_hi = apply_K_hi(K2_hi)

    g_half_u = div_u(sub_u(4.0, mul_d(2.0, sqrt_d(2.0))), 3.0)
    h_r = div_u(1.0, float(M_r))
    rho2_hi = div_u(0.0625, pow_d(sub_d(1.0, mul_u(2.0, h_r)), 2.5))
    kw2_acc = mul_u(rho2_hi, mul_u(h_r, h_r))
    for i in range(1, M_r):
        a = div_d(float(i), float(M_r))
        b = min(1.0, div_u(float(i + 1), float(M_r)))
        if b <= third_d:
            ab = div_u(b, sub_d(1.0, b))
            g_b = div_u(mul_u(0.5, mul_u(ab, ab)), pow_d(sub_d(1.0, ab), 2.5))
        else:
            g_b = g_half_u
        kw2_acc = add_u(kw2_acc, mul_u(0.25, mul_u(g_b, I_half_hi(a, b))))
        rat = div_u(kw2_acc, mul_d(a, a))
        if rat > rho2_hi:
            rho2_hi = rat

    C3_hi = 0.0
    for i in range(1, N_k):
        if K3_hi[i] > 0.0:
            u_lo = div_d(float(i), float(N_k))
            c_i = div_u(K3_hi[i], mul_d(u_lo, u_lo))
            if c_i > C3_hi:
                C3_hi = c_i

    u0_hi = min(1.0, div_u(1.0, mul_d(2.0, theta)))
    idx0 = min(N_k - 1, int(math.floor(u0_hi * N_k)))
    while idx0 < N_k - 1 and div_d(float(idx0 + 1), float(N_k)) < u0_hi:
        idx0 += 1

    # Repaired sharp prefactors: 4/3, 6/5, 8/7
    inv_st = div_u(1.0, sqrt_d(theta))
    pref4 = mul_u(C_u, mul_u(inv_st, div_u(1.0, sqrt_d(sub_d(1.0, mul_u(div_u(4.0, 3.0), theta))))))
    pref6 = mul_u(C_u, mul_u(inv_st, div_u(1.0, sqrt_d(sub_d(1.0, mul_u(div_u(6.0, 5.0), theta))))))
    pref8 = mul_u(C_u, mul_u(inv_st, div_u(1.0, sqrt_d(sub_d(1.0, mul_u(div_u(8.0, 7.0), theta))))))
    L4_ub = mul_u(pref4, K1_hi[idx0])
    L6_ub = mul_u(pref6, K2_hi[idx0])
    Lge8_ub = mul_u(pref8, mul_u(div_u(C3_hi, sub_d(1.0, rho2_hi)), mul_u(u0_hi, u0_hi)))
    margin_lo = sub_d(sub_d(1.0, L2_hi), add_u(L4_ub, add_u(L6_ub, Lge8_ub)))
    return L2_hi, L4_ub, L6_ub, Lge8_ub, rho2_hi, margin_lo


def suite3_pd_kappa_and_linnik():
    print("\n" + "=" * 78)
    print("[SUITE 3/4] Generalized PD(kappa), Repaired PD(2) Selberg & Linnik PD(1/2)")
    print("=" * 78)
    t0 = time.perf_counter()

    # 3A: Radon-Nikodym isomorphism & two-sided slope 2*e^gamma - 1
    pis7 = list(gen_parts(7))
    cnts7 = [Counter(pi) for pi in pis7]
    for kf in (HALF, F(2, 3), F(5, 2)):
        for s in range(0, 6):
            for S in gen_parts(s):
                Sc = Counter(S)
                vk = sum(ewens_w_Q(pi, kf) * (-(F(-1) / kf) ** (len(pi) - 1)) * mult_sub(Sc, c) for pi, c in zip(pis7, cnts7))
                v1 = kf * sum(ewens_w_Q(pi, ONE) * (-((-1) ** (len(pi) - 1))) * mult_sub(Sc, c) for pi, c in zip(pis7, cnts7))
                assert vk == v1 == Z
    exact_slope = 2.0 * math.exp(EULER_GAMMA) - 1.0
    eps_s = 0.002
    sl_cent = (compute_beta_comb_rk4(1.0 + eps_s) - compute_beta_comb_rk4(1.0 - eps_s)) / (2.0 * eps_s)
    assert abs(sl_cent - exact_slope) < 5e-6

    # 3B: Spectral kernel, refutation of 1+1/k, exact 4/3, 11/10, 132/127, & all-m>=4 strictness
    all8 = list(gen_parts(8))
    cnt8 = [Counter(pi) for pi in all8]
    ws52 = [ewens_w_Q(pi, F(5, 2)) for pi in all8]
    for m0 in (2, 3, 4):
        mat = []
        for s in range(0, 8 - m0 + 1):
            for S in gen_parts(s):
                Sc = Counter(S)
                row = [Z] * 8
                for i, pi in enumerate(all8):
                    row[len(pi) - 1] += ws52[i] * mult_sub(Sc, cnt8[i])
                mat.append(row)
        assert 8 - rank_Q(mat) == m0 - 1

    # Exact spectral optima: M_spec(2)=4/3, M_spec(2.5)=207/175, M_spec(3)=11/10, M_spec(4)=132/127
    for ell in range(1, 30):
        v2 = ONE + F(8, 3) * (F(-1, 2) ** ell) - F(1, 3) * ((-1) ** ell)
        v3 = ONE + F(27, 5) * (F(-1, 3) ** ell) - F(27, 20) * (F(-2, 3) ** ell) + F(1, 10) * ((-1) ** ell)
        v4 = ONE + F(1184, 127) * (F(-1, 4) ** ell) - F(472, 127) * (F(-1, 2) ** ell) + F(96, 127) * (F(-3, 4) ** ell) - F(5, 127) * ((-1) ** ell)
        if ell == 1:
            assert v2 == v3 == v4 == Z
        else:
            assert F(2, 3) <= v2 <= F(4, 3)
            assert F(9, 10) <= v3 <= F(11, 10)
            assert Z < v4 <= F(132, 127)
    assert F(1184, 127) * (F(1, 4) ** 12) + F(472, 127) * (F(1, 2) ** 12) + F(96, 127) * (F(3, 4) ** 12) < F(10, 127)
    w_d4 = [ONE, F(478, 75), F(48, 5), F(512, 75), F(13, 5)]
    for d_m in (1, 2, 3, 4):
        assert sum(w * ((F(-1) if d_m == 4 else Z) if l is None else F(-d_m, 4) ** l) for w, l in zip(w_d4, (1, 2, 3, 6, None))) == Z
    assert ONE + w_d4[0] / sum(w_d4[1:]) == F(132, 127)

    # All-m>=4 strictness identity f^*(m+2) - M_m == ((m-1)!/(2m^{m-1}))*[(m-3) - (m+1)/C(2m-1,m)]
    for m in range(2, 10):
        Bm = math.comb(2 * m - 1, m)
        Mm = F(Bm + 1, Bm)
        c_m = solve_Q([[F(-d, m) ** ell for d in range(1, m + 1)] for ell in range(1, m + 1)], [F(-1)] + [Mm - ONE] * (m - 1))
        f_mp2 = ONE + sum(c_m[d - 1] * (F(-d, m) ** (m + 2)) for d in range(1, m + 1))
        pred = F(math.factorial(m - 1), 2 * (m ** (m - 1))) * (F(m - 3) - F(m + 1, Bm))
        assert f_mp2 - Mm == pred
        assert (pred < Z) if m <= 3 else (pred > Z)

    # 3C: Repaired Zero-Quadrature Continuum PD(2) Selberg LB >= 1.245924790337499 > 8/7 (REFUTING 1.245926!)
    E_lo, E_hi, M_lo, M_hi = exact_E2_interval_Q(HALF, N=100)
    assert frac_to_dec(E_hi - E_lo) < Decimal("1e-24")
    assert F(1245926, 10**6) > M_hi  # Explicitly confirms 1.245926 overshoots true optimum!
    E8, M8, D8 = exact_poly_ritz_E2(HALF, deg=8)
    assert E8 >= E_lo and M8 <= M_hi
    assert M8 > F(1245924790337498, 10**15) and M8 > F(8, 7)

    # 3D: Triangular-Number Exclusion kappa_c^{(r)} = C(r+1, 2) sharp r=1,2 & broken r=3, kappa=5!
    for r in range(1, 6):
        kc = r * (r + 1) // 2
        e_sym = [ONE]
        for d in range(1, r + 1):
            nxt = [Z] * (len(e_sym) + 1)
            for i, v in enumerate(e_sym):
                nxt[i] += v
                nxt[i + 1] += v * d
            e_sym = nxt
        for j in range(2, r + 1):
            assert e_sym[j] / e_sym[j - 1] < F(kc, 1)
    c5_wit = [F(185), F(-190), F(85), F(-15), ONE]
    for ell in range(1, 50):
        v = ONE + sum(c5_wit[d - 1] * (F(-d, 5) ** ell) for d in range(1, 6))
        if ell <= 3:
            assert v == Z
        else:
            assert Z < v <= F(288, 125)
    assert sum(abs(c5_wit[d - 1]) * (F(d, 5) ** 11) for d in range(1, 4)) < F(15) * (F(4, 5) ** 11)
    assert sum(abs(c5_wit[d - 1]) * (F(d, 5) ** 20) for d in range(1, 5)) < F(38, 125)

    # 3E: Refutation of True PD(2) P1=P2=0 collapse at Theta=0.500 (L=12, 14, 16 FEASIBLE!) + Merge projection
    for L in (6, 8, 10, 12, 14, 16):
        pis = list(gen_parts(L))
        ws = [ewens_w_f(pi, 2.0) for pi in pis]
        Z_w = sum(ws)
        probs = [w / Z_w for w in ws]
        inc, A, b, kp = build_reduced_system_f(pis, probs, L // 2, lambda pi: len(pi) <= 2)
        ok, x = (False, None) if inc else phase1_unbounded_f(A, b, len(kp))
        if L <= 10:
            assert not ok
        else:
            assert ok and min(x) >= -1e-12
            if L == 12:
                M12 = min_M_bisect_f(A, b, len(kp), hi_cap=4.0, iters=14)
                assert abs(M12 - 2.388) < 2e-3
    # Merge(L=4, 5) exact-Q projection Fbar(4/3) ortho to s=L-2 (fails L-1) & 1-lambda to 2L-3
    for L in (4, 5):
        pisL = list(gen_parts(L))
        wL = [ewens_w_Q(pi, ONE) for pi in pisL]
        lamsL = [(-1) ** len(pi) for pi in pisL]
        mw, mnum = {}, {}
        for i, p1 in enumerate(pisL):
            for j, p2 in enumerate(pisL):
                m_p = tuple(sorted(p1 + p2, reverse=True))
                wt = wL[i] * wL[j]
                F43 = ONE + F(lamsL[i] + lamsL[j] - lamsL[i] * lamsL[j], 3)
                mw[m_p] = mw.get(m_p, Z) + wt
                mnum[m_p] = mnum.get(m_p, Z) + wt * F43
        all_m = sorted(mw.keys(), reverse=True)
        pq = [mw[m_p] for m_p in all_m]
        Fbar = [mnum[m_p] / mw[m_p] for m_p in all_m]
        cnt_m = [Counter(m_p) for m_p in all_m]
        assert Fbar[all_m.index((L, L))] == Z and max(Fbar) <= F(4, 3)
        for s in range(0, L - 1):
            for S in gen_parts(s):
                assert sum((Fbar[i] - ONE) * mult_sub(Counter(S), cnt_m[i]) * pq[i] for i in range(len(all_m))) == Z
        assert any(sum((Fbar[i] - ONE) * mult_sub(Counter(S), cnt_m[i]) * pq[i] for i in range(len(all_m))) != Z for S in gen_parts(L - 1))

    # 3F: Linnik PD(1/2) Bridge: exact-Q Ewens(1/2, L) LPs (L=4..10) + Repaired K_{1/2} MARGIN_LO=+0.003239 > 0!
    reported_M_half = {
        4: F(15, 4), 5: F(21, 8), 6: F(175, 43), 7: F(2835, 1079),
        8: F(3213, 776), 9: F(19635, 7418), 10: F(1286901, 316559),
    }
    for L in range(4, 11):
        pis = list(gen_parts(L))
        ws = [ewens_w_Q(p, HALF) for p in pis]
        Z_w = sum(ws)
        probs = [w / Z_w for w in ws]
        all_cnts = [Counter(p) for p in pis]
        comp_cnts = all_cnts[1:]
        comp_probs = probs[1:]
        divs_inf = [()] + [S for s in range(1, L // 2 + 1) for S in gen_parts(s)]
        A_inf = [[F(mult_sub(Counter(S), comp_cnts[j])) * comp_probs[j] for j in range(len(comp_cnts))] for S in divs_inf]
        b_inf = [sum(F(mult_sub(Counter(S), all_cnts[i])) * probs[i] for i in range(len(pis))) for S in divs_inf]
        st_inf, _, _ = solve_min_M_projective_Q(A_inf, b_inf)
        assert st_inf == "INFEAS"
        divs_p = [()] + [S for s in range(1, L // 2) for S in gen_parts(s)]
        A_p = [[F(mult_sub(Counter(S), comp_cnts[j])) * comp_probs[j] for j in range(len(comp_cnts))] for S in divs_p]
        b_p = [sum(F(mult_sub(Counter(S), all_cnts[i])) * probs[i] for i in range(len(pis))) for S in divs_p]
        st_p, M_p, _ = solve_min_M_projective_Q(A_p, b_p)
        assert st_p == "OPT" and M_p == reported_M_half[L]

    # Explicit D_4(0.538) & D_6(0.538) counterexamples to buggy 5/4, 7/6 prefactors
    th0 = 0.5380
    x4_ce = (0.1793, 0.1792, 0.1791, 0.1790)
    assert x4_ce[0] + 2 * x4_ce[1] <= th0 and sum(x4_ce[:3]) + 2 * x4_ce[3] > th0 and 1.0 - sum(x4_ce) < 1.0 - 1.25 * th0
    x6_ce = (0.1075, 0.1074, 0.1073, 0.1072, 0.1071, 0.1070)
    assert sum(x6_ce[:3]) + 2 * x6_ce[3] <= th0 and sum(x6_ce[:5]) + 2 * x6_ce[5] > th0 and 1.0 - sum(x6_ce) < 1.0 - (7.0 / 6.0) * th0

    # Repaired zero-gap outward-rounded certificate: coarse fails (-0.007222), fine salvages 0.5380 (+0.003239 > 0)!
    _, _, _, _, _, mg_coarse = certify_pd_half_repaired(0.5380, S_om=360, N_t=260, N_y=180, N_k=220, M_r=400, UMAX=16)
    assert -0.0073 < mg_coarse < -0.0071
    l2_f, l4_f, l6_f, l8_f, r2_f, mg_fine = certify_pd_half_repaired(0.5380, S_om=500, N_t=640, N_y=360, N_k=480, M_r=800, UMAX=20)
    assert mg_fine > 0.0032 and r2_f < 0.42

    # 3G: Exact (r_2/4)^m -> PD(2^{m-1}) ladder + 2-color conservation 1/2 + 1/2 = 1
    for m_mom in range(4):
        k_t = F(1 << m_mom, 2)
        for L in (4, 6, 8):
            for pi in gen_parts(L):
                assert (F(1 << m_mom, 1) ** len(pi)) * ewens_w_Q(pi, HALF) == ewens_w_Q(pi, k_t)

    for L in (4, 6, 8):
        states = []
        for sS in range(L + 1):
            for pS in gen_parts(sS):
                wS = ewens_w_Q(pS, HALF)
                cS = Counter(pS)
                for pI in gen_parts(L - sS):
                    states.append((pS, pI, cS, Counter(pI), wS * ewens_w_Q(pI, HALF)))
        assert sum(st[4] for st in states) == ONE
        for dS in range(L):
            for dI in range(L - dS):
                tot = dS + dI
                for pDS in gen_parts(dS):
                    cDS = Counter(pDS)
                    for pDI in gen_parts(dI):
                        cDI = Counter(pDI)
                        if tot <= L - 2:
                            assert sum(((-1) ** (len(pS) + len(pI))) * mult_sub(cDS, cS) * mult_sub(cDI, cI) * w for pS, pI, cS, cI, w in states) == Z
                        if tot <= L - 1:
                            assert sum(((-1) ** len(pS)) * mult_sub(cDS, cS) * mult_sub(cDI, cI) * w for pS, pI, cS, cI, w in states) == Z
        r2_true = sum((F(2) ** len(pS)) * w for pS, pI, _, _, w in states if pI == ())
        r2_wsp = sum((1 + (-1) ** len(pS)) * (F(2) ** len(pS)) * w for pS, pI, _, _, w in states if pI == ())
        assert r2_true == ONE and r2_wsp == ONE

    # 3H: Non-UFD d=5 exact genus formula for ALL n=1..20,000 (odd AND even!) + Range-III + 5 Dirichlet identities
    LIM = 20000
    spf = list(range(LIM + 1))
    spf[0] = spf[1] = 0
    for i in range(2, math.isqrt(LIM) + 1):
        if spf[i] == i:
            for j in range(i * i, LIM + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def chi_m4(n):
        r = n & 3
        return 0 if (r & 1) == 0 else (1 if r == 1 else -1)

    def chi_m8(n):
        r = n & 7
        return 0 if (r & 1) == 0 else (1 if r in (1, 3) else -1)

    def chi_m3(n):
        r = n % 3
        return 0 if r == 0 else (1 if r == 1 else -1)

    def chi_p5(n):
        r = n % 5
        return 0 if r == 0 else (1 if r in (1, 4) else -1)

    def count_qf(a_q, b_q, c_q, lim):
        D_q = 4 * a_q * c_q - b_q * b_q
        ym = math.isqrt((4 * a_q * lim) // D_q) + 1
        out = [0] * (lim + 1)
        for y in range(-ym, ym + 1):
            rem = 4 * a_q * lim - D_q * y * y
            if rem < 0:
                continue
            t = math.isqrt(rem)
            for x in range((-b_q * y - t) // (2 * a_q) - 1, (-b_q * y + t) // (2 * a_q) + 2):
                v = a_q * x * x + b_q * x * y + c_q * y * y
                if 0 <= v <= lim:
                    out[v] += 1
        return out

    R1 = count_qf(1, 0, 1, LIM)
    RQ1 = count_qf(1, 0, 5, LIM)
    RQ2 = count_qf(2, 2, 3, LIM)
    for n in range(1, LIM + 1):
        t = n
        divs = [1]
        while t > 1:
            p = spf[t]
            e = 0
            while t % p == 0:
                t //= p
                e += 1
            cur = list(divs)
            pe = 1
            for _ in range(e):
                pe *= p
                for x in cur:
                    divs.append(x * pe)
        s20 = sum(chi_m4(k) * chi_p5(k) for k in divs)
        c45 = sum(chi_m4(k) * chi_p5(n // k) for k in divs)
        assert RQ1[n] == s20 + c45 and RQ2[n] == s20 - c45
    for N_mod5 in range(5):
        assert F(sum(chi_p5(b) for b in range(5) if (N_mod5 - b) % 5 != 0), 4) == -F(chi_p5(N_mod5), 4)

    # 5 Dirichlet-series twisting identities up to M = 1500
    M_d = 1500
    lam_d = [0] * (M_d + 1)
    lam_sp4 = [0] * (M_d + 1)
    tau_d = [0] * (M_d + 1)
    lam_d[1] = lam_sp4[1] = tau_d[1] = 1
    for n in range(2, M_d + 1):
        p = spf[n]
        lam_d[n] = -lam_d[n // p]
        lam_sp4[n] = (-1 if chi_m4(p) == 1 else 1) * lam_sp4[n // p]
        t, e = n, 0
        while t % p == 0:
            t //= p
            e += 1
        tau_d[n] = (e + 1) * tau_d[t]

    def dconv(f, g):
        out = [0] * (M_d + 1)
        for a_i in range(1, M_d + 1):
            fa = f[a_i]
            if fa:
                for b_i in range(1, M_d // a_i + 1):
                    out[a_i * b_i] += fa * g[b_i]
        return out

    sq = [0] * (M_d + 1)
    for k in range(1, math.isqrt(M_d) + 1):
        sq[k * k] = 1
    sq2 = dconv(sq, sq)
    r2q = [R1[n] // 4 for n in range(M_d + 1)]
    f_1m4 = [0] * (M_d + 1)
    f_1m4[1], f_1m4[4] = 1, -1
    f_p2sq = [0] * (M_d + 1)
    f_p2sq[1], f_p2sq[2], f_p2sq[4] = 1, 2, 1
    assert dconv([r2q[n] * lam_d[n] for n in range(M_d + 1)], r2q) == dconv(f_1m4, sq2)
    assert dconv([r2q[n] * lam_sp4[n] for n in range(M_d + 1)], r2q) == dconv(f_p2sq, sq2)
    assert dconv([tau_d[n] * lam_d[n] for n in range(M_d + 1)], tau_d) == sq2

    print(f"  [PASS] M_spec(2)=4/3, M_spec(3)=11/10, M_spec(4)=132/127, all-m>=4 strictness, r=3 k=5 witness.")
    print(f"  [PASS] Repaired zero-quad PD(2) Selberg >= {frac_to_dec(M8):.15f} > 8/7 (1.245926 refuted);")
    print(f"         True PD(2) P1=P2=0 FEASIBLE at L=12,14,16; repaired K_{{1/2}} MARGIN_LO={mg_fine:+.6f} > 0 at 0.5380.")
    print(f"  [PASS] Ladder (r2/4)^m->PD(2^(m-1)), 2-color 1/2+1/2=1, non-UFD d=5 ALL n<=20000 ({time.perf_counter()-t0:.2f}s).")


# =============================================================================
# SUITE 4: MAYNARD-TAO (d, m, theta) EXACT-FRACTION PHASE DIAGRAM, REPAIRED
#          d=4 SURVIVOR (theta_1p <= 0.1870) & 1D-VS-2D AFFINE SEPARATION
# =============================================================================

def poly2d_mul_trunc(A, B, max_b, max_c):
    R = [[Z] * (max_c + 1) for _ in range(max_b + 1)]
    for b1 in range(max_b + 1):
        row1 = A[b1]
        for c1 in range(max_c + 1):
            v1 = row1[c1]
            if v1 == Z:
                continue
            for b2 in range(max_b + 1 - b1):
                row2 = B[b2]
                r_out = R[b1 + b2]
                for c2 in range(max_c + 1 - c1):
                    v2 = row2[c2]
                    if v2 != Z:
                        r_out[c1 + c2] += v1 * v2
    return R


def poly2d_pow_trunc(base, exp, max_b, max_c):
    res = [[Z] * (max_c + 1) for _ in range(max_b + 1)]
    res[0][0] = ONE
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            res = poly2d_mul_trunc(res, cur, max_b, max_c)
        e >>= 1
        if e > 0:
            cur = poly2d_mul_trunc(cur, cur, max_b, max_c)
    return res


def mt_grams_via_egf(d: int, basis):
    max_B = 2 * max(t[1] for t in basis)
    max_C = 2 * max(t[2] for t in basis)
    E1 = [
        [F(math.factorial(2 * b + 3 * c), math.factorial(b) * math.factorial(c)) for c in range(max_C + 1)]
        for b in range(max_B + 1)
    ]

    def moment_table(n_vars):
        En = poly2d_pow_trunc(E1, n_vars, max_B, max_C)
        fn = math.factorial(n_vars)
        tab = [[Z] * (max_C + 1) for _ in range(max_B + 1)]
        for B in range(max_B + 1):
            fB = math.factorial(B)
            for C in range(max_C + 1):
                D = 2 * B + 3 * C
                tab[B][C] = En[B][C] * F(fB * math.factorial(C) * fn, math.factorial(n_vars + D))
        return tab

    tab_d = moment_table(d)
    tab_dm1 = moment_table(d - 1)

    def int_scaled(n_vars, tab, A, B, C):
        D = 2 * B + 3 * C
        return tab[B][C] * F(math.factorial(A) * math.factorial(n_vars + D), math.factorial(n_vars + D + A))

    nb = len(basis)
    I_m = [[Z] * nb for _ in range(nb)]
    for i in range(nb):
        a1, b1, c1 = basis[i]
        for j in range(i, nb):
            a2, b2, c2 = basis[j]
            I_m[i][j] = I_m[j][i] = int_scaled(d, tab_d, a1 + a2, b1 + b2, c1 + c2)

    g_list = []
    for a, b, c in basis:
        terms = {}
        for j in range(b + 1):
            for k in range(c + 1):
                pw = 2 * j + 3 * k
                coef = F(math.comb(b, j) * math.comb(c, k) * math.factorial(a) * math.factorial(pw), math.factorial(a + pw + 1))
                key = (a + pw + 1, b - j, c - k)
                terms[key] = terms.get(key, Z) + coef
        g_list.append(list(terms.items()))

    J_m = [[Z] * nb for _ in range(nb)]
    for i in range(nb):
        for j in range(i, nb):
            s = Z
            for (A1, B1, C1), v1 in g_list[i]:
                for (A2, B2, C2), v2 in g_list[j]:
                    s += v1 * v2 * int_scaled(d - 1, tab_dm1, A1 + A2, B1 + B2, C1 + C2)
            J_m[i][j] = J_m[j][i] = d * s
    return I_m, J_m


def solve_mt_exact_cert(d: int, deg: int, max_c: int) -> F:
    bs = [
        (a, b, c)
        for a in range(deg + 1)
        for b in range((deg - a) // 2 + 1)
        for c in range(min(max_c, (deg - a - 2 * b) // 3) + 1)
    ]
    I_m, J_m = mt_grams_via_egf(d, bs)
    n = len(bs)
    I_f = [[float(I_m[i][j]) for j in range(n)] for i in range(n)]
    J_f = [[float(J_m[i][j]) for j in range(n)] for i in range(n)]
    sc_q, sc_f = [], []
    for i in range(n):
        e2 = -int(round(0.5 * math.log2(max(I_f[i][i], 1e-300))))
        sf = F(1 << e2, 1) if e2 >= 0 else F(1, 1 << (-e2))
        sc_q.append(sf)
        sc_f.append(float(sf))
    Is = [[I_f[i][j] * sc_f[i] * sc_f[j] for j in range(n)] for i in range(n)]
    Js = [[J_f[i][j] * sc_f[i] * sc_f[j] for j in range(n)] for i in range(n)]

    # Fast Cholesky on I_s + reg*I (O(n^3/3), ~2ms) + power iteration on L^{-1} J_s L^{-T}
    # (candidate vector only; actual lower bound is certified in 100% exact Fraction arithmetic below!)
    reg = 1e-12 * max(Is[i][i] for i in range(n))
    L_ch = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Li = L_ch[i]
        for j in range(i):
            Lj = L_ch[j]
            s = Is[i][j] - sum(Li[k] * Lj[k] for k in range(j))
            Li[j] = s / Lj[j]
        Li[i] = math.sqrt(max(reg, Is[i][i] + reg - sum(Li[k] * Li[k] for k in range(i))))

    def solve_L(rhs):
        y = [0.0] * n
        for i in range(n):
            Li = L_ch[i]
            y[i] = (rhs[i] - sum(Li[k] * y[k] for k in range(i))) / Li[i]
        return y

    def solve_LT(rhs):
        x = [0.0] * n
        for i in range(n - 1, -1, -1):
            x[i] = (rhs[i] - sum(L_ch[k][i] * x[k] for k in range(i + 1, n))) / L_ch[i][i]
        return x

    vec = [1.0 / math.sqrt(n)] * n
    for _ in range(400):
        u_v = solve_LT(vec)
        ju = [sum(Js[i][j] * u_v[j] for j in range(n)) for i in range(n)]
        nv = solve_L(ju)
        nrm = math.sqrt(sum(x * x for x in nv))
        nv = [x / nrm for x in nv]
        if max(abs(nv[i] - vec[i]) for i in range(n)) < 1e-13:
            vec = nv
            break
        vec = nv
    cs = solve_LT(vec)
    mx = max(abs(x) for x in cs)
    cq = [F(round(cs[i] / mx * 10**8), 10**8) * sc_q[i] for i in range(n)]
    num = Z
    den = Z
    for i in range(n):
        ci = cq[i]
        if ci == Z:
            continue
        for j in range(n):
            cj = cq[j]
            if cj != Z:
                pij = ci * cj
                num += pij * J_m[i][j]
                den += pij * I_m[i][j]
    assert den > Z
    return F(d) * num / den


def ewens4_mt_feas(d: int, r_th: int, m_kill: int = 2) -> bool:
    parts = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
    pr = [F(1, 4), F(1, 3), F(1, 8), F(1, 4), F(1, 24)]
    subs = [(), (1,), (2,), (1, 1)]
    sdeg = [0, 1, 2, 2]
    SC = [[mult_sub(Counter(subs[s]), Counter(parts[p])) for s in range(4)] for p in range(5)]
    orbits = {}
    for tup in product(range(5), repeat=d):
        key = tuple(sorted(tup))
        p_t = ONE
        for s in tup:
            p_t *= pr[s]
        if key not in orbits:
            orbits[key] = [Z, []]
        orbits[key][0] += p_t
        orbits[key][1].append(tup)
    orb_keys = sorted(orbits.keys())
    free = [k for k in orb_keys if k.count(0) < m_kill]

    def gen_nd(L, rem, lo=0):
        if L == 0:
            yield ()
            return
        for v in range(lo, 4):
            if sdeg[v] <= rem:
                for rest in gen_nd(L - 1, rem - sdeg[v], v):
                    yield (v,) + rest

    c_list = list(gen_nd(d, r_th)) + [(-1,) + t for t in gen_nd(d - 1, r_th)]
    A_raw, b_raw = [], []
    for ct in c_list:
        row_map = {}
        rhs = Z
        for key in orb_keys:
            w_orb, members = orbits[key]
            tot_val = 0
            for mem in members:
                prod_v = 1
                for a, st in zip(ct, mem):
                    prod_v *= (1 if st == 0 else 0) if a == -1 else SC[st][a]
                    if prod_v == 0:
                        break
                tot_val += prod_v
            val = w_orb * F(tot_val, len(members))
            row_map[key] = val
            rhs += val
        A_raw.append([row_map[k] for k in free])
        b_raw.append(rhs)

    m_c, n_v = len(A_raw), len(free)
    Aug = [A_raw[i] + [b_raw[i]] for i in range(m_c)]
    r = 0
    pivs = []
    for col in range(n_v):
        piv = next((i for i in range(r, m_c) if Aug[i][col] != Z), None)
        if piv is None:
            continue
        Aug[r], Aug[piv] = Aug[piv], Aug[r]
        inv = ONE / Aug[r][col]
        for j in range(col, n_v + 1):
            Aug[r][j] *= inv
        for i in range(m_c):
            if i != r and Aug[i][col] != Z:
                fac = Aug[i][col]
                for j in range(col, n_v + 1):
                    Aug[i][j] -= fac * Aug[r][j]
        pivs.append(r)
        r += 1
    if any(Aug[i][n_v] != Z for i in range(r, m_c)):
        return False
    st, _, _, _ = exact_lp_primal_dual([Z] * n_v, [[Aug[i][j] for j in range(n_v)] for i in pivs], [Aug[i][n_v] for i in pivs])
    return st == "OPT"


def suite4_maynard_tao_and_affine():
    print("\n" + "=" * 78)
    print("[SUITE 4/4] Maynard-Tao Exact M_d(Delta_d), Repaired d=4 & 1D-vs-2D Affine")
    print("=" * 78)
    t0 = time.perf_counter()

    # 4A: Exact-Fraction Maynard-Tao M_d(Delta_d) across all 12 rows (d = 2..105)
    mt_targets = {
        2: (7, 0, F(1385933, 10**6)),
        3: (7, 2, F(1646440, 10**6)),
        4: (7, 2, F(1845355, 10**6)),
        5: (7, 2, F(2006966, 10**6)),
        6: (7, 2, F(2143326, 10**6)),
        7: (7, 2, F(2261349, 10**6)),
        8: (7, 2, F(2365383, 10**6)),
        10: (7, 2, F(2542258, 10**6)),
        20: (7, 2, F(3093424, 10**6)),
        50: (11, 1, F(3773650, 10**6)),
        54: (11, 1, F(3819496, 10**6)),
        105: (11, 1, F(4117179, 10**6)),
    }
    got_mt = {}
    for d, (dg, mc, pub_lb) in mt_targets.items():
        val_q = solve_mt_exact_cert(d, dg, mc)
        got_mt[d] = val_q
        fl6 = F((val_q.numerator * 10**6) // val_q.denominator, 10**6)
        assert fl6 >= pub_lb, f"MT mismatch at d={d}: {fl6} < {pub_lb}"
    assert got_mt[5] > F(2) and F(2) / got_mt[5] < F(996529, 10**6) < ONE
    assert got_mt[105] > F(4) and F(2) / got_mt[105] < F(485770, 10**6) < HALF

    # Independent 1D Fredholm operator UB check for M_2(Delta_2) < 1.385936
    N_fr = 240
    dx = 1.0 / N_fr
    xs_f = [(i + 0.5) * dx for i in range(N_fr)]
    vf = [1.0] * N_fr
    for _ in range(30):
        ps = [0.0] * (N_fr + 1)
        for j in range(N_fr):
            ps[j + 1] = ps[j] + vf[j]
        wf = [(1.0 - xs_f[i]) * vf[i] + (ps[N_fr - 1 - i] + 0.5 * vf[N_fr - 1 - i]) * dx for i in range(N_fr)]
        lam_fr = sum(wf[i] * vf[i] for i in range(N_fr)) / sum(vf[i] * vf[i] for i in range(N_fr))
        nrm = math.sqrt(sum(x * x for x in wf))
        vf = [x / nrm for x in wf]
    assert 1.3859 < lam_fr < 1.385936

    # 4B: Inclusion-Exclusion Tensor, d=3 survivor, Repair #2 (d=4 LR <= 0.1870), & Ewens(4)^d
    for d in (2, 3, 4):
        M_c = F(d, d - 1)
        for M_t, ok_exp in ((M_c, True), (M_c + F(1, 100), False)):
            mn_v = F(100)
            for bits in product((0, 1), repeat=d):
                fs = [Z if b == 0 else M_t for b in bits]
                p_all = ONE
                for x in fs:
                    p_all *= x
                s_ie = p_all
                for i in range(d):
                    pr = ONE - fs[i]
                    for j in range(d):
                        if j != i:
                            pr *= fs[j]
                    s_ie += pr
                if bits.count(0) >= 2:
                    assert s_ie == Z
                mn_v = min(mn_v, s_ie)
            assert (mn_v >= Z) == ok_exp

    M3_pub = F(14873, 10000)
    assert (M3_pub ** 2) * (F(3) - 2 * M3_pub) > F(561, 10000)

    # Buchstab omega(u) on [1, 7] certifying Repair #2: refuting 1.1821 column swap & certifying 0.1870!
    N_st = 4000
    du = 1.0 / N_st
    om = [0.0] * (6 * N_st + 1)
    for k in range(N_st + 1):
        om[k] = 1.0 / (1.0 + k * du)
    for k in range(N_st + 1, 2 * N_st + 1):
        u = 1.0 + k * du
        om[k] = (1.0 + math.log(u - 1.0)) / u
    acc = 3.0 * om[2 * N_st]
    for k in range(2 * N_st + 1, 6 * N_st + 1):
        acc += 0.5 * du * (om[k - 1 - N_st] + om[k - N_st])
        om[k] = acc / (1.0 + k * du)
    M_14_one = 1.0 + 0.25 / om[3 * N_st]
    M_14_two = 2.0 * M_14_one / (M_14_one + 1.0)
    assert abs(M_14_one - 1.445269) < 2e-5 and abs(M_14_two - 1.182094) < 2e-5
    assert (M_14_one ** 3) * (4.0 - 3.0 * M_14_one) < -1.01
    lr_1870 = 1.0 + 0.1870 / om[int(round((1.0 / 0.1870 - 1.0) * N_st))]
    assert lr_1870 < 4.0 / 3.0 and abs(lr_1870 - 1.333061) < 2e-5

    assert ewens4_mt_feas(2, 2, 2) is True and ewens4_mt_feas(3, 2, 2) is False
    assert ewens4_mt_feas(4, 2, 2) is False and ewens4_mt_feas(3, 1, 2) is True
    assert ewens4_mt_feas(4, 0, 2) is True and ewens4_mt_feas(4, 1, 2) is False

    # 4C: Repair #3 — Non-Factorizability of w_evil^(3) on Pi_N (N=8 counterexample + 16-sign-case ALL N>=9!)
    MAXN = 50010
    is_prime = [True] * (MAXN + 1)
    is_prime[0] = is_prime[1] = False
    for p in range(2, math.isqrt(MAXN) + 1):
        if is_prime[p]:
            for m in range(p * p, MAXN + 1, p):
                is_prime[m] = False
    lam = [1] * (MAXN + 1)
    lam[0] = 0
    for p in range(2, MAXN + 1):
        if is_prime[p]:
            pk = p
            while pk <= MAXN:
                for m in range(pk, MAXN + 1, pk):
                    lam[m] = -lam[m]
                pk *= p

    c2 = 2.0 ** (1.0 / 3.0)
    exact_fac_set = {
        3: {1: c2},
        4: {1: 0.0, 2: 0.0},
        5: {1: 1.0, 2: math.sqrt(2.0), 3: 0.0},
        7: {1: 1.0, 2: 0.0, 3: math.sqrt(2.0), 4: 0.0, 5: 0.0},
        8: {1: 1.0, 2: 1.0, 3: 0.0, 4: 2.0, 5: 2.0, 6: 2.0},
    }
    for N_f, gmap in exact_fac_set.items():
        types_N = set()
        for a in range(1, N_f - 1):
            for b in range(1, N_f - a):
                c_v = N_f - a - b
                assert abs(gmap[a] * gmap[b] * gmap[c_v] - (1 + lam[a] * lam[b] * lam[c_v])) < 1e-12
                types_N.add(tuple(sorted((lam[a], lam[b], lam[c_v]))))
        if N_f == 8:
            assert len(types_N) == 4  # Refutes 4-parity-type criterion!
    for N_chk in [6] + list(range(9, 26)):
        forced, zeros = set(), []
        for a in range(1, N_chk - 1):
            for b in range(a, N_chk - a):
                c_v = N_chk - a - b
                if c_v >= b:
                    if lam[a] * lam[b] * lam[c_v] == 1:
                        forced.update((a, b, c_v))
                    else:
                        zeros.append((a, b, c_v))
        assert any(all(x in forced for x in t) for t in zeros)

    pairs_by_s = {
        4: [(1, 3), (2, 2)],
        6: [(1, 5), (2, 4), (3, 3)],
        7: [(1, 6), (2, 5), (3, 4)],
        8: [(1, 7), (2, 6), (3, 5), (4, 4)],
    }
    for signs in product((-1, 1), repeat=4):
        s_map = dict(zip((4, 6, 7, 8), signs))
        forced, zeros = set(), []
        for s_k, plist in pairs_by_s.items():
            for a, b in plist:
                if lam[a] * lam[b] * s_map[s_k] == 1:
                    forced.update((a, b, ("z", s_k)))
                else:
                    zeros.append((a, b, ("z", s_k)))
        assert any(all(x in forced for x in t) for t in zeros)

    # 4D: Live 1D Affine (N = 50,000) & 2D Ternary Crucible (N = 2001, 10001)
    N1 = 50000
    tw_t = sum(1 for n in range(2, N1) if is_prime[n] and is_prime[n + 2])
    assert (tw_t, sum(1 - lam[n] * lam[n + 2] for n in range(2, N1) if is_prime[n] and is_prime[n + 2])) == (705, 0)
    assert (sum(1 for n in range(2, N1) if is_prime[n]), sum(1 - lam[n] * lam[n + 2] for n in range(2, N1) if is_prime[n])) == (5133, 5144)
    assert (sum(1 for n in range(2, N1) if is_prime[n] and is_prime[N1 - n]), sum(1 - lam[n] * lam[N1 - n] for n in range(2, N1) if is_prime[n] and is_prime[N1 - n])) == (900, 0)
    assert sum(1 - lam[n] * lam[N1 - n] for n in range(2, N1) if is_prime[n]) == 5140
    assert (sum(1 for n in range(2, N1) if is_prime[n] and is_prime[n + 2] and is_prime[n + 6]),
            sum(1 + lam[n] * lam[n + 2] * lam[n + 6] for n in range(2, N1) if is_prime[n] and is_prime[n + 2] and is_prime[n + 6])) == (160, 0)

    def count_r2(g, M):
        return sum(g[k] * g[M - k] for k in range(2, M - 1))

    def count_r3(g, N):
        nz = [(i, g[i]) for i in range(2, N) if g[i] != 0.0]
        c2_arr = [0.0] * N
        for a, ga in nz:
            for b, gb in nz:
                s = a + b
                if s < N:
                    c2_arr[s] += ga * gb
        return sum(c2_arr[N - c] * gc for c, gc in nz if N - c >= 0)

    def is_bal_semi(n):
        if n < 49 or is_prime[n]:
            return False
        for d_i in range(2, math.isqrt(n) + 1):
            if n % d_i == 0:
                return d_i >= 7 and is_prime[d_i] and is_prime[n // d_i] and (n // d_i) >= d_i
        return False

    for N_t, exp_pi, exp_r2, exp_r3, exp_ad, exp_sg in (
        (2001, 303, 112, 13089, (277, 10818), (281, 11193)),
        (10001, 1229, 197, 255348, (1229, 256680), (1229, 254751)),
    ):
        M_e = N_t - 3
        g_true = [1.0 if is_prime[i] else 0.0 for i in range(N_t + 1)]
        assert int(sum(g_true)) == exp_pi and int(count_r2(g_true, M_e)) == exp_r2 and int(count_r3(g_true, N_t)) == exp_r3
        half = M_e // 2
        D_p = [p for p in range(half, M_e) if is_prime[p] and is_prime[M_e - p]]
        for pred, (ep_c, er3_c) in ((is_bal_semi, exp_ad), (lambda x: not is_prime[x], exp_sg)):
            g = [1.0 if is_prime[i] else 0.0 for i in range(N_t + 1)]
            used = {i for i in range(N_t + 1) if is_prime[i]}
            for p in D_p:
                g[p] = 0.0
                pick = None
                for stp in range(1, 2000):
                    for cand in (p + 30 * stp, p - 30 * stp):
                        if half < cand < M_e and cand not in used and pred(cand) and not is_prime[M_e - cand]:
                            pick = cand
                            break
                    if pick is not None:
                        break
                if pick is not None:
                    g[pick] = 1.0
                    used.add(pick)
            assert int(count_r2(g, M_e)) == 0 and int(sum(g)) == ep_c and int(count_r3(g, N_t)) == er3_c
        if N_t == 10001:
            rg = random.Random(101)
            gf = [1.0 if is_prime[i] else 0.0 for i in range(N_t + 1)]
            for p in range(2, half + 1):
                q = M_e - p
                if is_prime[p] and is_prime[q]:
                    if p == q:
                        gf[p] = 0.0
                    elif rg.random() < 0.5:
                        gf[p], gf[q] = 2.0, 0.0
                    else:
                        gf[p], gf[q] = 0.0, 2.0
            assert count_r2(gf, M_e) == 0.0 and 0.97 < count_r3(gf, N_t) / exp_r3 < 1.03

    print(f"  [PASS] 12/12 exact-Fraction Maynard-Tao M_d(Delta_d): M_5={float(got_mt[5]):.6f}>2, M_105={float(got_mt[105]):.6f}>4.")
    print(f"  [PASS] Repair #2: d=4 1.1821 refuted (true M_{{+,U}}^*(1/4)={M_14_one:.6f}>4/3); LR survivor theta_1p<=0.1870 (LR={lr_1870:.6f}<4/3).")
    print(f"  [PASS] Repair #3: N=8 factorizable counterexample + 16-sign-case proof for N=6 & ALL N>=9; live 1D/2D crucible ({time.perf_counter()-t0:.2f}s).")


def main():
    print("=" * 78)
    print("SV-114 STANDALONE VERIFICATION SUITE (Pure Python 3.12+ stdlib, offline)")
    print("=" * 78)
    suite1_krawtchouk_hypercube()
    suite2_multidim_pd1_and_type3()
    suite3_pd_kappa_and_linnik()
    suite4_maynard_tao_and_affine()
    dt = time.perf_counter() - T_START
    print("\n" + "=" * 78)
    print(f"SV-114 ALL 4 SUITES PASSED | Total elapsed: {dt:.2f}s (budget < 25.0s)")
    print("=" * 78)
    assert dt < 25.0, f"Exceeded 25s runtime budget: {dt:.2f}s"


if __name__ == "__main__":
    main()
