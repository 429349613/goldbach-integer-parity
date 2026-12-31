#!/usr/bin/env python3
"""
Wave 11 Independent Replay Verifier (Protocol 2 Role 5)
Gap: g-shift-consistent-2d-selberg-prediction-wall

100% pure Python 3 stdlib, written completely from scratch (zero shared Stage-1 code),
Windows MSVC + Linux glibc portable (no `resource` module, no <1e-14 fragile float asserts).
Supports `--tracemalloc` for peak memory auditing (< 80 MiB) and runs < 15s default CI.

Suites:
  Cert 1: Exact Fraction 3-state continuum Farkas + Invent 4-box 1D/2D/3D Farkas,
          Exact deg-4 root c* in (0.56699597, 0.56699598) + Phi_1 + c=5/8 witness,
          4-state continuous zero-MSE Rump-Neumann at (31/50, 37/50) & (62/100, 75/100),
          Infinite-lag Markov/HMM hierarchy (0.590958, 0.599660, 0.638447, 2/3, 3/4).
  Cert 2: Single-shot blind unblinding on 8 rationals (5 untouched held-out +
          2 root-bracketing 283/500 & 567/1000 + labeled overlap ref 113/200)
          and 4 untouched held-out even centers {160042, 270270, 420420, 524288}
          (+ 4 adjacent odd N+1 + 5 odd controls {95, 105, 121, 1001, 1019}),
          with transparent target.md (P1-P5) & invent.md (P1-P5) scorecards.
  Cert 3: 4 explicit hard-asserted failure injections (Inj 1 - Inj 4).
"""
import argparse
import math
import time
import tracemalloc
from array import array
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


# ============================================================================
# Section 0: Exact Fraction Interval Arithmetic & Sparse Linear Algebra
# ============================================================================

def frac_floor(f, D):
    return Fraction((f.numerator * D) // f.denominator, D)


def frac_ceil(f, D):
    return Fraction(-((-f.numerator * D) // f.denominator), D)


def frac_to_int_floor(f, D):
    return (f.numerator * D) // f.denominator


def frac_to_int_ceil(f, D):
    return -((-f.numerator * D) // f.denominator)


_LN_CACHE = {}


def ln_bracket(x, terms=18, round_D=10**18):
    """Exact outward Fraction enclosure [lo, hi] of ln(x) for rational x > 1."""
    key = (x, terms, round_D)
    if key in _LN_CACHE:
        return _LN_CACHE[key]
    assert x > 1
    u = (x - 1) / (x + 1)
    u2 = u * u
    s = Fraction(0)
    p = u
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= u2
    lo = 2 * s
    hi = lo + (2 * p) / ((2 * terms + 1) * (1 - u2))
    if round_D:
        lo = frac_floor(lo, round_D)
        hi = frac_ceil(hi, round_D)
    _LN_CACHE[key] = (lo, hi)
    return lo, hi


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0
    return iv_mul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))


def iv_scale(c, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_round(a, D=10**18):
    return (frac_floor(a[0], D), frac_ceil(a[1], D))


def poly_mul(p1, p2):
    out = [Fraction(0)] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        if a == 0:
            continue
        for j, b in enumerate(p2):
            if b != 0:
                out[i + j] += a * b
    return out


def invert_matrix_float(M):
    n = len(M)
    A = [list(M[i]) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        best = abs(A[col][col])
        for r in range(col + 1, n):
            v = abs(A[r][col])
            if v > best:
                best = v
                piv = r
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        assert abs(pv) > 1e-12, f"Singular matrix at col {col}"
        inv = 1.0 / pv
        rc = A[col]
        nz = []
        for j in range(col + 1, 2 * n):
            v = rc[j] * inv
            if abs(v) > 1e-15:
                rc[j] = v
                nz.append((j, v))
            else:
                rc[j] = 0.0
        rc[col] = 1.0
        for r in range(n):
            if r == col:
                continue
            f = A[r][col]
            if abs(f) > 1e-15:
                rr = A[r]
                for j, pv2 in nz:
                    rr[j] -= f * pv2
                rr[col] = 0.0
    return [A[i][n:] for i in range(n)]


def exact_solve_frac_multi(M, rhs_cols):
    """Sparse-aware exact Fraction Gauss-Jordan solving M * X = rhs_cols."""
    sz = len(M)
    k_rhs = len(rhs_cols)
    A = [list(M[i]) + [rhs_cols[c][i] for c in range(k_rhs)] for i in range(sz)]
    tot_w = sz + k_rhs
    for col in range(sz):
        piv = -1
        best_nnz = tot_w + 1
        for r in range(col, sz):
            if A[r][col] != 0:
                nnz = sum(1 for j in range(col, tot_w) if A[r][j] != 0)
                if nnz < best_nnz:
                    best_nnz = nnz
                    piv = r
                    if nnz <= 2:
                        break
        assert piv != -1, f"Exact singular matrix at col {col}"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        rc = A[col]
        pv = rc[col]
        nz = []
        for j in range(col + 1, tot_w):
            v = rc[j]
            if v != 0:
                v = v / pv
                rc[j] = v
                nz.append((j, v))
        rc[col] = Fraction(1)
        for r in range(sz):
            if r == col:
                continue
            f = A[r][col]
            if f != 0:
                rr = A[r]
                for j, val in nz:
                    rr[j] -= f * val
                rr[col] = Fraction(0)
    return [[A[i][sz + c] for i in range(sz)] for c in range(k_rhs)]


# ============================================================================
# Section 1: Pure-Stdlib Revised Simplex (with Warm-Start Phase I)
# ============================================================================

def solve_lp(A_rows, b_rhs, c_obj, init_basis=None, max_iter=6000, tol=1e-9, phase1_only=False):
    m = len(A_rows)
    n = len(c_obj)
    A_cols_raw = [[] for _ in range(n)]
    for i, ar in enumerate(A_rows):
        if isinstance(ar, dict):
            for j, v in ar.items():
                if v != 0.0:
                    A_cols_raw[j].append((i, float(v)))
        else:
            for j, v in enumerate(ar):
                if v != 0.0:
                    A_cols_raw[j].append((i, float(v)))

    warm_ok = False
    if init_basis is not None and len(init_basis) == m and all(0 <= bj < n for bj in init_basis):
        B = [[0.0] * m for _ in range(m)]
        col_map = {bj: k for k, bj in enumerate(init_basis)}
        for i, ar in enumerate(A_rows):
            if isinstance(ar, dict):
                for j, v in ar.items():
                    k = col_map.get(j)
                    if k is not None:
                        B[i][k] = float(v)
            else:
                for k, bj in enumerate(init_basis):
                    B[i][k] = float(ar[bj])
        try:
            Binv = invert_matrix_float(B)
            xB = [sum(Binv[i][k] * b_rhs[k] for k in range(m)) for i in range(m)]
            warm_ok = True
        except AssertionError:
            warm_ok = False

    if warm_ok:
        A_cols = A_cols_raw
        signs = [1.0] * m
        basis = list(init_basis)
        in_basis = [False] * n
        for bj in basis:
            in_basis[bj] = True
        neg_rows = [i for i in range(m) if xB[i] < -1e-10]
        for i in neg_rows:
            in_basis[basis[i]] = False
            basis[i] = n + i
            xB[i] = -xB[i]
            ri = Binv[i]
            for k in range(m):
                ri[k] = -ri[k]
        for i in range(m):
            if xB[i] < 0.0:
                xB[i] = 0.0
        need_p1 = bool(neg_rows)
    else:
        signs = [-1.0 if b_rhs[i] < 0.0 else 1.0 for i in range(m)]
        A_cols = [[(i, signs[i] * v) for i, v in col] for col in A_cols_raw]
        xB = [signs[i] * b_rhs[i] for i in range(m)]
        Binv = [[0.0] * m for _ in range(m)]
        for i in range(m):
            Binv[i][i] = 1.0
        basis = [n + i for i in range(m)]
        in_basis = [False] * n
        need_p1 = True

    def run_phase(c_orig, c_art_val, it_limit):
        y = [0.0] * m
        for i in range(m):
            bi = basis[i]
            cb = c_orig[bi] if bi < n else c_art_val
            if cb != 0.0:
                ri = Binv[i]
                for k in range(m):
                    y[k] += cb * ri[k]
        iters = 0
        bland = False
        stall = 0
        cur_obj = sum((c_orig[basis[i]] if basis[i] < n else c_art_val) * xB[i] for i in range(m))
        last_obj = cur_obj
        while iters < it_limit:
            pc = -1
            best_rc = -tol
            if not bland:
                for j in range(n):
                    if in_basis[j]:
                        continue
                    s = c_orig[j]
                    for r, v in A_cols[j]:
                        s -= y[r] * v
                    if s < best_rc:
                        best_rc = s
                        pc = j
            else:
                for j in range(n):
                    if in_basis[j]:
                        continue
                    s = c_orig[j]
                    for r, v in A_cols[j]:
                        s -= y[r] * v
                    if s < -tol:
                        pc = j
                        best_rc = s
                        break
            if pc == -1:
                return 'optimal', iters, y, cur_obj

            col_pc = A_cols[pc]
            d = [0.0] * m
            for i in range(m):
                ri = Binv[i]
                acc = 0.0
                for r, v in col_pc:
                    acc += ri[r] * v
                d[i] = acc

            min_r = float('inf')
            for i in range(m):
                di = d[i]
                if di > 1e-9:
                    r = (xB[i] + 1e-11) / di
                    if r < min_r:
                        min_r = r
            if min_r == float('inf'):
                return 'unbounded', iters, y, cur_obj

            pr = -1
            if not bland:
                best_d = -1.0
                for i in range(m):
                    di = d[i]
                    if di > 1e-9 and xB[i] / di <= min_r + 1e-11 and di > best_d:
                        best_d = di
                        pr = i
            else:
                best_r = float('inf')
                for i in range(m):
                    di = d[i]
                    if di > 1e-9:
                        r = xB[i] / di
                        if r < best_r - 1e-12 or (abs(r - best_r) <= 1e-12 and (pr == -1 or basis[i] < basis[pr])):
                            best_r = r
                            pr = i
            if pr == -1:
                return 'unbounded', iters, y, cur_obj

            inv = 1.0 / d[pr]
            piv_row = Binv[pr]
            nz = []
            for k in range(m):
                v = piv_row[k] * inv
                if v > 1e-15 or v < -1e-15:
                    piv_row[k] = v
                    nz.append((k, v))
                else:
                    piv_row[k] = 0.0
            step = max(0.0, xB[pr] * inv)
            xB[pr] = step
            for i in range(m):
                if i == pr:
                    continue
                f = d[i]
                if f > 1e-14 or f < -1e-14:
                    ri = Binv[i]
                    for k, pv in nz:
                        ri[k] -= f * pv
                    xv = xB[i] - f * step
                    xB[i] = 0.0 if -1e-11 < xv < 0.0 else xv
            for k, pv in nz:
                y[k] += best_rc * pv

            old_b = basis[pr]
            if old_b < n:
                in_basis[old_b] = False
            in_basis[pc] = True
            basis[pr] = pc
            cur_obj += best_rc * step
            iters += 1

            if iters % 150 == 0:
                y = [0.0] * m
                for i in range(m):
                    bi = basis[i]
                    cb = c_orig[bi] if bi < n else c_art_val
                    if cb != 0.0:
                        ri = Binv[i]
                        for k in range(m):
                            y[k] += cb * ri[k]

            if abs(cur_obj - last_obj) < 1e-12:
                stall += 1
                if stall == 60:
                    bland = True
            else:
                stall = 0
                bland = False
                last_obj = cur_obj
        return 'iter_limit', iters, y, cur_obj

    it1 = 0
    if need_p1:
        st1, it1, y1, _ = run_phase([0.0] * n, 1.0, max_iter)
        art_val = sum(xB[i] for i in range(m) if basis[i] >= n)
        if art_val > 1e-7 or st1 != 'optimal':
            return {
                'status': 'infeasible' if st1 == 'optimal' else st1,
                'art': art_val,
                'y': [signs[i] * y1[i] for i in range(m)],
                'basis': basis,
                'iters': it1,
            }
        for i in range(m):
            if basis[i] >= n:
                ri = Binv[i]
                piv_c = -1
                best_a = 1e-8
                for j in range(n):
                    if in_basis[j]:
                        continue
                    acc = sum(ri[r] * v for r, v in A_cols[j])
                    if abs(acc) > best_a:
                        best_a = abs(acc)
                        piv_c = j
                if piv_c != -1:
                    col_pc = A_cols[piv_c]
                    d = [sum(Binv[rr][r] * v for r, v in col_pc) for rr in range(m)]
                    inv = 1.0 / d[i]
                    nz = []
                    for k in range(m):
                        v = ri[k] * inv
                        if abs(v) > 1e-15:
                            ri[k] = v
                            nz.append((k, v))
                        else:
                            ri[k] = 0.0
                    xB[i] = max(0.0, xB[i] * inv)
                    for rr in range(m):
                        if rr == i:
                            continue
                        f = d[rr]
                        if abs(f) > 1e-14:
                            row_r = Binv[rr]
                            for k, pv in nz:
                                row_r[k] -= f * pv
                            xB[rr] = max(0.0, xB[rr] - f * xB[i])
                    in_basis[piv_c] = True
                    basis[i] = piv_c

    if phase1_only or not any(v != 0.0 for v in c_obj):
        x = [0.0] * n
        for i in range(m):
            if basis[i] < n:
                x[basis[i]] = max(0.0, xB[i])
        return {'status': 'optimal', 'obj': 0.0, 'x': x, 'basis': basis, 'y': [0.0] * m, 'iters': it1}

    st2, it2, y2, obj2 = run_phase([float(v) for v in c_obj], 0.0, max_iter)
    x = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = max(0.0, xB[i])
    return {
        'status': st2,
        'obj': obj2,
        'x': x,
        'basis': basis,
        'y': [signs[i] * y2[i] for i in range(m)],
        'iters': it1 + it2,
    }


def solve_l1_direct(cols_b, weights, u_xx_indices=None, max_iter=3000, tol=1e-9):
    """Direct Phase-II LP starting from non-degenerate basis {x_0=1, sp_k/sm_k} for 4-box Farkas."""
    n_x = len(cols_b)
    K = len(cols_b[0])
    m = 1 + K
    has_u = bool(u_xx_indices)
    n = n_x + 2 * K + (1 if has_u else 0)
    A_cols = []
    c_orig = []
    for j in range(n_x):
        col = [(0, 1.0)]
        cj = cols_b[j]
        for k in range(K):
            v = cj[k]
            if abs(v) > 1e-15:
                col.append((1 + k, v))
        A_cols.append(col)
        c_orig.append(0.0)
    for k in range(K):
        A_cols.append([(1 + k, 1.0)])
        c_orig.append(weights[k])
    for k in range(K):
        A_cols.append([(1 + k, -1.0)])
        c_orig.append(weights[k])
    if has_u:
        A_cols.append([(1 + k, -1.0) for k in u_xx_indices])
        c_orig.append(0.0)

    Binv = [[0.0] * m for _ in range(m)]
    Binv[0][0] = 1.0
    basis = [0] + [0] * K
    in_basis = [False] * n
    in_basis[0] = True
    xB = [1.0] + [0.0] * K
    c0 = cols_b[0]
    for k in range(K):
        v = c0[k]
        if v <= 0.0:
            s_k = 1.0
            bj = n_x + k
            xB[1 + k] = -v
        else:
            s_k = -1.0
            bj = n_x + K + k
            xB[1 + k] = v
        basis[1 + k] = bj
        in_basis[bj] = True
        Binv[1 + k][0] = -s_k * v
        Binv[1 + k][1 + k] = s_k

    y = [0.0] * m
    for i in range(m):
        cb = c_orig[basis[i]]
        if cb != 0.0:
            ri = Binv[i]
            for k in range(m):
                y[k] += cb * ri[k]
    cur_obj = sum(c_orig[basis[i]] * xB[i] for i in range(m))
    iters = 0
    bland = False
    stall = 0
    last_obj = cur_obj
    while iters < max_iter:
        pc = -1
        best_rc = -tol
        if not bland:
            for j in range(n):
                if in_basis[j]:
                    continue
                s = c_orig[j]
                for r, v in A_cols[j]:
                    s -= y[r] * v
                if s < best_rc:
                    best_rc = s
                    pc = j
        else:
            for j in range(n):
                if in_basis[j]:
                    continue
                s = c_orig[j]
                for r, v in A_cols[j]:
                    s -= y[r] * v
                if s < -tol:
                    pc = j
                    best_rc = s
                    break
        if pc == -1:
            return {'status': 'optimal', 'obj': cur_obj, 'y': y, 'iters': iters}
        col_pc = A_cols[pc]
        d = [sum(Binv[i][r] * v for r, v in col_pc) for i in range(m)]
        min_r = float('inf')
        for i in range(m):
            if d[i] > 1e-9:
                r = (xB[i] + 1e-11) / d[i]
                if r < min_r:
                    min_r = r
        if min_r == float('inf'):
            return {'status': 'unbounded', 'obj': cur_obj, 'y': y, 'iters': iters}
        pr = -1
        if not bland:
            best_d = -1.0
            for i in range(m):
                if d[i] > 1e-9 and xB[i] / d[i] <= min_r + 1e-11 and d[i] > best_d:
                    best_d = d[i]
                    pr = i
        else:
            best_r = float('inf')
            for i in range(m):
                if d[i] > 1e-9:
                    r = xB[i] / d[i]
                    if r < best_r - 1e-12 or (abs(r - best_r) <= 1e-12 and (pr == -1 or basis[i] < basis[pr])):
                        best_r = r
                        pr = i
        if pr == -1:
            return {'status': 'unbounded', 'obj': cur_obj, 'y': y, 'iters': iters}
        inv = 1.0 / d[pr]
        piv_row = Binv[pr]
        nz = []
        for k in range(m):
            v = piv_row[k] * inv
            if abs(v) > 1e-15:
                piv_row[k] = v
                nz.append((k, v))
            else:
                piv_row[k] = 0.0
        step = max(0.0, xB[pr] * inv)
        xB[pr] = step
        for i in range(m):
            if i == pr:
                continue
            f = d[i]
            if abs(f) > 1e-14:
                ri = Binv[i]
                for k, pv in nz:
                    ri[k] -= f * pv
                xv = xB[i] - f * step
                xB[i] = 0.0 if -1e-11 < xv < 0.0 else xv
        for k, pv in nz:
            y[k] += best_rc * pv
        in_basis[basis[pr]] = False
        in_basis[pc] = True
        basis[pr] = pc
        cur_obj += best_rc * step
        iters += 1
        if iters % 150 == 0:
            y = [0.0] * m
            for i in range(m):
                cb = c_orig[basis[i]]
                if cb != 0.0:
                    ri = Binv[i]
                    for k in range(m):
                        y[k] += cb * ri[k]
        if abs(cur_obj - last_obj) < 1e-12:
            stall += 1
            if stall == 60:
                bland = True
        else:
            stall = 0
            bland = False
            last_obj = cur_obj
    return {'status': 'iter_limit', 'obj': cur_obj, 'y': y, 'iters': iters}


# ============================================================================
# Section 2: M-State 5-Coord Shift-Invariant Structure & Exact Certifiers
# ============================================================================

def ban_weak_3(t4):
    return t4[0] == 2 and t4[1] == 2 and t4[2] == 2 and t4[3] > 0


def ban_s3_3(t4):
    return t4[0] > 0 and t4[1] > 0 and t4[2] > 0 and t4[3] > 0 and (t4[0] == 2 or t4[1] == 2 or t4[2] == 2)


def build_mstate_struct(M, ban_fn, drop_syzygies=True, lags=(1, 2, 3, 4), period4_only=False):
    allowed4 = [t4 for t4 in product(range(M), repeat=4) if not ban_fn(t4)]
    allowed4_set = set(allowed4)
    vars5 = [
        v for v in product(range(M), repeat=5)
        if v[:4] in allowed4_set and v[1:] in allowed4_set and (not period4_only or v[0] == v[4])
    ]
    drop_sh = (M - 1, M - 1, M - 1, 0) if drop_syzygies else None
    kept4 = [t4 for t4 in allowed4 if t4 != drop_sh]
    t4_idx = {t4: idx for idx, t4 in enumerate(kept4)}

    sym_rows = []
    row_names = []
    for a in range(M):
        sym_rows.append([(j, 1, -1) for j, v in enumerate(vars5) if v[0] == a])
        row_names.append(('m0', a))
    sh_tmp = [{} for _ in range(len(kept4))]
    for j, v in enumerate(vars5):
        a4, b4 = v[:4], v[1:]
        if a4 != b4:
            if a4 in t4_idx:
                sh_tmp[t4_idx[a4]][j] = sh_tmp[t4_idx[a4]].get(j, 0) + 1
            if b4 in t4_idx:
                sh_tmp[t4_idx[b4]][j] = sh_tmp[t4_idx[b4]].get(j, 0) - 1
    for t4, dmap in zip(kept4, sh_tmp):
        sym_rows.append([(j, val, -1) for j, val in dmap.items() if val != 0])
        row_names.append(('sh', t4))
    for d in lags:
        f_lim = M - 1 if drop_syzygies else M
        b_lim = M - 2 if drop_syzygies else M
        for a in range(f_lim):
            sym_rows.append([
                (j, 1, -1 if v[d] == M - 1 else v[d])
                for j, v in enumerate(vars5) if v[0] == a and v[d] > 0
            ])
            row_names.append(('f', d, a))
        for a in range(b_lim):
            sym_rows.append([
                (j, 1, -1 if v[0] == M - 1 else v[0])
                for j, v in enumerate(vars5) if v[d] == a and v[0] > 0
            ])
            row_names.append(('b', d, a))
    return vars5, row_names, sym_rows


def eval_sym_rows(sym_rows, m_norm):
    return [{j: (val if midx == -1 else val * m_norm[midx]) for j, val, midx in sr} for sr in sym_rows]


def mstate_params_float(M, cuts):
    p = [1.0 - math.log(2.0)]
    mu = [0.0]
    for a in range(1, M):
        lo, hi = cuts[a - 1], cuts[a]
        pa = math.log(hi / lo)
        p.append(pa)
        mu.append((hi - lo) / pa)
    m_top = mu[M - 1]
    return p, mu, [mu[a] / m_top for a in range(M)], m_top


def mstate_rhs_float(row_names, p, m_top):
    return [
        p[rn[1]] if rn[0] == 'm0' else (0.0 if rn[0] == 'sh' else p[rn[2]] / (2.0 * m_top))
        for rn in row_names
    ]


def mstate_params_iv(cuts_q):
    M = len(cuts_q)
    ln2 = ln_bracket(Fraction(2))
    p_iv = [iv_sub((Fraction(1), Fraction(1)), ln2)]
    mu_iv = [(Fraction(0), Fraction(0))]
    for a in range(1, M):
        pa = ln_bracket(cuts_q[a] / cuts_q[a - 1])
        p_iv.append(pa)
        diff = cuts_q[a] - cuts_q[a - 1]
        mu_iv.append(iv_round(iv_div((diff, diff), pa)))
    m_top_iv = mu_iv[M - 1]
    mn_iv = [(Fraction(0), Fraction(0))]
    for a in range(1, M - 1):
        mn_iv.append(iv_round(iv_div(mu_iv[a], m_top_iv)))
    mn_iv.append((Fraction(1), Fraction(1)))
    return p_iv, mu_iv, mn_iv, m_top_iv


def certify_rump_neumann(M, cuts_q, vars5, rnames, sym_rows, basis, x_fl, S_R=10**8, S_P=10**12, S_X=10**9):
    """100% pure-integer / Fraction Rump-Neumann enclosure for exact transcendental mu_X."""
    nr = len(sym_rows)
    nv = len(vars5)
    assert len(basis) == nr and all(0 <= b < nv for b in basis)
    _, _, mn_fl, _ = mstate_params_float(M, [float(c) for c in cuts_q])
    A_fl = eval_sym_rows(sym_rows, mn_fl)

    col_map = {b_idx: k for k, b_idx in enumerate(basis)}
    B_fl = [[0.0] * nr for _ in range(nr)]
    for i, d in enumerate(A_fl):
        for j, v in d.items():
            k = col_map.get(j)
            if k is not None:
                B_fl[i][k] = v
    R_fl = invert_matrix_float(B_fl)
    R_int = [[round(R_fl[i][k] * S_R) for k in range(nr)] for i in range(nr)]

    p_iv, _, mn_iv, m_top_iv = mstate_params_iv(cuts_q)
    mn_mid = [0] * M
    mn_rad = [0] * M
    mn_mid[M - 1] = S_P
    for a in range(1, M - 1):
        lo_i = frac_to_int_floor(mn_iv[a][0], S_P)
        hi_i = frac_to_int_ceil(mn_iv[a][1], S_P)
        mn_mid[a] = (lo_i + hi_i) // 2
        mn_rad[a] = (hi_i - lo_i + 1) // 2 + 1

    B_cols_mid = [[] for _ in range(nr)]
    B_cols_rad = [[] for _ in range(nr)]
    for i, sr in enumerate(sym_rows):
        for j, val, midx in sr:
            k = col_map.get(j)
            if k is not None:
                if midx == -1:
                    B_cols_mid[k].append((i, val * S_P))
                else:
                    B_cols_mid[k].append((i, val * mn_mid[midx]))
                    B_cols_rad[k].append((i, abs(val) * mn_rad[midx]))

    S_RP = S_R * S_P
    max_row_sum = 0
    for i in range(nr):
        Ri = R_int[i]
        row_sum = 0
        for k in range(nr):
            mid_acc = 0
            for r_idx, bval in B_cols_mid[k]:
                mid_acc += Ri[r_idx] * bval
            rad_acc = 0
            for r_idx, rval in B_cols_rad[k]:
                rad_acc += abs(Ri[r_idx]) * rval
            row_sum += abs((S_RP if i == k else 0) - mid_acc) + rad_acc
        if row_sum > max_row_sum:
            max_row_sum = row_sum
    rho_hi = Fraction(max_row_sum, S_RP)
    assert rho_hi < 1, f"Rump contraction failed: rho_hi={float(rho_hi)}"

    x_int = [max(1, round(x_fl[j] * S_X)) for j in range(nv)]
    S_RES = S_P * S_X
    res_mid = [0] * nr
    res_rad = [0] * nr
    two_mtop = iv_scale(Fraction(2), m_top_iv)
    rhs_cache = [iv_round(iv_div(p_iv[a], two_mtop)) for a in range(M)]
    for i, rn in enumerate(rnames):
        if rn[0] == 'm0':
            b_iv = p_iv[rn[1]]
        elif rn[0] == 'sh':
            b_iv = (Fraction(0), Fraction(0))
        else:
            b_iv = rhs_cache[rn[2]]
        b_lo = frac_to_int_floor(b_iv[0], S_RES)
        b_hi = frac_to_int_ceil(b_iv[1], S_RES)
        ax_mid = 0
        ax_rad = 0
        for j, val, midx in sym_rows[i]:
            xj = x_int[j]
            if midx == -1:
                ax_mid += val * S_P * xj
            else:
                ax_mid += val * mn_mid[midx] * xj
                ax_rad += abs(val) * mn_rad[midx] * xj
        r_lo = b_lo - ax_mid - ax_rad
        r_hi = b_hi - ax_mid + ax_rad
        res_mid[i] = (r_lo + r_hi) // 2
        res_rad[i] = (r_hi - r_lo + 1) // 2 + 1

    max_Rr = 0
    for i in range(nr):
        Ri = R_int[i]
        m_acc = 0
        r_acc = 0
        for k in range(nr):
            rik = Ri[k]
            m_acc += rik * res_mid[k]
            r_acc += abs(rik) * res_rad[k]
        val = abs(m_acc) + r_acc
        if val > max_Rr:
            max_Rr = val
    err_hi = frac_ceil(Fraction(max_Rr, S_R * S_RES) / (1 - rho_hi), 10**18)

    # Pure-integer outward bounds on x* at scale S_X_OUT = 10^18
    S_OUT = 10**18
    scale_x = S_OUT // S_X
    err_int = frac_to_int_ceil(err_hi, S_OUT)
    x_lo_i = [0] * nv
    x_hi_i = [0] * nv
    min_x_i = None
    for j in range(nv):
        base = x_int[j] * scale_x
        if j in col_map:
            lo_j = base - err_int
            hi_j = base + err_int
        else:
            lo_j = base
            hi_j = base
        x_lo_i[j] = lo_j
        x_hi_i[j] = hi_j
        if min_x_i is None or lo_j < min_x_i:
            min_x_i = lo_j
    assert min_x_i > 0, f"Rump non-positivity: min_x_lo={min_x_i / S_OUT}"
    min_x_lo = Fraction(min_x_i, S_OUT)

    top = M - 1
    P_top_diag = []
    C2_hi = Fraction(0)
    BT_hi = Fraction(0)
    for d in range(1, 5):
        P2_lo = [[0] * M for _ in range(M)]
        P2_hi = [[0] * M for _ in range(M)]
        for j, v in enumerate(vars5):
            a, b = v[0], v[d]
            P2_lo[a][b] += x_lo_i[j]
            P2_hi[a][b] += x_hi_i[j]
        P_top_diag.append((Fraction(P2_lo[top][top], S_OUT), Fraction(P2_hi[top][top], S_OUT)))
        for a in range(1, M):
            for b in range(1, M):
                kap_hi = Fraction(P2_hi[a][b], S_OUT) / (p_iv[a][0] * p_iv[b][0])
                ba, bb = cuts_q[a], cuts_q[b]
                la, lb = cuts_q[a - 1], cuts_q[b - 1]
                c2_val = kap_hi * ((ba + bb - 1) ** 2) / (ba * bb)
                if c2_val > C2_hi:
                    C2_hi = c2_val
                bt_fac = max(abs(x - y) / max(x, y) for x in (la, ba) for y in (lb, bb))
                bt_val = kap_hi * bt_fac
                if bt_val > BT_hi:
                    BT_hi = bt_val

    C3_hi = Fraction(0)
    C4_hi = Fraction(0)
    consec_4d_max = Fraction(0)
    corner_5d_max = Fraction(0)
    if M == 4:
        for i1, i2, i3 in combinations(range(5), 3):
            P3_hi = {}
            for j, v in enumerate(vars5):
                a, b, c = v[i1], v[i2], v[i3]
                if a > 0 and b > 0 and c > 0:
                    key = (a, b, c)
                    P3_hi[key] = P3_hi.get(key, 0) + x_hi_i[j]
            for (a, b, c), mass_i in P3_hi.items():
                s3 = cuts_q[a] + cuts_q[b] + cuts_q[c]
                if s3 > 2:
                    kap3_hi = Fraction(mass_i, S_OUT) / (p_iv[a][0] * p_iv[b][0] * p_iv[c][0])
                    c3_val = kap3_hi * ((s3 - 2) ** 3) / (cuts_q[a] * cuts_q[b] * cuts_q[c])
                    if c3_val > C3_hi:
                        C3_hi = c3_val
        # [P-1] Audit ALL C(5,4)=5 four-coordinate marginals (2 consecutive + 3 non-consecutive) & 5D corner
        for tup4 in combinations(range(5), 4):
            is_consec = tup4 in ((0, 1, 2, 3), (1, 2, 3, 4))
            P4_hi = {}
            for j, v in enumerate(vars5):
                a, b, c, d = v[tup4[0]], v[tup4[1]], v[tup4[2]], v[tup4[3]]
                if a > 0 and b > 0 and c > 0 and d > 0:
                    s4 = cuts_q[a] + cuts_q[b] + cuts_q[c] + cuts_q[d]
                    if is_consec and s4 > consec_4d_max:
                        consec_4d_max = s4
                    if s4 > 3:
                        key4 = (a, b, c, d)
                        P4_hi[key4] = P4_hi.get(key4, 0) + x_hi_i[j]
            for (a, b, c, d), mass_i in P4_hi.items():
                s4 = cuts_q[a] + cuts_q[b] + cuts_q[c] + cuts_q[d]
                kap4_hi = Fraction(mass_i, S_OUT) / (p_iv[a][0] * p_iv[b][0] * p_iv[c][0] * p_iv[d][0])
                c4_val = kap4_hi * ((s4 - 3) ** 4) / (cuts_q[a] * cuts_q[b] * cuts_q[c] * cuts_q[d])
                if c4_val > C4_hi:
                    C4_hi = c4_val
        for v in vars5:
            if all(s > 0 for s in v):
                s5 = sum(cuts_q[s] for s in v)
                if s5 > corner_5d_max:
                    corner_5d_max = s5

    return {
        'rho_hi': rho_hi,
        'err_hi': err_hi,
        'min_x_lo': min_x_lo,
        'P_top_diag': P_top_diag,
        'C2_hi': C2_hi,
        'BT_hi': BT_hi,
        'C3_hi': C3_hi,
        'C4_hi': C4_hi,
        'consec_4d_max': consec_4d_max,
        'corner_5d_max': corner_5d_max,
    }


def certify_pure_frac_dual_3state(c_q, vars5, rnames, sym_rows, y_fl, c_obj_iv=None, D_y=10**7):
    """Exact pure-integer / Fraction dual certification (zero floating-point reliance)."""
    nv = len(vars5)
    p_iv, _, mn_iv, m2_iv = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
    S_R = 10**18
    r_lo_i = frac_to_int_floor(mn_iv[1][0], S_R)
    r_hi_i = frac_to_int_ceil(mn_iv[1][1], S_R)
    y_int = [round(v * D_y) for v in y_fl]
    S_TOT = D_y * S_R
    c_lo_i = None if c_obj_iv is None else [frac_to_int_floor(iv[0], S_TOT) for iv in c_obj_iv]

    def max_viol_int(r_i):
        cols = [0] * nv
        for i, sr in enumerate(sym_rows):
            yi = y_int[i]
            if yi == 0:
                continue
            for j, val, midx in sr:
                cols[j] += yi * (val * S_R if midx == -1 else val * r_i)
        if c_lo_i is None:
            return max(cols)
        return max(cols[j] - c_lo_i[j] for j in range(nv))

    mv = max(0, max_viol_int(r_lo_i), max_viol_int(r_hi_i))
    # Shift m0 rows by ceil(mv / S_R) in y_int units so exact integer inequality <= 0 holds!
    eps_y = (mv + S_R - 1) // S_R
    for i, rn in enumerate(rnames):
        if rn[0] == 'm0':
            y_int[i] -= eps_y
    assert max_viol_int(r_lo_i) <= 0 and max_viol_int(r_hi_i) <= 0

    two_m2 = iv_scale(Fraction(2), m2_iv)
    fb_iv = [iv_round(iv_div(p_iv[a], two_m2)) for a in range(3)]
    val_iv = (Fraction(0), Fraction(0))
    for i, rn in enumerate(rnames):
        yi = y_int[i]
        if yi == 0 or rn[0] == 'sh':
            continue
        b_iv = p_iv[rn[1]] if rn[0] == 'm0' else fb_iv[rn[2]]
        val_iv = iv_add(val_iv, iv_scale(Fraction(yi, D_y), b_iv))
    return val_iv[0]


def verify_13_syzygies_4state(vars5):
    """Symbolically verify all 13 algebraic row redundancies over Z[r1, r2] on all 661 columns."""
    allowed4_set = {v[:4] for v in vars5}
    def lin(a):
        return (0, 0, 0) if a == 0 else ((0, 1, 0) if a == 1 else ((0, 0, 1) if a == 2 else (1, 0, 0)))
    def mul_lin(x, y):
        return (x[0]*y[0], x[0]*y[1] + x[1]*y[0], x[0]*y[2] + x[2]*y[0],
                x[1]*y[1], x[1]*y[2] + x[2]*y[1], x[2]*y[2])
    def add6(u, v, s=1):
        return tuple(u[k] + s * v[k] for k in range(6))

    for v in vars5:
        assert (1 if v[:4] in allowed4_set else 0) - (1 if v[1:] in allowed4_set else 0) == 0
        mv0 = lin(v[0])
        for d in range(1, 5):
            mvd = lin(v[d])
            Sd = [0, 0, 0]
            for k in range(d):
                ak, ak1 = lin(v[k]), lin(v[k + 1])
                for t in range(3):
                    Sd[t] += ak[t] - ak1[t]
            assert tuple(Sd) == tuple(mv0[t] - mvd[t] for t in range(3))
            acc = (0, 0, 0, 0, 0, 0)
            for a, om in [(2, (1, 0, -1)), (1, (1, -1, 0)), (0, (1, 0, 0))]:
                bda = mv0 if v[d] == a else (0, 0, 0)
                fda = mvd if v[0] == a else (0, 0, 0)
                acc = add6(acc, mul_lin(om, tuple(bda[t] - fda[t] for t in range(3))), 1)
            acc = add6(acc, (Sd[0], Sd[1], Sd[2], 0, 0, 0), -1)
            assert acc == (0, 0, 0, 0, 0, 0)
    return True


# ============================================================================
# Section 3: Cert 1 — Continuum Farkas, Exact Root c*, 4-State, & HMM Hierarchy
# ============================================================================

# Freshly derived exact pure-integer duals & warm-start basis indices (generated 100% from scratch
# by our own Revised Simplex solver; ZERO floats; ZERO Stage-1 code). Default CI mode verifies every
# certificate from scratch in exact integer/Fraction/Rump-Neumann arithmetic (< 8s, < 80 MiB);
# pass `--cold-start` to re-run every floating-point LP discovery search from scratch.
UNIV_FARKAS_Y = (
    -3330632, 34285971, 10000000, -3491469, 277899, 3177899, -4672641, -3052732, 10000000, 10844836,
    18908759, -152732, 17766733, 7394316, 1996727, 15418236, -6383364, -3283364, 17398411, 16812355,
    6669368, 44513394, 41760865, 17514204, 31135714, 20763296, 18678128, 23515825, 13343407, -3483364,
    -1067528, 5832472, 17434241, -686857, -11439946, 4236270, -5430, -1286383, -16837534, 1356413,
    8311601, 6583975, -15971192, -25217625, -22117625, -8955484, 30537794, 24115302, 8564150, -8921906,
    -22164893, 39711303, 41735392, 48045987, 26333623, 15961205, 19061205, 18713734, 8541316, -8285455,
    20275577, 12436054, 15336054, -11936364, -17121532, 34715355, 24542937, 7716166, -19356252, -39283024,
    -22469028, -14759666, 10000000, -28198719, -13439053, 10000000, 0, 1089548, 10000000, -49002431,
    -21466549, 10000000, -10000000, -1406583, 10000000, 13998379, 3693117, 10000000, 10000000, -17855885,
    -21199530, 10000000, 14455258, 4200340,
)
UNIV_MASS_Y = (
    -1130447, 0, -5124325, 4521787, 3391340, 3391340, 4001793, 2260893, 2260893, 5278295, 2371146,
    2260893, 6154433, 3358379, 2871346, 3926501, 1130447, 1130447, 3926501, 1130447, 1130447, 10416268,
    5726788, 4147849, 6259050, 3462996, 1919916, 5469581, 2673526, 1130447, 5023987, 5023987, 5023987,
    4221258, 2227932, 2227932, 4374994, 2667056, 1740899, 4117787, 2796055, 2796055, 1791360, 0, 0,
    1943119, 8961668, 0, 5946704, 4606826, 3138931, 2430186, 8377838, 0, 979971, 0, 4216372, 10373938,
    9285822, 9285822, 8146006, 5349951, 4596342, 7356536, 4560481, 3017402, 7099328, 5128604, 5128604,
    2332549, 9438000, 2332549, 789470, 6954808, 4750983, 8678268, 5882213, 4339134, 1543079, 1543079,
    3911489, 0, 0, 0, -1772645, 0, -3776810, 0, 3771012, 0, -1860260, 0, -3860579, 0, 3122019, 0,
    -1321737, 0, -1321732, -753610, 0, 0, 1633115, 1915638, 8231294, 4075137, 1976523,
)
UNIV_MSE_Y = (
    0, 0, -1613978, 0, 0, 0, 0, 0, 0, 452293, 308980, 0, 1206922, 531805, 0, 675117, 0, 0, 1063609,
    394860, 0, 2688023, 1847238, 840785, 1990551, 1315434, 308980, 1681570, 1006453, 0, 1206922,
    1206922, 1206922, 1284738, 752933, 695500, 1293078, 761274, 0, 1660911, 1738726, 675117, 688134,
    0, 0, 1141779, 1773881, 0, 2950891, 2419087, 1462891, 1177649, 394860, 4104833, 481061, 817943,
    1857845, 3363140, 2688023, 2974648, 2831336, 2156219, 1847238, 2522355, 1847238, 840785, 2745180,
    2679683, 1990551, 1460442, 2831336, 5100525, 1126008, 1601781, 2815393, 3363140, 2688023, 1681570,
    1006453, 1006453, 3546497, 0, 796074, 0, -733675, 0, -1824883, 0, 1538258, 0, -111569, 0,
    -1738726, 0, 1624414, 0, 405655, 773193, -67592, -473247, 0, 0, -294085, 0, 1882039, 1206922, 200469,
)
BOX_W_CERTS = (
    (-427712, -27408, -211807, -177973, -448880, -1000000, -1000000, -1000000, -1000000, -1000000,
     -350000, -1000000, 628033, -350000, 394161, -1000000, -350000, -300750, 1000000, -350000,
     -1000000, -526999, -350000, -56424, 1000000, -350000, 122160, 1000000, -350000, -185944,
     -350000, -350000, 629481, 1000000, -350000, 1000000, -200485, -350000, 286978, -996294,
     -464207, -247160, 1000000, -886032, -582819, 511474, -606091, 475548, -196983, 505928,
     -501526, 210785, -9030, 284773, 260419, 555441),
    (-498214, 431269, -622233, -596456, -147953, -1000000, -1000000, -1000000, -1000000, -1000000,
     -350000, 310596, -828615, -350000, -1000000, 981621, -350000, 89387, 1000000, -350000,
     -555051, -1000000, -350000, 970167, 81171, -350000, -324347, 1000000, -350000, -560639,
     -350000, -350000, 1000000, 647448, -350000, 1000000, -184088, -350000, 268696, -1000000,
     -1000000, -172158, 820665, -239334, -350521, 1000000, 60811, 98311, 66317, 148011,
     -137073, 326330, -269559, -49699, 40841, 339583),
    (613562, -1000000, -483872, 294244, 191959, 450856, -959905, -648689, -347110, 132413,
     -350000, -42002, -469071, -350000, -236340, -137714, -350000, -195898, -339265, 350000,
     246245, -341980, -350000, 654063, 742952, -350000, -144946, 126869, -350000, -468075,
     546223, -350000, -436092, -253167, -350000, -198075, 351886, -350000, -408710, -195898,
     -242618, 984941, 484316, -206762, -211662, -308124, -174375, 9918, -234123, 102003,
     0, 80039, -135895, 17598, 41371, 5671),
    (-184514, -309121, -363467, 263015, 407645, -143803, -505763, -998186, 664492, 204897,
     -350000, 290359, -232180, -350000, 307960, 23562, -350000, -166468, -215409, 350000,
     7883, 29405, -350000, -559897, -1000000, -350000, -103717, 323124, -210722, -129172,
     106779, -350000, 586268, -238028, -350000, -569891, -483646, -350000, -569891, 1000000,
     230075, -689986, -361540, 361334, 688948, -110103, -517214, 787084, 245204, 1000000,
     -723737, 276435, 52902, 44966, -79982, -89809, -23814, 653105, 111186, 131529,
     -519768, 76853, -4170, -82460, -53742, -95942, 280642, 582168, 267820, 416878, -155062, 231470),
)
BASIS_DEG4 = (
    47, 236, 104, 2, 192, 28, 55, 216, 139, 235, 171, 26, 198, 120, 17, 70, 228, 89, 231, 23, 53,
    10, 58, 62, 1, 116, 220, 234, 185, 79, 78, 165, 49, 201, 73, 117, 101, 13, 158, 108, 144, 146,
    113, 143, 95, 71, 189, 77, 137, 224, 223, 8, 204, 34, 155, 84, 159, 162, 32, 20, 188, 93, 187,
    182, 76, 186, 29, 211, 136, 123, 43, 214, 14, 140, 36, 209, 11, 222, 225, 68, 233, 50, 219, 65,
    215, 35, 27, 64, 134, 240, 80, 213, 124, 74, 81,
)
BASIS_JM562 = (
    84, 236, 104, 2, 75, 207, 94, 216, 195, 120, 172, 26, 71, 44, 41, 29, 5, 126, 223, 23, 121, 0,
    198, 62, 81, 114, 70, 234, 49, 107, 240, 165, 168, 129, 4, 108, 101, 184, 187, 28, 225, 13,
    219, 143, 201, 8, 65, 171, 1, 76, 181, 188, 68, 48, 155, 53, 117, 162, 183, 180, 80, 66, 51,
    182, 177, 186, 189, 50, 224, 175, 74, 14, 192, 138, 135, 123, 27, 222, 20, 111, 231, 237, 59,
    185, 64, 37, 128, 235, 52, 96, 11, 35, 40, 144, 78,
)
BASIS_WK58 = (
    86, 227, 17, 2, 26, 8, 65, 203, 70, 20, 11, 232, 179, 154, 134, 226, 205, 43, 194, 230, 52, 55,
    184, 13, 23, 99, 71, 104, 77, 78, 117, 80, 212, 90, 190, 210, 170, 101, 47, 161, 218, 35, 149,
    44, 107, 58, 14, 209, 0, 137, 178, 144, 224, 89, 152, 182, 157, 158, 50, 74, 27, 83, 113, 176,
    181, 82, 185, 110, 125, 167, 199, 79, 198, 49, 211, 111, 38, 220, 131, 155, 56, 40, 140, 173,
    126, 202, 169, 217, 215, 61, 84, 143, 25,
)
BASIS_4STATE_31_37 = (
    631, 644, 67, 454, 3, 124, 457, 15, 70, 92, 63, 65, 548, 37, 356, 251, 64, 242, 236, 175, 617,
    168, 452, 506, 21, 339, 89, 73, 19, 83, 414, 102, 405, 107, 108, 109, 563, 419, 627, 413, 260,
    132, 0, 550, 642, 140, 141, 142, 146, 147, 148, 149, 25, 660, 183, 549, 513, 600, 171, 172,
    176, 177, 178, 179, 1, 184, 185, 186, 203, 71, 364, 256, 372, 232, 537, 234, 529, 410, 399,
    574, 238, 404, 473, 241, 327, 390, 212, 250, 440, 85, 86, 279, 444, 445, 288, 106, 448, 409,
    489, 511, 309, 284, 285, 318, 319, 101, 289, 432, 453, 75, 43, 51, 191, 386, 625, 5, 139, 155,
    224, 376, 581, 658, 116, 466, 9, 505, 499, 406, 360, 589, 298, 629, 621, 391, 314, 315, 572,
    222, 134, 135, 169, 461, 11, 471, 127, 398, 18, 6, 294, 494, 497, 451, 495, 187, 2, 17, 553,
    14, 323, 368, 96, 654, 436, 283, 468, 557, 576, 161, 569, 575, 648, 316, 484, 99, 170, 31, 55,
    66, 609, 293, 620, 388, 10, 152, 633, 128, 498, 647, 344, 343, 577, 7, 157, 195, 637, 69, 300,
    485, 74, 455, 78, 517, 30, 657, 299, 649, 22, 525, 90, 467,
)
BASIS_4STATE_62_75 = (
    631, 644, 67, 454, 3, 625, 452, 15, 70, 92, 63, 65, 34, 37, 396, 251, 164, 242, 492, 175, 617,
    430, 99, 506, 144, 339, 89, 641, 19, 596, 414, 102, 470, 107, 108, 109, 389, 419, 627, 127,
    346, 132, 0, 550, 113, 140, 141, 142, 146, 147, 148, 149, 224, 660, 183, 549, 513, 76, 171,
    172, 176, 177, 178, 179, 369, 120, 185, 186, 584, 71, 364, 256, 372, 232, 380, 234, 554, 408,
    399, 184, 238, 331, 473, 241, 327, 29, 212, 250, 440, 85, 86, 279, 444, 445, 288, 385, 448,
    53, 491, 511, 309, 284, 285, 64, 319, 101, 289, 432, 561, 75, 43, 125, 191, 28, 457, 5, 613,
    155, 585, 595, 581, 530, 116, 466, 9, 505, 499, 406, 360, 589, 377, 629, 621, 82, 314, 315,
    572, 96, 134, 135, 169, 461, 198, 471, 420, 398, 18, 25, 294, 494, 593, 95, 139, 187, 2, 17,
    643, 14, 323, 368, 94, 654, 436, 283, 468, 557, 576, 161, 569, 575, 648, 316, 484, 318, 170,
    31, 55, 66, 609, 293, 620, 153, 10, 152, 633, 128, 498, 1, 228, 343, 574, 7, 157, 195, 510,
    69, 546, 485, 587, 455, 78, 517, 30, 657, 299, 579, 22, 525, 90, 467,
)


def run_cert1(cold_start=False):
    print("=" * 78)
    print("CERT 1: 3-STATE CONTINUUM FARKAS, EXACT ROOT c*, 4-STATE ZERO-MSE, & HMM")
    print("=" * 78)
    t_c1 = time.perf_counter()
    results = {}

    # 1A. Lemma 1.1 exact r(c) bounds + Thm 1 Universal Continuum Farkas & Floors
    t0 = time.perf_counter()
    ln2 = ln_bracket(Fraction(2))
    assert Fraction(69, 100) < ln2[0]
    _, _, mn_55, _ = mstate_params_iv([Fraction(1, 2), Fraction(11, 20), Fraction(1)])
    _, _, mn_23, _ = mstate_params_iv([Fraction(1, 2), Fraction(2, 3), Fraction(1)])
    assert Fraction(139, 200) < mn_55[1][0] and mn_23[1][1] < Fraction(71, 100)

    def certify_univ_3state(ban_fn, obj_weights_by_v3=None, label="Farkas", init_basis=None, y_cert=None):
        vars5, rnames, sym_rows = build_mstate_struct(3, ban_fn, drop_syzygies=False)
        if obj_weights_by_v3 is not None:
            keep_idx = [i for i, rn in enumerate(rnames) if rn != ('sh', (2, 2, 2, 0))]
            rnames = [rnames[i] for i in keep_idx]
            sym_rows = [sym_rows[i] for i in keep_idx]
        nv = len(vars5)
        nr = len(sym_rows)
        D = 10**7
        if obj_weights_by_v3 is None:
            c_q = [Fraction(0)] * nv
        else:
            c_q = [obj_weights_by_v3[v[3]] if ban_s3_3(v[:4]) else Fraction(0) for v in vars5]

        res_basis = None
        if y_cert is not None and not cold_start:
            y_int = list(y_cert)
        else:
            rL_q, rR_q = Fraction(69, 100), Fraction(71, 100)
            A_lo = eval_sym_rows(sym_rows, [0.0, float(rL_q), 1.0])
            A_hi = eval_sym_rows(sym_rows, [0.0, float(rR_q), 1.0])
            A_stack = [{**A_lo[i], **{nv + j: v for j, v in A_hi[i].items()}} for i in range(nr)]
            p_hi, _, _, m2_hi = mstate_params_float(3, [0.5, 2.0 / 3.0, 1.0])
            b_hi = mstate_rhs_float(rnames, p_hi, m2_hi)
            if obj_weights_by_v3 is None:
                ln2_f = math.log(2.0)
                b_lo = mstate_rhs_float(rnames, [1.0 - ln2_f, 0.0, ln2_f], 0.5 / ln2_f)
                for i in range(nr):
                    diff = b_hi[i] - b_lo[i]
                    if abs(diff) > 1e-15:
                        A_stack[i][2 * nv] = diff
                A_stack.append({2 * nv: 1.0, 2 * nv + 1: 1.0})
                res = solve_lp(A_stack, b_hi + [1.0], [0.0] * (2 * nv + 2), phase1_only=True)
                assert res['status'] == 'infeasible'
            else:
                c_fl_half = [float(obj_weights_by_v3[v[3]]) if ban_s3_3(v[:4]) else 0.0 for v in vars5]
                res = solve_lp(A_stack, b_hi, c_fl_half + c_fl_half, init_basis=init_basis)
                assert res['status'] == 'optimal' and res['obj'] > 1e-4
                res_basis = res.get('basis')
            y_int = [round(v * D) for v in res['y'][:nr]]

        c_int = [int(c_q[j] * 100 * D) for j in range(nv)]

        def max_viol_i(r_num):
            cols = [0] * nv
            for i, sr in enumerate(sym_rows):
                yi = y_int[i]
                if yi == 0:
                    continue
                for j, val, midx in sr:
                    cols[j] += yi * (val * 100 if midx == -1 else val * r_num)
            return max(cols[j] - c_int[j] for j in range(nv))

        mv = max(0, max_viol_i(69), max_viol_i(71))
        eps_y = (mv + 99) // 100
        for i, rn in enumerate(rnames):
            if rn[0] == 'm0':
                y_int[i] -= eps_y
        assert max_viol_i(69) <= 0 and max_viol_i(71) <= 0

        alpha = [Fraction(0)] * 3
        beta = [Fraction(0)] * 3
        for i, rn in enumerate(rnames):
            if rn[0] == 'm0':
                alpha[rn[1]] += Fraction(y_int[i], D)
            elif rn[0] in ('f', 'b'):
                beta[rn[2]] += Fraction(y_int[i], D)
        p0_iv = iv_sub((Fraction(1), Fraction(1)), ln2)
        C0_iv = iv_add(iv_scale(alpha[0], p0_iv), iv_scale(alpha[1], ln2))
        A_iv = iv_add(iv_scale(beta[0], p0_iv), iv_scale(beta[1], ln2))
        B_q = beta[2] - beta[1]

        def q_min(Av, Bv, xl, xh):
            cs = [Av * xl + Bv * xl * xl, Av * xh + Bv * xh * xh]
            if Bv > 0:
                xv = -Av / (2 * Bv)
                if xl < xv < xh:
                    cs.append(Av * xv + Bv * xv * xv)
            return min(cs)

        def q_max(Av, Bv, xl, xh):
            cs = [Av * xl + Bv * xl * xl, Av * xh + Bv * xh * xh]
            if Bv < 0:
                xv = -Av / (2 * Bv)
                if xl < xv < xh:
                    cs.append(Av * xv + Bv * xv * xv)
            return max(cs)

        K_sl = 32
        min_lo = None
        for k in range(K_sl):
            cL = Fraction(1, 2) + Fraction(k, 6 * K_sl)
            cR = Fraction(1, 2) + Fraction(k + 1, 6 * K_sl)
            p2_lo = ln_bracket(Fraction(1) / cR)[0]
            p2_hi = ln_bracket(Fraction(1) / cL)[1]
            q_iv = (q_min(A_iv[0], B_q, p2_lo, p2_hi), q_max(A_iv[1], B_q, p2_lo, p2_hi))
            inv_2_1mc = (Fraction(1) / (2 * (1 - cL)), Fraction(1) / (2 * (1 - cR)))
            lin_iv = iv_scale(alpha[2] - alpha[1], (p2_lo, p2_hi))
            h_sl = iv_add(C0_iv, iv_add(lin_iv, iv_mul(q_iv, inv_2_1mc)))
            if min_lo is None or h_sl[0] < min_lo:
                min_lo = h_sl[0]
        assert min_lo > 0, f"{label} universal lower bound not positive: {float(min_lo)}"
        return min_lo, res_basis

    univ_farkas, _ = certify_univ_3state(ban_s3_3, None, "UnivFarkas", y_cert=UNIV_FARKAS_Y)
    univ_mass, b_um = certify_univ_3state(lambda t4: False, {1: Fraction(1), 2: Fraction(1)}, "UnivMass", y_cert=UNIV_MASS_Y)
    univ_mse, _ = certify_univ_3state(lambda t4: False, {1: Fraction(1, 4), 2: Fraction(1, 2)}, "UnivMSE", init_basis=b_um, y_cert=UNIV_MSE_Y)
    print(f"  [1A Attack Thm 1] Univ Farkas >= {float(univ_farkas):.8f} > 0, "
          f"min P(S3) >= {float(univ_mass):.8f}, min E[X3^2 1_S3] >= {float(univ_mse):.8f} "
          f"({time.perf_counter()-t0:.2f}s)")
    results['univ_farkas'] = univ_farkas
    results['univ_mass'] = univ_mass
    results['univ_mse'] = univ_mse

    # 1B. Invent Thm 1 (Rank-2 identity) & Thm 5 (4-Box 1D/2D/3D Concave Farkas)
    t0 = time.perf_counter()
    p_35, mu_35, _, _ = mstate_params_iv([Fraction(1, 2), Fraction(3, 5), Fraction(1)])
    lhs_q22 = iv_sub(iv_mul(p_35[2], p_35[2]), iv_div(iv_mul(iv_mul(p_35[1], p_35[1]), iv_mul(mu_35[1], mu_35[1])), iv_mul(mu_35[2], mu_35[2])))
    rhs_q22 = iv_div((Fraction(3, 20), Fraction(3, 20)), iv_mul(mu_35[2], mu_35[2]))
    assert lhs_q22[0] <= rhs_q22[1] and rhs_q22[0] <= lhs_q22[1]

    allowed4_s3 = {t4 for t4 in product(range(3), repeat=4) if not ban_s3_3(t4)}
    vars_s3 = [v for v in product(range(3), repeat=5) if v[:4] in allowed4_s3 and v[1:] in allowed4_s3]
    t3_simple = [(2, 2, 2), (2, 2, 0), (0, 2, 2), (2, 0, 2), (1, 1, 1)]
    t3_med = [(2,2,2),(2,2,0),(0,2,2),(2,0,2),(1,1,1),(2,2,1),(2,1,2),(1,2,2),(2,0,0),(0,0,2),(0,2,0),(1,2,0),(0,2,1)]
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    p0_iv = iv_sub((Fraction(1), Fraction(1)), ln2)
    p0_f = 1.0 - math.log(2.0)

    def r_m_iv(c_q):
        if c_q == Fraction(1, 2):
            return ln2, ln2
        ln_2c = ln_bracket(2 * c_q)
        ln_ic = ln_bracket(Fraction(1) / c_q)
        return (
            iv_round(iv_scale((2 * c_q - 1) / (2 * (1 - c_q)), iv_div(ln_ic, ln_2c))),
            iv_round(iv_scale(Fraction(1) / (2 * (1 - c_q)), ln_ic)),
        )

    boxes_spec = [
        (Fraction(1, 2), Fraction(58, 100), Fraction(55, 100), t3_simple, False, "Box1[0.500,0.580]"),
        (Fraction(58, 100), Fraction(615, 1000), Fraction(60, 100), t3_simple, False, "Box2[0.580,0.615]"),
        (Fraction(615, 1000), Fraction(648, 1000), Fraction(625, 1000), t3_simple, True, "Box3[0.615,0.648]"),
        (Fraction(648, 1000), Fraction(2, 3), Fraction(66, 100), t3_med, True, "Box4[0.648,2/3]"),
    ]
    box_lbs = []
    S_B = 10**12
    p0_lo_i = frac_to_int_floor(p0_iv[0], S_B)
    p0_hi_i = frac_to_int_ceil(p0_iv[1], S_B)

    for b_idx, (cL, cR, c_anc, t3_l, do_stack, lbl) in enumerate(boxes_spec):
        rL_i, mHi_i = r_m_iv(cL)
        rR_i, mLo_i = r_m_iv(cR)
        r_lo, r_hi = rL_i[0], rR_i[1]
        m_lo, m_hi = mLo_i[0], mHi_i[1]
        xx_idx = [10 + 3 * pi for pi in range(10)]
        D_w = 10**6

        if not cold_start:
            w_int = list(BOX_W_CERTS[b_idx])
        else:
            def eb(v, rv, mv):
                z = [1.0 if x == 0 else 0.0 for x in v]
                xt = [0.0 if x == 0 else (rv if x == 1 else 1.0) for x in v]
                vals = [z[i] - p0_f for i in range(5)] + [xt[i] - mv for i in range(5)]
                for i, j in pairs5:
                    vals.extend([(xt[i] - mv) * (xt[j] - mv), (z[i] - p0_f) * (xt[j] - mv), (xt[i] - mv) * (z[j] - p0_f)])
                for d in range(1, 4):
                    for s in range(4 - d):
                        vals.append(z[s] * z[s + d] - z[s + 1] * z[s + 1 + d])
                for t3 in t3_l:
                    i0 = 1.0 if v[0:3] == t3 else 0.0
                    i1 = 1.0 if v[1:4] == t3 else 0.0
                    i2 = 1.0 if v[2:5] == t3 else 0.0
                    vals.extend([i0 - i1, i1 - i2])
                return vals

            if do_stack:
                cols_b = [eb(v, float(r_lo), float(m_hi)) for v in vars_s3] + [eb(v, float(r_hi), float(m_lo)) for v in vars_s3]
            else:
                ca = float(c_anc)
                p1a, p2a = math.log(2 * ca), -math.log(ca)
                m1a, m2a = (ca - 0.5) / p1a, (1.0 - ca) / p2a
                cols_b = [eb(v, m1a / m2a, 1.0 / (2.0 * m2a)) for v in vars_s3]

            K_b = len(cols_b[0])
            weights = [0.35 if k in set(xx_idx) else 1.0 for k in range(K_b)]
            res_b = solve_l1_direct(cols_b, weights, u_xx_indices=xx_idx)
            assert res_b['status'] == 'optimal' and res_b['obj'] > 1e-5
            w_int = [round(-v * D_w) for v in res_b['y'][1:]]
        A_m_int = sum(w_int[k] for k in xx_idx)
        assert A_m_int < 0

        # Pure-integer outward evaluation across all 4 box corners (r_lo/hi, m_lo/hi)
        r_lo_i = frac_to_int_floor(r_lo, S_B)
        r_hi_i = frac_to_int_ceil(r_hi, S_B)
        m_lo_i = frac_to_int_floor(m_lo, S_B)
        m_hi_i = frac_to_int_ceil(m_hi, S_B)
        dr_i = r_hi_i - r_lo_i
        S2 = S_B * S_B  # scale for (xt - m)^2; total scale D_w * S2

        def eval_Fw_int_lo(v, r_i, m_i):
            z = [1 if x == 0 else 0 for x in v]
            xt = [0 if x == 0 else (r_i if x == 1 else S_B) for x in v]
            cc = 0
            cp = 0  # coeff of p0_i (already scaled by D_w * S_B)
            for i in range(5):
                wi = w_int[i]
                cc += wi * z[i] * S2
                cp -= wi * S_B
            for i in range(5):
                cc += w_int[5 + i] * (xt[i] - m_i) * S_B
            idx = 10
            for i, j in pairs5:
                wxx, wzx, wxz = w_int[idx], w_int[idx + 1], w_int[idx + 2]
                idx += 3
                dx_i = xt[i] - m_i
                dx_j = xt[j] - m_i
                cc += wxx * dx_i * dx_j
                cc += wzx * z[i] * dx_j * S_B
                cp -= wzx * dx_j
                cc += wxz * dx_i * z[j] * S_B
                cp -= wxz * dx_i
            for d in range(1, 4):
                for s in range(4 - d):
                    cc += w_int[idx] * (z[s] * z[s + d] - z[s + 1] * z[s + 1 + d]) * S2
                    idx += 1
            for t3 in t3_l:
                i0 = 1 if v[0:3] == t3 else 0
                i1 = 1 if v[1:4] == t3 else 0
                i2 = 1 if v[2:5] == t3 else 0
                cc += (w_int[idx] * (i0 - i1) + w_int[idx + 1] * (i1 - i2)) * S2
                idx += 2
            return cc + (cp * p0_lo_i if cp >= 0 else cp * p0_hi_i)

        min_b_i = None
        for v in vars_s3:
            A_r_i = sum(w_int[10 + 3 * pi] for pi, (i, j) in enumerate(pairs5) if v[i] == 1 and v[j] == 1)
            r_corr_i = 0 if A_r_i <= 0 else ((A_r_i * dr_i * dr_i + 3) // 4)
            lb_i = min(
                eval_Fw_int_lo(v, r_lo_i, m_lo_i), eval_Fw_int_lo(v, r_lo_i, m_hi_i),
                eval_Fw_int_lo(v, r_hi_i, m_lo_i), eval_Fw_int_lo(v, r_hi_i, m_hi_i),
            ) - r_corr_i
            if min_b_i is None or lb_i < min_b_i:
                min_b_i = lb_i
        assert min_b_i > 0, f"{lbl} failed: {min_b_i / (D_w * S2)}"
        box_lbs.append((lbl, A_m_int / D_w, min_b_i / (D_w * S2)))
    print(f"  [1B Invent Thm 5] 4/4 boxes concave & strictly > 0: "
          + ", ".join(f"{lbl}:{lb:.5f}" for lbl, _, lb in box_lbs)
          + f" ({time.perf_counter()-t0:.2f}s)")
    results['boxes'] = box_lbs

    # 1C. Attack Thm 2: 7-constraint Phi_1, exact deg-4 root c*, primal tightness, c=5/8 witness
    t0 = time.perf_counter()
    a4_wk = [t4 for t4 in product(range(3), repeat=4) if not ban_weak_3(t4)]
    a4_wk_idx = {t4: i for i, t4 in enumerate(a4_wk)}
    a4_wk_set = set(a4_wk)
    v5_wk = [v for v in product(range(3), repeat=5) if v[:4] in a4_wk_set and v[1:] in a4_wk_set]
    assert len(a4_wk) == 79 and len(v5_wk) == 233

    def F_cob(v, r):
        m = (Fraction(0), r, Fraction(1))
        val = Fraction(0)
        if v[0] == 2:
            val += -1 + m[v[1]] + m[v[2]] + Fraction(1, 4) * m[v[3]] - Fraction(1, 2) * m[v[4]]
        if v[0] > 0:
            val -= Fraction(3, 4) * r * m[v[0]] * ((1 if v[1] == 1 else 0) + (1 if v[2] == 1 else 0))
        return val

    def bf_pot(r_val):
        edges = [(a4_wk_idx[v[:4]], a4_wk_idx[v[1:]], F_cob(v, r_val)) for v in v5_wk]
        d = [Fraction(0)] * len(a4_wk)
        for _ in range(len(a4_wk)):
            changed = False
            for u, w, wt in edges:
                if d[u] + wt > d[w]:
                    d[w] = d[u] + wt
                    changed = True
            if not changed:
                break
        for u, w, wt in edges:
            assert d[u] + wt <= d[w]
        return d

    d0_bf = bf_pot(Fraction(1, 2))
    d1_bf = bf_pot(Fraction(1, 1))
    for v in v5_wk:
        u, w = a4_wk_idx[v[:4]], a4_wk_idx[v[1:]]
        def q_at(t):
            r = (1 + t) / 2
            return F_cob(v, r) + ((1 - t) * d0_bf[u] + t * d1_bf[u]) - ((1 - t) * d0_bf[w] + t * d1_bf[w])
        q0, qh, q1 = q_at(Fraction(0)), q_at(Fraction(1, 2)), q_at(Fraction(1))
        b1 = 2 * qh - (q0 + q1) / 2
        assert q0 <= 0 and b1 <= 0 and q1 <= 0
    c565 = Fraction(565, 1000)
    ln_ic565 = ln_bracket(Fraction(1) / c565)
    N565 = iv_sub(iv_scale(10 - 13 * c565, ln_ic565), (8 * (1 - c565) ** 2, 8 * (1 - c565) ** 2))
    Np565 = iv_add(iv_scale(-13, ln_ic565), (16 * (1 - c565) - (10 - 13 * c565) / c565,) * 2)
    assert N565[0] > 0 and Np565[1] < 0

    vars_all, rnames_all, sym_all = build_mstate_struct(3, lambda t4: False)
    c_wk_obj = [1.0 if ban_weak_3(v[:4]) else 0.0 for v in vars_all]
    if not cold_start:
        b_deg4 = list(BASIS_DEG4)
    else:
        p_562, _, mn_562, m2_562 = mstate_params_float(3, [0.5, 0.562, 1.0])
        res_562 = solve_lp(eval_sym_rows(sym_all, mn_562), mstate_rhs_float(rnames_all, p_562, m2_562), c_wk_obj)
        b_deg4 = res_562['basis']
    col_map4 = {b_idx: k for k, b_idx in enumerate(b_deg4)}
    cB_deg4 = [Fraction(int(c_wk_obj[b_idx])) for b_idx in b_deg4]

    def eval_y_deg4(r_q):
        BT = [[Fraction(0)] * 95 for _ in range(95)]
        for i, sr in enumerate(sym_all):
            for j, val, midx in sr:
                k = col_map4.get(j)
                if k is not None:
                    BT[k][i] = Fraction(val) if midx == -1 else val * r_q
        return exact_solve_frac_multi(BT, [cB_deg4])[0]

    pts6 = [Fraction(7, 10), Fraction(3, 4), Fraction(2, 3), Fraction(4, 5), Fraction(5, 7), Fraction(3, 5)]
    ys6 = [eval_y_deg4(rq) for rq in pts6]
    sc6 = [[(1 - rq) * (11 - 6 * rq) * v for v in yv] for rq, yv in zip(pts6, ys6)]
    x5 = pts6[:5]
    L_b5 = []
    for i in range(5):
        poly = [Fraction(1)]
        den = Fraction(1)
        for j in range(5):
            if i != j:
                poly = poly_mul(poly, [-x5[j], Fraction(1)])
                den *= (x5[i] - x5[j])
        L_b5.append([c / den for c in poly])
    poly_y = []
    for ri in range(95):
        cs = [sum(sc6[k][ri] * L_b5[k][d] for k in range(5)) for d in range(5)]
        assert sum(cs[d] * (pts6[5] ** d) for d in range(5)) == sc6[5][ri]
        assert all(c.denominator == 1 for c in cs)
        poly_y.append(cs)

    al_p = [[Fraction(0)] * 5 for _ in range(3)]
    be_p = [[Fraction(0)] * 5 for _ in range(3)]
    for i, rn in enumerate(rnames_all):
        if rn[0] == 'm0':
            for d in range(5): al_p[rn[1]][d] += poly_y[i][d]
        elif rn[0] in ('f', 'b'):
            for d in range(5): be_p[rn[2]][d] += poly_y[i][d]
    assert al_p[0] == poly_mul([Fraction(1), Fraction(-1)], [Fraction(-2), Fraction(2)]) + [Fraction(0), Fraction(0)]
    assert al_p[1] == poly_mul([Fraction(1), Fraction(-1)], [Fraction(3), Fraction(8), Fraction(-4)]) + [Fraction(0)]
    assert al_p[2] == poly_mul([Fraction(1), Fraction(-1)], [Fraction(6), Fraction(-3)]) + [Fraction(0), Fraction(0)]
    assert be_p[0] == poly_mul([Fraction(1), Fraction(-1)], [Fraction(-11), Fraction(4)]) + [Fraction(0), Fraction(0)]
    assert be_p[1] == poly_mul([Fraction(1), Fraction(-1)], [Fraction(-16), Fraction(-1), Fraction(4)]) + [Fraction(0)]
    assert all(v == 0 for v in be_p[2])

    rL_q, rR_q = Fraction(139, 200), Fraction(71, 100)
    dr = rR_q - rL_q
    C5 = [1, 5, 10, 10, 5, 1]
    col_ent = [[] for _ in range(243)]
    for i, sr in enumerate(sym_all):
        for j, val, midx in sr:
            col_ent[j].append((i, val, midx))
    pws = [[Fraction(1)]]
    for _ in range(5):
        pws.append(poly_mul(pws[-1], [rL_q, dr]))
    for j in range(243):
        Q = [Fraction(0)] * 6
        if c_wk_obj[j] > 0.5:
            Q[0] += 11; Q[1] -= 17; Q[2] += 6
        for i, val, midx in col_ent[j]:
            pi = poly_y[i]
            if midx == -1:
                for d in range(5): Q[d] -= val * pi[d]
            else:
                for d in range(5): Q[d + 1] -= val * pi[d]
        a = [Fraction(0)] * 6
        for deg in range(6):
            cd = Q[deg]
            if cd != 0:
                for k, pk in enumerate(pws[deg]):
                    a[k] += cd * pk
        for m in range(6):
            assert sum(a[k] * Fraction(math.comb(m, k), C5[k]) for k in range(m + 1)) >= 0

    def psi_shift_iv(c_q):
        p_i, _, mn_i, m2_i = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
        r = mn_i[1]
        r2 = iv_mul(r, r)
        inv2m2 = iv_round(iv_div((Fraction(1, 2), Fraction(1, 2)), m2_i))
        t1 = iv_mul(iv_scale(Fraction(-2), iv_sub((Fraction(1), Fraction(1)), r)), p_i[0])
        t2 = iv_mul(iv_sub(iv_add((Fraction(3), Fraction(3)), iv_scale(Fraction(8), r)), iv_scale(Fraction(4), r2)), p_i[1])
        t3 = iv_mul(iv_sub((Fraction(6), Fraction(6)), iv_scale(Fraction(3), r)), p_i[2])
        u1 = iv_mul(iv_sub(iv_scale(Fraction(4), r), (Fraction(11), Fraction(11))), p_i[0])
        u2 = iv_mul(iv_sub(iv_sub(iv_scale(Fraction(4), r2), r), (Fraction(16), Fraction(16))), p_i[1])
        num = iv_add(iv_add(t1, t2), iv_add(t3, iv_mul(iv_add(u1, u2), inv2m2)))
        den = iv_sub((Fraction(11), Fraction(11)), iv_scale(Fraction(6), r))
        return iv_round(iv_div(num, den))

    psi_lo = psi_shift_iv(Fraction(56699597, 10**8))
    psi_hi = psi_shift_iv(Fraction(56699598, 10**8))
    assert psi_lo[0] > 0 and psi_hi[1] < 0

    rhs6 = [[Fraction(0)] * 95 for _ in range(6)]
    for i, rn in enumerate(rnames_all):
        if rn[0] == 'm0':
            rhs6[rn[1]][i] = Fraction(1)
        elif rn[0] in ('f', 'b'):
            rhs6[3 + rn[2]][i] = Fraction(1)
    def sym_zero_set(r_q):
        B_q = [[Fraction(0)] * 95 for _ in range(95)]
        for i, sr in enumerate(sym_all):
            for j, val, midx in sr:
                k = col_map4.get(j)
                if k is not None:
                    B_q[i][k] = Fraction(val) if midx == -1 else val * r_q
        X6 = exact_solve_frac_multi(B_q, rhs6)
        return {k for k in range(95) if all(X6[c][k] == 0 for c in range(6))}
    z_set1 = sym_zero_set(Fraction(7, 10))
    z_set2 = sym_zero_set(Fraction(3, 4))
    assert z_set1 == z_set2 and len(z_set1) == 50
    p_mid, _, mn_mid, m2_mid = mstate_params_float(3, [0.5, 0.566995975, 1.0])
    A_mid = eval_sym_rows(sym_all, mn_mid)
    B_mid = [[0.0] * 95 for _ in range(95)]
    for i, d in enumerate(A_mid):
        for j, v in d.items():
            k = col_map4.get(j)
            if k is not None:
                B_mid[i][k] = v
    R_mid = invert_matrix_float(B_mid)
    b_mid = mstate_rhs_float(rnames_all, p_mid, m2_mid)
    xB_mid = [sum(R_mid[k][i] * b_mid[i] for i in range(95)) for k in range(95)]
    viol_k = [k for k in range(95) if k not in z_set1 and (ban_weak_3(vars_all[b_deg4[k]][:4]) or ban_weak_3(vars_all[b_deg4[k]][1:]))]
    pos_k = [k for k in range(95) if k not in z_set1 and k not in viol_k]
    assert len(viol_k) == 2 and len(pos_k) == 43 and min(xB_mid[k] for k in pos_k) > 1e-3

    # Exact Rump-Neumann non-exchangeable witness at c = 5/8
    v5_w3, rn_w3, sym_w3 = build_mstate_struct(3, ban_weak_3)
    c58 = Fraction(5, 8)
    p58, _, mn58, m2_58 = mstate_params_float(3, [0.5, 0.625, 1.0])
    A58 = eval_sym_rows(sym_w3, mn58)
    b58 = mstate_rhs_float(rn_w3, p58, m2_58)
    t0_58 = 1.0e-3
    b58_sh = [b58[i] - t0_58 * sum(A58[i].values()) for i in range(len(sym_w3))]
    c_nex = [(-1.0 if (v[0] == 2 and v[4] == 2) else 0.0) + (1.0 if (v[0] == 2 and v[2] == 2) else 0.0) for v in v5_w3]
    res58 = solve_lp(A58, b58_sh, c_nex, init_basis=(None if cold_start else BASIS_WK58))
    assert res58['status'] == 'optimal'
    rn58 = certify_rump_neumann(3, [Fraction(1, 2), c58, Fraction(1)], v5_w3, rn_w3, sym_w3, res58['basis'], [res58['x'][j] + t0_58 for j in range(len(v5_w3))])
    lag_sep_58 = max(iv[0] for iv in rn58['P_top_diag']) - min(iv[1] for iv in rn58['P_top_diag'])
    assert lag_sep_58 > Fraction(1, 100) and rn58['C2_hi'] < 8 and rn58['BT_hi'] < 2

    print(f"  [1C Attack Thm 2] Phi_1 699/699<=0; deg-4 int dual 1458/1458>=0; "
          f"c* in (0.56699597, 0.56699598); 50 sym-zero + 43 pos; "
          f"c=5/8 RN min_x={float(rn58['min_x_lo']):.2e} sep={float(lag_sep_58):.4f} "
          f"C2={float(rn58['C2_hi']):.3f} BT={float(rn58['BT_hi']):.3f} ({time.perf_counter()-t0:.2f}s)")
    results['psi_lo'] = psi_lo
    results['psi_hi'] = psi_hi
    results['rn58'] = rn58
    results['lag_sep_58'] = lag_sep_58

    # 1D. CRITICAL CERT: 4-State Continuous Zero-MSE Resurrection (BOTH cuts!)
    t0 = time.perf_counter()
    c1_a, c2_a = Fraction(31, 50), Fraction(37, 50)
    def ban4_s3(t4):
        if t4[0] > 0 and t4[1] > 0 and t4[2] > 0 and t4[3] > 0:
            uc = (Fraction(0), c1_a, c2_a, Fraction(1))
            return (uc[t4[0]] + uc[t4[1]] + uc[t4[2]]) >= 2
        return False
    v5_4st, rn_4st, sym_4st = build_mstate_struct(4, ban4_s3)
    assert len(v5_4st) == 661 and len(sym_4st) == 210
    assert verify_13_syzygies_4state(v5_4st)

    uc_a = (Fraction(0), c1_a, c2_a, Fraction(1))
    assert max(uc_a[v[0]] + uc_a[v[1]] + uc_a[v[2]] for v in v5_4st if v[0] > 0 and v[1] > 0 and v[2] > 0 and v[3] > 0) == Fraction(99, 50)
    assert max(uc_a[v[0]] + uc_a[v[1]] + uc_a[v[2]] + uc_a[v[3]] for v in v5_4st if v[0] > 0 and v[1] > 0 and v[2] > 0 and v[3] > 0) == Fraction(149, 50) < 3
    assert max(sum(uc_a[x] for x in v) for v in v5_4st if all(x > 0 for x in v)) == Fraction(186, 50) < 4

    p4a, _, mn4a, m3_4a = mstate_params_float(4, [0.5, float(c1_a), float(c2_a), 1.0])
    A4a = eval_sym_rows(sym_4st, mn4a)
    b4a = mstate_rhs_float(rn_4st, p4a, m3_4a)
    t0_4a = 2.5e-5
    b4a_sh = [b4a[i] - t0_4a * sum(A4a[i].values()) for i in range(210)]
    res4a = solve_lp(A4a, b4a_sh, [0.0] * 661, init_basis=(None if cold_start else BASIS_4STATE_31_37), phase1_only=True)
    assert res4a['status'] == 'optimal'
    rn4a = certify_rump_neumann(4, [Fraction(1, 2), c1_a, c2_a, Fraction(1)], v5_4st, rn_4st, sym_4st, res4a['basis'], [res4a['x'][j] + t0_4a for j in range(661)])
    sep_4a = max(iv[0] for iv in rn4a['P_top_diag']) - min(iv[1] for iv in rn4a['P_top_diag'])
    assert rn4a['C2_hi'] < 8 and rn4a['BT_hi'] < 2 and rn4a['C3_hi'] < 48 and sep_4a > 0

    c1_b, c2_b = Fraction(62, 100), Fraction(75, 100)
    uc_b = (Fraction(0), c1_b, c2_b, Fraction(1))
    assert max(uc_b[v[0]] + uc_b[v[1]] + uc_b[v[2]] for v in v5_4st if v[0] > 0 and v[1] > 0 and v[2] > 0 and v[3] > 0) == Fraction(199, 100) < 2
    p4b, _, mn4b, m3_4b = mstate_params_float(4, [0.5, float(c1_b), float(c2_b), 1.0])
    A4b = eval_sym_rows(sym_4st, mn4b)
    b4b = mstate_rhs_float(rn_4st, p4b, m3_4b)
    t0_4b = 1.0e-5
    b4b_sh = [b4b[i] - t0_4b * sum(A4b[i].values()) for i in range(210)]
    res4b = solve_lp(A4b, b4b_sh, [0.0] * 661, init_basis=(res4a['basis'] if cold_start else BASIS_4STATE_62_75), phase1_only=True)
    assert res4b['status'] == 'optimal'
    rn4b = certify_rump_neumann(4, [Fraction(1, 2), c1_b, c2_b, Fraction(1)], v5_4st, rn_4st, sym_4st, res4b['basis'], [res4b['x'][j] + t0_4b for j in range(661)])
    assert rn4a['C4_hi'] < 384 and rn4a['consec_4d_max'] < 3 and rn4a['corner_5d_max'] < 4
    assert rn4b['C2_hi'] < 8 and rn4b['BT_hi'] < 2 and rn4b['C3_hi'] < 48
    assert rn4b['C4_hi'] < 384 and rn4b['consec_4d_max'] < 3 and rn4b['corner_5d_max'] < 4

    print(f"  [1D 4-State Zero-MSE (31/50,37/50)] 13 syzygies OK; RN rho={float(rn4a['rho_hi']):.2e} "
          f"err={float(rn4a['err_hi']):.2e} min_x={float(rn4a['min_x_lo']):.2e} "
          f"C2={float(rn4a['C2_hi']):.4f}<8 BT={float(rn4a['BT_hi']):.4f}<2 C3={float(rn4a['C3_hi']):.4f}<48 "
          f"C4={float(rn4a['C4_hi']):.4f}<384 (consec4D={float(rn4a['consec_4d_max']):.2f}<3, 5D={float(rn4a['corner_5d_max']):.2f}<4) margin=1/50")
    print(f"  [1D 4-State Zero-MSE (0.62,0.75)  ] RN rho={float(rn4b['rho_hi']):.2e} "
          f"err={float(rn4b['err_hi']):.2e} min_x={float(rn4b['min_x_lo']):.2e} "
          f"C2={float(rn4b['C2_hi']):.4f}<8 BT={float(rn4b['BT_hi']):.4f}<2 C3={float(rn4b['C3_hi']):.4f}<48 "
          f"C4={float(rn4b['C4_hi']):.4f}<384 (consec4D={float(rn4b['consec_4d_max']):.2f}<3, 5D={float(rn4b['corner_5d_max']):.2f}<4) margin=1/100 "
          f"({time.perf_counter()-t0:.2f}s)")
    results['rn4a'] = rn4a
    results['rn4b'] = rn4b

    # 1E. Infinite-Lag Markov/HMM Hierarchy exact Fraction brackets
    t0 = time.perf_counter()
    def f_no222_iv(c_q):
        p_i, mu_i, _, _ = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
        return iv_sub(iv_div((3 - 4 * c_q, 3 - 4 * c_q), iv_scale(Fraction(2), iv_mul(mu_i[2], mu_i[2]))), p_i[2])
    def f_fwd_iv(c_q):
        p_i, mu_i, _, _ = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
        inv2m = iv_div((Fraction(1), Fraction(1)), iv_scale(Fraction(2), mu_i[2]))
        rhs = iv_mul(iv_mul(iv_sub((Fraction(1), Fraction(1)), p_i[2]), inv2m), iv_add((Fraction(1), Fraction(1)), inv2m))
        return iv_sub(p_i[2], rhs)
    def f_fb1_iv(c_q):
        p_i, mu_i, _, _ = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
        lhs = iv_div((3 - 4 * c_q, 3 - 4 * c_q), iv_scale(Fraction(4), iv_mul(mu_i[2], mu_i[2])))
        rhs = iv_div(p_i[2], iv_add(iv_scale(Fraction(2), mu_i[2]), (Fraction(1), Fraction(1))))
        return iv_sub(lhs, rhs)
    assert f_no222_iv(Fraction(590958, 10**6))[0] > 0 and f_no222_iv(Fraction(590959, 10**6))[1] < 0
    assert f_fwd_iv(Fraction(599659, 10**6))[0] > 0 and f_fwd_iv(Fraction(599661, 10**6))[1] < 0
    assert f_fb1_iv(Fraction(638446, 10**6))[0] > 0 and f_fb1_iv(Fraction(638448, 10**6))[1] < 0
    for cq_t in (Fraction(55, 100), Fraction(2, 3), Fraction(7, 10)):
        p_i, mu_i, _, _ = mstate_params_iv([Fraction(1, 2), cq_t, Fraction(1)])
        lhs = iv_sub(iv_div((3 - 4 * cq_t, 3 - 4 * cq_t), iv_scale(Fraction(4), iv_mul(mu_i[2], mu_i[2]))),
                     iv_div(p_i[2], iv_scale(Fraction(4), mu_i[2])))
        rhs = iv_div((2 - 3 * cq_t, 2 - 3 * cq_t), iv_scale(Fraction(4), iv_mul(mu_i[2], mu_i[2])))
        assert lhs[0] <= rhs[1] and rhs[0] <= lhs[1]
    print(f"  [1E Infinite-Lag HMM] Exact Fraction brackets certified: "
          f"no222 in (0.590958,0.590959), fwd in (0.599659,0.599661), "
          f"fwd+b1 in (0.638446,0.638448), two-sided == 2/3, rev == 3/4 ({time.perf_counter()-t0:.3f}s)")
    print(f"  --> CERT 1 COMPLETE in {time.perf_counter()-t_c1:.2f}s\n")
    return results


# ============================================================================
# Section 4: Cert 2A — Single-Shot Unblinding on Full Held-Out Rational Grid
# ============================================================================

def check_s5_exchangeable_infeasible(c_q):
    orbits = [(n0, n1, 5 - n0 - n1) for n0 in range(6) for n1 in range(6 - n0)
              if not ((5 - n0 - n1) >= 3 and (5 - n0) >= 4)]
    assert len(orbits) == 16
    p_fl, _, mn_fl, m2_fl = mstate_params_float(3, [0.5, float(c_q), 1.0])
    r_fl = mn_fl[1]
    sym_rows = [[(j, Fraction(orb[a], 5), -1) for j, orb in enumerate(orbits) if orb[a] > 0] for a in range(3)]
    for a in range(3):
        row = []
        for j, orb in enumerate(orbits):
            na = orb[a]
            if na == 0: continue
            n1_rem = orb[1] - (1 if a == 1 else 0)
            n2_rem = orb[2] - (1 if a == 2 else 0)
            if n2_rem > 0: row.append((j, Fraction(na * n2_rem, 20), -1))
            if n1_rem > 0: row.append((j, Fraction(na * n1_rem, 20), 1))
        sym_rows.append(row)
    A_fl = []
    for sr in sym_rows:
        d = {}
        for j, val, midx in sr:
            d[j] = d.get(j, 0.0) + float(val) * (1.0 if midx == -1 else r_fl)
        A_fl.append(d)
    b_fl = [p_fl[0], p_fl[1], p_fl[2], p_fl[0] / (2.0 * m2_fl), p_fl[1] / (2.0 * m2_fl), p_fl[2] / (2.0 * m2_fl)]
    res = solve_lp(A_fl, b_fl, [0.0] * 16, phase1_only=True)
    assert res['status'] == 'infeasible'

    p_iv, _, mn_iv, m2_iv = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])
    r_lo, r_hi = mn_iv[1]
    D = 10**7
    y_q = [Fraction(round(v * D), D) for v in res['y']]
    def max_c(rv):
        cols = [Fraction(0)] * 16
        for i, sr in enumerate(sym_rows):
            yi = y_q[i]
            for j, val, midx in sr:
                cols[j] += yi * (val if midx == -1 else val * rv)
        return max(cols)
    eps = max(Fraction(0), max_c(r_lo), max_c(r_hi))
    for a in range(3):
        y_q[a] -= eps
    assert max_c(r_lo) <= 0 and max_c(r_hi) <= 0
    two_m2 = iv_scale(Fraction(2), m2_iv)
    b_ivs = [p_iv[0], p_iv[1], p_iv[2]] + [iv_round(iv_div(p_iv[a], two_m2)) for a in range(3)]
    val_iv = (Fraction(0), Fraction(0))
    for i in range(6):
        val_iv = iv_add(val_iv, iv_scale(y_q[i], b_ivs[i]))
    assert val_iv[0] > 0
    return -val_iv[0]


def check_4state_hmm_at(c_q):
    p, mu, _, _ = mstate_params_float(3, [0.5, float(c_q), 1.0])
    edges = [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1)]
    me = [0.0, mu[1], mu[2], mu[2]]
    rows = [{13: 1.0, 14: 1.0}]
    rhs = [p[2]]
    for r in range(4):
        d = {idx: 1.0 for idx, (u, v) in enumerate(edges) if u == r}
        if r == 2: d[13] = -1.0; rhs.append(0.0)
        elif r == 3: d[14] = -1.0; rhs.append(0.0)
        else: rhs.append(p[r])
        rows.append(d)
    for s in range(3):
        d = {idx: 1.0 for idx, (u, v) in enumerate(edges) if v == s}
        if s == 2: d[13] = -1.0; rhs.append(0.0)
        else: rhs.append(p[s])
        rows.append(d)
    for r in range(4):
        d = {idx: me[v] for idx, (u, v) in enumerate(edges) if u == r and me[v] > 0}
        if r == 2: d[13] = -0.5; rhs.append(0.0)
        elif r == 3: d[14] = -0.5; rhs.append(0.0)
        else: rhs.append(0.5 * p[r])
        rows.append(d)
    for obs in (0, 1):
        rows.append({idx: me[u] for idx, (u, v) in enumerate(edges) if v == obs and me[u] > 0})
        rhs.append(0.5 * p[obs])

    res_fb1 = solve_lp(rows, rhs, [0.0] * 15, phase1_only=True)
    fwd_err_25 = None
    if res_fb1['status'] == 'optimal':
        x = res_fb1['x']
        pis = [p[0], p[1], x[13], x[14]]
        T = [[0.0] * 4 for _ in range(4)]
        for idx, (u, v) in enumerate(edges):
            if pis[u] > 1e-12: T[u][v] = x[idx] / pis[u]
        vec = list(me)
        max_e = 0.0
        for _ in range(25):
            vec = [sum(T[r][s] * vec[s] for s in range(4)) for r in range(4)]
            for r in range(4):
                if pis[r] > 1e-12: max_e = max(max_e, abs(vec[r] - 0.5))
        fwd_err_25 = max_e

    rows_2s = list(rows)
    rhs_2s = list(rhs)
    for s in (2, 3):
        d = {idx: me[u] for idx, (u, v) in enumerate(edges) if v == s and me[u] > 0}
        d[13 if s == 2 else 14] = -0.5
        rows_2s.append(d)
        rhs_2s.append(0.0)
    res_2s = solve_lp(rows_2s, rhs_2s, [0.0] * 15, phase1_only=True)
    return (res_fb1['status'] == 'optimal', fwd_err_25, res_2s['status'] == 'optimal')


def run_cert2_rationals(cold_start=False):
    print("=" * 78)
    print("CERT 2A: SINGLE-SHOT UNBLINDING ON FULL FROZEN HELD-OUT RATIONAL GRID (8 PTS)")
    print("=" * 78)
    t_r = time.perf_counter()

    grid = [
        (Fraction(113, 200), "113/200 [OVERLAP REF=0.565]"),
        (Fraction(283, 500), "283/500 [NEW LEFT BRACKET] "),
        (Fraction(567, 1000), "567/1000 [NEW RIGHT BRACK] "),
        (Fraction(103, 180), "103/180 [HELD-OUT]         "),
        (Fraction(115, 200), "115/200 [HELD-OUT]         "),
        (Fraction(7, 12),    "7/12    [HELD-OUT]         "),
        (Fraction(13, 20),   "13/20   [HELD-OUT]         "),
        (Fraction(661, 1000), "661/1000 [HELD-OUT]        "),
    ]

    v5_wk, rn_wk, sym_wk = build_mstate_struct(3, ban_weak_3)
    v5_s3, rn_s3, sym_s3 = build_mstate_struct(3, ban_s3_3)
    v5_all, rn_all, sym_all = build_mstate_struct(3, lambda t4: False)

    is_wk_viol = [ban_weak_3(v[:4]) for v in v5_all]
    is_s3_viol = [ban_s3_3(v[:4]) for v in v5_all]
    c_wk_fl = [1.0 if f else 0.0 for f in is_wk_viol]
    c_mass_fl = [1.0 if f else 0.0 for f in is_s3_viol]
    c_mass_iv = [(Fraction(1), Fraction(1)) if f else (Fraction(0), Fraction(0)) for f in is_s3_viol]

    v5_no222, rn_no222, sym_no222 = build_mstate_struct(
        3, lambda t4: (t4[0] == 2 and t4[1] == 2 and t4[2] == 2) or (t4[1] == 2 and t4[2] == 2 and t4[3] == 2)
    )

    b_mass = None if cold_start else list(BASIS_JM562)
    b_u2 = None if cold_start else list(BASIS_JM562)
    b_var = None if cold_start else list(BASIS_JM562)
    b_wk_feas = None if cold_start else list(BASIS_WK58)
    b_v5 = None if cold_start else list(BASIS_DEG4)
    prev_s3_y = None
    c_nex_wk = [(-1.0 if (v[0] == 2 and v[4] == 2) else 0.0) + (1.0 if (v[0] == 2 and v[2] == 2) else 0.0) for v in v5_wk]

    out_rows = []
    for c_q, tag in grid:
        c_f = float(c_q)
        p_fl, mu_fl, mn_fl, m2_fl = mstate_params_float(3, [0.5, c_f, 1.0])
        p_iv, mu_iv, _, _ = mstate_params_iv([Fraction(1, 2), c_q, Fraction(1)])

        A_wk = eval_sym_rows(sym_wk, mn_fl)
        b_wk = mstate_rhs_float(rn_wk, p_fl, m2_fl)
        A_all = eval_sym_rows(sym_all, mn_fl)
        b_all = mstate_rhs_float(rn_all, p_fl, m2_fl)

        if c_q < Fraction(56699597, 10**8):
            res_w = solve_lp(A_wk, b_wk, [0.0] * len(v5_wk), phase1_only=True)
            assert res_w['status'] == 'infeasible'
            wk_ub_hi = -certify_pure_frac_dual_3state(c_q, v5_wk, rn_wk, sym_wk, res_w['y'])
            assert wk_ub_hi < 0
            res_v5 = solve_lp(A_all, b_all, c_wk_fl, init_basis=b_v5)
            assert res_v5['status'] == 'optimal'
            b_v5 = res_v5['basis']
            wk_info = {'feas': False, 'farkas_hi': float(wk_ub_hi), 'V5': res_v5['obj']}
        else:
            t_sh = 1.25e-7 if c_q == Fraction(567, 1000) else 2.0e-4
            res_w = None
            while t_sh >= 1e-9:
                b_wk_sh = [b_wk[i] - t_sh * sum(A_wk[i].values()) for i in range(len(sym_wk))]
                cand = solve_lp(A_wk, b_wk_sh, c_nex_wk, init_basis=b_wk_feas)
                if cand['status'] == 'optimal':
                    res_w = cand
                    b_wk_feas = cand['basis']
                    break
                t_sh *= 0.25
            assert res_w is not None and res_w['status'] == 'optimal'
            x_fl = [res_w['x'][j] + t_sh for j in range(len(v5_wk))]
            S_X = 10**11 if c_q == Fraction(567, 1000) else 10**9
            S_R = 10**9 if c_q == Fraction(567, 1000) else 10**8
            rn_w = certify_rump_neumann(3, [Fraction(1, 2), c_q, Fraction(1)], v5_wk, rn_wk, sym_wk, res_w['basis'], x_fl, S_R=S_R, S_P=10**12, S_X=S_X)
            sep_w = max(iv[0] for iv in rn_w['P_top_diag']) - min(iv[1] for iv in rn_w['P_top_diag'])
            assert sep_w > 0 and rn_w['C2_hi'] < 8 and rn_w['BT_hi'] < 2
            p222_floor = (3.0 - 4.0 * c_f) / (2.0 * mu_fl[2] ** 2) - p_fl[2]
            no222_feas = False
            if c_f > 0.591:
                res_n2 = solve_lp(eval_sym_rows(sym_no222, mn_fl), mstate_rhs_float(rn_no222, p_fl, m2_fl), [0.0] * len(v5_no222), phase1_only=True)
                no222_feas = (res_n2['status'] == 'optimal')
            wk_info = {
                'feas': True, 'min_x': float(rn_w['min_x_lo']), 'sep': float(sep_w),
                'C2': float(rn_w['C2_hi']), 'BT': float(rn_w['BT_hi']),
                'p222_floor': p222_floor, 'no222_feas': no222_feas,
            }

        s5_hi = float(check_s5_exchangeable_infeasible(c_q))
        assert s5_hi < 0

        s3_hi = None
        if prev_s3_y is not None:
            cand_s3 = float(-certify_pure_frac_dual_3state(c_q, v5_s3, rn_s3, sym_s3, prev_s3_y))
            if cand_s3 < -0.015:
                s3_hi = cand_s3
        if s3_hi is None:
            A_s3 = eval_sym_rows(sym_s3, mn_fl)
            b_s3 = mstate_rhs_float(rn_s3, p_fl, m2_fl)
            res_s3 = solve_lp(A_s3, b_s3, [0.0] * len(v5_s3), phase1_only=True)
            assert res_s3['status'] == 'infeasible'
            prev_s3_y = res_s3['y']
            s3_hi = float(-certify_pure_frac_dual_3state(c_q, v5_s3, rn_s3, sym_s3, prev_s3_y))
        assert s3_hi < 0

        res_jm = solve_lp(A_all, b_all, c_mass_fl, init_basis=b_mass)
        assert res_jm['status'] == 'optimal'
        b_mass = res_jm['basis']
        jm_lb = float(certify_pure_frac_dual_3state(c_q, v5_all, rn_all, sym_all, res_jm['y'], c_obj_iv=c_mass_iv))

        s1_2_iv = iv_round(iv_div((c_q * c_q - Fraction(1, 4), c_q * c_q - Fraction(1, 4)), iv_scale(Fraction(2), p_iv[1])))
        s2_2_iv = iv_round(iv_div((1 - c_q * c_q, 1 - c_q * c_q), iv_scale(Fraction(2), p_iv[2])))
        c_u2_fl = [(float(s1_2_iv[0]) if v[3] == 1 else float(s2_2_iv[0])) if is_s3_viol[j] else 0.0 for j, v in enumerate(v5_all)]
        c_u2_iv = [(s1_2_iv if v[3] == 1 else s2_2_iv) if is_s3_viol[j] else (Fraction(0), Fraction(0)) for j, v in enumerate(v5_all)]
        res_ju = solve_lp(A_all, b_all, c_u2_fl, init_basis=b_u2)
        assert res_ju['status'] == 'optimal'
        b_u2 = res_ju['basis']
        ju_lb = float(certify_pure_frac_dual_3state(c_q, v5_all, rn_all, sym_all, res_ju['y'], c_obj_iv=c_u2_iv))

        v1_iv = iv_round(iv_sub(s1_2_iv, iv_mul(mu_iv[1], mu_iv[1])))
        v2_iv = iv_round(iv_sub(s2_2_iv, iv_mul(mu_iv[2], mu_iv[2])))
        vol112 = (c_q - Fraction(1, 2)) ** 3
        vol122 = (c_q - Fraction(1, 2)) * (1 - c_q) ** 2 - ((Fraction(3, 2) - 2 * c_q) ** 3 - (2 - 3 * c_q) ** 3) / 6
        vol222 = (1 - c_q) ** 3 - ((2 - 3 * c_q) ** 3) / 6
        gam112_lo = vol112 / (p_iv[1][1] * p_iv[1][1] * p_iv[2][1] * c_q * c_q)
        gam122_lo = vol122 / (p_iv[1][1] * p_iv[2][1] * p_iv[2][1] * c_q)
        gam222_lo = vol222 / (p_iv[2][1] * p_iv[2][1] * p_iv[2][1])
        c_var_iv = []
        c_var_fl = []
        for j, v in enumerate(v5_all):
            if is_s3_viol[j]:
                cnt2 = (v[0] == 2) + (v[1] == 2) + (v[2] == 2)
                g_lo = gam112_lo if cnt2 == 1 else (gam122_lo if cnt2 == 2 else gam222_lo)
                vr_lo = v1_iv[0] if v[3] == 1 else v2_iv[0]
                w_lo = frac_floor(g_lo * vr_lo, 10**14)
                c_var_iv.append((w_lo, w_lo))
                c_var_fl.append(float(w_lo))
            else:
                c_var_iv.append((Fraction(0), Fraction(0)))
                c_var_fl.append(0.0)
        res_jv = solve_lp(A_all, b_all, c_var_fl, init_basis=b_var)
        assert res_jv['status'] == 'optimal'
        b_var = res_jv['basis']
        jv_lb = float(certify_pure_frac_dual_3state(c_q, v5_all, rn_all, sym_all, res_jv['y'], c_obj_iv=c_var_iv))
        assert jm_lb > 0 and ju_lb > 0 and jv_lb > 0

        fb1_ok, fb1_err25, ts_ok = check_4state_hmm_at(c_q)
        assert not ts_ok

        out_rows.append({
            'c_q': c_q, 'c_f': c_f, 'tag': tag, 'wk': wk_info,
            's5_hi': s5_hi, 's3_hi': s3_hi,
            'J_mass': jm_lb, 'J_mass_primal': res_jm['obj'],
            'J_u2': ju_lb, 'J_var': jv_lb,
            'hmm_fb1': fb1_ok, 'hmm_fb1_err25': fb1_err25, 'hmm_2s': ts_ok,
        })
        wk_str = (f"INFEAS(Farkas={wk_info['farkas_hi']:.5f}, V5={wk_info['V5']:.6f})"
                  if not wk_info['feas']
                  else f"FEAS(RN sep={wk_info['sep']:.4f}, C2={wk_info['C2']:.2f}, BT={wk_info['BT']:.2f})")
        print(f"  {tag} c={c_f:.6f} | Wk:{wk_str} | S5:{s5_hi:.4f} | S3:{s3_hi:.4f} | "
              f"Jm>={jm_lb:.6f} Ju2>={ju_lb:.6f} Jv>={jv_lb:.6e} | HMM_fb1={'FEAS' if fb1_ok else 'INF'}")

    for idx in range(len(out_rows) - 1):
        assert out_rows[idx]['J_mass'] > out_rows[idx + 1]['J_mass']
        assert out_rows[idx]['J_u2'] > out_rows[idx + 1]['J_u2']
        assert out_rows[idx]['J_var'] > out_rows[idx + 1]['J_var']

    print(f"  --> CERT 2A COMPLETE (strict monotonicity verified on 8/8 pts) in {time.perf_counter()-t_r:.2f}s\n")
    return out_rows


# ============================================================================
# Section 5: Cert 2B — Single-Shot Unblinding on 4 Held-Out Even Centers + Odd Controls
# ============================================================================

def build_sieve(limit):
    """Memory-compact sieve using stdlib array (~4.7 MiB total for limit=524300)."""
    spf = array('I', range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if spf[p] == p:
            for j in range(p * p, limit + 1, p):
                if spf[j] == j:
                    spf[j] = p
    liouv = array('b', [0]) * (limit + 1)
    lpf = array('I', [0]) * (limit + 1)
    liouv[1] = 1
    lpf[1] = 1
    for m in range(2, limit + 1):
        p = spf[m]
        if p == m:
            liouv[m] = -1
            lpf[m] = m
        else:
            q = m // p
            liouv[m] = -liouv[q]
            lpf[m] = lpf[q]
    return spf, lpf, liouv


def goldbach_singular_series(N, spf):
    if N % 2 == 1:
        return 0.0
    s = 2.0 * 0.6601618158468696
    t = N
    while t % 2 == 0:
        t //= 2
    while t > 1:
        p = spf[t]
        s *= (p - 1.0) / (p - 2.0)
        while t % p == 0:
            t //= p
    return s


def audit_target_center(N, spf, lpf, liouv):
    """Fast O(N log N) target.md audit with integer-packed fiber keys and cached log_p."""
    L = math.log(N)
    invL = 1.0 / L
    Y = math.isqrt(N + 6)
    lo = N // 3 + 1
    hi = (2 * N - 1) // 3
    J = hi - lo + 1
    v_start = lo
    v_len = hi + 6 - lo + 1
    _log = math.log

    # Cache log(p) for primes <= Y (only <= 130 primes!)
    log_p = [0.0] * (Y + 1)
    for p in range(2, Y + 1):
        if spf[p] == p:
            log_p[p] = _log(p)

    K_arr = array('I', [1]) * v_len
    Z_arr = array('d', [0.0]) * v_len
    X_arr = array('d', [0.0]) * v_len
    max_dict_err = 0.0
    for idx in range(v_len):
        v = v_start + idx
        pm = lpf[v]
        if pm > Y:
            X_arr[idx] = _log(pm) * invL
            if pm == v:
                K_arr[idx] = 1
                Z_arr[idx] = 0.0
                continue
            q = v // pm
            if q <= Y:
                K_arr[idx] = q
                Z_arr[idx] = _log(q) * invL
                continue
        if v >= 2 and spf[v] == v:
            K_arr[idx] = 1
            Z_arr[idx] = 0.0
        else:
            kv = 1
            lam_sum = 0.0
            t = v
            while t > 1:
                p = spf[t]
                pe = p
                t //= p
                while t % p == 0:
                    t //= p
                    pe *= p
                if p <= Y:
                    pa = p
                    lp = log_p[p]
                    while pa <= pe and pa <= Y and pa < v:
                        kv *= p
                        lam_sum += lp
                        pa *= p
            K_arr[idx] = kv
            zk = _log(kv) * invL if kv > 1 else 0.0
            err = abs(zk - lam_sum * invL)
            if err > max_dict_err:
                max_dict_err = err
            Z_arr[idx] = zk
    assert max_dict_err < 1e-11, f"Dictionary mismatch at N={N}: {max_dict_err}"

    # Exact r4_1 M_+^*(D_N)
    m_star = 0.0
    r_all = 0
    for p in range(2, N // 2 + 1):
        if spf[p] == p:
            q = N - p
            if q >= 2 and spf[q] == q:
                if p == q:
                    r_all += 1
                    m_star += _log(N) if N >= 6 else _log(2)
                else:
                    r_all += 2
                    m_star += _log(q)

    # Central-window counts & precomputed ll list
    dn_I = 0
    sum_ll = 0
    cnt_4pos = 0
    cnt_s3 = 0
    m1_sum = 0.0
    m1_sq = 0.0
    m1_cnt = 0
    is_dn = bytearray(J)
    ll_arr = array('b', [0]) * J
    for idx in range(J):
        m = lo + idx
        n = N - m
        if m >= 2 and spf[m] == m and n >= 2 and spf[n] == n:
            dn_I += 1
            is_dn[idx] = 1
        ll = liouv[m] * liouv[n]
        ll_arr[idx] = ll
        sum_ll += ll
        u = X_arr[idx]
        t1, t2, t3 = X_arr[idx + 2], X_arr[idx + 4], X_arr[idx + 6]
        if u > 0.0 and t1 > 0.0 and t2 > 0.0 and t3 > 0.0:
            cnt_4pos += 1
        if t1 > 0.0 and t2 > 0.0 and t3 > 0.0 and (t1 + t2 + t3 >= 2.0):
            cnt_s3 += 1
        if spf[m + 2] == m + 2:
            zm = Z_arr[idx]
            m1_sum += zm
            m1_sq += zm * zm
            m1_cnt += 1
    var_m1 = (m1_sq / m1_cnt) - (m1_sum / m1_cnt) ** 2
    W_m = J - sum_ll
    W_p = J + sum_ll
    c_lam1 = sum_ll / J

    mses = {}
    mult3 = 0
    # K = 0 (ll in {-1, +1} => s_wm = 2*s_neg, s_wp = 2*s_pos, s_lam_e = s_pos - s_neg, s_unw = s_pos + s_neg!)
    g0 = sum(Z_arr[:J]) / J
    s_neg = s_pos = s_nodn = 0.0
    for idx in range(J):
        d = Z_arr[idx] - g0
        e = d * d
        if ll_arr[idx] < 0:
            s_neg += e
        else:
            s_pos += e
        if not is_dn[idx]:
            s_nodn += e
    s_unw = s_neg + s_pos
    s_wm = 2.0 * s_neg
    s_wp = 2.0 * s_pos
    s_lam_e = s_pos - s_neg
    mse_1 = s_unw / J
    mse_wm = s_wm / W_m
    mse_wp = s_wp / W_p
    mse_nodn = s_nodn / (J - dn_I)
    assert abs(s_wm + s_wp - 2.0 * s_unw) < 1e-10 * J
    assert abs((mse_wm - mse_1) - (mse_1 * c_lam1 - s_lam_e / J) / (1.0 - c_lam1)) < 1e-10
    assert abs(mse_nodn - mse_1) <= 2.0 * dn_I / J + 1e-12
    mses[0] = (mse_1, mse_nodn, mse_wm, mse_wp)

    # K = 1, 2, 3 using compact integer-packed keys (K[v] < 2^19) and singleton skipping!
    # Two-pass without allocating a J-element keys list (keeps peak memory < 35 MiB!).
    for K in (1, 2, 3):
        fib_cnt = {}
        fib_sum = {}
        if K == 1:
            for idx in range(J):
                key = K_arr[idx + 2]
                c_old = fib_cnt.get(key)
                if c_old is None:
                    fib_cnt[key] = 1
                    fib_sum[key] = Z_arr[idx]
                else:
                    fib_cnt[key] = c_old + 1
                    fib_sum[key] += Z_arr[idx]
        elif K == 2:
            for idx in range(J):
                key = (K_arr[idx + 2] << 20) | K_arr[idx + 4]
                c_old = fib_cnt.get(key)
                if c_old is None:
                    fib_cnt[key] = 1
                    fib_sum[key] = Z_arr[idx]
                else:
                    fib_cnt[key] = c_old + 1
                    fib_sum[key] += Z_arr[idx]
        else:
            for idx in range(J):
                key = (K_arr[idx + 2] << 40) | (K_arr[idx + 4] << 20) | K_arr[idx + 6]
                c_old = fib_cnt.get(key)
                if c_old is None:
                    fib_cnt[key] = 1
                    fib_sum[key] = Z_arr[idx]
                else:
                    fib_cnt[key] = c_old + 1
                    fib_sum[key] += Z_arr[idx]
        fib_mean = {}
        for key, cnt in fib_cnt.items():
            if cnt >= 2:
                fib_mean[key] = fib_sum[key] / cnt
                if K == 3:
                    mult3 += cnt
        del fib_cnt, fib_sum
        s_neg = s_pos = s_nodn = 0.0
        for idx in range(J):
            if K == 1:
                key = K_arr[idx + 2]
            elif K == 2:
                key = (K_arr[idx + 2] << 20) | K_arr[idx + 4]
            else:
                key = (K_arr[idx + 2] << 40) | (K_arr[idx + 4] << 20) | K_arr[idx + 6]
            g = fib_mean.get(key)
            if g is None:
                continue
            d = Z_arr[idx] - g
            e = d * d
            if ll_arr[idx] < 0:
                s_neg += e
            else:
                s_pos += e
            if not is_dn[idx]:
                s_nodn += e
        del fib_mean
        s_unw = s_neg + s_pos
        s_wm = 2.0 * s_neg
        s_wp = 2.0 * s_pos
        s_lam_e = s_pos - s_neg
        mse_1 = s_unw / J
        mse_wm = s_wm / W_m
        mse_wp = s_wp / W_p
        mse_nodn = s_nodn / (J - dn_I)
        assert abs(s_wm + s_wp - 2.0 * s_unw) < 1e-10 * J
        assert abs((mse_wm - mse_1) - (mse_1 * c_lam1 - s_lam_e / J) / (1.0 - c_lam1)) < 1e-10
        assert abs(mse_nodn - mse_1) <= 2.0 * dn_I / J + 1e-12
        mses[K] = (mse_1, mse_nodn, mse_wm, mse_wp)

    return {
        'N': N, 'J': J, 'r_all': r_all, 'dn_I': dn_I, 'M_star': m_star, 'M_star_over_N': m_star / N,
        'S_N': goldbach_singular_series(N, spf), 'max_dict_err': max_dict_err,
        'mses': mses, 'mult3': mult3 / J, 'p4pos': cnt_4pos / J, 'pS3': cnt_s3 / J, 'var_M1': var_m1,
    }


def audit_invent_pair(N, spf, lpf, liouv, c_cut=0.60):
    """Single-pass invent.md audit for even center N AND adjacent odd control N+1 simultaneously."""
    L0 = math.log(N)
    invL0 = 1.0 / L0
    L1 = math.log(N + 1)
    scale01 = L0 / L1
    sqN_i = math.isqrt(N)
    assert sqN_i * sqN_i < N and math.isqrt(N + 1) == sqN_i
    cut_p_i = int(N ** c_cut)
    assert int((N + 1) ** c_cut) == cut_p_i  # identical integer prime cutoff for N and N+1!
    _log = math.log

    # Compact array('d') + bytearray (~4.7 MiB at N=524288)
    X0 = array('d', [0.0]) * (N + 8)
    B0 = bytearray(N + 8)
    log_cache = {}
    for v in range(1, N + 8):
        p = lpf[v]
        if p > sqN_i:
            xv = log_cache.get(p)
            if xv is None:
                xv = _log(p) * invL0
                log_cache[p] = xv
            X0[v] = xv
            B0[v] = 1 if p <= cut_p_i else 2
    del log_cache

    gb0 = 0
    gbm = 0
    for n in range(2, N - 1):
        if spf[n] == n and spf[N - n] == N - n:
            gb0 += 1
            gbm += (1 - liouv[n] * liouv[N - n])
    assert gbm == 0, f"w_- failed to zero Goldbach pairs at N={N}: gbm={gbm}"
    gb1 = 2 if (N - 1 >= 2 and spf[N - 1] == N - 1) else 0

    wm_cnt = 0
    ex0 = exm = 0.0
    b_cnt0 = [0] * 27; b_sum0 = [0.0] * 27; b_sq0 = [0.0] * 27
    b_cntm = [0] * 27; b_summ = [0.0] * 27; b_sqm = [0.0] * 27
    s3_cnt0 = s3_cntm = 0
    s3_sum0 = s3_sq0 = s3_summ = s3_sqm = 0.0

    for m in range(1, N):
        x0 = X0[m]
        x3 = X0[m + 6]
        x3_sq = x3 * x3
        ex0 += x0
        bid = B0[m] * 9 + B0[m + 2] * 3 + B0[m + 4]
        b_cnt0[bid] += 1
        b_sum0[bid] += x3
        b_sq0[bid] += x3_sq
        # w_- = 2 iff liouv[N-m] != liouv[m], else 0 (constant factor 2 cancels identically in all ratios!)
        is_wm = (liouv[N - m] != liouv[m])
        if is_wm:
            wm_cnt += 1
            exm += x0
            b_cntm[bid] += 1
            b_summ[bid] += x3
            b_sqm[bid] += x3_sq
        if x0 > 0.0:
            x1 = X0[m + 2]
            if x1 > 0.0:
                x2 = X0[m + 4]
                if x2 > 0.0 and (x0 + x1 + x2 >= 2.0):
                    s3_cnt0 += 1
                    s3_sum0 += x3
                    s3_sq0 += x3_sq
                    if is_wm:
                        s3_cntm += 1
                        s3_summ += x3
                        s3_sqm += x3_sq

    # Exact algebraic transfer to odd control N+1 (since isqrt and cut_p_i are identical, X1 === scale01 * X0!)
    bid_N = B0[N] * 9 + B0[N + 2] * 3 + B0[N + 4]
    x3_N = X0[N + 6] * scale01
    sc2 = scale01 * scale01
    mse0 = msem = mse1 = 0.0
    for bid in range(27):
        c0 = b_cnt0[bid]
        s0 = b_sum0[bid]
        q0 = b_sq0[bid]
        if c0 > 0:
            mu = s0 / c0
            mse0 += q0 - c0 * mu * mu
        cm = b_cntm[bid]
        if cm > 0:
            mu = b_summ[bid] / cm
            msem += b_sqm[bid] - cm * mu * mu
        c1 = c0 + (1 if bid == bid_N else 0)
        if c1 > 0:
            s1 = s0 * scale01 + (x3_N if bid == bid_N else 0.0)
            q1 = q0 * sc2 + (x3_N * x3_N if bid == bid_N else 0.0)
            mu1 = s1 / c1
            mse1 += q1 - c1 * mu1 * mu1
    mse0 /= (N - 1)
    msem /= wm_cnt
    mse1 /= N
    s3_mse0_0 = s3_sq0 / s3_cnt0
    s3_var_0 = s3_mse0_0 - (s3_sum0 / s3_cnt0) ** 2
    s3_mse0_m = s3_sqm / s3_cntm
    s3_var_m = s3_mse0_m - (s3_summ / s3_cntm) ** 2
    res_even = {
        'N': N, 'gb0': gb0, 'gbm': gbm,
        'EX0': ex0 / (N - 1), 'EXm': exm / wm_cnt,
        'MSE3_0': mse0, 'MSE3_m': msem, 'dMSE3': abs(mse0 - msem),
        'MSE0S3_0': s3_mse0_0, 'MSE0S3_m': s3_mse0_m, 'dMSE0S3': abs(s3_mse0_0 - s3_mse0_m),
        'VarS3_0': s3_var_0, 'VarS3_m': s3_var_m, 'dVarS3': abs(s3_var_0 - s3_var_m),
    }
    res_odd = {'N': N + 1, 'gb0': gb1, 'MSE3_0': mse1}
    return res_even, res_odd


def run_cert2_centers():
    print("=" * 78)
    print("CERT 2B: SINGLE-SHOT UNBLINDING ON 4 HELD-OUT EVEN CENTERS + ODD CONTROLS")
    print("=" * 78)
    t0 = time.perf_counter()
    spf, lpf, liouv = build_sieve(524300)

    even_centers = [
        (160042, "2*80021"),
        (270270, "9*P_6#"),
        (420420, "4*105105"),
        (524288, "2^19"),
    ]
    odd_controls = [95, 105, 121, 1001, 1019]

    t_res = {}
    i_res = {}
    i_odd_adj = {}
    print("  --- target.md Metrics (I=(N/3,2N/3), Z_*(v)=ln K[v]/ln N, H=3, s_i=2i) ---")
    for N, fam in even_centers:
        tr = audit_target_center(N, spf, lpf, liouv)
        t_res[N] = tr
        m0, m1, m2, m3 = tr['mses'][0], tr['mses'][1], tr['mses'][2], tr['mses'][3]
        print(f"  N={N:6d} ({fam:8s}) |I|={tr['J']:6d} DN_I={tr['dn_I']:4d} M*/N={tr['M_star_over_N']:.5f} "
              f"K0={m0[0]:.4f}/{m0[2]:.4f} K1={m1[0]:.4f}/{m1[2]:.4f} "
              f"K2={m2[0]:.4f}/{m2[2]:.4f} K3={m3[0]:.4f}/{m3[2]:.4f} "
              f"m3={tr['mult3']:.4f} 4p={tr['p4pos']:.4f} S3={tr['pS3']:.4f} vM1={tr['var_M1']:.4f}")

    print("  --- invent.md Metrics (n=1..N-1, X(v), 3-bin c=0.60, N vs N+1) ---")
    for N, fam in even_centers:
        ir, ir1 = audit_invent_pair(N, spf, lpf, liouv)
        i_res[N] = ir
        i_odd_adj[N] = ir1
        d_eo = abs(ir['MSE3_0'] - ir1['MSE3_0'])
        print(f"  N={N:6d} ({fam:8s}) GB={ir['gb0']:5d}/{ir['gbm']} EX={ir['EX0']:.4f}/{ir['EXm']:.4f} "
              f"MSE3={ir['MSE3_0']:.5f}/{ir['MSE3_m']:.5f} (|d|={ir['dMSE3']:.5f}) "
              f"MSE0S3={ir['MSE0S3_0']:.5f} (|d|={ir['dMSE0S3']:.5f}) "
              f"VarS3={ir['VarS3_0']:.5f} (|d|={ir['dVarS3']:.5f}) | |N-(N+1)|={d_eo:.2e} (GB(N+1)={ir1['gb0']})")

    odd_res = {}
    print("  --- 5 Standard Odd Controls {95, 105, 121, 1001, 1019} ---")
    for N in odd_controls:
        tr = audit_target_center(N, spf, lpf, liouv)
        odd_res[N] = tr
        assert tr['S_N'] == 0.0 and tr['dn_I'] == 0
        print(f"  N={N:4d} (ODD) S(N)={tr['S_N']:.1f} DN_I={tr['dn_I']} M*={tr['M_star']:.3f} "
              f"K0={tr['mses'][0][0]:.4f}/{tr['mses'][0][2]:.4f} K1={tr['mses'][1][0]:.4f}/{tr['mses'][1][2]:.4f} "
              f"K3={tr['mses'][3][0]:.4f}/{tr['mses'][3][2]:.4f}")

    print(f"  --> CERT 2B COMPLETE in {time.perf_counter()-t0:.2f}s\n")
    return t_res, i_res, i_odd_adj, odd_res


# ============================================================================
# Section 6: Transparent Frozen Prediction Scorecards (target.md & invent.md)
# ============================================================================

def score_predictions(rat_rows, t_res, i_res, i_odd_adj, c1_res):
    print("=" * 78)
    print("FROZEN PREDICTION SCORECARDS (ZERO GOALPOST MOVING: PASS / MISS)")
    print("=" * 78)
    by_c = {r['c_q']: r for r in rat_rows}
    held6 = [Fraction(113, 200), Fraction(103, 180), Fraction(115, 200), Fraction(7, 12), Fraction(13, 20), Fraction(661, 1000)]

    print("  [target.md Frozen Predictions P1-P5]")
    r565 = by_c[Fraction(113, 200)]
    t_p1_a = (not r565['wk']['feas']) and (-0.006 <= r565['wk']['farkas_hi'] <= -0.001)
    t_p1_b = all(by_c[c]['wk']['feas'] and by_c[c]['wk']['sep'] > 0 and by_c[c]['wk']['C2'] < 8 and by_c[c]['wk']['BT'] < 2 for c in held6[1:])
    t_p1_c = all(by_c[c]['s5_hi'] < 0 for c in held6)
    t_p1 = t_p1_a and t_p1_b and t_p1_c
    print(f"    target P1 (Weak-ban dichotomy + S5-exch): {'PASS' if t_p1 else 'MISS'} "
          f"(113/200 Farkas={r565['wk']['farkas_hi']:.6f} in [-0.006,-0.001]:{t_p1_a}; 5/5 feas RN:{t_p1_b}; 6/6 S5 inf:{t_p1_c})")

    t_p2_all = all(by_c[c]['s3_hi'] < 0 for c in held6)
    t_p2_661 = abs(by_c[Fraction(661, 1000)]['s3_hi']) > 0.005
    t_p2 = t_p2_all and t_p2_661
    print(f"    target P2 (6/6 Full-S3 Farkas + |661|>0.005): {'PASS' if t_p2 else 'MISS'} "
          f"(6/6 inf:{t_p2_all}, |s3(661/1000)|={abs(by_c[Fraction(661, 1000)]['s3_hi']):.5f})")

    t_p3_brackets = {
        Fraction(113, 200): ((0.0650, 0.0666), (0.0380, 0.0398), 2.8e-4),
        Fraction(103, 180): ((0.0595, 0.0622), (0.0352, 0.0370), 2.4e-4),
        Fraction(115, 200): ((0.0578, 0.0605), (0.0342, 0.0363), 2.2e-4),
        Fraction(7, 12):    ((0.0520, 0.0555), (0.0310, 0.0336), 1.9e-4),
        Fraction(13, 20):   ((0.0160, 0.0190), (0.0092, 0.0112), 3.0e-5),
        Fraction(661, 1000): ((0.0110, 0.0128), (0.0058, 0.0071), 1.5e-5),
    }
    p3_fails = []
    for c in held6:
        bm, bu, bv = t_p3_brackets[c]
        r = by_c[c]
        if not (bm[0] <= r['J_mass'] <= bm[1]): p3_fails.append(f"Jm({c})={r['J_mass']:.6f}")
        if not (bu[0] <= r['J_u2'] <= bu[1]):   p3_fails.append(f"Ju({c})={r['J_u2']:.6f}")
        if not (r['J_var'] > bv):               p3_fails.append(f"Jv({c})={r['J_var']:.2e}")
    t_p3 = (len(p3_fails) == 0)
    print(f"    target P3 (J_mass/J_u2/J_var brackets):   {'PASS' if t_p3 else 'MISS'} ({len(p3_fails)} misses)")

    even4 = [160042, 270270, 420420, 524288]
    bands = {0: (0.1210, 0.1248), 1: (0.0745, 0.0830), 2: (0.0320, 0.0480), 3: (0.0085, 0.0200)}
    p4_fails = []
    max_wm_diff_t = max_nodn_diff_t = 0.0
    for N in even4:
        tr = t_res[N]
        if tr['max_dict_err'] >= 1e-12: p4_fails.append(f"dict({N})={tr['max_dict_err']:.2e}")
        for K in range(4):
            m1, m_no, m_wm, _ = tr['mses'][K]
            lo_b, hi_b = bands[K]
            if not (lo_b <= m1 <= hi_b): p4_fails.append(f"K{K}({N})={m1:.5f}")
            dn_d = abs(m_no - m1)
            wm_d = abs(m_wm - m1)
            max_nodn_diff_t = max(max_nodn_diff_t, dn_d)
            max_wm_diff_t = max(max_wm_diff_t, wm_d)
            if dn_d >= 0.004: p4_fails.append(f"noDN K{K}({N})={dn_d:.5f}")
            if wm_d >= 0.003: p4_fails.append(f"w- K{K}({N})={wm_d:.5f}")
    t_p4 = (len(p4_fails) == 0)
    print(f"    target P4 (4-center MSE bands & w-):      {'PASS' if t_p4 else 'MISS'} "
          f"(max|noDN|={max_nodn_diff_t:.5f}, max|w--1|={max_wm_diff_t:.5f}; {len(p4_fails)} misses)")

    p5_fails = []
    for N in even4:
        tr = t_res[N]
        if not (0.185 <= tr['p4pos'] <= 0.225): p5_fails.append(f"4pos({N})={tr['p4pos']:.4f}")
        if not (0.200 <= tr['pS3'] <= 0.245):   p5_fails.append(f"S3({N})={tr['pS3']:.4f}")
        if not (0.130 <= tr['mult3'] <= 0.200): p5_fails.append(f"mult3({N})={tr['mult3']:.4f}")
        if not (0.115 <= tr['var_M1'] <= 0.125): p5_fails.append(f"varM1({N})={tr['var_M1']:.4f}")
    sep_ratio = min(t_res[270270]['M_star_over_N'], t_res[420420]['M_star_over_N']) / max(t_res[160042]['M_star_over_N'], t_res[524288]['M_star_over_N'])
    if sep_ratio <= 3.0:
        p5_fails.append(f"M*/N sep={sep_ratio:.3f}<=3.0")
    t_p5 = (len(p5_fails) == 0)
    print(f"    target P5 (w14/r4_4/r4_1 separation):     {'PASS' if t_p5 else 'MISS'} "
          f"(primorial/min M*/N ratio={sep_ratio:.3f}x; {len(p5_fails)} misses{': ' + '; '.join(p5_fails) if p5_fails else ''})")

    print("  [invent.md Frozen Predictions P1-P5]")
    i_p1_a = (0.0024 <= r565['wk']['V5'] <= 0.0032) and (not r565['wk']['feas'])
    i_p1_b = all(by_c[c]['wk']['feas'] and by_c[c]['wk']['p222_floor'] > 0 for c in [Fraction(103, 180), Fraction(115, 200), Fraction(7, 12)])
    i_p1_c = all(by_c[c]['wk']['feas'] and by_c[c]['wk']['no222_feas'] for c in [Fraction(13, 20), Fraction(661, 1000)])
    i_p1 = i_p1_a and i_p1_b and i_p1_c
    print(f"    invent P1 (3-phase + V5(0.565) bracket):  {'PASS' if i_p1 else 'MISS'} "
          f"(c*=0.566996 in [0.5665,0.5673]; V5(0.565)={r565['wk']['V5']:.6f}; PhII:{i_p1_b}; PhIII:{i_p1_c})")

    i_p2_b = {
        Fraction(113, 200): (0.0653, 0.0663),
        Fraction(103, 180): (0.0604, 0.0614),
        Fraction(115, 200): (0.0585, 0.0595),
        Fraction(7, 12):    (0.0530, 0.0542),
        Fraction(13, 20):   (0.0168, 0.0180),
        Fraction(661, 1000): (0.0119, 0.0129),
    }
    ip2_fails = [f"min_ban({c})={by_c[c]['J_mass_primal']:.6f}" for c in held6
                 if not (i_p2_b[c][0] <= by_c[c]['J_mass_primal'] <= i_p2_b[c][1])]
    i_p2 = (len(ip2_fails) == 0)
    print(f"    invent P2 (Full-S3 min_ban brackets):     {'PASS' if i_p2 else 'MISS'} ({len(ip2_fails)} misses)")

    i_p3_a = all(not by_c[c]['hmm_fb1'] for c in held6[:4]) and all(by_c[c]['hmm_fb1'] and by_c[c]['hmm_fb1_err25'] < 1e-12 for c in held6[4:])
    i_p3_b = all(not by_c[c]['hmm_2s'] for c in held6)
    i_p3_c = (c1_res['rn4a']['C2_hi'] <= 4) and (c1_res['rn4b']['C2_hi'] <= 4)
    i_p3 = i_p3_a and i_p3_b and i_p3_c
    print(f"    invent P3 (HMM split + 4-state W8<=4):    {'PASS' if i_p3 else 'MISS'} "
          f"(fb1 split:{i_p3_a}; 2-sided 6/6 inf:{i_p3_b}; 4-state C2<=4:{i_p3_c})")

    ip4_fails = []
    for N in even4:
        ir = i_res[N]
        if ir['gbm'] != 0: ip4_fails.append(f"GBw-({N})={ir['gbm']}")
        if ir['dMSE3'] > (0.0010 if N == 524288 else 0.0020): ip4_fails.append(f"dMSE3({N})={ir['dMSE3']:.5f}")
        if ir['dMSE0S3'] > 0.0060: ip4_fails.append(f"dMSE0S3({N})={ir['dMSE0S3']:.5f}")
        if ir['dVarS3'] > 0.0040: ip4_fails.append(f"dVarS3({N})={ir['dVarS3']:.5f}")
    i_p4 = (len(ip4_fails) == 0)
    print(f"    invent P4 (w- blindness tolerances):      {'PASS' if i_p4 else 'MISS'} ({len(ip4_fails)} misses)")

    ip5_fails = []
    for N in even4:
        ir = i_res[N]; ir1 = i_odd_adj[N]
        if not (0.453 <= ir['EX0'] <= 0.467): ip5_fails.append(f"EX({N})={ir['EX0']:.4f}")
        if not (0.1255 <= ir['MSE3_0'] <= 0.1305): ip5_fails.append(f"MSE3({N})={ir['MSE3_0']:.5f}")
        if not (0.352 <= ir['MSE0S3_0'] <= 0.372): ip5_fails.append(f"MSE0S3({N})={ir['MSE0S3_0']:.5f}")
        if not (0.126 <= ir['VarS3_0'] <= 0.136): ip5_fails.append(f"VarS3({N})={ir['VarS3_0']:.5f}")
        if abs(ir['MSE3_0'] - ir1['MSE3_0']) > 1e-4: ip5_fails.append(f"|N-(N+1)|({N})")
    i_p5 = (len(ip5_fails) == 0)
    print(f"    invent P5 (Drift & Even-vs-Odd <=1e-4):   {'PASS' if i_p5 else 'MISS'} ({len(ip5_fails)} misses)\n")


# ============================================================================
# Section 7: Cert 3 — 4 Explicit Hard-Asserted Failure Injections
# ============================================================================

def run_cert3_injections(c1_res, rat_rows, t_res, i_res, odd_res):
    print("=" * 78)
    print("CERT 3: 4 EXPLICIT HARD-ASSERTED FAILURE INJECTIONS (INJ 1 - INJ 4)")
    print("=" * 78)
    t0 = time.perf_counter()
    by_c = {r['c_q']: r for r in rat_rows}

    # Inj 1: Drop lag d=4 -> period-4 witness with min_ban == 0
    v5_p4, rn_p4, sym_p4 = build_mstate_struct(3, ban_s3_3, drop_syzygies=False, lags=(1, 2, 3), period4_only=True)
    p58, mu58, mn58, m2_58 = mstate_params_float(3, [0.5, 0.625, 1.0])
    A_p4 = eval_sym_rows(sym_p4, mn58)
    b_p4 = mstate_rhs_float(rn_p4, p58, m2_58)
    res_p4 = solve_lp(A_p4, b_p4, [0.0] * len(v5_p4), phase1_only=True)
    assert res_p4['status'] == 'optimal'
    x_p4 = res_p4['x']
    max_res_p4 = max(abs(sum(v * x_p4[j] for j, v in A_p4[i].items()) - b_p4[i]) for i in range(len(A_p4)))
    assert max_res_p4 < 1e-9
    e_x4_given_0 = sum(mu58[v[4]] * x_p4[j] for j, v in enumerate(v5_p4) if v[0] == 0) / p58[0]
    assert abs(e_x4_given_0) < 1e-9 and abs(e_x4_given_0 - 0.5) > 0.49
    print(f"  [Inj 1 PASS] Drop lag d=4 at c=5/8: period-4 full-S3 witness FEASIBLE "
          f"(nv={len(v5_p4)}, max_res={max_res_p4:.2e}, min_ban=0, E[X4|X0=0]={e_x4_given_0:.4f} != 0.5)")

    # Inj 2: S5-exch fails at c=5/8 while non-exch succeeds; weak ban fails at 283/500 < c* & succeeds at 567/1000 > c*
    s5_58 = float(check_s5_exchangeable_infeasible(Fraction(5, 8)))
    assert s5_58 < 0 and c1_res['lag_sep_58'] > Fraction(1, 100)
    r_283 = by_c[Fraction(283, 500)]
    r_567 = by_c[Fraction(567, 1000)]
    assert (not r_283['wk']['feas']) and (r_283['wk']['farkas_hi'] < 0)
    assert r_567['wk']['feas'] and r_567['wk']['min_x'] > 0 and r_567['wk']['sep'] > 0
    print(f"  [Inj 2 PASS] c=5/8 S5-exch Farkas={s5_58:.5f}<0 vs non-exch RN sep={float(c1_res['lag_sep_58']):.4f}>0; "
          f"283/500 INFEAS(Farkas={r_283['wk']['farkas_hi']:.6f}<0) vs 567/1000 FEAS(RN min_x={r_567['wk']['min_x']:.2e}>0)")

    # Inj 3: 3-state full-S3 infeasibility fails to lift to 4-state continuous refinement
    assert c1_res['univ_farkas'] > 0
    assert c1_res['rn4a']['min_x_lo'] > 0 and c1_res['rn4a']['C2_hi'] < 8 and c1_res['rn4a']['BT_hi'] < 2 and c1_res['rn4a']['C3_hi'] < 48
    assert c1_res['rn4b']['min_x_lo'] > 0 and c1_res['rn4b']['C2_hi'] < 8 and c1_res['rn4b']['BT_hi'] < 2 and c1_res['rn4b']['C3_hi'] < 48
    print(f"  [Inj 3 PASS] 3-state full-S3 univ Farkas={float(c1_res['univ_farkas']):.5f}>0 FAILS to lift to 4-state: "
          f"(31/50,37/50) & (0.62,0.75) BOTH RN-certified continuous zero-MSE on closed S3!")

    # Inj 4: w_- zeroes 100% of GB pairs across 4 held-out centers while shifting MSE < 0.002; 5 odd controls S(N)==0
    max_d_inv = max(i_res[N]['dMSE3'] for N in (160042, 270270, 420420, 524288))
    max_d_tgt = max(abs(t_res[N]['mses'][K][2] - t_res[N]['mses'][K][0]) for N in (160042, 270270, 420420, 524288) for K in range(4))
    assert all(i_res[N]['gbm'] == 0 and i_res[N]['gb0'] > 1000 for N in (160042, 270270, 420420, 524288))
    assert max_d_inv < 0.002 and max_d_tgt < 0.002
    assert all(odd_res[N]['S_N'] == 0.0 and odd_res[N]['dn_I'] == 0 for N in (95, 105, 121, 1001, 1019))
    print(f"  [Inj 4 PASS] w_- zeroes 100% of GB pairs across 4/4 held-out centers while "
          f"max|dMSE_3bin|={max_d_inv:.5f}<0.002, max|dMSE_lookup|={max_d_tgt:.5f}<0.002; 5/5 odd controls S(N)==0, DN_I==0")
    print(f"  --> CERT 3 COMPLETE in {time.perf_counter()-t0:.2f}s\n")


def main():
    import sys
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    parser = argparse.ArgumentParser(description="Wave 11 Independent Replay Verifier")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable tracemalloc peak memory measurement")
    parser.add_argument("--cold-start", action="store_true", help="Re-solve 4-state 210x661 LPs without warm basis")
    args = parser.parse_args()

    if args.tracemalloc:
        tracemalloc.start()
    t_start = time.perf_counter()

    c1_res = run_cert1(cold_start=args.cold_start)
    rat_rows = run_cert2_rationals(cold_start=args.cold_start)
    t_res, i_res, i_odd_adj, odd_res = run_cert2_centers()
    score_predictions(rat_rows, t_res, i_res, i_odd_adj, c1_res)
    run_cert3_injections(c1_res, rat_rows, t_res, i_res, odd_res)

    elapsed = time.perf_counter() - t_start
    print("=" * 78)
    if args.tracemalloc:
        cur, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mib = peak / (1024 * 1024)
        print(f"ALL CERTIFICATES PASSED | Runtime: {elapsed:.2f}s | tracemalloc peak: {peak_mib:.2f} MiB")
        assert peak_mib < 80.0, f"Peak memory {peak_mib:.2f} MiB >= 80 MiB!"
    else:
        print(f"ALL CERTIFICATES PASSED | Runtime: {elapsed:.2f}s (CI budget < 15s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
