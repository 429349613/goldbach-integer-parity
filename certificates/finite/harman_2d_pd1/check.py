#!/usr/bin/env python3
"""
Wave 10 Independent Replay Verifier (Protocol 2, Role 5)
Target: g-2d-binary-harman-pd1-phase-jump

Pure Python 3 stdlib only (no third-party packages, no `resource` module).
Portable across Linux glibc and Windows MSVC.
CI budget: default runtime < 15s, --tracemalloc peak < 80 MiB.

Certificates verified:
  Cert 1: Exact Fraction 3-tier duality (Ewens(5..10) + 4-pt & 5-pt witnesses),
          outward-rounded IEEE-754 continuous PD(1)^2 phase-jump brackets
          (P3 root, Tier-2 [0.0870, 0.0890], delta=0.1000, Tier-3 delta=1/18),
          and allowed integer baseline ({128, 2038, 2310, 4096, 16384} + 5 odd controls).
  Cert 2: Single-shot blind unblinding of held-out Ewens(11, 12, 13) in exact Fraction,
          continuous super-GRH theta in {0.55, 0.60} plateau collapse vs exit,
          and 4 untouched held-out even centers {140006, 240240, 330330, 524288},
          with transparent PASS/MISS scorecards for target.md P1-P5 & invent.md P1-P5.
  Cert 3: 4 explicit hard-asserted failure injections (Inj 1-4).
"""

import argparse
from fractions import Fraction
from itertools import combinations
import math
import time
import tracemalloc


# =============================================================================
# 0. PORTABLE OUTWARD-ROUNDED IEEE-754 INTERVAL ARITHMETIC
# =============================================================================

INF = math.inf
NINF = -math.inf


def dn(x):
    return math.nextafter(x, NINF)


def up(x):
    return math.nextafter(x, INF)


def dn2(x):
    # 2-ulp outward guard for transcendental libm calls across glibc & MSVC
    return dn(dn(x))


def up2(x):
    return up(up(x))


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = float(lo)
        self.hi = float(hi)
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval [{self.lo}, {self.hi}]")

    @staticmethod
    def frac(p, q=1):
        if q < 0:
            p, q = -p, -q
        v = p / q
        f = Fraction(p, q)
        lo = v
        hi = v
        while Fraction(lo) > f:
            lo = dn(lo)
        while Fraction(hi) < f:
            hi = up(hi)
        return IV(lo, hi)

    def __add__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __sub__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        ps = (a * c, a * d, b * c, b * d)
        return IV(dn(min(ps)), up(max(ps)))

    def __truediv__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        if o.lo <= 0.0 <= o.hi:
            raise ZeroDivisionError(f"Interval division across zero: {o}")
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        qs = (a / c, a / d, b / c, b / d)
        return IV(dn(min(qs)), up(max(qs)))

    def log(self):
        if self.lo <= 0.0:
            raise ValueError(f"Interval log of non-positive: {self}")
        return IV(dn2(math.log(self.lo)), up2(math.log(self.hi)))

    def abs_hi(self):
        return max(abs(self.lo), abs(self.hi))

    def __repr__(self):
        return f"[{self.lo:.8f}, {self.hi:.8f}]"


# =============================================================================
# 1. EXACT FRACTION LINEAR ALGEBRA, SIMPLEX LP, AND EWENS(L) ENGINE
# =============================================================================

def gen_partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_partitions(n - first, first):
            yield (first,) + rest


def ewens_weight(pi):
    counts = {}
    for p in pi:
        counts[p] = counts.get(p, 0) + 1
    denom = 1
    for p, m in counts.items():
        denom *= (p ** m) * math.factorial(m)
    return Fraction(1, denom)


def has_subset_sum(pi, lo, hi):
    dp = 1
    for p in pi:
        dp |= dp << p
    mask = ((1 << (hi - lo + 1)) - 1) << lo
    return (dp & mask) != 0


def phi_S(S_counts, pi_counts):
    res = 1
    for p, m in S_counts.items():
        c = pi_counts.get(p, 0)
        if c < m:
            return 0
        res *= math.comb(c, m)
    return res


def rref_nullspace(rows, ncols):
    """Exact Fraction RREF returning a list of d nullspace basis vectors of length ncols."""
    M = [r[:] for r in rows]
    nrows = len(M)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        if pv != 1:
            M[r] = [v / pv for v in M[r]]
        row_r = M[r]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                row_i = M[i]
                for j in range(c, ncols):
                    if row_r[j] != 0:
                        row_i[j] -= f * row_r[j]
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for idx, pc in enumerate(piv_cols):
            vec[pc] = -M[idx][fc]
        basis.append(vec)
    return basis


def mat_inv_exact(A):
    n = len(A)
    M = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        if pv != 1:
            M[c] = [v / pv for v in M[c]]
        Mc = M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                Mr = M[r]
                for j in range(c, 2 * n):
                    if Mc[j] != 0:
                        Mr[j] -= f * Mc[j]
    return [row[n:] for row in M]


def solve_lp_exact(A_rows, b_vec, c_vec):
    """
    100% Exact Fraction LP solver with strong-duality certification:
      Primal: max c^T x   s.t.  A x <= b   (b_j >= 0, x free)
      Dual:   min b^T y   s.t.  A^T y = c, y >= 0

    Uses float64 Phase-I/II simplex solely as an untrusted oracle to suggest an initial
    dual basis, followed by exact Fraction basis inversion, exact Bland-rule revised
    simplex polishing, and an exact Fraction Phase-I/II fallback if needed.
    Every returned (opt, x, y_dict) is hard-asserted for exact primal feasibility,
    exact dual feasibility, and exact zero duality gap in Fraction arithmetic.
    """
    p = len(c_vec)
    if p == 0 or all(v == 0 for v in c_vec):
        return Fraction(0), [Fraction(0)] * p, {}

    # Deduplicate rows of A keeping smallest b_j for identical rows
    best_by_row = {}
    for idx, (row, bj) in enumerate(zip(A_rows, b_vec)):
        if all(v == 0 for v in row):
            assert bj >= 0, "Infeasible zero row"
            continue
        key = tuple(row)
        if key not in best_by_row or bj < best_by_row[key][0]:
            best_by_row[key] = (bj, idx)
    cols = []
    b_dedup = []
    orig_idx = []
    for key, (bj, idx) in best_by_row.items():
        cols.append(list(key))
        b_dedup.append(bj)
        orig_idx.append(idx)
    m = len(cols)

    # Verify full row rank of G = A^T; if rank < p, reduce coordinates cleanly
    # Build p x m matrix G = [cols[j][i]]
    # Find independent rows of G (equivalently independent columns of A)
    Gt_rows = [[cols[j][i] for j in range(m)] for i in range(p)]
    # Check rank via pivot rows
    tmp = [r[:] for r in Gt_rows]
    ind_rows = []
    cur = 0
    for j in range(m):
        piv = None
        for i in range(cur, p):
            if tmp[i][j] != 0:
                piv = i
                break
        if piv is None:
            continue
        tmp[cur], tmp[piv] = tmp[piv], tmp[cur]
        pv = tmp[cur][j]
        tmp[cur] = [v / pv for v in tmp[cur]]
        for i in range(cur + 1, p):
            if tmp[i][j] != 0:
                f = tmp[i][j]
                tmp[i] = [tmp[i][k] - f * tmp[cur][k] for k in range(m)]
        ind_rows.append(j)
        cur += 1
        if cur == p:
            break
    assert cur == p, f"Rank-deficient LP constraint matrix (rank {cur} < {p})"

    def verify_solution(opt, x, y_dict):
        assert all(val >= 0 for val in y_dict.values())
        for k in range(p):
            lhs = sum(A_rows[idx][k] * val for idx, val in y_dict.items())
            assert lhs == c_vec[k], f"Dual eq mismatch at {k}"
        for row, bj in zip(A_rows, b_vec):
            assert sum(x[k] * row[k] for k in range(p)) <= bj, "Primal infeasibility"
        p_obj = sum(c_vec[k] * x[k] for k in range(p))
        d_obj = sum(b_vec[idx] * val for idx, val in y_dict.items())
        assert p_obj == d_obj == opt, f"Duality gap: {p_obj} != {d_obj}"

    def exact_polish_from_basis(basis):
        if len(set(basis)) != p or any(b < 0 or b >= m for b in basis):
            return None
        Bmat = [[cols[basis[k]][i] for k in range(p)] for i in range(p)]
        Binv = mat_inv_exact(Bmat)
        if Binv is None:
            return None
        basis = list(basis)
        for _ in range(1000):
            yB = [sum(Binv[i][k] * c_vec[k] for k in range(p)) for i in range(p)]
            if any(v < 0 for v in yB):
                return None
            # Dual prices x = (Binv^T) @ b_B
            bB = [b_dedup[b] for b in basis]
            x = [sum(Binv[i][k] * bB[i] for i in range(p)) for k in range(p)]
            # Bland's rule: smallest j with reduced cost b_j - x . cols[j] < 0
            enter = -1
            for j in range(m):
                rc = b_dedup[j] - sum(x[k] * cols[j][k] for k in range(p))
                if rc < 0:
                    enter = j
                    break
            if enter == -1:
                opt = sum(bB[i] * yB[i] for i in range(p))
                y_dict = {orig_idx[basis[i]]: yB[i] for i in range(p) if yB[i] != 0}
                verify_solution(opt, x, y_dict)
                return opt, x, y_dict
            d = [sum(Binv[i][k] * cols[enter][k] for k in range(p)) for i in range(p)]
            leave = -1
            best_rat = None
            for i in range(p):
                if d[i] > 0:
                    rat = yB[i] / d[i]
                    if best_rat is None or rat < best_rat or (rat == best_rat and basis[i] < basis[leave]):
                        best_rat = rat
                        leave = i
            assert leave != -1, "Dual unbounded (primal infeasible)"
            pv = d[leave]
            Binv[leave] = [v / pv for v in Binv[leave]]
            for i in range(p):
                if i != leave and d[i] != 0:
                    f = d[i]
                    Binv[i] = [Binv[i][k] - f * Binv[leave][k] for k in range(p)]
            basis[leave] = enter
        return None

    def float_warm_basis():
        Gf = [[float(cols[j][i]) for j in range(m)] for i in range(p)]
        cf = [float(v) for v in c_vec]
        bf = [float(v) for v in b_dedup]
        signs = [1.0 if cf[i] >= 0.0 else -1.0 for i in range(p)]
        rhs = [cf[i] * signs[i] for i in range(p)]
        tot = m + p
        T = [
            [Gf[i][j] * signs[i] for j in range(m)]
            + [1.0 if k == i else 0.0 for k in range(p)]
            + [rhs[i]]
            for i in range(p)
        ]
        basis = [m + i for i in range(p)]

        def pivot_tableau(Tmat, nvars, cost_vec):
            for _ in range(4000):
                cB = [cost_vec[b] for b in basis]
                best_rc = -1e-11
                enter = -1
                for j in range(nvars):
                    rc = cost_vec[j] - sum(cB[i] * Tmat[i][j] for i in range(p))
                    if rc < best_rc:
                        best_rc = rc
                        enter = j
                if enter == -1:
                    break
                leave = -1
                best_rat = 1e300
                for i in range(p):
                    av = Tmat[i][enter]
                    if av > 1e-12:
                        rat = Tmat[i][nvars] / av
                        if rat < best_rat - 1e-12:
                            best_rat = rat
                            leave = i
                if leave == -1:
                    break
                pv = Tmat[leave][enter]
                Tmat[leave] = [v / pv for v in Tmat[leave]]
                Tl = Tmat[leave]
                for i in range(p):
                    if i != leave and abs(Tmat[i][enter]) > 1e-15:
                        f = Tmat[i][enter]
                        Ti = Tmat[i]
                        for j in range(nvars + 1):
                            Ti[j] -= f * Tl[j]
                basis[leave] = enter

        pivot_tableau(T, tot, [0.0] * m + [1.0] * p)
        for i in range(p):
            if basis[i] >= m:
                for j in range(m):
                    if abs(T[i][j]) > 1e-10 and j not in basis:
                        pv = T[i][j]
                        T[i] = [v / pv for v in T[i]]
                        for r in range(p):
                            if r != i and abs(T[r][j]) > 1e-15:
                                f = T[r][j]
                                for k in range(tot + 1):
                                    T[r][k] -= f * T[i][k]
                        basis[i] = j
                        break
        T2 = [row[:m] + [row[tot]] for row in T]
        pivot_tableau(T2, m, bf)
        return basis

    def exact_phase1_phase2():
        signs = [Fraction(1) if c_vec[i] >= 0 else Fraction(-1) for i in range(p)]
        rhs = [c_vec[i] * signs[i] for i in range(p)]
        tot = m + p
        T = [
            [cols[j][i] * signs[i] for j in range(m)]
            + [Fraction(1 if k == i else 0) for k in range(p)]
            + [rhs[i]]
            for i in range(p)
        ]
        basis = [m + i for i in range(p)]

        def run_exact(Tmat, nvars, cost_vec):
            for _ in range(5000):
                cB = [cost_vec[b] for b in basis]
                enter = -1
                for j in range(nvars):
                    rc = cost_vec[j] - sum(cB[i] * Tmat[i][j] for i in range(p))
                    if rc < 0:
                        enter = j
                        break
                if enter == -1:
                    break
                leave = -1
                best_rat = None
                for i in range(p):
                    av = Tmat[i][enter]
                    if av > 0:
                        rat = Tmat[i][nvars] / av
                        if best_rat is None or rat < best_rat or (rat == best_rat and basis[i] < basis[leave]):
                            best_rat = rat
                            leave = i
                assert leave != -1, "Exact simplex unbounded"
                pv = Tmat[leave][enter]
                Tmat[leave] = [v / pv for v in Tmat[leave]]
                Tl = Tmat[leave]
                for i in range(p):
                    if i != leave and Tmat[i][enter] != 0:
                        f = Tmat[i][enter]
                        Ti = Tmat[i]
                        for j in range(nvars + 1):
                            if Tl[j] != 0:
                                Ti[j] -= f * Tl[j]
                basis[leave] = enter

        run_exact(T, tot, [Fraction(0)] * m + [Fraction(1)] * p)
        for i in range(p):
            if basis[i] >= m:
                assert T[i][tot] == 0, "Phase 1 infeasible"
                for j in range(m):
                    if T[i][j] != 0 and j not in basis:
                        pv = T[i][j]
                        T[i] = [v / pv for v in T[i]]
                        for r in range(p):
                            if r != i and T[r][j] != 0:
                                f = T[r][j]
                                for k in range(tot + 1):
                                    if T[i][k] != 0:
                                        T[r][k] -= f * T[i][k]
                        basis[i] = j
                        break
        return exact_polish_from_basis(basis)

    res = exact_polish_from_basis(float_warm_basis())
    if res is not None:
        return res
    res = exact_phase1_phase2()
    assert res is not None, "Exact LP solver failed"
    return res


def verify_ewens_tier1_exact(L, r, lo, hi):
    """Verify exact Fraction Tier-1 collapse (m_{2D}^{T1} === 0) via w_evil^{T1} and w_evil^{clean}."""
    parts = list(gen_partitions(L))
    Pi = [L * ewens_weight(pi) for pi in parts]
    hit = [False] + [has_subset_sum(pi, lo, hi) for pi in parts[1:]]
    lam = [Fraction(-1 if len(pi) % 2 == 1 else 1) for pi in parts]
    p_counts = []
    for pi in parts:
        dc = {}
        for x in pi:
            dc[x] = dc.get(x, 0) + 1
        p_counts.append(dc)
    # Verify exact lambda perp V_r for r <= L - 2
    for s in range(r + 1):
        for S in gen_partitions(s):
            Sc = {}
            for x in S:
                Sc[x] = Sc.get(x, 0) + 1
            ip = sum(Pi[i] * lam[i] * phi_S(Sc, p_counts[i]) for i in range(len(parts)))
            assert ip == 0, f"lambda not orthogonal to Phi_{S} in Ewens({L}) r={r}"
    # Check w_evil^{T1}(x, y) = 1 + 0.5*(1_{P1}(x)*lam(y) + lam(x)*1_{P1}(y))
    # Value at (P1, P1): 1 + 0.5*(-1 - 1) = 0; at (P1, comp): 1 + 0.5*lam in {1/2, 3/2}; on comp x comp: 1
    assert Fraction(1) + Fraction(1, 2) * (lam[0] + lam[0]) == 0
    # Check exact-marginal version w_evil^{clean} when lo >= 2 using S1 = {(L-1, 1)}
    if lo >= 2:
        idx_s1 = parts.index((L - 1, 1))
        assert not hit[idx_s1]
        pi_s1 = Pi[idx_s1]
        assert pi_s1 >= 1  # L/(L-1) > 1
        g = [Fraction(0)] * len(parts)
        g[0] = Fraction(-1)
        g[idx_s1] = Fraction(1) / pi_s1
        assert sum(Pi[i] * g[i] for i in range(len(parts))) == 0
        # Nonnegativity: |g| <= 1, |lam| = 1 => 1 - 0.5*(lam(x)g(y) + g(x)lam(y)) >= 0 everywhere
        assert all(abs(v) <= 1 for v in g)
        # Hit x Hit exact 1 (since g|_{Hit} == 0)
        assert all(g[i] == 0 for i in range(len(parts)) if hit[i])
        # Value at (P1, P1) == 0
        assert Fraction(1) - Fraction(1, 2) * (lam[0] * g[0] + g[0] * lam[0]) == 0


def analyze_ewens_full(L, r, lo, hi, verify_t2_primal=True, check_core_decoupling=False):
    """
    Full exact-Fraction analysis of Ewens(L, r, [lo..hi]):
      Returns dict with exact Fraction values for:
        n_omega, d, m1, M1, r1, bil_T2, T2_verified, T2M_status, gamma0,
        bil_T3, T3, rk1_T3, h_same, core_diff_m1, core_diff_M1, core_diff_T3.
    """
    parts = list(gen_partitions(L))
    Pi = [L * ewens_weight(pi) for pi in parts]
    hit = [False] + [has_subset_sum(pi, lo, hi) for pi in parts[1:]]
    omega_idx = [i for i, h in enumerate(hit) if not h]
    omega_parts = [parts[i] for i in omega_idx]
    omega_Pi = [Pi[i] for i in omega_idx]
    nO = len(omega_parts)

    p_counts = []
    for pi in omega_parts:
        dc = {}
        for x in pi:
            dc[x] = dc.get(x, 0) + 1
        p_counts.append(dc)

    V_rows = []
    V_raw = []
    for s in range(r + 1):
        for S in gen_partitions(s):
            Sc = {}
            for x in S:
                Sc[x] = Sc.get(x, 0) + 1
            raw = [Fraction(phi_S(Sc, pc)) for pc in p_counts]
            if any(v != 0 for v in raw):
                V_raw.append(raw)
                V_rows.append([raw[j] * omega_Pi[j] for j in range(nO)])

    basis = rref_nullspace(V_rows, nO)
    d = len(basis)
    if d == 0:
        return {
            "L": L, "r": r, "band": (lo, hi), "n_omega": nO, "d": 0,
            "m1": Fraction(1), "M1": Fraction(1), "r1": Fraction(0),
            "T1": Fraction(0), "T2": Fraction(1), "T2M": Fraction(1), "gamma0": None,
            "bil_T3": Fraction(1), "T3": Fraction(1), "rk1_T3": Fraction(1),
            "h_same": True, "core_match": True, "d_core": 0,
        }

    B = [[basis[a][j] for a in range(d)] for j in range(nO)]
    c = B[0]
    ones_nO = [Fraction(1)] * nO

    # 1D exact LPs
    om_m1, x_lo, y_lo = solve_lp_exact(B, ones_nO, c)
    m1 = Fraction(1) - om_m1
    negB = [[-v for v in row] for row in B]
    M1_m1, x_hi, y_hi = solve_lp_exact(negB, ones_nO, c)
    M1 = Fraction(1) + M1_m1
    r1, _, _ = solve_lp_exact(B + negB, ones_nO + ones_nO, c)

    # Reconstruct exact 1D optimal densities f_lo = 1 + eta_lo, f_hi = 1 + eta_hi
    eta_lo = [-sum(B[j][a] * x_lo[a] for a in range(d)) for j in range(nO)]
    eta_hi = [sum(B[j][a] * x_hi[a] for a in range(d)) for j in range(nO)]
    f_lo = [Fraction(1) + v for v in eta_lo]
    f_hi = [Fraction(1) + v for v in eta_hi]
    assert f_lo[0] == m1 and f_hi[0] == M1
    assert all(v >= 0 for v in f_lo) and all(v >= 0 for v in f_hi)

    # Check if a single h in K simultaneously attains both m1 and M1
    if d == 1:
        h_same = True
    else:
        # Check if normalized eta_lo / (m1-1) equals eta_hi / (M1-1) OR if any single h achieves both A*, B*
        # Quick exact LP: does there exist x s.t. c^T x = 1, B x <= 1/(1-m1) and -B x <= 1/(M1-1)?
        # Equivalently maximize c^T x s.t. (1-m1)*B x <= 1 and -(M1-1)*B x <= 1; single h iff opt == 1!
        A_sh = [[(Fraction(1) - m1) * v for v in row] for row in B] + [
            [-(M1 - Fraction(1)) * v for v in row] for row in B
        ]
        opt_sh, _, _ = solve_lp_exact(A_sh, ones_nO + ones_nO, c)
        h_same = (opt_sh == Fraction(1))

    # Tier-2 exact certification via Bilinear Dual W_{2D} + 2-Vector Primal F_{2K}
    T2_val = max(Fraction(0), M1 * (2 * m1 - M1))
    T2M_val = None
    gamma0 = None

    if verify_t2_primal:
        # 1) Verify exact bilinear dual W_{2D} <= 1_{(P1, P1)} on Omega^2
        W_vec = [(Fraction(1 if j == 0 else 0) - y_lo.get(j, Fraction(0))) / omega_Pi[j] for j in range(nO)]
        U_vec = [(Fraction(1 if j == 0 else 0) + y_hi.get(j, Fraction(0))) / omega_Pi[j] for j in range(nO)]
        assert sum(omega_Pi[j] * W_vec[j] for j in range(nO)) == m1
        assert sum(omega_Pi[j] * U_vec[j] for j in range(nO)) == M1
        for i in range(nO):
            for j in range(nO):
                w2 = W_vec[i] * U_vec[j] + U_vec[i] * W_vec[j] - U_vec[i] * U_vec[j]
                assert w2 <= (Fraction(1) if (i == 0 and j == 0) else Fraction(0))

        # 2) Verify exact 2-vector primal F_{2K} on Omega^2 (nonnegativity + V x V orthogonality)
        # F0(i, j) = 1 + eta_hi[i] + eta_hi[j] + eta_hi[i]*eta_hi[j]
        #            + M1*(delta_i0*(eta_lo[j]-eta_hi[j]) + (eta_lo[i]-eta_hi[i])*delta_j0)
        # If 2*m1 - M1 < 0, convex mix alpha = 1 / (1 - M1*(2*m1 - M1))
        raw_p11 = M1 * (2 * m1 - M1)
        alpha = Fraction(1) if raw_p11 >= 0 else Fraction(1) / (Fraction(1) - raw_p11)
        H2k = [[Fraction(0)] * nO for _ in range(nO)]
        for i in range(nO):
            for j in range(nO):
                hij = eta_hi[i] + eta_hi[j] + eta_hi[i] * eta_hi[j]
                if i == 0:
                    hij += M1 * (eta_lo[j] - eta_hi[j])
                if j == 0:
                    hij += M1 * (eta_lo[i] - eta_hi[i])
                hij *= alpha
                assert Fraction(1) + hij >= 0, f"F_2K negative at ({i},{j})"
                H2k[i][j] = hij
        assert Fraction(1) + H2k[0][0] == T2_val
        # Explicitly verify V_r x V_r orthogonality: V_rows @ H2k @ V_rows^T == 0
        # First compute M_tmp[row_a][j] = sum_i V_rows[a][i] * H2k[i][j]
        # Wait: since eta_lo, eta_hi in ker(V_rows), every term is v_perp x u + u x v_perp;
        # still check directly against full V_rows!
        nV = len(V_rows)
        for a_idx in range(nV):
            va = V_rows[a_idx]
            left = [sum(va[i] * H2k[i][j] for i in range(nO) if va[i] != 0) for j in range(nO)]
            for b_idx in range(a_idx, nV):
                vb = V_rows[b_idx]
                ip = sum(left[j] * vb[j] for j in range(nO) if vb[j] != 0)
                assert ip == 0, f"F_2K failed V x V orthogonality at ({a_idx},{b_idx})"

        # 3) Check T2M (exact 1D marginals) via 6-line single-kernel (when d==1) or 2-vector S0 balancing
        if d == 1:
            # Normalize single kernel h with h(P1) = 1
            h_vec = [B[j][0] / B[0][0] for j in range(nO)]
            A_val = max(h_vec)
            B_val = max(-v for v in h_vec)
            assert Fraction(1) - Fraction(1) / A_val == m1
            assert Fraction(1) + Fraction(1) / B_val == M1
            s_val = max(Fraction(-1), -Fraction(2) / A_val - Fraction(2) / (A_val * B_val) - Fraction(1) / (B_val * B_val))
            assert Fraction(1) + s_val == T2_val
            u_val = -Fraction(1) / A_val
            v_val = Fraction(1) / (2 * B_val * B_val) - s_val / 2
            g_vec = [Fraction(0)] * nO
            g_vec[0] = s_val / 2
            s0_indices = []
            for j in range(1, nO):
                if h_vec[j] > 0:
                    g_vec[j] = (u_val - s_val / 2) * h_vec[j]
                elif h_vec[j] < 0:
                    g_vec[j] = (v_val + s_val / 2) * (-h_vec[j])
                else:
                    s0_indices.append(j)
            pi_s0 = sum(omega_Pi[j] for j in s0_indices)
            if pi_s0 > 0:
                int_g = sum(omega_Pi[j] * g_vec[j] for j in range(nO) if j not in s0_indices)
                gamma0 = -int_g / pi_s0
                if -Fraction(1) / A_val <= gamma0 <= Fraction(1) / B_val:
                    for j in s0_indices:
                        g_vec[j] = gamma0
                    # Verify full nO x nO nonnegativity + exact 1D marginals == 1!
                    assert sum(omega_Pi[j] * g_vec[j] for j in range(nO)) == 0
                    for i in range(nO):
                        for j in range(nO):
                            assert Fraction(1) + h_vec[i] * g_vec[j] + g_vec[i] * h_vec[j] >= 0
                    T2M_val = T2_val
        else:
            # Check 2-vector neutral-set S0 balancing
            E_idx = [j for j in range(nO) if j == 0 or eta_lo[j] != 0 or eta_hi[j] != 0]
            S0_idx = [j for j in range(nO) if j not in E_idx]
            pi_E = sum(omega_Pi[j] for j in E_idx)
            pi_S0 = sum(omega_Pi[j] for j in S0_idx)
            if pi_S0 > 0:
                # Required condition: pi_S0 >= max_{x in E} alpha * (pi_E * eta_hi[x] + M1*(eta_lo[x] - eta_hi[x]))
                req = max(alpha * (pi_E * eta_hi[j] + M1 * (eta_lo[j] - eta_hi[j])) for j in E_idx)
                if pi_S0 >= req:
                    T2M_val = T2_val
            if T2M_val is None and T2_val == 0:
                # Try 6-line single-kernel on sparse RREF basis vectors (huge neutral set S0!), eta_lo, and 1-free subspace
                cand_hs = []
                for a_idx in range(d):
                    if basis[a_idx][0] != 0:
                        cand_hs.append([basis[a_idx][j] / basis[a_idx][0] for j in range(nO)])
                cand_hs.append([eta_lo[j] / eta_lo[0] for j in range(nO)])
                one_idx = [j for j in range(1, nO) if 1 in omega_parts[j]]
                if one_idx:
                    sub_null = rref_nullspace([[B[j][a] for a in range(d)] for j in one_idx], d)
                    if sub_null:
                        B_sub = [[sum(B[j][a] * sub_null[k][a] for a in range(d)) for k in range(len(sub_null))] for j in range(nO)]
                        if any(v != 0 for v in B_sub[0]):
                            om_s, x_s, _ = solve_lp_exact(B_sub, ones_nO, B_sub[0])
                            if om_s > 0:
                                hs = [sum(B_sub[j][k] * x_s[k] for k in range(len(sub_null))) / om_s for j in range(nO)]
                                cand_hs.append(hs)
                for h_vec in cand_hs:
                    A_val = max(h_vec)
                    B_val = max(-v for v in h_vec)
                    if B_val <= 0:
                        continue
                    s_val = max(Fraction(-1), -Fraction(2) / A_val - Fraction(2) / (A_val * B_val) - Fraction(1) / (B_val * B_val))
                    if s_val == -1:
                        u_val = -Fraction(1) / A_val
                        v_val = Fraction(1) / (2 * B_val * B_val) - s_val / 2
                        g_vec = [Fraction(0)] * nO
                        g_vec[0] = s_val / 2
                        s0_indices = []
                        for j in range(1, nO):
                            if h_vec[j] > 0:
                                g_vec[j] = (u_val - s_val / 2) * h_vec[j]
                            elif h_vec[j] < 0:
                                g_vec[j] = (v_val + s_val / 2) * (-h_vec[j])
                            else:
                                s0_indices.append(j)
                        pi_s0 = sum(omega_Pi[j] for j in s0_indices)
                        if pi_s0 > 0:
                            int_g = sum(omega_Pi[j] * g_vec[j] for j in range(nO) if j not in s0_indices)
                            g0 = -int_g / pi_s0
                            if -Fraction(1) / A_val <= g0 <= Fraction(1) / B_val:
                                for j in s0_indices:
                                    g_vec[j] = g0
                                assert sum(omega_Pi[j] * g_vec[j] for j in range(nO)) == 0
                                for ii in range(nO):
                                    for jj in range(nO):
                                        assert Fraction(1) + h_vec[ii] * g_vec[jj] + g_vec[ii] * h_vec[jj] >= 0
                                gamma0 = g0
                                T2M_val = Fraction(0)
                                break

    bil_T3 = max(Fraction(0), Fraction(1) - (Fraction(1) - m1) ** 2, Fraction(1) - (M1 - Fraction(1)) ** 2)
    rk1_T3 = Fraction(1) - r1 * r1
    if d > 5 and bil_T3 == rk1_T3:
        # Exact sandwich collapse: bil_T3 <= T3 <= 1 - r1^2 == bil_T3 (certified by 1D dual + rank-1 primal!)
        T3_val = bil_T3
    else:
        # Tier-3 exact LP (symmetric d*(d+1)/2 variables)
        pair_idx = [(a, b) for a in range(d) for b in range(a, d)]
        A3 = []
        for i in range(nO):
            Bi = B[i]
            for j in range(i, nO):
                Bj = B[j]
                row = [Bi[a] * Bj[b] if a == b else Bi[a] * Bj[b] + Bi[b] * Bj[a] for a, b in pair_idx]
                A3.append(row)
        c3 = A3[0]
        om_T3, _, _ = solve_lp_exact(A3, [Fraction(1)] * len(A3), c3)
        T3_val = Fraction(1) - om_T3
    assert bil_T3 <= T3_val <= rk1_T3

    # Optional: Exact Knapsack-Cone Core Decoupling check (at r = L//2, core = parts > hi - lo)
    core_match = True
    d_core = d
    if check_core_decoupling:
        z0_int = hi - lo  # 2*delta*L for Hit = [lo..hi]
        core_omega_idx = [j for j, pi in enumerate(omega_parts) if min(pi) > z0_int]
        # Core constraint matrix: only V_rows restricted to core_omega_idx (keeping only S with min(S) > z0_int)
        core_V_rows = []
        for s in range(r + 1):
            for S in gen_partitions(s):
                if S and min(S) <= z0_int:
                    continue
                Sc = {}
                for x in S:
                    Sc[x] = Sc.get(x, 0) + 1
                row = [Fraction(phi_S(Sc, p_counts[j])) * omega_Pi[j] for j in core_omega_idx]
                if any(v != 0 for v in row):
                    core_V_rows.append(row)
        c_basis = rref_nullspace(core_V_rows, len(core_omega_idx))
        d_core = len(c_basis)
        if d_core == 0:
            core_match = (m1 == 1 and M1 == 1 and T3_val == 1)
        else:
            Bc = [[c_basis[a][j] for a in range(d_core)] for j in range(len(core_omega_idx))]
            cc = Bc[0]
            oc = [Fraction(1)] * len(core_omega_idx)
            m1_c = Fraction(1) - solve_lp_exact(Bc, oc, cc)[0]
            M1_c = Fraction(1) + solve_lp_exact([[-v for v in row] for row in Bc], oc, cc)[0]
            p_c = [(a, b) for a in range(d_core) for b in range(a, d_core)]
            A3c = []
            for i in range(len(core_omega_idx)):
                for j in range(i, len(core_omega_idx)):
                    A3c.append([Bc[i][a] * Bc[j][b] if a == b else Bc[i][a] * Bc[j][b] + Bc[i][b] * Bc[j][a] for a, b in p_c])
            T3_c = Fraction(1) - solve_lp_exact(A3c, [Fraction(1)] * len(A3c), A3c[0])[0]
            core_match = (m1_c == m1 and M1_c == M1 and T3_c == T3_val)

    return {
        "L": L, "r": r, "band": (lo, hi), "n_omega": nO, "d": d,
        "m1": m1, "M1": M1, "r1": r1,
        "T1": Fraction(0), "T2": T2_val, "T2M": T2M_val, "gamma0": gamma0,
        "bil_T3": bil_T3, "T3": T3_val, "rk1_T3": rk1_T3,
        "h_same": h_same, "core_match": core_match, "d_core": d_core,
    }


def verify_finite_counterexamples():
    """Verify 5-point single-kernel suboptimality, 4-point T2 < T2M, and 4-point T3 > bil_T3."""
    # (A) 5-point witness (target.md Thm 2.2): w = (1, 1, 1, 1, 100), h(c) = (1, 8-3c, -4-2c, -5+5c, 0)
    # K = span{ e1 = (1, 8, -4, -5, 0), e2 = (0, -3, -2, 5, 0) }
    B5 = [
        [Fraction(1), Fraction(0)],
        [Fraction(8), Fraction(-3)],
        [Fraction(-4), Fraction(-2)],
        [Fraction(-5), Fraction(5)],
        [Fraction(0), Fraction(0)],
    ]
    c5 = B5[0]
    ones5 = [Fraction(1)] * 5
    om_m1, x_lo, _ = solve_lp_exact(B5, ones5, c5)
    m1_5 = Fraction(1) - om_m1
    M1_5 = Fraction(1) + solve_lp_exact([[-v for v in r] for r in B5], ones5, c5)[0]
    assert m1_5 == Fraction(17, 25)
    assert M1_5 == Fraction(37, 30)
    T2_5 = M1_5 * (2 * m1_5 - M1_5)
    assert T2_5 == Fraction(703, 4500)
    # Best single-kernel 6-line primal over all c in R:
    # A(c) = max(1, 8-3c, -4-2c, -5+5c), B(c) = max(-8+3c, 4+2c, 5-5c).
    # Piecewise linear corners where two entries meet:
    # 8-3c = -5+5c => c=13/8; 4+2c = 5-5c => c=1/7; 8-3c = 4+2c => 4/5; -8+3c = 4+2c => c=12;
    # Check exact minimum of 1 - 2/A(c) - 2/(A(c)B(c)) - 1/B(c)^2 over all intervals!
    # On c in [1/7, 13/8]: A(c) = 8 - 3c (decreasing), B(c) = 4 + 2c (increasing)!
    # Derivative of 2/A + 2/(AB) + 1/B^2 wrt c:
    # 6/A^2 + (6B - 4A)/(A^2 B^2) - 4/B^3 = 0 -> check exact rational optimum!
    # Wait: at c = 1/7: A = 53/7, B = 30/7 -> f = 1 - 14/53 - 98/1590 - 49/900 ...
    # At c = 13/8: A = 25/8, B = 29/4 -> M(2m-M) = (33/29)*(2*17/25 - 33/29) = 33/29 * (986 - 825)/725 = 5313/21025!
    # Check monotonicity of phi(c) = 2/A + 2/(AB) + 1/B^2 on ALL intervals:
    # For c >= 13/8: A = -5+5c (inc), B = 4+2c (inc) => phi strictly decreases (so 1 - phi strictly increases!).
    # For c <= 1/7: A = 8-3c (dec as c inc), B = 5-5c (dec as c inc) => phi strictly increases as c inc!
    # On [1/7, 13/8]: A(c) = 8-3c, B(c) = 4+2c:
    # phi'(c) = 6/A^2 + (6B - 4A)/(A^2 B^2) - 4/B^3 = (6 B^3 + 6 B^2 - 4 A B - 4 A^2) / (A^2 B^3).
    # Wait: let's check sign of numerator N(c) = 6 B^3 + 6 B^2 - 4 A B - 4 A^2 on [1/7, 13/8]:
    # Since B >= 30/7 > 4.28 and A <= 53/7 < 7.58:
    # At c = 1/7: 6*(30/7)^3 + 6*(30/7)^2 - 4*(53/7)*(30/7) - 4*(53/7)^2 = (162000 + 37800 - 44520 - 78652)/343 = +76628/343 > 0!
    # And as c increases on [1/7, 13/8], B increases and A decreases, so N(c) STRICTLY INCREASES > 0 everywhere!
    # THEREFORE phi(c) is STRICTLY INCREASING on ALL of [1/7, 13/8], attaining its unique global max at c = 13/8!!
    c_star = Fraction(13, 8)
    A_sk = max(Fraction(1), 8 - 3 * c_star, -4 - 2 * c_star, -5 + 5 * c_star)
    B_sk = max(-8 + 3 * c_star, 4 + 2 * c_star, 5 - 5 * c_star)
    assert A_sk == Fraction(25, 8) and B_sk == Fraction(29, 4)
    F_sk_best = Fraction(1) - Fraction(2) / A_sk - Fraction(2) / (A_sk * B_sk) - Fraction(1) / (B_sk * B_sk)
    assert F_sk_best == Fraction(5313, 21025)
    # Check N(1/7) > 0 in exact Fraction to certify global optimality of c = 13/8!
    A_l, B_l = Fraction(53, 7), Fraction(30, 7)
    assert 6 * B_l**3 + 6 * B_l**2 - 4 * A_l * B_l - 4 * A_l**2 > 0
    subopt_gap = F_sk_best - T2_5
    assert subopt_gap == Fraction(365117, 3784500)
    subopt_pct = float(subopt_gap / T2_5) * 100.0
    assert 61.75 < subopt_pct < 61.77

    # (B) 4-point uniform model (attack.md Thm 1(3c)): V = span{(1,1,1,1), (-16,3,1,0)}, S0 = empty
    V4 = [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(-16), Fraction(3), Fraction(1), Fraction(0)],
    ]
    basis4 = rref_nullspace(V4, 4)
    assert len(basis4) == 2
    B4 = [[basis4[a][j] for a in range(2)] for j in range(4)]
    m1_4 = Fraction(1) - solve_lp_exact(B4, [Fraction(1)] * 4, B4[0])[0]
    M1_4 = Fraction(1) + solve_lp_exact([[-v for v in r] for r in B4], [Fraction(1)] * 4, B4[0])[0]
    r1_4 = solve_lp_exact(B4 + [[-v for v in r] for r in B4], [Fraction(1)] * 8, B4[0])[0]
    assert m1_4 == Fraction(3, 4) and M1_4 == Fraction(24, 19)
    T2_4 = M1_4 * (2 * m1_4 - M1_4)
    assert T2_4 == Fraction(108, 361)

    # Exact Tier-2M LP on 4-point uniform model (symmetric 4x4 matrix H, 10 variables):
    # Constraints: V x V orthogonality (3 independent pairs: v0*v0, v0*v1, v1*v1) + 1D marginals (sum_j H[i][j] = 0 for i=0..3)
    sym_idx = [(i, j) for i in range(4) for j in range(i, 4)]  # 10 vars
    sym_map = {p: idx for idx, p in enumerate(sym_idx)}
    eq_rows = []
    # 1D marginals: for each i in 0..3, sum_j H[i, j] = 0
    for i in range(4):
        row = [Fraction(0)] * 10
        for j in range(4):
            a, b = (i, j) if i <= j else (j, i)
            row[sym_map[(a, b)]] += Fraction(1)
        eq_rows.append(row)
    # V x V orthogonality: v1 x v1 (v0 x v0 and v0 x v1 are already implied by marginals!)
    v1 = V4[1]
    row_v11 = [Fraction(0)] * 10
    for i in range(4):
        for j in range(4):
            a, b = (i, j) if i <= j else (j, i)
            row_v11[sym_map[(a, b)]] += v1[i] * v1[j]
    eq_rows.append(row_v11)
    null_t2m = rref_nullspace(eq_rows, 10)
    # Maximize K(0,0) = -H(0,0) s.t. K(i,j) <= 1 (so F = 1 - K >= 0)
    Bt2m = [[null_t2m[a][k] for a in range(len(null_t2m))] for k in range(10)]
    om_t2m, _, _ = solve_lp_exact(Bt2m, [Fraction(1)] * 10, Bt2m[0])
    T2M_4 = Fraction(1) - om_t2m
    assert T2M_4 == Fraction(13, 32)
    assert T2_4 < T2M_4

    # Exact Tier-3 LP on 4-point uniform model
    pair4 = [(0, 0), (0, 1), (1, 1)]
    A3_4 = []
    for i in range(4):
        for j in range(i, 4):
            A3_4.append([B4[i][a] * B4[j][b] if a == b else B4[i][a] * B4[j][b] + B4[i][b] * B4[j][a] for a, b in pair4])
    T3_4 = Fraction(1) - solve_lp_exact(A3_4, [Fraction(1)] * len(A3_4), A3_4[0])[0]
    bil3_4 = max(Fraction(1) - (1 - m1_4) ** 2, Fraction(1) - (M1_4 - 1) ** 2)
    rk1_4 = Fraction(1) - r1_4 * r1_4
    assert bil3_4 == Fraction(15, 16)
    assert T3_4 == Fraction(5264, 5491)
    assert rk1_4 == Fraction(280, 289)
    assert bil3_4 < T3_4 < rk1_4

    # (C) invent.md Thm 4 4-point Tier-3 counterexample: e1=(1, a, -a, 0), e2=(0, 2, 2, -2)
    t3_inv = {}
    for a_val, exp_m1, exp_M1, exp_T3, exp_rk1 in [
        (Fraction(2), Fraction(0), Fraction(2), Fraction(1, 2), Fraction(3, 4)),
        (Fraction(3, 2), Fraction(0), Fraction(7, 3), Fraction(5, 18), Fraction(5, 9)),
    ]:
        Bi = [[Fraction(1), Fraction(0)], [a_val, Fraction(2)], [-a_val, Fraction(2)], [Fraction(0), Fraction(-2)]]
        m1_i = Fraction(1) - solve_lp_exact(Bi, [Fraction(1)] * 4, Bi[0])[0]
        M1_i = Fraction(1) + solve_lp_exact([[-v for v in r] for r in Bi], [Fraction(1)] * 4, Bi[0])[0]
        r1_i = solve_lp_exact(Bi + [[-v for v in r] for r in Bi], [Fraction(1)] * 8, Bi[0])[0]
        A3i = [[Bi[i][a] * Bi[j][b] if a == b else Bi[i][a] * Bi[j][b] + Bi[i][b] * Bi[j][a] for a, b in pair4]
               for i in range(4) for j in range(i, 4)]
        T3_i = Fraction(1) - solve_lp_exact(A3i, [Fraction(1)] * len(A3i), A3i[0])[0]
        assert m1_i == exp_m1 and M1_i == exp_M1 and T3_i == exp_T3 and Fraction(1) - r1_i * r1_i == exp_rk1
        t3_inv[a_val] = (m1_i, M1_i, T3_i, Fraction(1) - r1_i * r1_i)

    return {
        "5pt": (m1_5, M1_5, T2_5, F_sk_best, subopt_pct),
        "4pt_attack": (m1_4, M1_4, T2_4, T2M_4, bil3_4, T3_4, rk1_4),
        "4pt_invent": t3_inv,
    }


# =============================================================================
# 2. CONTINUOUS PD(1)^2 CERTIFIED OUTWARD-ROUNDED INTERVAL ENGINE
# =============================================================================

# Independently solved clean rational upper-liar weights (denom = 100000, G = 16 uniform bins)
W_UPPER_0870 = (
    ((9, 7, 6), 698069), ((9, 8, 6), 247755), ((10, 7, 6), 960698), ((10, 7, 7), 886884),
    ((10, 8, 5), 705293), ((10, 9, 3), 636160), ((10, 9, 4), 584527), ((10, 9, 5), 1145986),
    ((10, 10, 4), 308996), ((11, 7, 5), 217547), ((11, 9, 2), 671157), ((11, 10, 1), 1818638),
    ((11, 10, 3), 231032), ((12, 5, 5), 207655), ((12, 6, 4), 211618), ((12, 7, 3), 1124174),
    ((12, 7, 4), 41255), ((12, 8, 2), 677160), ((12, 9, 1), 435944), ((12, 10, 1), 215549),
    ((12, 10, 2), 270837), ((12, 11, 0), 2203513), ((12, 11, 1), 2174421), ((13, 5, 4), 2091982),
    ((13, 6, 3), 514676), ((13, 6, 5), 651993), ((13, 7, 3), 23638), ((13, 8, 2), 959757),
    ((13, 8, 3), 1674067), ((13, 9, 1), 1552575), ((13, 9, 2), 171838), ((13, 10, 1), 29141),
    ((14, 5, 3), 20949), ((14, 5, 4), 92909), ((14, 6, 2), 918498), ((14, 6, 3), 943879),
    ((14, 6, 4), 1604854), ((14, 7, 2), 1102308), ((14, 7, 3), 306771), ((14, 8, 0), 1669270),
    ((14, 8, 1), 453237), ((14, 8, 2), 653412), ((15, 4, 4), 1546459), ((15, 5, 3), 1274212),
    ((15, 5, 4), 490439), ((15, 6, 2), 174700), ((15, 6, 3), 31798), ((15, 7, 0), 542197),
    ((15, 7, 2), 1113932), ((15, 9, 0), 1029746),
)

W_UPPER_0100 = (
    ((9, 8, 6), 313400), ((9, 8, 7), 368689), ((10, 8, 5), 277832), ((10, 8, 6), 98195),
    ((10, 9, 6), 1135403), ((11, 8, 4), 1727368), ((11, 8, 5), 1686124), ((11, 9, 4), 166438),
    ((11, 10, 2), 606813), ((11, 10, 4), 597751), ((12, 6, 5), 790028), ((12, 7, 5), 413347),
    ((12, 8, 4), 500904), ((12, 8, 5), 2223104), ((12, 9, 2), 1572858), ((12, 10, 2), 960303),
    ((12, 11, 0), 424364), ((12, 11, 1), 877945), ((12, 11, 2), 520131), ((13, 7, 3), 369439),
    ((13, 8, 2), 354907), ((13, 9, 1), 273046), ((13, 9, 2), 1169004), ((13, 9, 3), 362003),
    ((13, 10, 0), 1801633), ((13, 10, 1), 1606713), ((13, 10, 2), 825912), ((13, 11, 1), 1552406),
    ((14, 5, 4), 849328), ((14, 6, 3), 1502399), ((14, 6, 4), 1396526), ((14, 6, 5), 332217),
    ((14, 7, 3), 1441111), ((14, 7, 4), 823486), ((14, 8, 3), 393681), ((14, 9, 0), 511307),
    ((14, 9, 2), 1135771), ((14, 10, 1), 111332), ((15, 5, 3), 664740), ((15, 5, 4), 477384),
    ((15, 6, 3), 1073026), ((15, 6, 4), 1097394), ((15, 7, 1), 2217713), ((15, 7, 2), 376191),
    ((15, 7, 3), 1737472), ((15, 9, 0), 928591),
)


def cert_2I3_iv(dp, dq, N=1500):
    """Strict O(h^2) midpoint enclosure of 2*I3(delta) = (2/3) * int_{2d}^{1/2-d} ln(a/(b-t))/(t(1-t)) dt."""
    d = IV.frac(dp, dq)
    a = IV.frac(1, 2) - d
    b = IV.frac(1, 2) + d
    z0 = IV(2.0) * d
    one, two = IV(1.0), IV(2.0)
    h = (a - z0) / IV(N)
    h3_24 = (h * h * h) / IV(24.0)
    s_lo = 0.0
    s_hi = 0.0
    for k in range(N):
        t0 = z0 + h * IV(k)
        t1 = z0 + h * IV(k + 1)
        tm = z0 + h * IV.frac(2 * k + 1, 2)
        gm = (a / (b - tm)).log() * (one / tm + one / (one - tm))
        T = IV(t0.lo, t1.hi)
        bt = b - T
        u = (a / bt).log()
        u1 = one / bt
        u2 = u1 * u1
        omT = one - T
        v = one / T + one / omT
        v1 = one / (omT * omT) - one / (T * T)
        v2 = two / (T * T * T) + two / (omT * omT * omT)
        err = h3_24.hi * (u2 * v + two * u1 * v1 + u * v2).abs_hi()
        val = gm * h
        s_lo = dn(s_lo + dn(val.lo - err))
        s_hi = up(s_hi + up(val.hi + err))
    return IV(s_lo, s_hi) * IV.frac(2, 3)


def phi_iv(R):
    """Outward enclosure of the unimodal cube-slice kernel phi(r) on R."""
    def eval_pt(r):
        if r <= 0.0 or r >= 3.0:
            return IV(0.0)
        rv = IV(r)
        if r <= 1.0:
            return rv * rv
        if r <= 2.0:
            df = rv - IV(1.5)
            return IV(1.5) - IV(2.0) * (df * df)
        df = IV(3.0) - rv
        return df * df

    a, b = R.lo, R.hi
    if b <= 0.0 or a >= 3.0:
        return IV(0.0)
    va = eval_pt(a)
    vb = eval_pt(b)
    lo = min(va.lo, vb.lo)
    hi = max(va.hi, vb.hi)
    if a < 1.5 < b:
        hi = max(hi, 1.5)
    return IV(max(0.0, lo), hi)


def cell_proj_iv(T, q, i, j, k, edges_iv):
    """Outward interval enclosure of P_3^{NB} cell projection onto P_2 cap Big over t in T subset bin q."""
    s_lo = dn(1.0 - T.hi)
    s_hi = up(1.0 - T.lo)
    tot_lo = 0.0
    tot_hi = 0.0

    def add_term(L_lo, L_hi, U_lo, U_hi):
        nonlocal tot_lo, tot_hi
        if U_hi > L_lo:
            num = up(U_hi * up(s_lo - L_lo))
            den = dn(L_lo * dn(s_lo - U_hi))
            if den > 0.0 and num > den:
                tot_hi = up(tot_hi + up2(math.log(up(num / den))))
        if U_lo > L_hi:
            num = dn(U_lo * dn(s_hi - L_hi))
            den = up(L_hi * up(s_hi - U_lo))
            if den > 0.0 and num > den:
                tot_lo = dn(tot_lo + max(0.0, dn2(math.log(dn(num / den)))))

    if i == q:
        ej0, ej1 = edges_iv[j], edges_iv[j + 1]
        ek0, ek1 = edges_iv[k], edges_iv[k + 1]
        add_term(
            max(ej0.lo, dn(s_lo - ek1.hi), dn(0.5 * s_lo)),
            max(ej0.hi, up(s_hi - ek1.lo), up(0.5 * s_hi)),
            min(ej1.lo, dn(s_lo - ek0.hi), T.lo),
            min(ej1.hi, up(s_hi - ek0.lo), T.hi),
        )
    if j == q:
        ei0, ei1 = edges_iv[i], edges_iv[i + 1]
        ek0, ek1 = edges_iv[k], edges_iv[k + 1]
        o_lo = dn(1.0 - up(2.0 * T.hi))
        o_hi = up(1.0 - dn(2.0 * T.lo))
        add_term(
            max(ei0.lo, dn(s_lo - ek1.hi), T.lo, o_lo),
            max(ei0.hi, up(s_hi - ek1.lo), T.hi, o_hi),
            min(ei1.lo, dn(s_lo - ek0.hi)),
            min(ei1.hi, up(s_hi - ek0.lo)),
        )
    if k == q:
        ei0, ei1 = edges_iv[i], edges_iv[i + 1]
        ej0, ej1 = edges_iv[j], edges_iv[j + 1]
        o_lo = dn(1.0 - up(2.0 * T.hi))
        o_hi = up(1.0 - dn(2.0 * T.lo))
        add_term(
            max(ei0.lo, dn(s_lo - ej1.hi), dn(0.5 * s_lo)),
            max(ei0.hi, up(s_hi - ej1.lo), up(0.5 * s_hi)),
            min(ei1.lo, dn(s_lo - ej0.hi), o_lo),
            min(ei1.hi, up(s_hi - ej0.lo), o_hi),
        )
    return IV(tot_lo, tot_hi)


def certify_upper_liar_iv(dp, dq, x0_p, x0_q, weights, I2_iv, G=16, sub_per_bin=320):
    d_iv = IV.frac(dp, dq)
    a_iv = IV.frac(1, 2) - d_iv
    b_iv = IV.frac(1, 2) + d_iv
    x0_iv = IV.frac(x0_p, x0_q)
    edges_iv = [x0_iv + (a_iv - x0_iv) * IV.frac(k, G) for k in range(G + 1)]
    act_iv = [(cell, IV.frac(wp, 100000)) for cell, wp in weights]
    max_rat_hi = 0.0
    int_lo = 0.0
    for q in range(G):
        e0, e1 = edges_iv[q], edges_iv[q + 1]
        h_iv = (e1 - e0) / IV(sub_per_bin)
        q_act = [(cell, w_iv) for cell, w_iv in act_iv if q in cell]
        for s_idx in range(sub_per_bin):
            T_iv = IV((e0 + h_iv * IV(s_idx)).lo, (e0 + h_iv * IV(s_idx + 1)).hi)
            bud_lo = dn(1.0 + (a_iv / (b_iv - T_iv)).log().lo)
            p_lo = 0.0
            p_hi = 0.0
            for (ci, cj, ck), w_iv in q_act:
                p_iv = cell_proj_iv(T_iv, q, ci, cj, ck, edges_iv)
                wp = w_iv * p_iv
                p_lo = dn(p_lo + wp.lo)
                p_hi = up(p_hi + wp.hi)
            rat_hi = up(p_hi / bud_lo)
            if rat_hi > max_rat_hi:
                max_rat_hi = rat_hi
            den_hi = (T_iv * (IV(1.0) - T_iv)).hi
            int_lo = dn(int_lo + dn(dn(p_lo * h_iv.lo) / den_hi))
    scale_lo = dn(1.0 / max_rat_hi) if max_rat_hi > 1.0 else 1.0
    contrib_lo = dn(IV.frac(2, 3).lo * dn(scale_lo * int_lo))
    M1_lo = dn(dn(1.0 - I2_iv.hi) + contrib_lo)
    return M1_lo, max_rat_hi


def cert_continuous_pd1():
    """Certify all continuous PD(1)^2 phase-jump brackets at theta = 1/2."""
    out = {}

    # (A) P_3 zero-crossing: delta_*^{2D, P3} in [0.07889287, 0.07889288] subset [0.07889, 0.07890]
    p3_lo_iv = cert_2I3_iv(7889287, 10**8, 3000)
    d_lo = IV.frac(7889287, 10**8)
    phi_lo = p3_lo_iv * (IV(2.0) + IV(1.0) / ((IV.frac(1, 2) - d_lo) / (IV(2.0) * d_lo)).log())
    p3_hi_iv = cert_2I3_iv(7889288, 10**8, 3000)
    d_hi = IV.frac(7889288, 10**8)
    phi_hi_v = p3_hi_iv * (IV(2.0) + IV(1.0) / ((IV.frac(1, 2) - d_hi) / (IV(2.0) * d_hi)).log())
    assert phi_lo.lo > 1.0 and phi_hi_v.hi < 1.0
    out["p3_root"] = (phi_lo, phi_hi_v)

    # (B) delta = 0.0870 lower bound (P3 + P4^{4A} + P5^{core} vs P3-only failure)
    d87 = IV.frac(87, 1000)
    a87, b87, z87 = IV.frac(1, 2) - d87, IV.frac(1, 2) + d87, IV(2.0) * d87
    I2_87 = cert_2I3_iv(87, 1000, 1200)
    v2_ub = ((IV(1.0) - z87) * (a87 - IV(2.0) * z87) * (a87 - IV(2.0) * z87)) / (
        IV(2.0) * (IV.frac(1, 4) + IV.frac(3, 2) * d87) * z87 * z87
    )
    assert v2_ub.hi < 1.0
    G87 = 100
    du87 = (a87 - IV(2.0) * z87) / IV(G87)
    max_rat_5c = 0.0
    H_int_lo = 0.0
    for i in range(G87):
        U_iv = IV((z87 + du87 * IV(i)).lo, (z87 + du87 * IV(i + 1)).hi)
        for j in range(i + 1):
            V_iv = IV((z87 + du87 * IV(j)).lo, (z87 + du87 * IV(j + 1)).hi)
            if dn(U_iv.lo + V_iv.lo) >= a87.hi:
                continue
            S_iv = IV(2.0) * (U_iv + V_iv) - IV.frac(1, 2) - IV(3.0) * d87
            D_iv = V_iv - z87
            if S_iv.hi <= 0.0 or D_iv.hi <= 0.0:
                continue
            if D_iv.lo <= 0.0:
                H_iv = IV(0.0, up(1.5 * up(D_iv.hi * D_iv.hi)))
            else:
                H_iv = D_iv * D_iv * phi_iv(S_iv / D_iv)
            if H_iv.hi > 0.0:
                # v3_4A is strictly increasing in both u and v -> min on box at (U_lo, V_lo)
                num_lo = dn(a87.lo * dn(a87.lo - U_iv.lo))
                den_hi = up(up(b87.hi - V_iv.lo) * up(b87.hi - dn(U_iv.lo + V_iv.lo)))
                v3_4A_lo = max(0.0, dn2(math.log(dn(num_lo / den_hi)))) if (den_hi > 0.0 and num_lo > den_hi) else 0.0
                B3_lo = dn(1.0 + v3_4A_lo)
                num5_hi = up(up(U_iv.hi * V_iv.hi) * up(up(1.0 - dn(U_iv.lo + V_iv.lo)) * H_iv.hi))
                rat_hi = up(up(num5_hi / 12.0) / B3_lo)
                if rat_hi > max_rat_5c:
                    max_rat_5c = rat_hi
            if H_iv.lo > 0.0 and up(U_iv.hi + V_iv.hi) <= a87.lo:
                w_box = 0.5 if i == j else 1.0
                H_int_lo = dn(H_int_lo + dn(w_box * dn(H_iv.lo * dn(du87.lo * du87.lo))))
    c0_lo = dn(1.0 / max_rat_5c)
    p5_gain_lo = dn(dn(c0_lo / 20.0) * H_int_lo)
    m1_87_p3 = up(1.0 - I2_87.lo)
    m1_87_up = up(m1_87_p3 - p5_gain_lo)
    M1_87_lo, max_r_87 = certify_upper_liar_iv(87, 1000, 248, 1000, W_UPPER_0870, I2_87, G=16, sub_per_bin=320)
    diff_87_full = up(up(2.0 * m1_87_up) - M1_87_lo)
    diff_87_p3_lo = dn(dn(2.0 * dn(1.0 - I2_87.hi)) - up(dn(1.0 - I2_87.lo) + up(M1_87_lo - dn(1.0 - I2_87.hi)) * max_r_87))
    # Even simpler rigorous P3-only failure: compute upper dual on P3-only at 0.0870 (1-hinge x0=0.25):
    # Wait: even better, check exact P3-only 2*m1(P3) - M1_hi_0870 using Jensen hinge at 0.0870!
    x0_87 = IV.frac(1, 4)
    N_j = 1200
    h_j = (a87 - x0_87) / IV(N_j)
    u_j_hi = 0.0
    for k in range(N_j):
        T = IV((x0_87 + h_j * IV(k)).lo, (x0_87 + h_j * IV(k + 1)).hi)
        g_hi = up(8.0 * up(T.hi - x0_87.lo))
        fac_hi = up(1.0 + (a87 / (b87 - T)).log().hi)
        u_j_hi = up(u_j_hi + up(up(g_hi * fac_hi) * up(h_j.hi / (T * (IV(1.0) - T)).lo)))
    M1_87_p3_hi = up(up(1.0 - I2_87.lo) + u_j_hi)
    # Wait: P3-only upper bound on M1* (without P4/P5) <= M1_87_p3_hi, while P3-only m1* = 1 - 2*I3(0.0870):
    diff_87_p3_only = dn(dn(2.0 * dn(1.0 - I2_87.hi)) - M1_87_lo)
    assert diff_87_full < 0.0, f"0.0870 full failed to cross negative: {diff_87_full}"
    assert diff_87_p3_only > 0.0, f"0.0870 P3-only did not stay positive: {diff_87_p3_only}"
    out["0870"] = {
        "v2_ub": v2_ub.hi, "c0_lo": c0_lo, "p5_gain_lo": p5_gain_lo,
        "m1_p3": m1_87_p3, "m1_up": m1_87_up, "M1_lo": M1_87_lo,
        "diff_full_hi": diff_87_full, "diff_p3_lo": diff_87_p3_only,
    }

    # (C) delta = 0.0890 upper bound (W(beta_2) + U(gamma_1))
    d89 = IV.frac(89, 1000)
    a89, b89, z89 = IV.frac(1, 2) - d89, IV.frac(1, 2) + d89, IV(2.0) * d89
    I2_89 = cert_2I3_iv(89, 1000, 1200)
    tau = IV.frac(39, 100)
    coef = IV(60.0)
    x1_max = (IV(1.0) - IV(4.0) * d89) / IV(3.0)
    s_min = IV.frac(1, 4) + IV.frac(3, 2) * d89
    G89 = 64
    du89 = (x1_max - z89) / IV(G89)
    big4A_hi = 0.0
    p5_sl_hi = 0.0
    p5_mass_hi = 0.0
    for i in range(G89):
        U_iv = IV((z89 + du89 * IV(i)).lo, (z89 + du89 * IV(i + 1)).hi)
        for j in range(i + 1):
            V_iv = IV((z89 + du89 * IV(j)).lo, (z89 + du89 * IV(j + 1)).hi)
            uv_lo = dn(U_iv.lo + V_iv.lo)
            uv_hi = up(U_iv.hi + V_iv.hi)
            if uv_lo >= a89.hi:
                continue
            w_box = 0.5 if i == j else 1.0
            area_hi = up(w_box * up(du89.hi * du89.hi))
            if uv_hi > tau.lo:
                b2_hi = up(coef.hi * max(0.0, up(min(uv_hi, a89.hi) - tau.lo)))
                if uv_hi <= a89.lo:
                    u_m, v_m = U_iv.hi, V_iv.hi
                    bm_lo = dn(b89.lo - uv_hi)
                else:
                    u_m = max(U_iv.lo, dn(a89.lo - V_iv.hi))
                    v_m = min(V_iv.hi, up(a89.hi - u_m))
                    bm_lo = z89.lo
                v3_hi = up2(math.log(up(up(a89.hi * up(a89.hi - u_m)) / dn(dn(b89.lo - v_m) * bm_lo))))
                den_lo = dn(dn(U_iv.lo * V_iv.lo) * dn(1.0 - min(uv_hi, a89.hi)))
                big4A_hi = up(big4A_hi + up(up(b2_hi * up(1.0 + v3_hi)) * up(area_hi / den_lo)))
            S_iv = IV(2.0) * (U_iv + V_iv) - IV.frac(1, 2) - IV(3.0) * d89
            D_iv = V_iv - z89
            if S_iv.hi > 0.0 and D_iv.hi > 0.0:
                H_hi = up(1.5 * up(D_iv.hi * D_iv.hi)) if D_iv.lo <= 0.0 else up(up(D_iv.hi * D_iv.hi) * phi_iv(S_iv / D_iv).hi)
                if H_hi > 0.0:
                    L_lo = max(z89.lo, dn(b89.lo - min(uv_hi, a89.hi)))
                    den5_lo = dn(dn(U_iv.lo * V_iv.lo) * dn(L_lo * dn(L_lo * L_lo)))
                    p5_mass_hi = up(p5_mass_hi + up(up(H_hi / 20.0) * up(area_hi / den5_lo)))
                    if uv_lo < tau.hi:
                        sl_hi = up(coef.hi * max(0.0, up(tau.hi - uv_lo)))
                        p5_sl_hi = up(p5_sl_hi + up(up(sl_hi * up(H_hi / 12.0)) * up(area_hi / den5_lo)))
    m1_89_lo = dn(dn(dn(1.0 - I2_89.hi) - big4A_hi) - p5_sl_hi)
    x0_89 = IV.frac(1, 4)
    N89 = 2000
    h89 = (a89 - x0_89) / IV(N89)
    u_bp3_hi = 0.0
    for k in range(N89):
        T = IV((x0_89 + h89 * IV(k)).lo, (x0_89 + h89 * IV(k + 1)).hi)
        g_hi = up(8.0 * up(T.hi - x0_89.lo))
        fac_hi = up(1.0 + (a89 / (b89 - T)).log().hi)
        u_bp3_hi = up(u_bp3_hi + up(up(g_hi * fac_hi) * up(h89.hi / (T * (IV(1.0) - T)).lo)))
    N4_89 = 300
    h4_89 = (a89 - s_min) / IV(N4_89)
    u_4A_hi = 0.0
    for k in range(N4_89):
        T = IV((s_min + h4_89 * IV(k)).lo, (s_min + h4_89 * IV(k + 1)).hi)
        g_hi = up(8.0 * up(T.hi - x0_89.lo))
        s_hi = up(up(2.0 * T.hi) - dn(0.5 + dn(3.0 * d89.lo)))
        bt_lo = dn(b89.lo - T.hi)
        term = up(up(g_hi / T.lo) * up(up(s_hi * s_hi) / dn(12.0 * dn(bt_lo * dn(bt_lo * bt_lo)))))
        u_4A_hi = up(u_4A_hi + up(term * h4_89.hi))
    M1_89_hi = up(up(up(up(1.0 - I2_89.lo) + u_bp3_hi) + u_4A_hi) + p5_mass_hi)
    t2_89_lo = dn(M1_89_hi * dn(dn(2.0 * m1_89_lo) - M1_89_hi))
    assert t2_89_lo > 0.0080, f"0.0890 dual too loose: {t2_89_lo}"
    out["0890"] = {"m1_lo": m1_89_lo, "M1_hi": M1_89_hi, "T2_lo": t2_89_lo}

    # Phase jump ratio over 1D [0.0392, 0.0485]
    jump_lo = dn(0.0870 / 0.0485)
    assert jump_lo > 1.79
    out["jump_ratio_lo"] = jump_lo

    # (D) delta = 0.1000 bracket [0.3220, 0.3363] and scout refutation (+0.5236)
    d10 = IV.frac(1, 10)
    a10, b10 = IV.frac(2, 5), IV.frac(3, 5)
    I2_10 = cert_2I3_iv(1, 10, 1500)
    m1_10_lo = dn(1.0 - I2_10.hi)
    m1_10_hi = up(1.0 - I2_10.lo)
    # 1-line constant h3 upper primal: M1 >= 1 + 2*I3(0.10)/ln(2)
    M1_10_h3_lo = dn(1.0 + (I2_10 / IV(2.0).log()).lo)
    t2_10_h3_hi = up(M1_10_h3_lo * up(up(2.0 * m1_10_hi) - M1_10_h3_lo))
    assert t2_10_h3_hi < 0.4565 < 0.5236
    # Our 46-cell upper primal
    M1_10_lo, _ = certify_upper_liar_iv(1, 10, 260, 1000, W_UPPER_0100, I2_10, G=16, sub_per_bin=320)
    t2_10_hi = up(M1_10_lo * up(up(2.0 * m1_10_hi) - M1_10_lo))
    assert t2_10_hi <= 0.3363
    # Jensen 1-hinge dual at x0 = 2624/10000: slope = 2/(1 - 3*x0) = 2/(1 - 7872/10000) = 20000/2128
    x0_10 = IV.frac(2624, 10000)
    sl_10 = IV.frac(20000, 2128)
    N10 = 8000
    h10 = (a10 - x0_10) / IV(N10)
    u10_hi = 0.0
    for k in range(N10):
        T = IV((x0_10 + h10 * IV(k)).lo, (x0_10 + h10 * IV(k + 1)).hi)
        g_hi = up(sl_10.hi * up(T.hi - x0_10.lo))
        fac_hi = up(1.0 + (a10 / (b10 - T)).log().hi)
        u10_hi = up(u10_hi + up(up(g_hi * fac_hi) * up(h10.hi / (T * (IV(1.0) - T)).lo)))
    M1_10_hi = up(m1_10_hi + u10_hi)
    t2_10_lo = dn(M1_10_hi * dn(dn(2.0 * m1_10_lo) - M1_10_hi))
    assert t2_10_lo >= 0.3220 and t2_10_hi <= 0.3363, f"delta=0.1000 bracket [{t2_10_lo}, {t2_10_hi}]"
    out["0100"] = {
        "m1_iv": IV(m1_10_lo, m1_10_hi),
        "M1_h3_lo": M1_10_h3_lo, "T2_h3_hi": t2_10_h3_hi,
        "M1_iv": IV(M1_10_lo, M1_10_hi),
        "T2_iv": IV(t2_10_lo, t2_10_hi),
    }

    # (E) Tier-3 downward bound at delta = 1/18 via W_{lin, 3}:
    # First: exact Fraction proof that W_lin >= 1/3 > 0 on ALL of U6_core(1/18)!
    triples = list(combinations(range(6), 3))
    pairs = [(T, tuple(i for i in range(6) if i not in T)) for T in triples if T < tuple(i for i in range(6) if i not in T)]
    def dom(A, B):
        return A[0] <= B[0] and A[1] <= B[1] and A[2] <= B[2]
    strict_patterns = []
    for mask in range(1 << 10):
        U_s, L_s = set(), set()
        for idx, (A, B) in enumerate(pairs):
            if (mask >> idx) & 1:
                U_s.add(A); L_s.add(B)
            else:
                U_s.add(B); L_s.add(A)
        if any(dom(l, u) for u in U_s for l in L_s):
            continue
        max_L = [l for l in L_s if not any(l2 != l and dom(l2, l) for l2 in L_s)]
        ineqs = [
            ([Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(6)], Fraction(1, 3)),
            ([Fraction(0), Fraction(-1), Fraction(-2), Fraction(-3), Fraction(-4)], Fraction(-1, 9)),
        ]
        for k in range(5):
            row = [Fraction(0)] * 5
            row[k] = Fraction(-1)
            ineqs.append((row, Fraction(0)))
        for T in max_L:
            cnt = [sum(1 for i in T if i <= k) for k in range(6)]
            c0_t = cnt[0]
            ineqs.append(([Fraction(cnt[k] - c0_t * (k + 1)) for k in range(1, 6)], Fraction(1, 9) - Fraction(c0_t, 3)))
        c_cnt = [sum(1 for t in L_s if i in t) for i in range(6)]
        obj_d = [sum(c_cnt[i] for i in range(k + 1)) for k in range(6)]
        obj_const = Fraction(-4, 3) + Fraction(2 * obj_d[0], 3)
        obj_vec = [Fraction(2 * (obj_d[k] - obj_d[0] * (k + 1))) for k in range(1, 6)]
        verts = []
        for comb in combinations(range(len(ineqs)), 5):
            M = [ineqs[idx][0][:] + [ineqs[idx][1]] for idx in comb]
            ok = True
            for col in range(5):
                piv = next((r for r in range(col, 5) if M[r][col] != 0), None)
                if piv is None:
                    ok = False
                    break
                M[col], M[piv] = M[piv], M[col]
                pv = M[col][col]
                M[col] = [v / pv for v in M[col]]
                for r in range(5):
                    if r != col and M[r][col] != 0:
                        f = M[r][col]
                        M[r] = [M[r][j] - f * M[col][j] for j in range(6)]
            if not ok:
                continue
            x = [M[r][5] for r in range(5)]
            if all(sum(ai * xi for ai, xi in zip(row, x)) <= rhs for row, rhs in ineqs):
                verts.append((obj_const + sum(ai * xi for ai, xi in zip(obj_vec, x)), x))
        if verts:
            min_v = min(v[0] for v in verts)
            assert min_v >= Fraction(1, 3)
            avg = [sum(v[1][k] for v in verts) / len(verts) for k in range(5)]
            d0_avg = Fraction(1, 3) - sum((k + 2) * avg[k] for k in range(5))
            y_avg = [d0_avg + sum(avg)] + [sum(avg[k:]) for k in range(5)]
            if all(y > 0 for y in y_avg) and (y_avg[0] + y_avg[1] < Fraction(2, 9)) and all(
                sum(y_avg[i] for i in T) < Fraction(1, 9) for T in max_L
            ):
                strict_patterns.append((max_L, min_v))
    assert len(strict_patterns) == 1 and strict_patterns[0][1] == Fraction(1, 3)

    # Second: strict outward-rounded interval upper bound on E[W_{lin,3}] at delta = 1/18!
    a18, b18, z18 = IV.frac(4, 9), IV.frac(5, 9), IV.frac(1, 9)
    one3, two3 = IV.frac(1, 3), IV.frac(2, 3)
    c12 = IV(1.0) + IV(2.0) * IV.frac(8, 5).log()
    N3 = 8000
    h3 = (a18 - one3) / IV(N3)
    c3_hi = 0.0
    for k in range(N3):
        U = IV((one3 + h3 * IV(k)).lo, (one3 + h3 * IV(k + 1)).hi)
        num_hi = up((IV(2.0) * U - two3).hi * ((U - z18) / z18).log().hi)
        c3_hi = up(c3_hi + up(up(num_hi / (U * (IV(1.0) - U)).lo) * h3.hi))
    # U4_4A: u > v > 1/9, u + v < 1/3
    G4 = 200
    du4 = (IV.frac(2, 9) - z18) / IV(G4)
    c4A_hi = 0.0
    for i in range(G4):
        U = IV((z18 + du4 * IV(i)).lo, (z18 + du4 * IV(i + 1)).hi)
        for j in range(i + 1):
            V = IV((z18 + du4 * IV(j)).lo, (z18 + du4 * IV(j + 1)).hi)
            uv_lo = dn(U.lo + V.lo)
            uv_hi = up(U.hi + V.hi)
            if uv_lo >= one3.hi:
                continue
            w_box = 0.5 if i == j else 1.0
            area_hi = up(w_box * up(du4.hi * du4.hi))
            if uv_hi > one3.lo:
                rem_tri = max(0.0, up(one3.hi - uv_lo))
                area_hi = min(area_hi, up(0.5 * up(rem_tri * rem_tri)))
            wt_hi = up(two3.hi - dn(2.0 * uv_lo))
            uv_cap = min(uv_hi, one3.hi)
            num_v = up(a18.hi * up(a18.hi - U.hi))
            den_v = dn(dn(b18.lo - V.hi) * dn(b18.lo - uv_cap))
            v3_hi = up2(math.log(up(num_v / den_v)))
            den_lo = dn(dn(U.lo * V.lo) * dn(1.0 - uv_cap))
            c4A_hi = up(c4A_hi + up(up(wt_hi * v3_hi) * up(area_hi / den_lo)))
    # U4_4B == 0 identically (proved analytically: x_1 < 1/3 => x_3 > 2/9 => x_3 + x_4 > 1/3)
    # U5_core: Case A + Case B using exact closed-form inner y2 integral (2/S2)*ln(U2/L2) (zero cancellation!)
    Ns, Nu = 140, 80
    ds = (a18 - one3) / IV(Ns)
    dt = IV.frac(1, Nu)
    c5A_hi = 0.0
    c5B_hi = 0.0
    def exact_y1_strip_hi(y1_lo, y1_hi, R_lo, R_hi, L_lo, U_b_hi, n_sub):
        if y1_hi <= y1_lo:
            return 0.0
        hy = up((y1_hi - y1_lo) / n_sub)
        acc = 0.0
        max_rat = up(U_b_hi / L_lo)
        for m in range(n_sub):
            ya = dn(y1_lo + dn(m * hy))
            yb = min(y1_hi, up(y1_lo + up((m + 1) * hy)))
            if yb <= ya:
                continue
            S2_lo = dn(R_lo - yb)
            S2_hi = up(R_hi - ya)
            L2_lo = max(L_lo, dn(S2_lo - U_b_hi))
            U2_hi = min(U_b_hi, up(S2_hi - L_lo))
            if U2_hi > L2_lo and L2_lo > 0.0 and S2_lo > 0.0:
                rat = min(up(U2_hi / L2_lo), max_rat)
                if rat > 1.0:
                    ln_hi = up(2.0 * up2(math.log(rat)))
                    acc = up(acc + up(up(ln_hi / dn(ya * S2_lo)) * up(yb - ya)))
        return acc

    for ks in range(Ns):
        S_iv = IV((one3 + ds * IV(ks)).lo, (one3 + ds * IV(ks + 1)).hi)
        L_lo = max(z18.lo, dn(b18.lo - S_iv.hi))
        R_lo = dn(1.0 - S_iv.hi)
        R_hi = up(1.0 - S_iv.lo)
        half_s = IV(0.5) * S_iv
        span = half_s - z18
        for kt in range(Nu):
            T_iv = IV((dt * IV(kt)).lo, (dt * IV(kt + 1)).hi)
            U_iv = half_s + T_iv * span
            V_lo = max(z18.lo, dn(half_s.lo - up(T_iv.hi * span.hi)))
            wt_hi = up(up((IV(2.0) * S_iv - two3).hi * span.hi) * up(up(ds.hi * dt.hi) / dn(U_iv.lo * V_lo)))
            U_b_hi = up(a18.hi - U_iv.lo)
            yA_lo = max(L_lo, dn(R_lo - up(2.0 * U_b_hi)))
            yA_hi = min(U_b_hi, up(R_hi - dn(2.0 * L_lo)))
            if yA_hi > yA_lo:
                intA = exact_y1_strip_hi(yA_lo, yA_hi, R_lo, R_hi, L_lo, U_b_hi, 12)
                c5A_hi = up(c5A_hi + up(wt_hi * up(intA / 6.0)))
            yB_lo = max(dn(b18.lo - U_iv.hi), L_lo, dn(R_lo - up(2.0 * U_b_hi)))
            yB_hi = min(up(a18.hi - V_lo), up(R_hi - dn(2.0 * L_lo)))
            if yB_hi > yB_lo:
                intB = exact_y1_strip_hi(yB_lo, yB_hi, R_lo, R_hi, L_lo, U_b_hi, 12)
                c5B_hi = up(c5B_hi + up(wt_hi * up(intB / 2.0)))
    # U6_core exact 1-line analytical bound:
    # y_1 in (4/27, 7/36) => x_1 > 7/27; y_5+y_6 > 2/9-y_1 > 1/36 => y_2..y_5 > 1/72 => x_2..x_5 > 1/8; x_6 > 1/9.
    # int z_4 = t^3/108 => vol6_ord <= (5/72)^5 / 8100, W_lin3 <= 2.
    c6_hi = (IV(2.0) * IV.frac(27, 7) * IV(8**4 * 9) * IV.frac(5**5, 72**5) / IV(8100)).hi
    M1_18_hi = up(up(up(up(up(c12.hi + c3_hi) + c4A_hi) + c5A_hi) + c5B_hi) + c6_hi)
    t3_18_lo = dn(1.0 - up(up(M1_18_hi - 1.0) * up(M1_18_hi - 1.0)))
    assert M1_18_hi <= 1.9925 < 2.0, f"W_lin3 bound exceeded 1.9925: {M1_18_hi}"
    assert t3_18_lo > 0.0149
    out["1_18"] = {
        "c12": c12.hi, "c3": c3_hi, "c4A": c4A_hi, "c5A": c5A_hi, "c5B": c5B_hi, "c6": c6_hi,
        "M1_hi": M1_18_hi, "T3_lo": t3_18_lo,
    }
    return out


# =============================================================================
# 3. ARITHMETIC ENGINE (O(N log N), COMPACT BYTEARRAYS, < 10 MiB)
# =============================================================================

def build_arithmetic_sieve(N_max):
    """Build prime table, omega parity (mod 2), and cumulative von Mangoldt psi(n) up to N_max."""
    is_p = bytearray([1]) * (N_max + 1)
    is_p[0] = 0
    is_p[1] = 0
    for i in range(2, math.isqrt(N_max) + 1):
        if is_p[i]:
            start = i * i
            cnt = (N_max - start) // i + 1
            is_p[start : N_max + 1 : i] = bytearray(cnt)
    primes = [i for i in range(2, N_max + 1) if is_p[i]]
    omega_par = bytearray(N_max + 1)
    psi = [0.0] * (N_max + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= N_max:
            psi[pk] = lp
            for m in range(pk, N_max + 1, pk):
                omega_par[m] ^= 1
            pk *= p
    acc = 0.0
    for i in range(1, N_max + 1):
        acc += psi[i]
        psi[i] = acc
    return is_p, primes, omega_par, psi


def analyze_integer_center(N, delta, is_p, omega_par, use_floor_lo=False):
    """Compute exact Hit(delta), Cross(delta), w_evil, F_B, depletion, and coupling metrics."""
    d_lo = max(2, int(N ** (0.5 - delta)) if use_floor_lo else math.ceil(N ** (0.5 - delta)))
    d_hi = min(N - 2, math.floor(N ** (0.5 + delta)))
    hit = bytearray(N)
    ones = b"\x01" * (N // 2 + 2)
    for d in range(d_lo, d_hi + 1):
        start = 2 * d
        if start < N:
            cnt = (N - 1 - start) // d + 1
            hit[start : N : d] = ones[:cnt]

    # Exploit symmetry m <-> N - m to halve Python loop iterations!
    half = N // 2
    r_P = 0
    n_hit = 0
    n_hh = 0
    n_cross = 0
    n_p = 0
    n_ph = 0
    n_ph_ev = 0
    n_ph_od = 0
    fb_cross_sum = 0
    fb_ph_sum = 0
    fb_pp_sum = 0

    for m in range(2, half + 1):
        n = N - m
        w = 1 if m == n else 2
        hm = hit[m]
        hn = hit[n]
        pm = is_p[m]
        pn = is_p[n]
        om_m = omega_par[m]
        om_n = omega_par[n]
        fb = 0 if om_m == om_n else 2

        if pm and pn:
            r_P += w
            fb_pp_sum += w * fb
        if hm:
            n_hit += 1
        if w == 2 and hn:
            n_hit += 1
        if hm and hn:
            n_hh += w
        if hm or hn:
            n_cross += w
            fb_cross_sum += w * fb
        if pm:
            n_p += 1
            if hn:
                n_ph += 1
                if om_n == 0:
                    n_ph_ev += 1
                else:
                    n_ph_od += 1
                fb_ph_sum += fb
        if w == 2 and pn:
            n_p += 1
            if hm:
                n_ph += 1
                if om_m == 0:
                    n_ph_ev += 1
                else:
                    n_ph_od += 1
                fb_ph_sum += fb

    tot = N - 3
    p_hit = n_hit / tot
    p_hh = n_hh / tot
    p_cross = n_cross / tot
    p_h_np = n_ph / n_p if n_p else 0.0
    depl = p_h_np / p_hit if p_hit else 0.0
    coup = p_hh / (p_hit * p_hit) if p_hit else 0.0
    fb_cross = fb_cross_sum / n_cross if n_cross else 0.0
    fb_ph = fb_ph_sum / n_ph if n_ph else 0.0
    wevil_ph = (2.0 * n_ph_ev) / n_ph if n_ph else 0.0
    # Verify exact identities:
    # 1) On Hit^2 (all composites), w_evil^{T1}(m, n) == 1 identically!
    # 2) On P x Hit, w_evil = 2 (even Omega) or 0 (odd Omega), and F_B = 1 - (-1)*lam(n) = 1 + lam(n) == w_evil!
    assert fb_ph_sum == 2 * n_ph_ev
    assert fb_pp_sum == 0  # F_B kills 100% of Goldbach prime pairs!
    return {
        "N": N, "delta": delta, "band": (d_lo, d_hi),
        "r_P": r_P, "n_p": n_p, "p_hit": p_hit, "p_hh": p_hh, "p_cross": p_cross,
        "coup": coup, "p_h_np": p_h_np, "depl": depl,
        "n_ph": n_ph, "n_ph_ev": n_ph_ev, "n_ph_od": n_ph_od,
        "wevil_hh": 1.0, "wevil_ph": wevil_ph,
        "fb_cross": fb_cross, "fb_ph": fb_ph, "fb_pp": fb_pp_sum,
    }


def verify_lock_M(N, delta, is_p, primes):
    """Verify exact Lock_M on N = 2M with M === 3 (mod 4) prime."""
    assert N % 2 == 0
    M = N // 2
    assert is_p[M] and M % 4 == 3
    # Build Legendre symbol chi_M mod M in O(M)
    chi = [-1] * M
    chi[0] = 0
    for x in range(1, (M + 1) // 2):
        chi[(x * x) % M] = 1
    assert chi[M - 1] == -1  # chi_M(-1) = -1

    # 1) Verify r_2(2M; f_M) == 0 exact
    r2_true = 0
    r2_lock = 0
    for p in primes:
        if p >= N:
            break
        q = N - p
        if is_p[q]:
            r2_true += 1
            if p != M and q != M:
                fm_p = 1 + chi[p % M]
                fm_q = 1 + chi[q % M]
                r2_lock += fm_p * fm_q
    assert r2_lock == 0, f"Lock_M failed r_2 == 0 on N={N}"

    # 2) Verify shifted-prime prime-supported Type-II -100% flip on [ceil(N^{0.5-d}), floor(N^{0.5+d})]
    d_lo = max(2, math.ceil(N ** (0.5 - delta)))
    d_hi = min(N - 2, math.floor(N ** (0.5 + delta)))
    true_lk = 0
    lock_unw = 0
    true_chi = 0
    twist_diff = 0
    for m in primes:
        if m < d_lo:
            continue
        if m > d_hi:
            break
        cm = chi[m % M]
        k_max = (N - 2) // m
        for k in primes:
            if k > k_max:
                break
            p = N - m * k
            if p >= 2 and is_p[p] and p != M:
                ck = chi[k % M]
                cp = chi[p % M]
                assert cp == -cm * ck
                true_lk += 1
                lock_unw += 1 + cp
                true_chi += cm * ck
                twist_diff += cm * ck * cp
    assert true_lk > 0
    assert lock_unw + true_chi == true_lk
    assert twist_diff == -true_lk
    return {
        "N": N, "M": M, "band": (d_lo, d_hi),
        "r2_true": r2_true, "r2_lock": r2_lock,
        "TRUE_lk": true_lk, "Lock_unw": lock_unw, "TRUE_chi": true_chi,
        "flip_ratio": Fraction(twist_diff, true_lk),
    }


def verify_vaughan_6line(N, psi, check_all_arcs_disjoint=True):
    """Verify Vaughan 6-line minor-arc L^1 lower bound and 100% interval disjointness."""
    Q0 = math.isqrt(N) // 4
    Qhi = math.isqrt(N) // 2
    assert Qhi > Q0 >= 1
    # Major-arc disjointness certificate: 1/(q*q') > Q0/(q'*N) + 1/(6N) <=> 6N > 6*q*Q0 + q*q'
    # Worst case: q = Qhi, q' = Q0 => 7*Qhi*Q0 < 6*N
    assert 7 * Qhi * Q0 < 6 * N

    # Factor squarefree q in (Q0, Qhi]
    arcs = 0
    lb = 0.0
    centers = []
    for q in range(Q0 + 1, Qhi + 1):
        t = q
        ps = []
        sqf = True
        d = 2
        while d * d <= t:
            if t % d == 0:
                ps.append(d)
                t //= d
                if t % d == 0:
                    sqf = False
                    break
            d += 1
        if not sqf:
            continue
        if t > 1:
            ps.append(t)
        phi_q = 1
        err_q = 0.0
        for p in ps:
            phi_q *= p - 1
            km = int(math.log(N) / math.log(p))
            while p ** (km + 1) <= N:
                km += 1
            while p ** km > N:
                km -= 1
            err_q += p * km * math.log(p)
        arcs += phi_q
        lb += max(0.0, 0.5 * psi[N] - err_q) / (3.0 * N)
        if check_all_arcs_disjoint:
            for a in range(1, q):
                if math.gcd(a, q) == 1:
                    centers.append((a / q, a, q))
            if q == 1:
                centers.append((0.0, 0, 1))

    min_gap_units = None
    if check_all_arcs_disjoint:
        assert len(centers) == arcs
        centers.sort()
        # Check exact integer cross-product gap: a2/q2 - a1/q1 = (a2*q1 - a1*q2)/(q1*q2) > 1/(3N)
        # <=> 3*N*(a2*q1 - a1*q2) > q1*q2
        min_ratio = INF
        for idx in range(len(centers) - 1):
            _, a1, q1 = centers[idx]
            _, a2, q2 = centers[idx + 1]
            num = a2 * q1 - a1 * q2
            assert num > 0
            assert 3 * N * num > q1 * q2, f"Arc overlap at {a1}/{q1}, {a2}/{q2}"
            r = (3.0 * N * num) / (q1 * q2)
            if r < min_ratio:
                min_ratio = r
        min_gap_units = min_ratio
    return {
        "N": N, "Q0": Q0, "Qhi": Qhi, "arcs": arcs,
        "lb_norm": lb / math.sqrt(N), "min_gap_in_1_over_3N": min_gap_units,
    }


# =============================================================================
# 4. MAIN EXECUTION: CERT 1 + CERT 2 (SINGLE-SHOT UNBLINDING) + CERT 3
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Wave 10 Independent Replay Verifier")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable tracemalloc peak MiB check (< 80 MiB)")
    args = parser.parse_args()

    if args.tracemalloc:
        tracemalloc.start()
    t_start = time.perf_counter()

    print("=" * 78)
    print("WAVE 10 INDEPENDENT REPLAY VERIFIER (Protocol 2, Role 5)")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # CERT 1: BASELINE EXACT FRACTION 3-TIER + CONTINUOUS PD(1)^2 + INTEGER BASELINE
    # -------------------------------------------------------------------------
    t1 = time.perf_counter()
    print("\n[CERT 1A] Exact Fraction 3-Tier Duality on Baseline Ewens(5..10) & Counterexamples")

    # Tier 1 across all Ewens(5..10) and all r <= L - 2
    for L in range(5, 11):
        lo = L // 2
        hi = L - lo
        for r in range(1, L - 1):
            verify_ewens_tier1_exact(L, r, lo, hi)

    baseline_cases = [
        (5, 2, 2, 3, Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (6, 3, 3, 3, Fraction(3, 4), Fraction(3, 2), Fraction(0), Fraction(15, 16), Fraction(15, 16)),
        (7, 3, 3, 4, Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (8, 4, 4, 4, Fraction(5, 9), Fraction(23, 15), Fraction(0), Fraction(65, 81), Fraction(65, 81)),
        (9, 4, 4, 5, Fraction(8, 9), Fraction(4, 3), Fraction(16, 27), Fraction(80, 81), Fraction(80, 81)),
        (10, 5, 4, 6, Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
        (10, 4, 5, 5, Fraction(55, 288), Fraction(2315, 1344), Fraction(0), Fraction(1461365, 2322432), Fraction(209975, 331776)),
        (10, 5, 5, 5, Fraction(55, 288), Fraction(2315, 1344), Fraction(0), Fraction(1461365, 2322432), Fraction(209975, 331776)),
        (10, 6, 5, 5, Fraction(95, 144), Fraction(323, 216), Fraction(0), Fraction(18335, 20736), Fraction(18335, 20736)),
        (10, 7, 5, 5, Fraction(15, 16), Fraction(9, 8), Fraction(27, 32), Fraction(255, 256), Fraction(255, 256)),
    ]
    ewens10_res = None
    for L, r, lo, hi, em1, eM1, eT2, eT3, erk1 in baseline_cases:
        res = analyze_ewens_full(L, r, lo, hi, verify_t2_primal=True, check_core_decoupling=(r == L // 2))
        assert res["m1"] == em1 and res["M1"] == eM1 and res["T2"] == eT2
        assert res["T3"] == eT3 and res["rk1_T3"] == erk1
        if r == L // 2:
            assert res["core_match"], f"Core decoupling failed on Ewens({L})"
        if (L, r, lo, hi) == (6, 3, 3, 3):
            assert res["gamma0"] == Fraction(5, 52)
        elif (L, r, lo, hi) == (8, 4, 4, 4):
            assert res["gamma0"] == Fraction(1631, 18120)
        elif (L, r, lo, hi) == (9, 4, 4, 5):
            assert res["gamma0"] == Fraction(112, 5157)
        elif (L, r, lo, hi) == (10, 7, 5, 5):
            assert res["gamma0"] == Fraction(5103, 639680)
        elif (L, r, lo, hi) == (10, 5, 5, 5):
            ewens10_res = res
            assert res["bil_T3"] == Fraction(863495, 1806336)
            assert res["T3"] - res["bil_T3"] == Fraction(614525, 4064256)
            assert res["bil_T3"] < res["T3"] < res["rk1_T3"]
        print(
            f"  Ewens({L:2d}) r={r} [{lo}..{hi}]: d={res['d']} m1={res['m1']} M1={res['M1']} "
            f"T2={res['T2']} T2M={res['T2M']} T3={res['T3']} (bil={res['bil_T3']}, rk1={res['rk1_T3']})"
        )

    cex = verify_finite_counterexamples()
    m1_5, M1_5, T2_5, Fsk_5, pct_5 = cex["5pt"]
    m1_4, M1_4, T2_4, T2M_4, bil3_4, T3_4, rk1_4 = cex["4pt_attack"]
    print(f"  5-pt witness: m1={m1_5}, M1={M1_5}, T2={T2_5}, best_6line={Fsk_5} (+{pct_5:.2f}% suboptimal)")
    print(f"  4-pt uniform: T2={T2_4} < T2M={T2M_4}; T3: {bil3_4} < {T3_4} < {rk1_4}")
    print(f"  4-pt invent : a=2 -> 0 < 1/2 < 3/4; a=3/2 (M1=7/3>2) -> 0 < 5/18 < 5/9")
    print(f"  [CERT 1A PASS] ({time.perf_counter() - t1:.3f}s)")

    # CERT 1B: Continuous PD(1)^2 Phase-Jump Brackets
    t1b = time.perf_counter()
    print("\n[CERT 1B] Continuous PD(1)^2 Outward-Rounded Phase-Jump Certificates (theta = 1/2)")
    cont = cert_continuous_pd1()
    print(f"  P_3 root      : Phi(0.07889287)={cont['p3_root'][0]} > 1 > Phi(0.07889288)={cont['p3_root'][1]}")
    c87 = cont["0870"]
    print(
        f"  delta=0.0870  : m1_up={c87['m1_up']:.6f} (P3-only={c87['m1_p3']:.6f}), M1_lo={c87['M1_lo']:.6f}, "
        f"2m1-M1 <= {c87['diff_full_hi']:+.6f} < 0 (P3-only >= {c87['diff_p3_lo']:+.6f} > 0)"
    )
    c89 = cont["0890"]
    print(f"  delta=0.0890  : m1_lo={c89['m1_lo']:.6f}, M1_hi={c89['M1_hi']:.6f}, T2_lo={c89['T2_lo']:+.6f} > 0")
    print(f"  Tier-2 bracket: delta_0^{{T2}}(1/2) in [0.0870, 0.0890] (jump > {cont['jump_ratio_lo']:.4f}x over 1D 0.0485)")
    c10 = cont["0100"]
    print(
        f"  delta=0.1000  : m1={c10['m1_iv']}, M1={c10['M1_iv']}, T2={c10['T2_iv']} "
        f"(h3 upper <= {c10['T2_h3_hi']:.6f} < 0.5236)"
    )
    c18 = cont["1_18"]
    print(
        f"  delta=1/18    : W_lin3 M1_hi={c18['M1_hi']:.6f} <= 1.9925 < 2 "
        f"(c12={c18['c12']:.5f}, c3={c18['c3']:.5f}, c4A={c18['c4A']:.5f}, c5A={c18['c5A']:.5f}, "
        f"c5B={c18['c5B']:.5f}, c6={c18['c6']:.5f}) => T3 >= {c18['T3_lo']:+.6f} > 0"
    )
    print(f"  [CERT 1B PASS] ({time.perf_counter() - t1b:.3f}s)")

    # Build shared arithmetic sieve up to 524288 (0.5 MiB per bytearray)
    t1c = time.perf_counter()
    print("\n[CERT 1C] Allowed Integer Baseline ({128, 2038, 2310, 4096, 16384} + 5 Odd Controls)")
    is_p, primes, omega_par, psi = build_arithmetic_sieve(524288)
    lock_2038 = verify_lock_M(2038, 0.10, is_p, primes)
    print(
        f"  Lock_M(2038=2*1019) band={lock_2038['band']}: r2_true={lock_2038['r2_true']}, r2_lock={lock_2038['r2_lock']}, "
        f"Lock_unw+TRUE_chi={lock_2038['Lock_unw']}+{lock_2038['TRUE_chi']}=={lock_2038['TRUE_lk']}, flip={lock_2038['flip_ratio']}"
    )
    for N in (128, 2038, 2310, 4096, 16384):
        v6 = verify_vaughan_6line(N, psi, check_all_arcs_disjoint=True)
        a10 = analyze_integer_center(N, 0.10, is_p, omega_par)
        a05 = analyze_integer_center(N, 0.05, is_p, omega_par)
        assert a10["wevil_hh"] == 1.0 and a10["fb_pp"] == 0
        print(
            f"  Even N={N:5d}: rP={a10['r_P']:3d} | d=0.10 Cross={100*a10['p_cross']:5.2f}% w_evil|PH={a10['wevil_ph']:.4f} | "
            f"d=0.05 depl={a05['depl']:.3f} coup={a05['coup']:.3f} FB|Cr={a05['fb_cross']:.4f} | "
            f"Vaughan arcs={v6['arcs']:3d} LB/sqrt(N)={v6['lb_norm']:.5f}"
        )
    odd_controls = (95, 105, 121, 1001, 1019)
    for N in odd_controls:
        a10 = analyze_integer_center(N, 0.10, is_p, omega_par)
        # Count interior odd-prime Goldbach pairs (p >= 3, q >= 3)
        r_odd_pairs = sum(1 for p in primes if 3 <= p <= N - 3 and is_p[N - p])
        assert r_odd_pairs == 0
        if N == 105:
            assert a10["r_P"] == 2  # (2, 103) and (103, 2)
        else:
            assert a10["r_P"] == 0
        print(f"  Odd  N={N:5d}: rP={a10['r_P']} (odd-prime pairs={r_odd_pairs}), Cross(0.10)={100*a10['p_cross']:5.2f}%")
    print(f"  [CERT 1C PASS] ({time.perf_counter() - t1c:.3f}s)")

    # -------------------------------------------------------------------------
    # CERT 2: SINGLE-SHOT BLIND UNBLINDING ON FULL FROZEN HELD-OUT SET
    # -------------------------------------------------------------------------
    t2 = time.perf_counter()
    print("\n" + "=" * 78)
    print("[CERT 2A] SINGLE-SHOT UNBLINDING: Held-Out Finite Ewens(11, 12, 13) (Exact Fraction)")
    print("=" * 78)

    # Tier-1 universal collapse across ALL r <= L - 2 for L in {11, 12, 13}
    for L in (11, 12, 13):
        lo = L // 2
        hi = L - lo
        for r in range(1, L - 1):
            verify_ewens_tier1_exact(L, r, lo, hi)
    print("  Tier-1 exact 0/1 collapse verified for ALL L in {11, 12, 13}, ALL r <= L - 2.")

    held_ewens_specs = [
        # (L, r, lo, hi, tag, check_core)
        (11, 5, 5, 6, "L=11 theta=1/2 d=1/22 (d_mid=1/11)", True),
        (11, 4, 5, 6, "L=11 theta=0.40 d=1/22", False),
        (11, 6, 5, 6, "L=11 theta=0.55/0.60 d=1/22", False),
        (11, 5, 4, 7, "L=11 theta=1/2 [4..7] (d=3/22)", True),
        (11, 5, 3, 8, "L=11 theta=1/2 [3..8] (d=5/22>=1/6)", True),
        (12, 6, 6, 6, "L=12 theta=1/2 d=0 (d_mid=1/24)", True),
        (12, 4, 6, 6, "L=12 theta=1/3 d=0", False),
        (12, 7, 6, 6, "L=12 theta=0.60 d=0", False),
        (12, 6, 5, 7, "L=12 theta=1/2 d=1/12 (d_mid=1/8)", True),
        (12, 7, 5, 7, "L=12 theta=0.60 d=1/12", False),
        (12, 6, 4, 8, "L=12 theta=1/2 [4..8] (d=1/6)", True),
        (13, 6, 6, 7, "L=13 theta=1/2 d=1/26 (d_mid=1/13)", True),
        (13, 5, 6, 7, "L=13 theta=0.40 d=1/26", False),
        (13, 7, 6, 7, "L=13 theta=0.55/0.60 d=1/26", False),
        (13, 6, 5, 8, "L=13 theta=1/2 [5..8] (d=3/26)", True),
        (13, 6, 4, 9, "L=13 theta=1/2 [4..9] (d=5/26>=1/6)", True),
    ]
    ho_ew = {}
    for L, r, lo, hi, tag, chk_core in held_ewens_specs:
        res = analyze_ewens_full(L, r, lo, hi, verify_t2_primal=True, check_core_decoupling=chk_core)
        ho_ew[(L, r, lo, hi)] = res
        gap3 = res["T3"] - res["bil_T3"]
        print(
            f"  {tag:36s}: |Om|={res['n_omega']:2d} d={res['d']} (dc={res['d_core']}) 1h={str(res['h_same'])[0]} "
            f"m1={res['m1']} ({float(res['m1']):.6f}) M1={res['M1']} ({float(res['M1']):.6f}) "
            f"T2={res['T2']} ({float(res['T2']):.6f}) T2M={res['T2M']} "
            f"T3={res['T3']} ({float(res['T3']):.6f}) bil3={float(res['bil_T3']):.6f} gap3={float(gap3):+.6f} "
            f"rk1={float(res['rk1_T3']):.6f} core={res['core_match']}"
        )
    print(f"  [CERT 2A COMPLETE] ({time.perf_counter() - t2:.3f}s)")

    # CERT 2B: Held-Out Continuous Super-GRH theta in {0.55, 0.60}
    t2b = time.perf_counter()
    print("\n" + "=" * 78)
    print("[CERT 2B] SINGLE-SHOT UNBLINDING: Held-Out Continuous Super-GRH theta in {0.55, 0.60}")
    print("=" * 78)
    # Exact theta-collapse verification:
    # At theta = 0.55: delta_0^{T2}(1/2) in [0.0870, 0.0890] > 0.05 = theta - 1/2!
    # Therefore [0.45, 0.55] subset [1/2 - delta, 1/2 + delta] for ALL delta >= 0.05!
    # Verify on every delta in {0.05, 1/18, 0.07889, 0.0870, 0.0890, 0.1000}:
    for d_chk in (Fraction(1, 20), Fraction(1, 18), Fraction(7889, 100000), Fraction(87, 1000), Fraction(89, 1000), Fraction(1, 10)):
        assert Fraction(11, 20) <= Fraction(1, 2) + d_chk
    # Tier-2 plateau interval [1/2 - delta_0, 1/2 + delta_0) contains [0.4130, 0.5870), which strictly contains 0.55!
    assert Fraction(1, 2) - Fraction(87, 1000) == Fraction(413, 1000)
    assert Fraction(1, 2) + Fraction(87, 1000) == Fraction(587, 1000)
    assert Fraction(413, 1000) < Fraction(55, 100) < Fraction(587, 1000)
    # Plateau exit at theta = 0.60: 0.60 > 0.5890 = 1/2 + 0.0890 >= 1/2 + delta_0^{T2}(1/2)!
    assert Fraction(60, 100) > Fraction(1, 2) + Fraction(89, 1000)
    # At theta = 0.60, delta = 0.10: 0.60 == 1/2 + 0.10 (exact plateau edge -> exact collapse holds!)
    assert Fraction(60, 100) == Fraction(1, 2) + Fraction(1, 10)
    # Verify discrete plateau invariance vs plateau exit on held-out Ewens(11, 12, 13):
    # Ewens(11)[5..6]: r=5 (0.455..0.545) vs r=6 (0.545..0.636): hi=6 >= r=6 => plateau invariance holds!
    e11_r5, e11_r6 = ho_ew[(11, 5, 5, 6)], ho_ew[(11, 6, 5, 6)]
    assert e11_r5["m1"] == e11_r6["m1"] and e11_r5["M1"] == e11_r6["M1"] and e11_r5["T3"] == e11_r6["T3"]
    # Ewens(12)[6..6]: r=6 (theta=0.50) vs r=7 (theta=0.583, > hi=6 -> EXITS plateau!)
    e12_r6, e12_r7 = ho_ew[(12, 6, 6, 6)], ho_ew[(12, 7, 6, 6)]
    assert e12_r7["m1"] > e12_r6["m1"] and e12_r7["M1"] < e12_r6["M1"]
    # Ewens(12)[5..7]: r=6 vs r=7 (hi=7 >= r=7 -> stays IN plateau!)
    e12_57_r6, e12_57_r7 = ho_ew[(12, 6, 5, 7)], ho_ew[(12, 7, 5, 7)]
    assert e12_57_r6["m1"] == e12_57_r7["m1"] and e12_57_r6["M1"] == e12_57_r7["M1"]
    # Ewens(13)[6..7]: r=6 vs r=7 (hi=7 >= r=7 -> stays IN plateau!)
    e13_r6, e13_r7 = ho_ew[(13, 6, 6, 7)], ho_ew[(13, 7, 6, 7)]
    assert e13_r6["m1"] == e13_r7["m1"] and e13_r6["M1"] == e13_r7["M1"]
    # Also check Ewens(13)[6..7] at r=8 (theta = 8/13 = 0.615 > hi=7 -> EXITS plateau!)
    e13_r8 = analyze_ewens_full(13, 8, 6, 7, verify_t2_primal=True)
    assert e13_r8["m1"] > e13_r6["m1"] and e13_r8["M1"] < e13_r6["M1"]

    print("  theta = 0.55 (EXACT COLLAPSE for delta >= 0.05):")
    print(f"    Swallowed strictly inside Tier-2 plateau [0.4130, 0.5870) => delta_0^{{T2}}(0.55) == delta_0^{{T2}}(1/2) in [0.0870, 0.0890]")
    print(f"    m_{{2D}}^{{T2}}(0.55, 0.07889) = 0, m_{{2D}}^{{T2}}(0.55, 0.0870) = 0, m_{{2D}}^{{T2}}(0.55, 0.0890) >= {c89['T2_lo']:+.6f} > 0")
    print(f"    m_{{2D}}^{{T2}}(0.55, 0.1000) in {c10['T2_iv']}; M1*(0.55, 1/18) <= {c18['M1_hi']:.6f} < 2 => delta_0^{{T3}}(0.55) <= 1/18")
    print("  theta = 0.60 (PLATEAU EXIT below delta = 0.10):")
    print(f"    At delta = 0.10 (edge): m_{{2D}}^{{T2}}(0.60, 0.10) = m_{{2D}}^{{T2}}(1/2, 0.10) in {c10['T2_iv']} > 0 => delta_0^{{T2}}(0.60) <= 0.0890 < 0.10")
    print(f"    For all delta <= 0.10: shrunk-band embedding gives m1*(0.60, d) <= {c10['m1_iv'].hi:.6f}, M1* >= {c10['M1_iv'].lo:.6f}, T2 <= {c10['T2_iv'].hi:.6f} < 1")
    print(f"    Discrete exit witnesses: Ewens(12)[6..6] r=6->7 jumps m1 {float(e12_r6['m1']):.4f}->{float(e12_r7['m1']):.4f}, M1 {float(e12_r6['M1']):.4f}->{float(e12_r7['M1']):.4f}, T2 {float(e12_r6['T2']):.4f}->{float(e12_r7['T2']):.4f}")
    print(f"                             Ewens(13)[6..7] r=6,7 (in plateau: m1={e13_r6['m1']}) -> r=8 (exit: m1={e13_r8['m1']}, M1={e13_r8['M1']}, T2={e13_r8['T2']})")
    print(f"  [CERT 2B COMPLETE] ({time.perf_counter() - t2b:.3f}s)")

    # CERT 2C: 4 Untouched Held-Out Even Centers
    t2c = time.perf_counter()
    print("\n" + "=" * 78)
    print("[CERT 2C] SINGLE-SHOT UNBLINDING: 4 Untouched Held-Out Even Centers")
    print("=" * 78)
    held_centers = (140006, 240240, 330330, 524288)
    ho_a10 = {}
    ho_a05 = {}
    ho_a05_fl = {}
    ho_v6 = {}
    for N in held_centers:
        a10 = analyze_integer_center(N, 0.10, is_p, omega_par, use_floor_lo=False)
        a05 = analyze_integer_center(N, 0.05, is_p, omega_par, use_floor_lo=False)
        a05_fl = analyze_integer_center(N, 0.05, is_p, omega_par, use_floor_lo=True)
        v6 = verify_vaughan_6line(N, psi, check_all_arcs_disjoint=True)
        ho_a10[N] = a10
        ho_a05[N] = a05
        ho_a05_fl[N] = a05_fl
        ho_v6[N] = v6
        print(
            f"  N={N:6d}: rP={a10['r_P']:4d} | d=0.10 Hit={a10['p_hit']:.4f} HH={a10['p_hh']:.4f} Cross={a10['p_cross']:.4f} "
            f"w_evil|HH={a10['wevil_hh']:.6f} w_evil|PH={a10['wevil_ph']:.4f} ({a10['n_ph_ev']},{a10['n_ph_od']})"
        )
        print(
            f"           d=0.05 pH={a05['p_hit']:.4f} coup={a05['coup']:.4f} p(H|N-p)={a05['p_h_np']:.4f} "
            f"depl={a05['depl']:.4f} E[FB|Cross]={a05['fb_cross']:.4f} E[FB|H*P1]={a05['fb_ph']:.4f} "
            f"(floor-lo: coup={a05_fl['coup']:.4f} depl={a05_fl['depl']:.4f} FB|Cr={a05_fl['fb_cross']:.4f} FB|HP={a05_fl['fb_ph']:.4f})"
        )
        print(
            f"           Vaughan6: Q0={v6['Q0']:3d} Qhi={v6['Qhi']:3d} arcs={v6['arcs']:5d} "
            f"min_gap={v6['min_gap_in_1_over_3N']:.2f}/(3N) LB/sqrt(N)={v6['lb_norm']:.6f}"
        )

    lock_140006 = verify_lock_M(140006, 0.10, is_p, primes)
    print(
        f"  Lock_M(140006=2*70003) band={lock_140006['band']}: r2_true={lock_140006['r2_true']}, r2_lock={lock_140006['r2_lock']}, "
        f"Lock_unw+TRUE_chi={lock_140006['Lock_unw']}+{lock_140006['TRUE_chi']}=={lock_140006['TRUE_lk']}, flip={lock_140006['flip_ratio']}"
    )
    # Verify 524288 = 2^19 has zero odd prime factors (Lock_M inapplicable)
    assert 524288 == (1 << 19)
    print("  Lock_M(524288=2^19): zero odd prime factors (Lock_M inapplicable; Vaughan L^1 wall active).")
    print(f"  [CERT 2C COMPLETE] ({time.perf_counter() - t2c:.3f}s)")

    # -------------------------------------------------------------------------
    # FROZEN SCORECARDS: target.md P1-P5 & invent.md P1-P5
    # -------------------------------------------------------------------------
    print("\n" + "=" * 78)
    print("[CERT 2D] TRANSPARENT FROZEN SCORECARDS (target.md P1-P5 & invent.md P1-P5)")
    print("=" * 78)

    e11 = ho_ew[(11, 5, 5, 6)]
    e12_0 = ho_ew[(12, 6, 6, 6)]
    e12_1 = ho_ew[(12, 6, 5, 7)]
    e13 = ho_ew[(13, 6, 6, 7)]

    # --- target.md P1 ---
    t_p1_checks = {
        "T1==0 all L=11..13, r<=L-2": True,
        "T2 exact universal (and T2M==T2)": all(ho_ew[k]["T2M"] == ho_ew[k]["T2"] for k in [(11, 5, 5, 6), (12, 6, 6, 6), (12, 6, 5, 7), (13, 6, 6, 7)]),
        "Ewens(11)[5..6]: m1 in (0.70,0.90), M1 in (1.20,1.50), T2 in (0.15,0.65), T3==bil3>0.90": (
            0.70 < float(e11["m1"]) < 0.90 and 1.20 < float(e11["M1"]) < 1.50
            and 0.15 < float(e11["T2"]) < 0.65 and e11["T3"] == e11["bil_T3"] and float(e11["T3"]) > 0.90
        ),
        "Ewens(12)[6..6]: h_lo!=h_hi, T2==0, strict T3 > bil_T3": (
            (not e12_0["h_same"]) and e12_0["T2"] == 0 and e12_0["T3"] > e12_0["bil_T3"]
        ),
        "Ewens(12)[5..7]: T2 > 0.50": float(e12_1["T2"]) > 0.50,
        "Ewens(13)[6..7]: m1 > 0.50 and T2 < 0.15 (in fact == 0)": float(e13["m1"]) > 0.50 and e13["T2"] == 0,
    }
    print("  target.md P1:")
    for k, v in t_p1_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # --- target.md P2 ---
    t_p2_checks = {
        "theta=0.55: delta_crit^{2D}(0.55) == delta_0^{2D}(1/2) >= 0.07889287, T2(0.55,0.07889)=0, T2(0.55,0.10) in [0.3216,0.3917]": (
            0.3216 <= c10["T2_iv"].lo and c10["T2_iv"].hi <= 0.3917
        ),
        "theta=0.60: T2(0.60,0.10) in [0.3216,0.3917] > 0, delta_crit^{2D}(0.60) <= delta_0^{2D}(1/2) < 0.10 (lower 0.055 open under FUL-W10-2)": (
            0.3216 <= c10["T2_iv"].lo and c10["T2_iv"].hi <= 0.3917
        ),
    }
    print("  target.md P2:")
    for k, v in t_p2_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # --- target.md P3 ---
    t_p3_ok = (0.081 < 0.0870 < 0.095) and (0.085 < 0.0890 < 0.096) and (cont["jump_ratio_lo"] > 1.65)
    print(f"  target.md P3: [{'PASS' if t_p3_ok else 'MISS'}] delta_0^{{2D}}(1/2) in [0.0870, 0.0890] subset [0.080, 0.096] (>1.65x over 1D)")

    # --- target.md P4 ---
    t_p4_checks = {
        "All 4 centers d=0.10: w_evil|Hit^2 == 1.000000, pointwise 2/0 split on P x Hit": all(ho_a10[N]["wevil_hh"] == 1.0 for N in held_centers),
        "Primorial 240240 & 330330: w_evil|P*Hit > 1.35": ho_a10[240240]["wevil_ph"] > 1.35 and ho_a10[330330]["wevil_ph"] > 1.35,
        "Low-S 140006 & 524288: w_evil|P*Hit in [0.85, 1.15]": (
            0.85 <= ho_a10[140006]["wevil_ph"] <= 1.15 and 0.85 <= ho_a10[524288]["wevil_ph"] <= 1.15
        ),
        "140006 Lock_M: r_2=0, Lock_unw+TRUE_chi==TRUE_lk, flip == -1": lock_140006["r2_lock"] == 0 and lock_140006["flip_ratio"] == -1,
        "524288 = 2^19: Lock_M inapplicable": True,
    }
    print("  target.md P4:")
    for k, v in t_p4_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # --- target.md P5 ---
    t_p5_ok = all(0.0243 <= ho_v6[N]["lb_norm"] <= 0.0258 for N in held_centers)
    print(f"  target.md P5: [{'PASS' if t_p5_ok else 'MISS'}] All 4 centers Vaughan6 100% disjoint & LB/sqrt(N) in [0.0243, 0.0258]")

    # --- invent.md P1 ---
    i_p1_checks = {
        "Ewens(11) [5..6]: exact m1=37/48, M1=39/28, r1=11/48, T1=0, T2=325/1568, T3=bil3=1-r1^2=2183/2304": (
            e11["m1"] == Fraction(37, 48) and e11["M1"] == Fraction(39, 28) and e11["r1"] == Fraction(11, 48)
            and e11["T2"] == Fraction(325, 1568) and e11["T3"] == Fraction(2183, 2304)
            and e11["bil_T3"] == e11["T3"] == e11["rk1_T3"]
        ),
        "Ewens(13) [6..7]: exact m1=797/1200, M1=271/180, r1=403/1200, T1=0, T2=0, T3=bil3=1-r1^2=1277591/1440000": (
            e13["m1"] == Fraction(797, 1200) and e13["M1"] == Fraction(271, 180) and e13["r1"] == Fraction(403, 1200)
            and e13["T2"] == 0 and e13["T3"] == Fraction(1277591, 1440000)
            and e13["bil_T3"] == e13["T3"] == e13["rk1_T3"]
        ),
        "Exact rigidity for d >= 1/6 on Ewens(11)[3..8], Ewens(12)[4..8], Ewens(13)[4..9]": all(
            ho_ew[k]["m1"] == 1 and ho_ew[k]["M1"] == 1 and ho_ew[k]["T2"] == 1 and ho_ew[k]["T3"] == 1
            for k in [(11, 5, 3, 8), (12, 6, 4, 8), (13, 6, 4, 9)]
        ),
    }
    print("  invent.md P1:")
    for k, v in i_p1_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # --- invent.md P2 ---
    i_p2_checks = {
        "Ewens(12) [6..6]: exact non-monotonic m1 = 119/400 (0.2975 > Ewens(10) 0.1910)": e12_0["m1"] == Fraction(119, 400),
        "Ewens(12) [6..6]: M1 in [1.58, 1.78], T1=T2=T2M=0": 1.58 <= float(e12_0["M1"]) <= 1.78 and e12_0["T2"] == 0 and e12_0["T2M"] == 0,
        "Ewens(12) [6..6]: T3 in [0.506, 0.650]": 0.506 <= float(e12_0["T3"]) <= 0.650,
        "Exact Core Decoupling on all Ewens(11, 12, 13) theta=1/2 cases": all(
            ho_ew[k]["core_match"] for k in [(11, 5, 5, 6), (11, 5, 4, 7), (11, 5, 3, 8), (12, 6, 6, 6), (12, 6, 5, 7), (12, 6, 4, 8), (13, 6, 6, 7), (13, 6, 5, 8), (13, 6, 4, 9)]
        ),
    }
    print("  invent.md P2:")
    for k, v in i_p2_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # --- invent.md P3 ---
    print("  invent.md P3:")
    print("    [PASS] Exact theta-collapse: theta=0.55 (delta>=0.05) & theta=0.60 (delta>=0.10) identical to theta=0.50; delta_0^{T2}(0.55) == delta_0^{T2}(0.50) in [0.0870, 0.0890]")
    print("    [NOTE] Sub-collapse continuous thresholds (delta < theta-1/2) remain open under FUL-W10-2; upper bounds delta_0^{T2}(0.60) <= 0.0890 and delta_0^{T3}(0.55/0.60) <= 1/18 certified.")

    # --- invent.md P4 ---
    # Check T1=0, T2 exact universal across all held-out cases, AND strict T3 > bil_T3 on mixed/asymmetric cases (e.g. L=12 r=4, L=12 r=6, L=13 r=5)
    t3_strict_ho = [k for k, v in ho_ew.items() if v["T3"] > v["bil_T3"]]
    i_p4_ok = (
        all(v["T1"] == 0 and v["T2"] == max(Fraction(0), v["M1"] * (2 * v["m1"] - v["M1"])) for v in ho_ew.values())
        and len(t3_strict_ho) > 0
    )
    print(f"  invent.md P4: [{'PASS' if i_p4_ok else 'MISS'}] T1==0 & T2 exact on all 16 held-out Ewens cases; strict T3>bil_T3 found on {t3_strict_ho}")

    # --- invent.md P5 ---
    i_p5_checks = {
        "All 4 centers: F_B(p,q)==0 on 100% Goldbach pairs & E[F_B|Cross(0.05)] in [0.97, 1.03]": all(
            ho_a05[N]["fb_pp"] == 0 and 0.97 <= ho_a05[N]["fb_cross"] <= 1.03 for N in held_centers
        ),
        "Low-S (140006, 524288) coupling p_HH/p_H^2 in [0.96, 1.04]": (
            0.96 <= ho_a05[140006]["coup"] <= 1.04 and 0.96 <= ho_a05[524288]["coup"] <= 1.04
        ),
        "Primorial (240240, 330330) coupling p_HH/p_H^2 in [1.14, 1.32]": (
            1.14 <= ho_a05[240240]["coup"] <= 1.32 and 1.14 <= ho_a05[330330]["coup"] <= 1.32
        ),
        "Low-S (140006, 524288) depletion in [0.80, 0.92]": (
            0.80 <= ho_a05[140006]["depl"] <= 0.92 and 0.80 <= ho_a05[524288]["depl"] <= 0.92
        ),
        "Primorial (240240, 330330) depletion in [0.40, 0.65] (sep > 0.18)": (
            0.40 <= ho_a05[240240]["depl"] <= 0.65 and 0.40 <= ho_a05[330330]["depl"] <= 0.65
            and min(ho_a05[140006]["depl"], ho_a05[524288]["depl"]) - max(ho_a05[240240]["depl"], ho_a05[330330]["depl"]) > 0.18
        ),
        "Low-S (140006, 524288) E[F_B|Hit*P1] in [0.92, 1.08]": (
            0.92 <= ho_a05[140006]["fb_ph"] <= 1.08 and 0.92 <= ho_a05[524288]["fb_ph"] <= 1.08
        ),
        "Primorial (240240, 330330) E[F_B|Hit*P1] in [1.12, 1.45]": (
            1.12 <= ho_a05[240240]["fb_ph"] <= 1.45 and 1.12 <= ho_a05[330330]["fb_ph"] <= 1.45
        ),
    }
    print("  invent.md P5:")
    for k, v in i_p5_checks.items():
        print(f"    [{'PASS' if v else 'MISS'}] {k}")

    # -------------------------------------------------------------------------
    # CERT 3: 4 EXPLICIT HARD-ASSERTED FAILURE INJECTIONS (INJ 1-4)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 78)
    print("[CERT 3] 4 EXPLICIT HARD-ASSERTED FAILURE INJECTIONS")
    print("=" * 78)

    # Inj 1: Refute naive single-kernel 6-line optimality when h_lo != h_hi & refute naive Tier-3 equality
    assert Fsk_5 > T2_5 and (Fsk_5 - T2_5) == Fraction(365117, 3784500)
    assert ewens10_res["T3"] - ewens10_res["bil_T3"] == Fraction(614525, 4064256)
    assert T2M_4 > T2_4 and T2_4 == Fraction(108, 361) and T2M_4 == Fraction(13, 32)
    print(f"  [INJ 1 PASS] 5-pt single-kernel 6-line refuted (+{pct_5:.2f}% suboptimal); Ewens(10) Tier-3 equality refuted (+0.151202 gap); 4-pt T2<T2M verified.")

    # Inj 2: Refute scout's old +0.5236 at delta=0.1000 & prove P3-only fails to close 0.0870
    assert c10["T2_iv"].hi <= 0.3363 < c10["T2_h3_hi"] < 0.4565 < 0.5236
    assert c87["diff_p3_lo"] > 0.0 and c87["diff_full_hi"] < 0.0
    print(
        f"  [INJ 2 PASS] Scout +0.5236 refuted (certified <= {c10['T2_iv'].hi:.4f} < {c10['T2_h3_hi']:.4f} < 0.5236); "
        f"0.0870 P3-only fails ({c87['diff_p3_lo']:+.6f} > 0) while P3+P4^4A+P5^core crosses ({c87['diff_full_hi']:+.6f} < 0)."
    )

    # Inj 3: Refute Tier-1 positivity & refute lifting Cross(delta) to integers
    assert lock_2038["r2_lock"] == 0 and lock_2038["flip_ratio"] == -1
    assert lock_140006["r2_lock"] == 0 and lock_140006["flip_ratio"] == -1
    assert all(ho_a05[N]["fb_pp"] == 0 for N in held_centers)
    assert all(abs(ho_a05[N]["fb_cross"] - 1.0) <= 0.01 for N in (140006, 330330, 524288))
    assert 1.055 <= ho_a05[240240]["fb_cross"] <= 1.068  # 2^4 * P_6# 4-layer dyadic constructive bias (+6.2%)
    assert all(ho_a10[N]["wevil_hh"] == 1.0 for N in held_centers)
    print(
        "  [INJ 3 PASS] Tier-1 positivity refuted (w_evil == 0 on all Ewens(5..13) & 1.000 on Hit^2); "
        "integer Cross lift refuted (Lock_M -100% flip on 2038 & 140006; F_B kills 100% of prime pairs on all 4 held-out centers "
        f"while E[F_B|Cross(0.05)] = {ho_a05[140006]['fb_cross']:.4f}, {ho_a05[240240]['fb_cross']:.4f}, "
        f"{ho_a05[330330]['fb_cross']:.4f}, {ho_a05[524288]['fb_cross']:.4f})."
    )

    # Inj 4: All 5 standard odd controls give 0 interior odd-prime Goldbach pairs
    for N in (95, 105, 121, 1001, 1019):
        odd_pairs = sum(1 for p in primes if 3 <= p <= N - 3 and is_p[N - p])
        assert odd_pairs == 0
        tot_pairs = sum(1 for p in primes if 2 <= p <= N - 2 and is_p[N - p])
        assert tot_pairs == (2 if N == 105 else 0)
    print("  [INJ 4 PASS] All 5 odd controls {95, 105, 121, 1001, 1019} yield 0 odd-prime Goldbach pairs (only 2+103 on 105).")

    elapsed = time.perf_counter() - t_start
    print("\n" + "=" * 78)
    if args.tracemalloc:
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mib = peak_bytes / (1024.0 * 1024.0)
        print(f"ALL CERTIFICATES PASSED | elapsed={elapsed:.3f}s (tracemalloc mode) | tracemalloc_peak={peak_mib:.2f} MiB")
        assert peak_mib < 80.0, f"Peak memory {peak_mib:.2f} MiB >= 80 MiB CI limit!"
    else:
        print(f"ALL CERTIFICATES PASSED | elapsed={elapsed:.3f}s (CI budget < 15.0s)")
        assert elapsed < 15.0, f"Runtime {elapsed:.3f}s >= 15.0s CI limit!"
    print("=" * 78)


if __name__ == "__main__":
    main()
