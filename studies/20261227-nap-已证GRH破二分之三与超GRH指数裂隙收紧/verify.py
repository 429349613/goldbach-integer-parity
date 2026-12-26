#!/usr/bin/env python3
"""
SV-103 Offline Verification Suite:
Proved-GRH Zero-Gap Break Below 3/2 & Super-GRH Two-Sided Exponential-Chasm Squeeze.

Author:       nap
Date:         2026-12-27
Dependencies: Pure Python 3.12+ standard library only (zero external packages, offline).
Invocation:   py -3 -E -S -B -X utf8 verify.py
Target time:  < 24 seconds (100% deterministic, zero Monte Carlo in any certificate).

Suites (100% hostile-audit repaired):
  [SUITE 1] Proved-GRH (theta = 1/2^-) Universal 3/2 Obstruction for Pure f = 1 + lam*V
            (4-line h_triangle proof + exact Q Ewens(2m, m) m = 3, 4, 5, 6).
  [SUITE 2] Proved-GRH Zero-Sampling-Gap Upper Bound M_{+,U}^*(1/2^-) <= 2963/2000 = 1.4815 < 3/2:
            denominator-free all-k V_poly4, exact symbolic Q k <= 5 Billingsley cascade,
            18 exact 4D simplices (vol = 11/46080), 46/46 exact Q-integer Bernstein proofs (291 leaves).
  [SUITE 3] Proved-GRH Zero-Quadrature Lower Bound M_{+,U}^*(1/2^-) >= 1.336545793925
            (re-certified >= 1.336546551744 via IEEE-754-free 2^80 big-int Buchstab S=32768 +
            60-digit Decimal E[B_1] + Concave Hyperbox CS r=1..5) + Live Ceiling Hierarchy
            (Pure Level-2 Put_2 = 1.334032, 7-slab bracket [1.337395, 1.339605] < 1.3400,
            audited live L1 + 0.25*L2 = 1.337412).
  [SUITE 4] Super-GRH (theta = 1 - c) Audited Dual Obstructions & ALL 7/7 Zero-Quadrature
            Level-1 Signed Putinar M_LB Records (repaired alpha*M_0 - 1 derivative + exact
            rational m_hi overlap + 60-digit Decimal outward log).
  [SUITE 5] Super-GRH Primal eta = 1 Sharpening & Repaired Complex-Renewal Dichotomy:
            global 4(e-2)/(e^{1/c}+3e-7) >= 2.4847*e^{-1/c}, O(h^3) contractive G_Unif
            (width 3.32e-8 at U=20), c <= 1/6 law >= 3.9719*e^{-1/c}, ALL 9/9 12-decimal M_UB
            records, complex A_abs = 0.987159 < 1, discrete (1-z)^2(1+alpha*z) = 1.482333 < 3/2,
            and TRUE integer-k full Re(D_1) negative witnesses for both parities.
  [SUITE 6] Exact-Q Ewens(L, L-k) Scaling: lower-triangular H_small with diagonal (-1)^L prod(pi),
            ALL 31 exact-Q Strong-Duality theorems, BLIND exact-Q Simplex spot-checks (raw divisor
            incidence k=6 L=7..10 & blind R-Simplex k=4 L=13,14; k=5 L=12), P_2 + c-smooth Gaussian
            duals, and unified 60-digit Decimal strictly outward-rounded phase-band tables.
"""

import cmath
import heapq
import math
import random
import time
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, lcm

getcontext().prec = 60

F = Fraction
ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
INF = math.inf
NINF = -math.inf
_NA = math.nextafter

SV85_UB_FRAC = F(6209621, 4098500)
PRIOR_DARBOUX_LB = Decimal("1.335047747832079")
PRIOR_PURE_L1_LB = Decimal("1.333374488509291")


# ============================================================================
# STRICT OUTWARD-ROUNDED IEEE-754 INTERVAL & 60-DIGIT DECIMAL UTILITIES
# ============================================================================

def dn(x):
    return _NA(x, NINF)


def up(x):
    return _NA(x, INF)


def frac_to_iv(fr):
    """Exact strict outward IEEE-754 enclosure [lo, hi] of a Fraction."""
    v = float(fr)
    fv = F(v)
    if fv == fr:
        return (v, v)
    return (v, _NA(v, INF)) if fv < fr else (_NA(v, NINF), v)


def iv_add(a, b):
    return (_NA(a[0] + b[0], NINF), _NA(a[1] + b[1], INF))


def iv_sub(a, b):
    return (_NA(a[0] - b[1], NINF), _NA(a[1] - b[0], INF))


def iv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = p0 if p0 < p1 else p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    hi = p0 if p0 > p1 else p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    return (_NA(lo, NINF), _NA(hi, INF))


def iv_div(a, b):
    assert b[0] > 0.0
    ps = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    return (_NA(min(ps), NINF), _NA(max(ps), INF))


def dec_log_iv(fr):
    """Strict outward float interval for ln(fr) computed via 60-digit Decimal."""
    d_val = Decimal(fr.numerator) / Decimal(fr.denominator)
    fl = float(d_val.ln())
    return (_NA(_NA(fl, NINF), NINF), _NA(_NA(fl, INF), INF))


def dec_exp_iv(u_fl):
    """Strict outward float interval for exp(u_fl) computed via 60-digit Decimal."""
    fl = float(Decimal.from_float(u_fl).exp())
    return (_NA(_NA(fl, NINF), NINF), _NA(_NA(fl, INF), INF))


def exp_iv(a):
    return (_NA(math.exp(a[0]), NINF), _NA(math.exp(a[1]), INF))


def dec_from_frac(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def dec_from_float(x):
    return dec_from_frac(F(x))


def fmt_floor_dec(val_dec, places):
    q = Decimal(10) ** (-places)
    s = str(val_dec.quantize(q, rounding=ROUND_FLOOR))
    assert Decimal(s) <= val_dec
    return s


def fmt_ceil_dec(val_dec, places):
    q = Decimal(10) ** (-places)
    s = str(val_dec.quantize(q, rounding=ROUND_CEILING))
    assert Decimal(s) >= val_dec
    return s


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def ewens_prob_frac(pi):
    cnt = Counter(pi)
    denom = 1
    for part, mult in cnt.items():
        denom *= (part ** mult) * factorial(mult)
    return F(1, denom)


def sub_mult(sub_c, pi_c):
    ans = 1
    for part, req in sub_c.items():
        have = pi_c.get(part, 0)
        if have < req:
            return 0
        ans *= math.comb(have, req)
    return ans


def eval_lam_ewens_q(pi, z):
    dp = [0] * z
    dp[0] = 1
    for a in pi:
        if a < z:
            for s in range(z - 1, a - 1, -1):
                dp[s] -= dp[s - a]
    return sum(F(dp[s]) * (ONE - F(s, z)) for s in range(z))


def eval_lam_ewens_fl(pi, z):
    dp = [0] * z
    dp[0] = 1
    for a in pi:
        if a < z:
            for s in range(z - 1, a - 1, -1):
                dp[s] -= dp[s - a]
    invz = 1.0 / z
    return sum(dp[s] * (1.0 - s * invz) for s in range(z))


def exact_solve_frac(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != ZERO), None)
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv = ONE / M[col][col]
        mc = M[col]
        for j in range(col, n + 1):
            if mc[j] != ZERO:
                mc[j] *= inv
        for r in range(n):
            if r != col and M[r][col] != ZERO:
                fac = M[r][col]
                mr = M[r]
                for j in range(col, n + 1):
                    if mc[j] != ZERO:
                        mr[j] -= fac * mc[j]
    return [M[i][n] for i in range(n)]


# ============================================================================
# SUITE 1: PROVED-GRH UNIVERSAL 3/2 OBSTRUCTION FOR PURE f = 1 + lam*V
# ============================================================================

def run_suite_1():
    t0 = time.perf_counter()
    print("=" * 92)
    print("[SUITE 1] Proved-GRH Universal Obstruction: Pure Sub-theta Modulation f = 1 + lam*V")
    print("          CANNOT Break 3/2 = 1.5000 (Even Signed!) for ANY V in V_{1/2}, V(P_1) = 1")
    print("=" * 92)

    E_P1 = F(-1)
    E_P2 = F(3, 2)
    E_T3 = F(-1, 2)
    assert E_P1 + E_P2 + E_T3 == ZERO
    rhs_const = -(E_P1 + (-E_P2) + E_T3)
    pos_mass = E_P2 + (-E_T3)
    floor_pure_V = rhs_const / pos_mass
    assert floor_pure_V == F(3, 2)
    print(f"  [1.1] Continuum h_tri in V_{{1/2}}^perp exact conservation: E_P1={E_P1}, E_P2={E_P2}, E_T3={E_T3}")
    print(f"        Universal floor for ANY pure f = 1 + lam*V (V in V_{{1/2}}): M >= {rhs_const}/{pos_mass} = {float(floor_pure_V):.6f}  PASS")

    for m in (3, 4, 5, 6):
        L = 2 * m
        pis = list(partitions(L))
        probs = {pi: ewens_prob_frac(pi) for pi in pis}
        cnts = {pi: Counter(pi) for pi in pis}
        divs = [()]
        for s in range(1, m + 1):
            divs.extend(partitions(s))
        hw = {pi: ZERO for pi in pis}
        norm_q = F(6, (m - 1) * (m - 2))
        hw[(L,)] = -ONE
        for u in range(1, m):
            hw[(L - u, u)] = F(u - 1, 2) * norm_q
        for pi in pis:
            if len(pi) == 3 and pi[0] <= m - 1:
                hw[pi] = -F(pi[0] * pi[1] * pi[2]) * probs[pi] * norm_q
        for S in divs:
            Sc = Counter(S)
            val = sum(F(sub_mult(Sc, cnts[pi])) * hw[pi] for pi in pis if hw[pi] != ZERO)
            assert val == ZERO
        e_p1 = hw[(L,)]
        e_p2 = sum(hw[pi] for pi in pis if len(pi) == 2)
        e_t3 = sum(hw[pi] for pi in pis if len(pi) == 3)
        assert e_p1 == F(-1) and e_p2 == F(3, 2) and e_t3 == F(-1, 2)
        assert (-(e_p1 - e_p2 + e_t3)) / (e_p2 - e_t3) == F(3, 2)
    print(f"  [1.2] Discrete Ewens(2m, m) exact Q h_tri^(m) in V_m^perp (m = 3, 4, 5, 6): ALL 4 exact 3/2  PASS ({time.perf_counter()-t0:.2f}s)")


# ============================================================================
# SUITE 2: PROVED-GRH ZERO-SAMPLING-GAP UPPER BOUND (M <= 2963/2000 = 1.4815)
# ============================================================================

O4 = (0, 0, 0, 0)


class P4(dict):
    """Exact rational 4-variable polynomial over Q."""
    def __init__(self, v):
        if not isinstance(v, dict):
            v = {O4: F(v)}
        super().__init__((e, t) for e, t in v.items() if t)

    def __add__(self, other):
        r = self.copy()
        for e, v in (other if isinstance(other, P4) else P4(other)).items():
            nv = r.get(e, ZERO) + v
            if nv:
                r[e] = nv
            elif e in r:
                del r[e]
        return P4(r)

    __radd__ = __add__

    def __neg__(self):
        return P4({e: -v for e, v in self.items()})

    def __sub__(self, other):
        return self + (-(other if isinstance(other, P4) else P4(other)))

    def __rsub__(self, other):
        return (other if isinstance(other, P4) else P4(other)) + (-self)

    def __mul__(self, other):
        if not isinstance(other, P4):
            f = F(other)
            if not f:
                return P4({})
            return P4({e: v * f for e, v in self.items()})
        r = {}
        for (a0, a1, a2, a3), v in other.items():
            for (i0, i1, i2, i3), w in self.items():
                e = (a0 + i0, a1 + i1, a2 + i2, a3 + i3)
                r[e] = r.get(e, ZERO) + v * w
        return P4(r)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (ONE / F(other))

    def integrate(self, dim, lo, hi):
        if not self:
            return P4(0)
        m = max(e[dim] for e in self) + 1
        p_hi = hi if isinstance(hi, P4) else P4(hi)
        p_lo = lo if isinstance(lo, P4) else P4(lo)
        pw_hi, pw_lo = [P4(1)], [P4(1)]
        for _ in range(m):
            pw_hi.append(pw_hi[-1] * p_hi)
            pw_lo.append(pw_lo[-1] * p_lo)
        base = {k: {} for k in range(1, m + 1)}
        for e, v in self.items():
            a = e[:dim] + (0,) + e[dim + 1:]
            base[e[dim] + 1][a] = v
        out = P4(0)
        for k in range(1, m + 1):
            if base[k]:
                out = out + P4(base[k]) * ((pw_hi[k] - pw_lo[k]) / k)
        return out

    def permute(self, p):
        return P4({(e[p[0]], e[p[1]], e[p[2]], e[p[3]]): v for e, v in self.items()})

    def scalar(self):
        assert set(self) <= {O4}
        return self.get(O4, ZERO)


def iz_add(a, b, sc=1):
    r = a.copy()
    for e, v in b.items():
        nv = r.get(e, 0) + sc * v
        if nv:
            r[e] = nv
        elif e in r:
            del r[e]
    return r


def iz_mul(a, b):
    r = {}
    for (a0, a1, a2, a3), v in a.items():
        for (i0, i1, i2, i3), w in b.items():
            e = (a0 + i0, a1 + i1, a2 + i2, a3 + i3)
            r[e] = r.get(e, 0) + v * w
    return {e: v for e, v in r.items() if v}


def iz_sub_affine(poly_p4, aff_p4s):
    den_p = lcm(*(v.denominator for v in poly_p4.values())) if poly_p4 else 1
    p_iz = {e: int(v * den_p) for e, v in poly_p4.items()}
    den_a = 1
    for ap in aff_p4s:
        for v in ap.values():
            den_a = lcm(den_a, v.denominator)
    a_izs = [{e: int(v * den_a) for e, v in ap.items()} for ap in aff_p4s]
    tot_deg = max(sum(e) for e in p_iz) if p_iz else 0
    maxes = [max((e[dim] for e in p_iz), default=0) for dim in range(4)]
    tabs = []
    for dim in range(4):
        t = [{O4: 1}]
        for _ in range(maxes[dim]):
            t.append(iz_mul(t[-1], a_izs[dim]))
        tabs.append(t)
    den_a_pows = [den_a ** k for k in range(tot_deg + 1)]
    grp3 = {}
    for (i0, i1, i2, i3), val in p_iz.items():
        grp3.setdefault((i0, i1, i2), []).append((i3, val * den_a_pows[tot_deg - (i0 + i1 + i2 + i3)]))
    grp2 = {}
    for (i0, i1, i2), lst in grp3.items():
        p3 = {}
        for i3, v in lst:
            p3 = iz_add(p3, tabs[3][i3], v)
        grp2.setdefault((i0, i1), []).append((i2, p3))
    grp1 = {}
    for (i0, i1), lst in grp2.items():
        p2 = {}
        for i2, p3 in lst:
            p2 = iz_add(p2, iz_mul(tabs[2][i2], p3)) if i2 else iz_add(p2, p3)
        grp1.setdefault(i0, []).append((i1, p2))
    res = {}
    for i0, lst in grp1.items():
        p1 = {}
        for i1, p2 in lst:
            p1 = iz_add(p1, iz_mul(tabs[1][i1], p2)) if i1 else iz_add(p1, p2)
        res = iz_add(res, iz_mul(tabs[0][i0], p1)) if i0 else iz_add(res, p1)
    return res, den_p * den_a_pows[tot_deg]


@cache
def splits(n, k):
    if k == 1:
        return [(n,)]
    return [(i, *s) for i in range(n + 1) for s in splits(n - i, k - 1)]


@cache
def bern_plan(n, d, i, j):
    groups = {}
    for k, e in enumerate(splits(n, d + 1)):
        key = tuple(u for a, u in enumerate(e) if a != i and a != j)
        groups.setdefault(key, []).append((e[j], k))
    return [[v for _, v in sorted(s)] for s in groups.values()]


@cache
def _bern_multinom(rem, d):
    facs = [factorial(k) for k in range(rem + 1)]
    fr = facs[rem]
    out = []
    for h in splits(rem, d + 1):
        denom = 1
        for hi in h:
            denom *= facs[hi]
        out.append((h, fr // denom))
    return out


def iz_to_bern(p_iz, den, d):
    n = max(sum(e) for e in p_iz) if p_iz else 1
    out = dict.fromkeys(splits(n, d + 1), 0)
    for e0, val in p_iz.items():
        e = (0, *e0[:d])
        rem = n - sum(e)
        e0_0 = e[0]
        if d == 4:
            e1, e2, e3, e4 = e[1], e[2], e[3], e[4]
            for h, mn in _bern_multinom(rem, 4):
                a = (e0_0 + h[0], e1 + h[1], e2 + h[2], e3 + h[3], e4 + h[4])
                out[a] += val * mn
        else:
            for h, mn in _bern_multinom(rem, d):
                a = tuple(i + j for i, j in zip(e, h))
                out[a] += val * mn
    facs = [factorial(k) for k in range(n + 1)]
    res = []
    for a, v in out.items():
        c = v
        for ai in a:
            c *= facs[ai]
        res.append(c)
    return res, n, den * facs[n]


def split_bern(coeff, n, d, i, j):
    x, y = [0] * len(coeff), [0] * len(coeff)
    for ids in bern_plan(n, d, i, j):
        vals = [coeff[k] for k in ids]
        for step in range(len(ids)):
            sh = n - step
            x[ids[step]] = vals[0] << sh
            y[ids[-1 - step]] = vals[-1] << sh
            vals = [a + b for a, b in zip(vals, vals[1:])]
    return x, y


def check_bern_nonneg(ctrl, n, d, max_leaves=1500):
    corners = [(0,) * d] + [tuple(int(i == j) for j in range(d)) for i in range(d)]
    pending = [(ctrl, corners, 0)]
    sp = splits(n, d + 1)
    ends = [k for k, e in enumerate(sp) if n in e]
    pairs = list(combinations(range(d + 1), 2))
    leaves = depth = 0
    while pending:
        b, v, m = pending.pop()
        if min(b) >= 0:
            leaves += 1
            if m > depth:
                depth = m
            continue
        for k in ends:
            if b[k] < 0:
                return False, leaves, depth
        if leaves + len(pending) > max_leaves:
            return False, leaves, depth
        i, j = max(pairs, key=lambda ij: sum((a - b2) ** 2 for a, b2 in zip(v[ij[0]], v[ij[1]])))
        mids = tuple(a + b2 for a, b2 in zip(v[i], v[j]))
        vv = [tuple(2 * a for a in p) for p in v]
        left, right = split_bern(b, n, d, i, j)
        for arr, t_idx in ((left, j), (right, i)):
            z = vv.copy()
            z[t_idx] = mids
            pending.append((arr, z, m + 1))
    return True, leaves, depth


def clip_simplex(verts, fn):
    vals = [fn(v) for v in verts]
    neg = [v for v, val in zip(verts, vals) if val < ZERO]
    pos = [v for v, val in zip(verts, vals) if val > ZERO]
    zer = [v for v, val in zip(verts, vals) if val == ZERO]
    if not pos:
        return [verts], []
    if not neg:
        return [], [verts]

    def interp(u, w):
        vu, vw = fn(u), fn(w)
        t = (-vu) / (vw - vu)
        return tuple(u[r] + t * (w[r] - u[r]) for r in range(len(u)))

    def split_side(A, B, bz):
        p, q = len(A), len(B)
        if p == 1:
            return [bz + [A[0]] + [interp(A[0], b) for b in B]]
        if q == 1:
            b0 = B[0]
            cs = [interp(a, b0) for a in A]
            return [bz + A[:i + 1] + cs[i:] for i in range(p)]
        mp = interp(A[0], B[0])
        return split_side(A, B[1:], bz + [mp]) + split_side(A[1:], B, bz + [mp])

    return split_side(neg, pos, zer), split_side(pos, neg, zer)


def det_frac(M):
    n = len(M)
    A = [list(row) for row in M]
    det = ONE
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != ZERO), None)
        if piv is None:
            return ZERO
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        inv = ONE / A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != ZERO:
                fac = A[r][i] * inv
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return det


def simp_vol(verts):
    d = len(verts[0])
    M = [[verts[j][r] - verts[0][r] for r in range(d)] for j in range(1, d + 1)]
    return abs(det_frac(M)) / F(factorial(d))


def run_suite_2():
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("[SUITE 2] Proved-GRH Zero-Sampling-Gap Upper Bound: M_{+,U}^*(1/2^-) <= 2963/2000 = 1.4815")
    print("          All-k V_poly4 + k <= 5 Exact Symbolic Q Cascade + 46/46 Q-Bernstein Proofs")
    print("=" * 92)

    X0, X1, X2, X3 = (P4({tuple(int(i == j) for j in range(4)): ONE}) for i in range(4))
    assert (ONE - X0) * (ONE + X0 + X0 * X0) == ONE - X0 * X0 * X0

    def eval_V_poly4(xs, strict=True):
        s1 = sum(x for x in xs if (x < HALF if strict else x <= HALF))
        s2 = sum(F(2) * xs[i] * xs[j] * (F(2) + xs[i] + xs[j] + xs[i] ** 2 + xs[j] ** 2)
                 for i in range(len(xs)) for j in range(i + 1, len(xs))
                 if ((xs[i] + xs[j] < HALF) if strict else (xs[i] + xs[j] <= HALF)))
        return ONE - F(2) * s1 + s2

    eps = F(1, 10 ** 6)
    test_pts = [tuple([F(1, k)] * k) for k in range(1, 16)] + [
        (HALF, F(1, 4), F(1, 4)),
        (HALF, HALF - eps, eps),
        (F(1, 3), F(1, 6), F(1, 3), F(1, 6)),
        (F(1, 4) - eps, F(1, 4) - eps, F(1, 4) - eps, F(1, 4) + F(3) * eps),
        (F(3, 8),) + (F(1, 8),) * 5,
    ]
    for xs_t in test_pts:
        assert sum(xs_t) == ONE
        for st in (True, False):
            vv = eval_V_poly4(xs_t, st)
            assert -ONE <= vv <= ONE
    print(f"  [2.1] V_poly4 in V_{{1/2}} cap [-1, +1] exact identity + {len(test_pts)*2} Q stress checks       PASS")

    W4_RAW = [F(s) for s in [
        '-5313/2500', '-203933/2500', '153073/2000', '25399/250', '-27233/5000',
        '-481271/5000', '2488/125', '33211/1250', '-7781/400',
    ]]
    W5_RAW = [F(s) for s in [
        '-4181/10000', '923899/10000', '-42269/1000', '-4804963/10000', '62329/5000',
        '1717379/10000', '-44217/10000', '-930499/10000', '28711/2500', '-122343/5000',
    ]]
    a, b, c, d = X0, X1, X2, ONE - X0 - X1 - X2
    e2 = a * b + a * c + a * d + b * c + b * d + c * d
    e3 = a * b * c + a * b * d + a * c * d + b * c * d
    e4 = a * b * c * d
    u2, u3, u4 = 8 * (e2 - F(5, 16)), 16 * (e3 - F(1, 32)), 256 * (e4 - F(1, 512))
    u2_2 = u2 * u2
    w4_p = sum((W4_RAW[i] * 256 * p for i, p in enumerate(
        (P4(1), u2, u3, u2_2, u4, u2 * u3, u2_2 * u2, u3 * u3, u2 * u4))), P4(0))

    xs = (X0, X1, X2, X3, ONE - X0 - X1 - X2 - X3)
    e2_5 = sum((xs[i] * xs[j] for i in range(5) for j in range(i + 1, 5)), P4(0))
    e3_5 = sum((xs[i] * xs[j] * xs[k] for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)), P4(0))
    e4_5 = sum((xs[i] * xs[j] * xs[k] * xs[l]
                for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5) for l in range(k + 1, 5)), P4(0))
    e5_5 = xs[0] * xs[1] * xs[2] * xs[3] * xs[4]
    v2, v3 = 5 * (e2_5 - F(9, 25)), 25 * (e3_5 - F(3, 50))
    v4, v5 = 250 * (e4_5 - F(1, 200)), 3125 * (e5_5 - F(1, 6250))
    v2_2 = v2 * v2
    w5_p = sum((W5_RAW[i] * 3125 * p for i, p in enumerate(
        (P4(1), v2, v3, v2_2, v4, v2 * v3, v5, v2_2 * v2, v3 * v3, v2 * v4))), P4(0))

    c4 = w4_p.integrate(2, HALF - X0 - X1, HALF)
    h2d4 = c4.integrate(1, 0, HALF - X0) / 3 - w4_p.integrate(2, 0, ONE - X0 - X1).integrate(1, HALF - X0, HALF) / 6
    h3d4 = -c4 / 2

    c5 = w5_p.integrate(3, HALF - X0 - X1 - X2, HALF)
    T5A = c5.integrate(2, 0, HALF - X0 - X1)
    Bin = w5_p.integrate(3, 0, ONE - X0 - X1 - X2)
    T5B = Bin.integrate(2, HALF - X0 - X1, HALF)
    h2d5 = (-T5A.integrate(1, 0, HALF - X0) / 8 + T5B.integrate(1, 0, HALF - X0) / 8
            - Bin.integrate(2, 0, ONE - X0 - X1).integrate(1, HALF - X0, HALF) / 24)
    h3d5 = T5A / 3 - T5B / 6
    h4d5 = -c5 / 2

    E_P2_4 = h2d4.integrate(0, 0, HALF).scalar()
    E_P3_4 = (h3d4.integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 2).scalar()
    E_Q4_A = (c4.integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 24).scalar()
    E_Q4_B = (w4_p.integrate(2, 0, ONE - X0 - X1).integrate(1, HALF - X0, HALF).integrate(0, 0, HALF) / 24).scalar()
    assert E_P2_4 + E_P3_4 + E_Q4_A + E_Q4_B == ZERO

    E_P2_5 = h2d5.integrate(0, 0, HALF).scalar()
    E_P3_5 = (h3d5.integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 2).scalar()
    E_P4_5 = (h4d5.integrate(2, 0, HALF - X0 - X1).integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 6).scalar()
    E_O5_A = (T5A.integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 120).scalar()
    E_O5_B = (T5B.integrate(1, 0, HALF - X0).integrate(0, 0, HALF) / 120).scalar()
    E_O5_C = (Bin.integrate(2, 0, ONE - X0 - X1).integrate(1, HALF - X0, HALF).integrate(0, 0, HALF) / 120).scalar()
    h1_by_cons = -(E_P2_5 + E_P3_5 + E_P4_5 + E_O5_A + E_O5_B + E_O5_C)
    h1_by_mob = (-2 * (X0 * h2d5)).integrate(0, 0, HALF).scalar()
    assert h1_by_cons == h1_by_mob and h1_by_cons != ZERO

    sc = -ONE / h1_by_cons
    w4_p *= sc
    w5_p *= sc
    h2d = (h2d4 + h2d5) * sc
    h3d = (h3d4 + h3d5) * sc
    h4d = h4d5 * sc
    assert h3d == h3d.permute((1, 0, 2, 3))
    assert h4d == h4d.permute((1, 0, 2, 3)) and h4d == h4d.permute((0, 2, 1, 3))
    h5_full = e5_5 * w5_p
    h4_full = e4 * w4_p
    print("  [2.2] Exact symbolic Q 0/1/2/3-mark Billingsley cascade + symmetry (h_1=-1, h_1^(4)=0)     PASS")

    base5 = [
        (ONE, ZERO, ZERO, ZERO),
        (HALF, HALF, ZERO, ZERO),
        (F(1, 3), F(1, 3), F(1, 3), ZERO),
        (F(1, 4), F(1, 4), F(1, 4), F(1, 4)),
        (F(1, 5), F(1, 5), F(1, 5), F(1, 5)),
    ]
    O5_SIMPS, _ = clip_simplex(base5, lambda v: v[0] - HALF)
    for fn in (lambda v: v[0] + v[1] - HALF, lambda v: v[0] + v[2] - HALF, lambda v: v[0] + v[3] - HALF,
               lambda v: ONE - v[1] - v[2] - v[3] - HALF, lambda v: v[1] + v[2] - HALF):
        nxt = []
        for smp in O5_SIMPS:
            ng, ps = clip_simplex(smp, fn)
            nxt.extend(ng)
            nxt.extend(ps)
        O5_SIMPS = nxt
    vol_o5 = sum(simp_vol(smp) for smp in O5_SIMPS)
    assert len(O5_SIMPS) == 18 and vol_o5 == F(11, 46080)
    # Verify all 10 pair sums are sign-constant on every simplex
    for smp in O5_SIMPS:
        v5s = [v + (ONE - sum(v),) for v in smp]
        for i, j in combinations(range(5), 2):
            vals = [v5[i] + v5[j] - HALF for v5 in v5s]
            assert not (any(x < ZERO for x in vals) and any(x > ZERO for x in vals))

    t_f = F(13, 25)
    MAX_F = F(2963, 2000)
    assert F(2) - t_f == F(37, 25) <= MAX_F

    def pair_poly(pa, pb):
        return 2 * pa * pb * (2 + pa + pb + pa * pa + pb * pb)

    tot_leaves = max_depth = n_checks = 0
    ch_masks = set()

    def verify_ch(name, d, p_iz, den):
        nonlocal tot_leaves, max_depth, n_checks
        ctrl, deg, sc_i = iz_to_bern(p_iz, den, d)
        ok_lo, lv_lo, dp_lo = check_bern_nonneg(ctrl, deg, d)
        m_num, m_den = MAX_F.numerator * sc_i, MAX_F.denominator
        ctrl_hi = [m_num - m_den * c for c in ctrl]
        ok_hi, lv_hi, dp_hi = check_bern_nonneg(ctrl_hi, deg, d)
        assert ok_lo and ok_hi, f"Bernstein proof FAILED on {name}"
        tot_leaves += lv_lo + lv_hi
        max_depth = max(max_depth, dp_lo, dp_hi)
        n_checks += 2

    u = X0 / 2
    verify_ch("P2", 1, *iz_sub_affine((ONE - t_f) * (2 - 2 * X0) + t_f * (ONE + X0 * (ONE - X0) * h2d),
                                      (u, P4(0), P4(0), P4(0))))
    u1, u2 = X0 / 4, X0 / 4 + X1 / 2
    verify_ch("P3_out", 2, *iz_sub_affine(
        (ONE - t_f) * (2 * (X0 + X1) - pair_poly(X0, X1)) + t_f * (ONE + X0 * X1 * (ONE - X0 - X1) * h3d),
        (u1, u2, P4(0), P4(0))))
    w3 = X2 / 3
    w2 = X1 / 2 + w3
    w1 = X0 + w2
    zs4 = (X0, X1, X2, ONE - X0 - X1 - X2)
    for sig in (-1, 1):
        ts = [sig * w for w in (w1, w2, w3)]
        p0 = (ONE + sum(ts, P4(0))) / 4
        z = [p0] + [(ONE + w) / 2 - p0 for w in ts]
        fV4 = sum((pair_poly(zs4[i], zs4[j]) for i, j in combinations(range(4), 2) if (i == 0) == (sig < 0)), P4(0))
        verify_ch(f"Q4({sig:+d})", 3, *iz_sub_affine((ONE - t_f) * fV4 + t_f * (ONE + h4_full),
                                                     (z[0], z[1], z[2], P4(0))))
    u1 = X2 / 6
    u2 = X1 / 4 + X2 / 6
    u3 = X0 / 2 + X1 / 4 + X2 / 6
    fV4o = 2 - 2 * (X0 + X1 + X2) + pair_poly(X0, X1) + pair_poly(X0, X2) + pair_poly(X1, X2)
    verify_ch("P4_out", 3, *iz_sub_affine(
        (ONE - t_f) * fV4o + t_f * (ONE + X0 * X1 * X2 * (ONE - X0 - X1 - X2) * h4d),
        (u1, u2, u3, P4(0))))
    bvars = (X0, X1, X2, X3)
    f5_by_mask = {}
    for idx_s, smp in enumerate(O5_SIMPS):
        xs_aff = []
        for dim in range(4):
            expr = P4(smp[0][dim])
            for k in range(4):
                diff = smp[k + 1][dim] - smp[0][dim]
                if diff:
                    expr = expr + bvars[k] * diff
            xs_aff.append(expr)
        c4c = tuple(sum(v[d] for v in smp) / F(5) for d in range(4))
        c5c = c4c + (ONE - sum(c4c),)
        mask = tuple((i, j) for i, j in combinations(range(5), 2) if c5c[i] + c5c[j] < HALF)
        ch_masks.add(mask)
        if mask not in f5_by_mask:
            fV5 = P4(2) - sum((pair_poly(xs[i], xs[j]) for i, j in mask), P4(0))
            f5_by_mask[mask] = (ONE - t_f) * fV5 + t_f * (ONE + h5_full)
        verify_ch(f"O5[{idx_s:2d}]", 4, *iz_sub_affine(f5_by_mask[mask], tuple(xs_aff)))

    assert len(ch_masks) == 6 and n_checks == 46 and tot_leaves == 291
    print(f"  [2.3] Ordered Omega_5^in exact triangulation: 18 4D simplices, 6 chambers, vol = {vol_o5}  PASS")
    print(f"  [2.4] Analytic strata: P_1 = 0, T_{{<1/2}} === {F(2)-t_f}, k >= 6 in [{t_f}, {F(2)-t_f}]            PASS")
    print(f"  [2.5] ALL {n_checks}/{n_checks} exact Q-integer Bernstein proofs PASSED (leaves={tot_leaves}, max_depth={max_depth})!")
    print(f"        >>> CERTIFIED ZERO-SAMPLING-GAP UB: M_{{+,U}}^*(1/2^-) <= {MAX_F} = {float(MAX_F):.8f} < 3/2 <<< ({time.perf_counter()-t0:.2f}s)")
    return MAX_F, tot_leaves


# ============================================================================
# SUITE 3: PROVED-GRH ZERO-QUADRATURE LOWER BOUND & LIVE CEILING HIERARCHY
# ============================================================================

def build_bigint_buchstab(S=32768, BLK=64, BITS=80):
    """100% IEEE-754-free 2^80 fixed-point big-int outward enclosure of Buchstab omega on [1, 4]."""
    ONE_Q = 1 << BITS
    N = 3 * S
    U_lo = [ONE_Q] * (N + 1)
    U_hi = [ONE_Q] * (N + 1)
    C_lo_q = [0] * N
    C_hi_q = [0] * N
    for i in range(S):
        C_lo_q[i] = (ONE_Q * S) // (S + i + 1)
        C_hi_q[i] = (ONE_Q * S + (S + i) - 1) // (S + i)
    for i in range(S, N):
        U_lo[i + 1] = U_lo[i] + (C_lo_q[i - S] // S)
        U_hi[i + 1] = U_hi[i] + ((C_hi_q[i - S] + S - 1) // S)
        C_lo_q[i] = (U_lo[i] * S) // (S + i + 1)
        C_hi_q[i] = (U_hi[i + 1] * S + (S + i) - 1) // (S + i)
    scale_inv = math.ldexp(1.0, -BITS)
    na, ni, pi = _NA, NINF, INF
    C_lo = [na(q * scale_inv, ni) for q in C_lo_q]
    C_hi = [na(q * scale_inv, pi) for q in C_hi_q]
    for i in range(0, N, 1024):
        assert F(C_lo[i]) <= F(C_lo_q[i], ONE_Q) <= F(C_hi_q[i], ONE_Q) <= F(C_hi[i])
    nb = (N + BLK - 1) // BLK
    B_lo = [min(C_lo[b * BLK : min(N, (b + 1) * BLK)]) for b in range(nb)]
    invS = 1.0 / S

    def omega_lo(a, b, _S=S, _N=N, _BLK=BLK, _invS=invS, _C=C_lo, _B=B_lo, _na=_NA, _ni=NINF):
        if b < 1.0:
            return 0.0
        if b <= 2.0:
            return _na(1.0 / b, _ni)
        i0 = int((a - 1.0) * _S) - 1
        if i0 < 0:
            i0 = 0
        i1 = int((b - 1.0) * _S) + 1
        if i1 >= _N:
            i1 = _N - 1
        while 1.0 + (i0 + 1) * _invS < a and i0 < i1:
            i0 += 1
        while 1.0 + i1 * _invS > b and i1 > i0:
            i1 -= 1
        b0, b1 = i0 // _BLK, i1 // _BLK
        if b0 == b1:
            return min(_C[i0 : i1 + 1])
        lo = min(_C[i0 : (b0 + 1) * _BLK])
        if b0 + 1 < b1:
            m1 = min(_B[b0 + 1 : b1])
            if m1 < lo:
                lo = m1
        m2 = min(_C[b1 * _BLK : i1 + 1])
        return m2 if m2 < lo else lo

    return omega_lo, C_lo, C_hi, S


def eval_lam_pa_pt(ys, z, alpha):
    zm = z - 1e-15
    sm = [y for y in ys if y < zm]
    n = len(sm)
    if n == 0:
        return 1.0
    invz = 1.0 / z
    if n == 1:
        v = 1.0 - sm[0] * invz
        return 1.0 - v * ((1.0 - alpha) + alpha * v)
    if n >= (2 if alpha == 0.0 else 3) and sum(sm) < zm:
        return 0.0
    tot = 0.0
    st = [(0, 0.0, 1.0)]
    oma = 1.0 - alpha
    st_pop = st.pop
    st_app = st.append
    while st:
        idx, s, sg = st_pop()
        v = 1.0 - s * invz
        tot += sg * (v * (oma + alpha * v))
        for i in range(idx, n):
            ns = s + sm[i]
            if ns < zm:
                st_app((i + 1, ns, -sg))
    return tot


def concave_lam_p1(lo_l, hi_l, mids, z_fl, inv_z_lo, inv_z_hi, sgn, r, skip_idx=-1,
                   _na=_NA, _ni=NINF):
    nc = 1 << r
    loc = [i for i in range(r) if i != skip_idx and lo_l[i] < z_fl]
    m = len(loc)
    if m == 0:
        return [1.0 if sgn > 0 else -1.0] * nc
    c0_act = 0
    d_act = [0] * m
    neg_strad = []
    st = [(0, 0.0, 0.0, 0.0, sgn, 0)]
    st_pop = st.pop
    st_app = st.append
    while st:
        pos, slo, shi, smid, ts, lmask = st_pop()
        if shi <= z_fl or (ts > 0 and smid < z_fl):
            c0_act += ts
            lm = lmask
            while lm:
                lb = lm & -lm
                d_act[lb.bit_length() - 1] -= ts
                lm ^= lb
        elif ts < 0:
            neg_strad.append(lmask)
        nts = -ts
        for b in range(pos, m):
            ii = loc[b]
            nslo = _na(lo_l[ii] + slo, _ni)
            if nslo < z_fl:
                st_app((b + 1, nslo, hi_l[ii] + shi, mids[ii] + smid, nts, lmask | (1 << b)))
    base_c0 = float(c0_act)
    out = [base_c0]
    err_mag = abs(base_c0)
    v_lo_by_i = [0.0] * r
    v_hi_by_i = [0.0] * r
    has_i = [False] * r
    for b in range(m):
        da = d_act[b]
        if da:
            ii = loc[b]
            cb = _na(float(da) * inv_z_lo, _ni) if da > 0 else _na(float(da) * inv_z_hi, _ni)
            vl = cb * lo_l[ii]
            vh = cb * hi_l[ii]
            al, ah = abs(vl), abs(vh)
            err_mag += al if al > ah else ah
            v_lo_by_i[ii] = vl
            v_hi_by_i[ii] = vh
            has_i[ii] = True
    rem_neg = []
    if neg_strad:
        inv_z_m = (1.0 - 1e-14) * inv_z_lo
        for lmask in neg_strad:
            if (lmask & (lmask - 1)) == 0:
                ii = loc[lmask.bit_length() - 1]
                t_lo = 1.0 - lo_l[ii] * inv_z_m
                if t_lo > 0.0:
                    v_lo_by_i[ii] -= t_lo * (1.0 + 1e-14) + 1e-15
                t_hi = 1.0 - hi_l[ii] * inv_z_m
                if t_hi > 0.0:
                    v_hi_by_i[ii] -= t_hi * (1.0 + 1e-14) + 1e-15
                has_i[ii] = True
                err_mag += 1.0
            else:
                rem_neg.append(lmask)
    for ii in range(r):
        if has_i[ii]:
            vl, vh = v_lo_by_i[ii], v_hi_by_i[ii]
            out = [x + vl for x in out] + [x + vh for x in out]
        else:
            out = out + out
    if rem_neg:
        inv_z_m = (1.0 - 1e-14) * inv_z_lo
        for lmask in rem_neg:
            mask_r = 0
            lm = lmask
            while lm:
                lb = lm & -lm
                mask_r |= 1 << loc[lb.bit_length() - 1]
                lm ^= lb
            sv_arr = [0.0]
            for ii in range(r):
                if (mask_r >> ii) & 1:
                    a_i, b_i = lo_l[ii], hi_l[ii]
                    sv_arr = [x + a_i for x in sv_arr] + [x + b_i for x in sv_arr]
                else:
                    sv_arr = sv_arr + sv_arr
            for c in range(nc):
                t_up = 1.0 - sv_arr[c] * inv_z_m
                if t_up > 0.0:
                    out[c] -= t_up * (1.0 + 1e-14) + 1e-15
            err_mag += 1.0
    pad = err_mag * (m + 6) * 2e-15 + 1e-290
    return [v - pad for v in out]


def concave_lam_p_half(lo_l, hi_l, mids, z_fl, inv_z_lo, inv_z_hi, sgn, r, skip_idx=-1,
                       _na=_NA, _ni=NINF, _pi=INF):
    nc = 1 << r
    loc = [i for i in range(r) if i != skip_idx and lo_l[i] < z_fl]
    m = len(loc)
    if m == 0:
        return [1.0 if sgn > 0 else -1.0] * nc
    c0_lo = 0.0
    d_lo = [0.0] * m
    neg_terms = []
    err_mag = 0.0
    st = [(0, 0.0, 0.0, sgn, 0)]
    st_pop = st.pop
    st_app = st.append
    while st:
        pos, slo, smid, ts, lmask = st_pop()
        if ts > 0:
            if lmask == 0:
                c0_lo += 1.0
                err_mag += 1.0
            else:
                u_m = smid * inv_z_lo
                if u_m < 1.0:
                    if u_m < 0.0:
                        u_m = 0.0
                    a0 = _na(1.0 - _na(0.5 * _na(u_m * u_m, _pi), _pi), _ni)
                    slp_hi = _na(_na(1.5 - u_m, _pi) * inv_z_hi, _pi)
                    c0_lo = _na(c0_lo + a0, _ni)
                    err_mag += abs(a0) + slp_hi
                    lm = lmask
                    while lm:
                        lb = lm & -lm
                        idx_b = lb.bit_length() - 1
                        d_lo[idx_b] = _na(d_lo[idx_b] - slp_hi, _ni)
                        lm ^= lb
        else:
            neg_terms.append(lmask)
        nts = -ts
        for b in range(pos, m):
            ii = loc[b]
            nslo = _na(lo_l[ii] + slo, _ni)
            if nslo < z_fl:
                st_app((b + 1, nslo, mids[ii] + smid, nts, lmask | (1 << b)))
    v_lo_by_i = [0.0] * r
    v_hi_by_i = [0.0] * r
    has_i = [False] * r
    for b in range(m):
        cb = d_lo[b]
        if cb != 0.0:
            ii = loc[b]
            vl = _na(cb * lo_l[ii], _ni)
            vh = _na(cb * hi_l[ii], _ni)
            err_mag += abs(vh)
            v_lo_by_i[ii] = vl
            v_hi_by_i[ii] = vh
            has_i[ii] = True
    rem_neg = []
    if neg_terms:
        inv_z_m = (1.0 - 1e-14) * inv_z_lo
        for lmask in neg_terms:
            if lmask == 0:
                c0_lo -= 1.0
                err_mag += 1.0
            elif (lmask & (lmask - 1)) == 0:
                ii = loc[lmask.bit_length() - 1]
                t_lo = 1.0 - lo_l[ii] * inv_z_m
                if t_lo > 0.0:
                    v_lo_by_i[ii] -= (0.5 * t_lo * (1.0 + t_lo)) * (1.0 + 2e-14) + 1e-15
                t_hi = 1.0 - hi_l[ii] * inv_z_m
                if t_hi > 0.0:
                    v_hi_by_i[ii] -= (0.5 * t_hi * (1.0 + t_hi)) * (1.0 + 2e-14) + 1e-15
                has_i[ii] = True
                err_mag += 1.0
            else:
                rem_neg.append(lmask)
    out = [c0_lo]
    for ii in range(r):
        if has_i[ii]:
            vl, vh = v_lo_by_i[ii], v_hi_by_i[ii]
            out = [x + vl for x in out] + [x + vh for x in out]
        else:
            out = out + out
    if rem_neg:
        inv_z_m = (1.0 - 1e-14) * inv_z_lo
        for lmask in rem_neg:
            mask_r = 0
            lm = lmask
            while lm:
                lb = lm & -lm
                mask_r |= 1 << loc[lb.bit_length() - 1]
                lm ^= lb
            sv_arr = [0.0]
            for ii in range(r):
                if (mask_r >> ii) & 1:
                    a_i, b_i = lo_l[ii], hi_l[ii]
                    sv_arr = [x + a_i for x in sv_arr] + [x + b_i for x in sv_arr]
                else:
                    sv_arr = sv_arr + sv_arr
            for c in range(nc):
                t_up = 1.0 - sv_arr[c] * inv_z_m
                if t_up > 0.0:
                    out[c] -= (0.5 * t_up * (1.0 + t_up)) * (1.0 + 2e-14) + 1e-15
            err_mag += 1.0
    pad = err_mag * (m + 6) * 2e-15 + 1e-290
    return [v - pad for v in out]


def exact_gram_frac(zi_f, pi, zj_f, pj):
    zm = zi_f if zi_f < zj_f else zj_f

    def pow_lin(z_f, deg):
        res = [ONE]
        for _ in range(deg):
            nxt = [ZERO] * (len(res) + 1)
            for k, c in enumerate(res):
                nxt[k] += c
                nxt[k + 1] -= c / z_f
            res = nxt
        return res

    pA, pB = pow_lin(zi_f, pi - 1), pow_lin(zj_f, pj - 1)
    prod = [ZERO] * (len(pA) + len(pB) - 1)
    for i, a in enumerate(pA):
        for j, b in enumerate(pB):
            prod[i + j] += a * b
    integ = sum(c * (zm ** (k + 1)) / F(k + 1) for k, c in enumerate(prod))
    return F(pi * pj) / (zi_f * zj_f) * integ


SLABS_CHAMPION = [
    (F(9, 16),  F(10, 16), F(7, 1000)),
    (F(10, 16), F(11, 16), F(15, 1000)),
    (F(22, 32), F(23, 32), F(22, 1000)),
    (F(23, 32), F(24, 32), F(30, 1000)),
    (F(24, 32), F(25, 32), F(38, 1000)),
    (F(25, 32), F(26, 32), F(47, 1000)),
    (F(26, 32), F(27, 32), F(52, 1000)),
    (F(27, 32), F(28, 32), F(54, 1000)),
    (F(28, 32), F(29, 32), F(54, 1000)),
    (F(29, 32), F(30, 32), F(52, 1000)),
    (F(30, 32), F(31, 32), F(52, 1000)),
    (F(31, 32), F(32, 32), F(48, 1000)),
]


def run_suite_3(ub_frac):
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("[SUITE 3] Proved-GRH Zero-Quadrature Lower Bound (2^80 Big-Int Buchstab) & Ceiling Audit")
    print("=" * 92)

    for z_f in (F(1, 4), F(1, 8), F(19, 128)):
        g11 = exact_gram_frac(z_f, 1, z_f, 1)
        g12 = exact_gram_frac(z_f, 1, z_f, 2)
        g22 = exact_gram_frac(z_f, 2, z_f, 2)
        assert F(1, 4) * g11 + F(1, 2) * g12 + F(1, 4) * g22 == F(13, 12) / z_f

    omega_lo, C_lo, C_hi, S_OM = build_bigint_buchstab(32768, 64, 80)
    for j in range(1, 500):
        u = 2.0 + j / 500.0
        exact_u = (1.0 + math.log(u - 1.0)) / u
        idx = min(3 * S_OM - 1, int((u - 1.0) * S_OM))
        assert C_lo[idx] <= exact_u <= C_hi[idx]

    # Deterministic 2,400-check self-audit of concave_lam_p1 & concave_lam_p_half (0 leaks)
    rng = random.Random(20261227)
    for fn_conc, alpha_ref in ((concave_lam_p1, 0.0), (concave_lam_p_half, 0.5)):
        for _ in range(300):
            r = rng.randint(1, 5)
            lo_l = tuple(sorted(rng.uniform(0.0, 0.85) for _ in range(r)))
            hi_l = tuple(min(1.0, lo_l[i] + rng.uniform(0.005, 0.25)) for i in range(r))
            mids = [0.5 * (lo_l[i] + hi_l[i]) for i in range(r)]
            z_f = rng.choice([F(1, 2), F(9, 16), F(5, 8), F(11, 16), F(3, 4), ONE])
            zf = float(z_f)
            izl, izh = frac_to_iv(ONE / z_f)
            sk = rng.randint(-1, r - 1)
            sg = rng.choice([-1, 1])
            cs = fn_conc(lo_l, hi_l, mids, zf, izl, izh, sg, r, sk)
            nc = 1 << r
            for _ in range(4):
                ts = [rng.random() for _ in range(r)]
                pt = [lo_l[i] + ts[i] * (hi_l[i] - lo_l[i]) for i in range(r)]
                rem = pt if sk < 0 else pt[:sk] + pt[sk + 1:]
                true_v = sg * eval_lam_pa_pt(rem, zf, alpha_ref)
                lb = 0.0
                for c in range(nc):
                    w = 1.0
                    for i in range(r):
                        w *= ts[i] if ((c >> i) & 1) else (1.0 - ts[i])
                    lb += w * cs[c]
                assert lb <= true_v + 1e-12
    print(f"  [3.1] Exact Gram (13/12)/z + 2^80 big-int Buchstab (S=32768) + 2,400 concave audits        PASS ({time.perf_counter()-t0:.2f}s)")

    FAC_INV_LO = [frac_to_iv(F(1, factorial(k)))[0] for k in range(10)]
    slabs = []
    EB_dec_hi = Decimal(0)
    prev_b = ZERO
    for a_f, b_f, p_f in SLABS_CHAMPION:
        assert a_f >= prev_b and a_f < b_f <= ONE and p_f > ZERO
        prev_b = b_f
        zy_f = ONE - b_f / F(2)
        assert b_f / F(4) + F(2) * (zy_f / F(4)) == HALF
        iz_lo, iz_hi = frac_to_iv(ONE / zy_f)
        p_lo, p_hi = frac_to_iv(p_f)
        slabs.append((float(a_f), float(b_f), float(zy_f), iz_lo, iz_hi, p_lo, p_hi,
                      dn(math.sqrt(p_lo)), up(math.sqrt(p_hi))))
        ratio = Decimal(b_f.numerator * a_f.denominator) / Decimal(b_f.denominator * a_f.numerator)
        coef_f = F(13, 3) * p_f / zy_f
        EB_dec_hi += (Decimal(coef_f.numerator) / Decimal(coef_f.denominator)) * ratio.ln() + Decimal("1e-55")
    min_act = slabs[0][0]
    slab_by_32 = [None] * 32
    for k32 in range(18, 32):
        mid32 = (k32 + 0.5) / 32.0
        for s_t in slabs:
            if s_t[0] < mid32 <= s_t[1]:
                slab_by_32[k32] = s_t
                break
        assert slab_by_32[k32] is not None
    print(f"  [3.2] 12-slab Fixed-N Transfer-Admissibility (b_j/4 + 2*z_{{1,j}} == 1/2): E[B_1] <= {str(EB_dec_hi)[:16]}")

    def eval_box(lo_l, hi_l, r, _na=_NA, _ni=NINF, _pi=INF, _sb32=slab_by_32, _min_act=min_act,
                 _fac=FAC_INV_LO, _om=omega_lo):
        sum_lo = sum_hi = 0.0
        mids = [0.0] * r
        for i in range(r):
            a_i = lo_l[i]
            b_i = hi_l[i]
            sum_lo = _na(sum_lo + a_i, _ni)
            sum_hi = _na(sum_hi + b_i, _pi)
            mids[i] = 0.5 * (a_i + b_i)
        if sum_lo >= 3.0 or (r >= 2 and sum_hi <= 1.0):
            return 0.0, 0.0
        sym_lo = cs_geo_lo = est_meas = 1.0
        i = 0
        while i < r:
            a = lo_l[i]
            b = hi_l[i]
            j = i + 1
            while j < r and lo_l[j] == a and hi_l[j] == b:
                j += 1
            run = j - i
            w_lo = _na(b - a, _ni)
            fac_g = _na(_na(2.0 * w_lo, _ni) / _na(a + b, _pi), _ni)
            wm = (b - a) / mids[i]
            for _ in range(run):
                cs_geo_lo = _na(cs_geo_lo * fac_g, _ni)
                est_meas *= wm
            if run > 1:
                f_inv = _fac[run]
                sym_lo = _na(sym_lo * f_inv, _ni)
                est_meas *= f_inv
            i = j
        active_i = []
        strad_slab = False
        for idx in range(r):
            yi_hi = hi_l[idx]
            if yi_hi <= _min_act:
                continue
            yi_lo = lo_l[idx]
            if yi_lo < _min_act:
                strad_slab = True
            else:
                k32 = int(yi_lo * 32.0)
                if k32 > 31:
                    k32 = 31
                s_t = _sb32[k32]
                if yi_lo >= s_t[0] and yi_hi <= s_t[1]:
                    active_i.append((idx, s_t))
                else:
                    strad_slab = True
        if not active_i and not strad_slab:
            return 0.0, 0.0
        sum_m = sum(mids)
        l0_m = eval_lam_pa_pt(mids, 1.0, 0.0)
        a0_m = l0_m * l0_m
        b1_tm = []
        b1_m = 0.0
        for idx, s_t in active_i:
            lv = eval_lam_pa_pt(mids[:idx] + mids[idx + 1:], s_t[2], 0.5)
            b1_tm.append(lv)
            b1_m += s_t[5] * lv * lv
        if sum_m < 3.0 and a0_m > 1e-18 and b1_m > 1e-18 and not strad_slab:
            u_m = 4.0 - sum_m
            if u_m < 1.0:
                u_m = 1.0
            est = est_meas * 4.0 * _om(u_m, u_m) * (a0_m if a0_m < b1_m else b1_m)
        else:
            est = 0.0
            for aq_p, wt_a in ((0.5, 1.0), (0.8, 0.35), (0.25, 0.35), (0.95, 0.12)):
                qp = [lo_l[k] + aq_p * (hi_l[k] - lo_l[k]) for k in range(r)]
                sq = sum(qp)
                if sq >= 3.0:
                    continue
                aq = eval_lam_pa_pt(qp, 1.0, 0.0) ** 2
                if aq <= 1e-18:
                    continue
                bq = 0.0
                for idx in range(r):
                    q_v = qp[idx]
                    if q_v <= _min_act:
                        continue
                    k32 = int(q_v * 32.0)
                    if k32 > 31:
                        k32 = 31
                    s_t = _sb32[k32]
                    if q_v == s_t[0] and k32 > 18:
                        s_t = _sb32[k32 - 1]
                    bq += s_t[5] * (eval_lam_pa_pt(qp[:idx] + qp[idx + 1:], s_t[2], 0.5) ** 2)
                if bq <= 1e-18:
                    continue
                mq = sym_lo
                for k in range(r):
                    mq *= (hi_l[k] - lo_l[k]) / qp[k]
                u_q = 4.0 - sq
                if u_q < 1.0:
                    u_q = 1.0
                eq = wt_a * mq * 4.0 * _om(u_q, u_q) * (aq if aq < bq else bq)
                if eq > est:
                    est = eq
        if (not active_i) or sum_hi >= 3.0 or a0_m <= 1e-18 or b1_m <= 1e-18:
            return 0.0, est
        u_lo = _na(4.0 - sum_hi, _ni)
        if u_lo < 1.0:
            u_lo = 1.0
        u_hi = _na(4.0 - sum_lo, _pi)
        if u_hi > 4.0:
            u_hi = 4.0
        om_lo = _na(4.0 * _om(u_lo, u_hi), _ni)
        if om_lo <= 0.0:
            return 0.0, est
        g0_c = concave_lam_p1(lo_l, hi_l, mids, 1.0, 1.0, 1.0, 1 if l0_m >= 0.0 else -1, r)
        nc = 1 << r
        if len(active_i) == 1:
            idx, s_t = active_i[0]
            raw = concave_lam_p_half(lo_l, hi_l, mids, s_t[2], s_t[3], s_t[4],
                                     1 if b1_tm[0] >= 0.0 else -1, r, idx)
            s7, s8 = s_t[7], s_t[8]
            g1_c = [_na(s7 * v, _ni) if v >= 0.0 else _na(s8 * v, _ni) for v in raw]
        else:
            ws_r = [s_t[7] * abs(lv) for (_, s_t), lv in zip(active_i, b1_tm)]
            s2_hi = 0.0
            for w in ws_r:
                s2_hi = _na(s2_hi + _na(w * w, _pi), _pi)
            if s2_hi <= 1e-30:
                return 0.0, est
            nrm_hi = _na(math.sqrt(s2_hi), _pi)
            g1_c = [0.0] * nc
            for (idx, s_t), lv, wr in zip(active_i, b1_tm, ws_r):
                if wr <= 0.0:
                    continue
                al_lo = _na(wr / nrm_hi, _ni)
                cl, ch = _na(al_lo * s_t[7], _ni), _na(al_lo * s_t[8], _pi)
                raw = concave_lam_p_half(lo_l, hi_l, mids, s_t[2], s_t[3], s_t[4],
                                         1 if lv >= 0.0 else -1, r, idx)
                for c in range(nc):
                    v = raw[c]
                    g1_c[c] = _na(g1_c[c] + (_na(cl * v, _ni) if v >= 0.0 else _na(ch * v, _ni)), _ni)
        s_g = 0.0
        for c in range(nc):
            g0v = g0_c[c]
            g1v = g1_c[c]
            s_g = _na(s_g + (g0v if g0v < g1v else g1v), _ni)
        if s_g <= 0.0:
            return 0.0, est
        Eg_lo = _na(s_g / float(nc), _ni)
        clo = _na(_na(_na(om_lo * sym_lo, _ni) * cs_geo_lo, _ni) * _na(Eg_lo * Eg_lo, _ni), _ni)
        return clo, (clo if clo > est else est)

    def split_box(lo_l, hi_l, r, _sb32=slab_by_32, _min_act=min_act):
        bi, bj, bsc = 0, 1, -1.0
        i = 0
        while i < r:
            a = lo_l[i]
            b = hi_l[i]
            j = i + 1
            while j < r and lo_l[j] == a and hi_l[j] == b:
                j += 1
            w = b - a
            if b <= _min_act:
                is_s = False
            elif a < _min_act:
                is_s = True
            else:
                k32 = int(a * 32.0)
                if k32 > 31:
                    k32 = 31
                is_s = b > _sb32[k32][1]
            sc = w * (3.0 if is_s else 1.0)
            if sc > bsc:
                bsc, bi, bj = sc, i, j
            i = j
        a, b = lo_l[bi], hi_l[bi]
        mid = 0.5 * (a + b)
        run = bj - bi
        out = []
        for k in range(run + 1):
            nlo, nhi = list(lo_l), list(hi_l)
            for t in range(k):
                nlo[bi + t] = a
                nhi[bi + t] = mid
            for t in range(k, run):
                nlo[bi + t] = mid
                nhi[bi + t] = b
            out.append((tuple(nlo), tuple(nhi)))
        return out

    slab_cuts = sorted({float(a) for a, b, _ in SLABS_CHAMPION} | {float(b) for a, b, _ in SLABS_CHAMPION})
    budgets = [(1, 300), (2, 2500), (3, 9000), (4, 28000), (5, 28000)]
    D_lo = D_r4_lo = 0.0
    for r, bud in budgets:
        tr0 = time.perf_counter()
        if r <= 3:
            cuts = sorted({0.0, 0.25, 0.5} | set(slab_cuts))
        elif r == 4:
            cuts = [0.0, 0.25, 0.5, 0.625, 0.75, 0.875, 1.0]
        else:
            cuts = [0.0, 0.25, 0.5, 0.75, 1.0]
        bins = [(cuts[i], cuts[i + 1]) for i in range(len(cuts) - 1)]
        heap = []

        def gen(pos, sb, clo, chi):
            if pos == r:
                if chi[-1] <= min_act or sum(clo) >= 3.0 or (r >= 2 and sum(chi) <= 1.0):
                    return
                c1, e1 = eval_box(clo, chi, r)
                if e1 > 0.0 or c1 > 0.0:
                    heapq.heappush(heap, (-(e1 - c1), clo, chi, c1, e1))
                return
            for bi in range(sb, len(bins)):
                gen(pos + 1, bi, clo + (bins[bi][0],), chi + (bins[bi][1],))

        gen(0, 0, (), ())
        sp = 0
        hpop, hpush = heapq.heappop, heapq.heappush
        while heap and sp < bud:
            ng, lo_l, hi_l, cl, es = hpop(heap)
            if -ng < 1e-10:
                hpush(heap, (ng, lo_l, hi_l, cl, es))
                break
            for nlo, nhi in split_box(lo_l, hi_l, r):
                c1, e1 = eval_box(nlo, nhi, r)
                if e1 > 0.0 or c1 > 0.0:
                    hpush(heap, (-(e1 - c1), nlo, nhi, c1, e1))
            sp += 1
        tl = te = 0.0
        for it in heap:
            tl = _NA(tl + it[3], NINF)
            te += it[4]
        D_lo = _NA(D_lo + tl, NINF)
        if r == 4:
            D_r4_lo = D_lo
        print(f"    r={r}: splits={sp:5d}, leaves={len(heap):5d} | D_{r}_lo={tl:.8f} (est={te:.8f}) ({time.perf_counter()-tr0:.2f}s)")

    d4_dec = dec_from_float(D_r4_lo)
    d5_dec = dec_from_float(D_lo)
    M_r4_dec = (Decimal(4) - EB_dec_hi) / (Decimal(3) - d4_dec)
    M_r5_dec = (Decimal(4) - EB_dec_hi) / (Decimal(3) - d5_dec)
    M_r4_12 = fmt_floor_dec(M_r4_dec, 12)
    M_r5_12 = fmt_floor_dec(M_r5_dec, 12)
    assert Decimal(M_r4_12) >= Decimal("1.336207160994")
    assert Decimal(M_r5_12) >= Decimal("1.336545793925")
    print(f"  [3.3] r = 1..4 ALONE certified zero-quad LB: M >= {M_r4_12} (>= 1.336207160994)")
    print(f"        >>> CERTIFIED ZERO-QUAD LB (r=1..5):   M >= {M_r5_12} (>= 1.336545793925!) <<<")

    # 3.4 Live Zero-Aliasing Ceiling Hierarchy at theta = 1/2 (audited rows ONLY!)
    def omega_mid(u):
        if u < 1.0:
            return 0.0
        if u <= 2.0:
            return 1.0 / u
        if u <= 3.0:
            return (1.0 + math.log(u - 1.0)) / u
        idx = min(3 * S_OM - 1, int((u - 1.0) * S_OM))
        return 0.5 * (C_lo[idx] + C_hi[idx])

    nds5 = []
    for r, N in ((1, 128), (2, 32), (3, 16), (4, 16), (5, 16)):
        h = 1.0 / N

        def rec(pos, si, ci, cy, s):
            if pos == r:
                if s < 3.0:
                    cs = {}
                    for idx in ci:
                        cs[idx] = cs.get(idx, 0) + 1
                    fac = 1.0
                    for c in cs.values():
                        fac /= factorial(c)
                    pr = 1.0
                    for y in cy:
                        pr *= y
                    nds5.append((fac * (h ** r) * 4.0 * omega_mid(4.0 - s) / pr, cy))
                return
            for i in range(si, N):
                y = (i + 0.5) * h
                if s + y < 3.0:
                    rec(pos + 1, i, ci + (i,), cy + (y,), s + y)

        rec(0, 0, (), (), 0.0)

    ws_A0 = [eval_lam_pa_pt(cy, 1.0, 0.0) ** 2 for _, cy in nds5]

    slabs7_p1 = [
        (F(9, 16), F(10, 16), F(8, 1000)), (F(10, 16), F(11, 16), F(17, 1000)),
        (F(11, 16), F(12, 16), F(28, 1000)), (F(12, 16), F(13, 16), F(42, 1000)),
        (F(13, 16), F(14, 16), F(55, 1000)), (F(14, 16), F(15, 16), F(53, 1000)),
        (F(15, 16), F(16, 16), F(40, 1000)),
    ]
    slabs7_p2 = [
        (F(9, 16), F(10, 16), F(55, 10000)), (F(10, 16), F(11, 16), F(115, 10000)),
        (F(11, 16), F(12, 16), F(210, 10000)), (F(12, 16), F(13, 16), F(325, 10000)),
        (F(13, 16), F(14, 16), F(350, 10000)), (F(14, 16), F(15, 16), F(275, 10000)),
        (F(15, 16), F(16, 16), F(135, 10000)),
    ]
    slabs7_ph = [
        (F(9, 16), F(10, 16), F(7, 1000)), (F(10, 16), F(11, 16), F(15, 1000)),
        (F(11, 16), F(12, 16), F(25, 1000)), (F(12, 16), F(13, 16), F(43, 1000)),
        (F(13, 16), F(14, 16), F(50, 1000)), (F(14, 16), F(15, 16), F(48, 1000)),
        (F(15, 16), F(16, 16), F(48, 1000)),
    ]
    slabs7_ph_vz = [
        (F(9, 16), F(10, 16), F(7, 1000)), (F(10, 16), F(11, 16), F(15, 1000)),
        (F(11, 16), F(12, 16), F(28, 1000)), (F(12, 16), F(13, 16), F(45, 1000)),
        (F(13, 16), F(14, 16), F(53, 1000)), (F(14, 16), F(15, 16), F(53, 1000)),
        (F(15, 16), F(16, 16), F(55, 1000)),
    ]
    p2_live = [
        (F(1, 2), F(5, 8), F(1, 2), F(5, 8), F(10, 1000)),
        (F(1, 2), F(5, 8), F(5, 8), F(3, 4), F(25, 1000)),
        (F(5, 8), F(3, 4), F(5, 8), F(3, 4), F(5, 1000)),
        (F(3, 8), F(1, 2), F(5, 8), F(3, 4), F(15, 1000)),
    ]

    def eval_subq_live(spec, alpha, varz=False):
        efac = 1.0 + (alpha * alpha) / 3.0
        eb = 0.0
        for a, b, p in spec:
            if varz:
                ya, yb = float(a), float(b)
                eb += float(p) * efac * 4.0 * math.log(((yb / 4.0) * (0.5 - ya / 4.0)) / ((ya / 4.0) * (0.5 - yb / 4.0)))
            else:
                zy = ONE - b / F(2)
                eb += float(p) * efac * float(F(4) / zy) * math.log(float(b / a))
        sl_fl = [(float(a), float(b), float(ONE - b / F(2)), float(p)) for a, b, p in spec]
        e_r5 = d_r5 = 0.0
        for idx_n, (wt, cy) in enumerate(nds5):
            b1 = 0.0
            for i, y in enumerate(cy):
                if y <= 0.5625:
                    continue
                for sa, sb, zy, pf in sl_fl:
                    if sa < y <= sb:
                        zuse = 0.5 * (2.0 - y) if varz else zy
                        b1 += pf * (eval_lam_pa_pt(cy[:i] + cy[i + 1:], zuse, alpha) ** 2)
                        break
            if b1 > 0.0:
                a0 = ws_A0[idx_n]
                e_r5 += wt * b1
                d_r5 += wt * (a0 if a0 < b1 else b1)
        return (4.0 - eb) / (3.0 - d_r5), (4.0 - eb) / (3.0 - (d_r5 + max(0.0, eb - e_r5))), eb, e_r5

    M_p1_r5, _, _, _ = eval_subq_live(slabs7_p1, 0.0, False)
    M_p2_r5, _, _, _ = eval_subq_live(slabs7_p2, 1.0, False)
    M_vz_r5, M_vz_ub, _, _ = eval_subq_live(slabs7_ph_vz, 0.5, True)
    eb_7 = sum(float(F(13, 3) * p / (ONE - b / F(2))) * math.log(float(b / a)) for a, b, p in slabs7_ph)
    sl7_fl = [(float(a), float(b), float(ONE - b / F(2)), float(p)) for a, b, p in slabs7_ph]
    eb_p2 = 0.0
    p2_fl = []
    for a1, b1, a2, b2, pf in p2_live:
        zy2 = ONE - (b1 + b2) / F(2)
        assert (b1 + b2) / F(4) + F(2) * (zy2 / F(4)) == HALF
        same = (a1 == a2 and b1 == b2)
        eb_p2 += (0.5 if same else 1.0) * float(F(13, 3) * pf / zy2) * math.log(float(b1 / a1)) * math.log(float(b2 / a2))
        p2_fl.append((float(a1), float(b1), float(a2), float(b2), same, float(zy2), float(pf)))

    e_b1_7 = d_b1_7 = d_b2 = d_12_sc = 0.0
    for idx_n, (wt, cy) in enumerate(nds5):
        a0 = ws_A0[idx_n]
        b1 = 0.0
        for i, y in enumerate(cy):
            if y <= 0.5625:
                continue
            for sa, sb, zy, pf in sl7_fl:
                if sa < y <= sb:
                    b1 += pf * (eval_lam_pa_pt(cy[:i] + cy[i + 1:], zy, 0.5) ** 2)
                    break
        b2 = 0.0
        m_y = len(cy)
        if m_y >= 2:
            for i in range(m_y):
                yi = cy[i]
                if yi <= 0.375 or yi > 0.75:
                    continue
                for j in range(i + 1, m_y):
                    yj = cy[j]
                    if yj <= 0.375 or yj > 0.75:
                        continue
                    for a1, b1u, a2, b2u, same, zy2, pf in p2_fl:
                        if (a1 < yi <= b1u and a2 < yj <= b2u) or ((not same) and a1 < yj <= b1u and a2 < yi <= b2u):
                            b2 += pf * (eval_lam_pa_pt(cy[:i] + cy[i + 1:j] + cy[j + 1:], zy2, 0.5) ** 2)
        if b1 > 0.0:
            e_b1_7 += wt * b1
            d_b1_7 += wt * (a0 if a0 < b1 else b1)
        if b2 > 0.0:
            d_b2 += wt * (a0 if a0 < b2 else b2)
        b12 = b1 + 0.25 * b2
        if b12 > 0.0:
            d_12_sc += wt * (a0 if a0 < b12 else b12)

    M_7_lo = (4.0 - eb_7) / (3.0 - d_b1_7)
    M_7_hi = (4.0 - eb_7) / (3.0 - (d_b1_7 + max(0.0, eb_7 - e_b1_7)))
    M_p2_lo = (4.0 - eb_p2) / (3.0 - d_b2)
    M_12_sc = (4.0 - eb_7 - 0.25 * eb_p2) / (3.0 - d_12_sc)
    assert M_p2_lo > 1.3340 and M_7_hi < 1.3400 and M_12_sc > 1.3374 and M_vz_r5 > 1.3376

    ub_dec = dec_from_frac(ub_frac)
    sv85_ub_dec = dec_from_frac(SV85_UB_FRAC)
    old_w = sv85_ub_dec - PRIOR_DARBOUX_LB
    new_w = ub_dec - M_r5_dec
    red_pct = (Decimal(1) - new_w / old_w) * Decimal(100)
    ub_12 = fmt_ceil_dec(ub_dec, 12)
    print(f"  [3.4] Live Zero-Alias Hierarchy (r<=5): Pure Put_2={M_p2_lo:.6f}, 7-slab p=1:{M_p1_r5:.6f}, "
          f"p=2:{M_p2_r5:.6f}, P_{{1/2}}:[{M_7_lo:.6f},{M_7_hi:.6f}]<1.34, L1+0.25*L2={M_12_sc:.6f}, var-z={M_vz_r5:.6f}")
    print(f"  [3.5] PROVED-GRH BAND (theta=1/2^-): [{M_r5_12}, {ub_12}] "
          f"(width -{fmt_floor_dec(red_pct, 2)}% vs prior [{fmt_floor_dec(PRIOR_DARBOUX_LB, 12)}, {fmt_ceil_dec(sv85_ub_dec, 12)}]) ({time.perf_counter()-t0:.2f}s)")
    return M_r5_12, ub_12


# ============================================================================
# SUITE 4: SUPER-GRH AUDITED DUAL OBSTRUCTIONS & ALL 7/7 ZERO-QUAD M_LB RECORDS
# ============================================================================

def build_wpos_rational(c_f):
    K = math.ceil((ONE - c_f) / (F(2) * c_f))
    xs_q = [HALF * (ONE - F(2 * (K - j) - 1) * c_f) for j in range(K)]
    if xs_q[0] <= ZERO:
        K -= 1
        xs_q = [HALF * (ONE - F(2 * (K - j) - 1) * c_f) for j in range(K)]
    xs = [float(x) for x in xs_q]
    sgn = [1.0 if (j % 2 == 0) else -1.0 for j in range(K)]
    Qden = [[min(xs[i], xs[j]) for j in range(K)] for i in range(K)]
    Qnum = [[sgn[i] * sgn[j] * (min(xs[i], xs[j]) - 2.0 * xs[i] * xs[j]) for j in range(K)] for i in range(K)]
    L = [[0.0] * K for _ in range(K)]
    for i in range(K):
        for j in range(i + 1):
            sm = Qden[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = math.sqrt(sm) if i == j else sm / L[j][j]
    Linv = [[0.0] * K for _ in range(K)]
    for i in range(K):
        Linv[i][i] = 1.0 / L[i][i]
        for j in range(i):
            Linv[i][j] = -sum(L[i][k] * Linv[k][j] for k in range(j, i)) / L[i][i]
    T = [[sum(Linv[i][k] * Qnum[k][j] for k in range(K)) for j in range(K)] for i in range(K)]
    B = [[sum(T[i][k] * Linv[j][k] for k in range(K)) for j in range(K)] for i in range(K)]
    V = [[1.0 if i == j else 0.0 for j in range(K)] for i in range(K)]
    for _ in range(5000):
        p, q, mx = 0, 1, 0.0
        for i in range(K):
            for j in range(i + 1, K):
                if abs(B[i][j]) > mx:
                    mx, p, q = abs(B[i][j]), i, j
        if mx < 1e-14:
            break
        diff = B[q][q] - B[p][p]
        phi = 0.5 * diff / B[p][q] if abs(diff) > 1e-30 else 0.0
        t = (1.0 / (phi + math.sqrt(phi * phi + 1.0))) if phi >= 0 else (-1.0 / (-phi + math.sqrt(phi * phi + 1.0)))
        cc = 1.0 / math.sqrt(1.0 + t * t)
        ss = t * cc
        tau = ss / (1.0 + cc)
        h = t * B[p][q]
        B[p][p] -= h
        B[q][q] += h
        B[p][q] = B[q][p] = 0.0
        for r in range(K):
            if r != p and r != q:
                g, hr = B[r][p], B[r][q]
                B[r][p] = B[p][r] = g - ss * (hr + g * tau)
                B[r][q] = B[q][r] = hr + ss * (g - hr * tau)
        for r in range(K):
            g, hr = V[r][p], V[r][q]
            V[r][p] = g - ss * (hr + g * tau)
            V[r][q] = hr + ss * (g - hr * tau)
    idx = min(range(K), key=lambda i: B[i][i])
    c_opt = [sum(Linv[k][i] * V[k][idx] for k in range(K)) for i in range(K)]
    if sum(c_opt) < 0:
        c_opt = [-v for v in c_opt]
    mx = max(abs(v) for v in c_opt)
    c_q = [F(int(round(v / mx * 100000)), 100000) for v in c_opt]
    t_q = [c_q[j] * xs_q[j] for j in range(K)]
    s_q = [ONE if (j % 2 == 0) else -ONE for j in range(K)]
    norm_sum_sq = sum(c_q[i] * c_q[j] * min(xs_q[i], xs_q[j]) for i in range(K) for j in range(K))
    norm_dif_sq = sum(s_q[i] * s_q[j] * c_q[i] * c_q[j] * min(xs_q[i], xs_q[j]) for i in range(K) for j in range(K))
    inner_1_dif = sum(s_q[i] * c_q[i] * xs_q[i] for i in range(K))
    E_ev_q = HALF * norm_sum_sq
    E_od_q = HALF * (norm_dif_sq - F(2) * inner_1_dif * inner_1_dif)
    W1_q = E_ev_q - E_od_q
    for j in range(K):
        assert sum(c_q[l] for l in range(j, K)) >= ZERO
    return xs_q, c_q, t_q, s_q, E_ev_q, E_od_q, W1_q


def enclose_Fm_rect_fast(p0, p1, y10, y11, y20, y21, xs_iv, sc_iv, st_iv, _na=_NA, _ni=NINF, _pi=INF):
    C0l = C0h = Cpl = Cph = Cyl = Cyh = reml = remh = 0.0
    p1y1_l, p1y1_h = _na(p0 + y10, _ni), _na(p1 + y11, _pi)
    om_y1_l, om_y1_h = _na(1.0 - y11, _ni), _na(1.0 - y10, _pi)
    om_p_l, om_p_h = _na(1.0 - p1, _ni), _na(1.0 - p0, _pi)
    for j in range(len(xs_iv)):
        zl, zh = xs_iv[j]
        scl, sch = sc_iv[j]
        C0l = _na(C0l + st_iv[j][0], _ni)
        C0h = _na(C0h + st_iv[j][1], _pi)
        zm1l, zm1h = _na(zl - 1.0, _ni), _na(zh - 1.0, _pi)
        # 6 subset terms: (-p), (-y1), (-y2), (+p+y1), (+1-y1), (+1-p)
        for sgn, slo, shi, c0l, c0h, cpm, cym in (
            (-1, p0, p1, zl, zh, -1, 0),
            (-1, y10, y11, zl, zh, 0, -1),
            (-1, y20, y21, zm1l, zm1h, 1, 1),
            (1, p1y1_l, p1y1_h, zl, zh, -1, -1),
            (1, om_y1_l, om_y1_h, zm1l, zm1h, 0, 1),
            (1, om_p_l, om_p_h, zm1l, zm1h, 1, 0),
        ):
            if slo >= zh:
                continue
            wl, wh = (scl, sch) if sgn > 0 else (-sch, -scl)
            if shi <= zl:
                a0, a1, a2, a3 = wl * c0l, wl * c0h, wh * c0l, wh * c0h
                ml = a0 if a0 < a1 else a1
                if a2 < ml:
                    ml = a2
                if a3 < ml:
                    ml = a3
                mh = a0 if a0 > a1 else a1
                if a2 > mh:
                    mh = a2
                if a3 > mh:
                    mh = a3
                C0l = _na(C0l + _na(ml, _ni), _ni)
                C0h = _na(C0h + _na(mh, _pi), _pi)
                if cpm == 1:
                    Cpl = _na(Cpl + wl, _ni)
                    Cph = _na(Cph + wh, _pi)
                elif cpm == -1:
                    Cpl = _na(Cpl - wh, _ni)
                    Cph = _na(Cph - wl, _pi)
                if cym == 1:
                    Cyl = _na(Cyl + wl, _ni)
                    Cyh = _na(Cyh + wh, _pi)
                elif cym == -1:
                    Cyl = _na(Cyl - wh, _ni)
                    Cyh = _na(Cyh - wl, _pi)
            else:
                vl = _na(zl - shi, _ni)
                if vl < 0.0:
                    vl = 0.0
                vh = _na(zh - slo, _pi)
                if vh < 0.0:
                    vh = 0.0
                a0, a1, a2, a3 = wl * vl, wl * vh, wh * vl, wh * vh
                ml = a0 if a0 < a1 else a1
                if a2 < ml:
                    ml = a2
                if a3 < ml:
                    ml = a3
                mh = a0 if a0 > a1 else a1
                if a2 > mh:
                    mh = a2
                if a3 > mh:
                    mh = a3
                reml = _na(reml + _na(ml, _ni), _ni)
                remh = _na(remh + _na(mh, _pi), _pi)
    tot = iv_add((C0l, C0h), (reml, remh))
    tot = iv_add(tot, iv_mul((Cpl, Cph), (p0, p1)))
    tot = iv_add(tot, iv_mul((Cyl, Cyh), (y10, y11)))
    return tot


def certify_put1_zero_quad(c_f, a_f, b_f, phi_norm_f, np_g=36, ny_g=180):
    assert ZERO < a_f < b_f < HALF
    xs_q, c_q, t_q, s_q, Eev_q, Eod_q, _ = build_wpos_rational(c_f)
    c_in_f = c_f / (ONE - b_f)
    assert b_f + (ONE - b_f) * (ONE - c_in_f) == ONE - c_f
    xs_i_q, c_i_q, _, _, Eev_i_q, _, W1_i_q = build_wpos_rational(c_in_f)
    phi_f = phi_norm_f * Eev_q / Eev_i_q

    rat_q = (b_f * (ONE - a_f)) / (a_f * (ONE - b_f))
    ln_iv = dec_log_iv(rat_q)
    EB1_iv = iv_mul(frac_to_iv(F(2) * phi_f * Eev_i_q), ln_iv)

    Fp_a_q = sum(c_q[j] * min(a_f, xs_q[j]) for j in range(len(xs_q)))
    B_p2_q = phi_f * W1_i_q
    if B_p2_q <= Fp_a_q * Fp_a_q:
        D2_lo = iv_mul(frac_to_iv(B_p2_q), ln_iv)[0]
    else:
        D2_lo = 0.0
        hp_q = (b_f - a_f) / F(np_g)
        for ip in range(np_g):
            p0_q = a_f + F(ip) * hp_q
            p1_q = p0_q + hp_q
            fp0 = sum(c_q[j] * min(p0_q, xs_q[j]) for j in range(len(xs_q)))
            mval = min(fp0 * fp0, B_p2_q)
            r_cell = (p1_q * (ONE - p0_q)) / (p0_q * (ONE - p1_q))
            D2_lo = _NA(D2_lo + iv_mul(frac_to_iv(mval), dec_log_iv(r_cell))[0], NINF)

    K = len(xs_q)
    Ki = len(xs_i_q)
    xs_iv = [frac_to_iv(x) for x in xs_q]
    sc_iv = [frac_to_iv(s_q[j] * c_q[j]) for j in range(K)]
    st_iv = [frac_to_iv(s_q[j] * t_q[j]) for j in range(K)]
    xsi_iv = [frac_to_iv(x) for x in xs_i_q]
    ci_iv = [frac_to_iv(x) for x in c_i_q]
    phi_lo = frac_to_iv(phi_f)[0]

    hp_q = (b_f - a_f) / F(np_g)
    D3_lo = 0.0
    na, ni, pi = _NA, NINF, INF
    for ip in range(np_g):
        p0_q = a_f + F(ip) * hp_q
        p1_q = p0_q + hp_q
        p0, p1 = frac_to_iv(p0_q)[0], frac_to_iv(p1_q)[1]
        dp_lo = frac_to_iv(hp_q)[0]
        ymax_q = (ONE - p1_q) / F(2)
        hy_q = ymax_q / F(ny_g)
        area_lo = na(dp_lo * frac_to_iv(hy_q)[0], ni)
        one_m_p0_hi = frac_to_iv(ONE - p0_q)[1]
        for iy in range(ny_g):
            y0_q = F(iy) * hy_q
            y1_q = y0_q + hy_q
            y2_lo_q = ONE - p1_q - y1_q
            if y2_lo_q <= ZERO:
                continue
            y2_hi_q = ONE - p0_q - y0_q
            y10, y11 = frac_to_iv(y0_q)[0], frac_to_iv(y1_q)[1]
            y20, y21 = frac_to_iv(y2_lo_q)[0], frac_to_iv(y2_hi_q)[1]
            # Exact rational overlap test for m_hi (zero 1-ULP risk)
            m_hi = 1.0
            if not (y1_q < a_f or y0_q > b_f):
                m_hi += 1.0
            if not (y2_hi_q < a_f or y2_lo_q > b_f):
                m_hi += 1.0
            u_lo = na(y10 / one_m_p0_hi, ni)
            fp_in_lo = 0.0
            for j in range(Ki):
                xj0, xj1 = xsi_iv[j]
                if u_lo < xj0:
                    mn_l, mn_h = u_lo, u_lo
                elif u_lo > xj1:
                    mn_l, mn_h = xj0, xj1
                else:
                    mn_l, mn_h = (u_lo if u_lo < xj0 else xj0), (u_lo if u_lo > xj1 else xj1)
                cjl, cjh = ci_iv[j]
                p_min = min(cjl * mn_l, cjl * mn_h, cjh * mn_l, cjh * mn_h)
                fp_in_lo = na(fp_in_lo + na(p_min, ni), ni)
            if fp_in_lo <= 0.0:
                continue
            B3_lo = na(phi_lo * na(fp_in_lo * fp_in_lo, ni), ni)
            Fm_lo, Fm_hi = enclose_Fm_rect_fast(p0, p1, y10, y11, y20, y21, xs_iv, sc_iv, st_iv)
            mag_lo = Fm_lo if Fm_lo > 0.0 else (-Fm_hi if Fm_hi < 0.0 else 0.0)
            if mag_lo <= 0.0:
                continue
            A3_lo = na(mag_lo * mag_lo, ni)
            mn_AB = A3_lo if A3_lo < B3_lo else B3_lo
            den_hi = na(na(p1 * y11, pi) * na(y21 * m_hi, pi), pi)
            D3_lo = na(D3_lo + na(na(area_lo * mn_AB, ni) / den_hi, ni), ni)

    M0_q = F(2) * Eev_q / (Eev_q + Eod_q)
    E0_lo = frac_to_iv(F(2) * Eev_q)[0]
    C0_hi = frac_to_iv(Eev_q + Eod_q)[1]
    M_cert = na(na(E0_lo - EB1_iv[1], ni) / na(C0_hi - na(D2_lo + D3_lo, ni), pi), ni)
    return M0_q, M_cert, D2_lo / EB1_iv[1], D3_lo / EB1_iv[1]


def run_suite_4():
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("[SUITE 4] Super-GRH Audited Dual Obstructions & ALL 7/7 Zero-Quad Level-1 Putinar M_LB")
    print("=" * 92)

    # 4.1 True non-PSD pointwise gap of checkerboard bilinear W_{cb, c} on Ewens(L)
    ratios = []
    for M_base in (2, 3, 4, 5, 6):
        c = 0.5 / M_base
        L = 4 * M_base
        pis = list(partitions(L))
        probs = [float(ewens_prob_frac(pi)) for pi in pis]
        K = M_base // 2
        b = [math.cos(math.pi * (1 + 2 * k) * c) for k in range(K)]
        fB = [v for k in range(K) for v in (b[k], b[k])] + ([0.0] if M_base % 2 == 1 else [])
        fA = [0.0] * M_base
        fA[0] = fB[0]
        for k in range(1, K):
            fA[2 * k - 1] = fA[2 * k] = 0.5 * (fB[2 * k - 1] + fB[2 * k])
        if M_base % 2 == 1:
            fA[M_base - 2] = fA[M_base - 1] = 0.5 * fB[M_base - 2]
        to_lam = lambda fb: [(round(j * c * L), j * c * (fb[j - 1] - (fb[j] if j < M_base else 0.0)))
                             for j in range(1, M_base + 1) if abs(fb[j - 1] - (fb[j] if j < M_base else 0.0)) > 1e-14]
        cA, cB = to_lam(fA), to_lam(fB)
        al = 1.0 / math.cos(math.pi * c)
        E_ev = E_neg = E_psd = 0.0
        for idx, pi in enumerate(pis):
            kl = len(pi)
            if kl < 2 or (kl & 1) == 1:
                continue
            FA = sum(co * eval_lam_ewens_fl(pi, z) for z, co in cA)
            FB = sum(co * eval_lam_ewens_fl(pi, z) for z, co in cB)
            W_val = 2.0 * FA * FB
            p = probs[idx]
            E_ev += p * W_val
            if W_val < 0.0:
                E_neg += p * (-W_val)
            E_psd += p * (0.5 * ((al * FA - FB) ** 2) / al)
        rat = E_neg / E_psd
        assert 0.65 < rat < 0.90
        if ratios:
            assert rat > ratios[-1]
        ratios.append(rat)
    print(f"  [4.1] Checkerboard W_{{cb,c}} non-PSD ratio tau_TRUE/tau_PSD (c=1/4..1/12): {[round(x, 4) for x in ratios]}  PASS")

    # 4.2 Complement-flip separation wall (Thm 1.1) & repaired c->0+ Stirling parity obstruction
    for r in (3, 4, 5, 6):
        assert HALF - (r - 1) * F(1, 2 * (r - 1)) == ZERO
    for j in range(2, 13):
        poly = [ZERO, ONE]
        for m in range(1, j):
            npoly = [ZERO] * (len(poly) + 1)
            for deg, c in enumerate(poly):
                npoly[deg] += c * m
                npoly[deg + 1] += c
            poly = npoly
        fac_jm1 = F(factorial(j - 1))
        e_pk = [c / fac_jm1 for c in poly]
        assert sum(e_pk[k] * ((-1) ** k) for k in range(1, j + 1)) == ZERO
        q_m2 = sum(e_pk[k] * ((-2) ** k) for k in range(1, j + 1))
        assert (q_m2 == F(2)) if j == 2 else (q_m2 == ZERO)
    # Finite-c contrast check (c=1/4, P(1-u)=u^3): confirms Thm 1.2 applies strictly to c->0+ limit W_P^(0)
    N_g = 120
    h_g = 0.25 / N_g
    e_p3_c3 = 0.5 * sum(-((i + j + 1.0) * h_g) ** 3 / (((i + 0.5) * h_g) * ((j + 0.5) * h_g) * (1.0 - (i + j + 1.0) * h_g)) * h_g * h_g
                        for i in range(N_g) for j in range(N_g) if (i + j + 1.0) * h_g >= 0.25)
    assert (1.0 / 32.0 + e_p3_c3) < 0.0
    print("  [4.2] Complement-flip wall (r=3..6) & repaired c->0+ Stirling obstruction (j=2..12)        PASS")

    # 4.3 Repaired Level-1 Putinar right-derivative check on Ewens(16), c=1/4: (alpha*M_0 - 1)
    xs4, _, t4, _, _, _, _ = build_wpos_rational(F(1, 4))
    pis16 = list(partitions(16))
    probs16 = [ewens_prob_frac(pi) for pi in pis16]
    W_ew, B_ew = [], []
    for pi in pis16:
        lams = [eval_lam_ewens_q(pi, int(x * 16)) for x in xs4]
        lams_c = [eval_lam_ewens_q(pi, 16 - int(x * 16)) for x in xs4]
        w_val = sum(
            (t4[i] * t4[j] * lams[i] * lams[j] if i == j else
             t4[i] * t4[j] * ((ONE - max(xs4[i], xs4[j])) / max(xs4[i], xs4[j])) * lams[0] * lams_c[1])
            for i in range(2) for j in range(2)
        )
        W_ew.append(w_val)
        tot_b = ZERO
        for idx_p, a_p in enumerate(pi):
            if a_p == 1:
                rem = pi[:idx_p] + pi[idx_p + 1:]
                dl = eval_lam_ewens_q(rem, 2) - eval_lam_ewens_q(rem, 4)
                tot_b += dl * dl
        B_ew.append(tot_b)
    N0 = sum(probs16[i] * W_ew[i] for i in range(len(pis16)))
    D0 = sum(probs16[i] * W_ew[i] for i in range(1, len(pis16)))
    M0 = N0 / D0
    EB = sum(probs16[i] * B_ew[i] for i in range(len(pis16)))
    alpha_ew = sum(probs16[i] * B_ew[i] for i in range(1, len(pis16)) if W_ew[i] > 0) / EB
    eps_t = F(1, 10 ** 12)
    D_eps = sum(probs16[i] * max(ZERO, W_ew[i] - eps_t * B_ew[i]) for i in range(1, len(pis16)))
    dM_true = float(((N0 - eps_t * EB) / D_eps - M0) / eps_t)
    dM_rep = float((EB / D0) * (alpha_ew * M0 - ONE))
    assert abs(dM_true - dM_rep) < 1e-6 and ZERO < alpha_ew < ONE
    print(f"  [4.3] Repaired right-derivative check (Ewens(16), alpha={float(alpha_ew):.6f}): true={dM_true:+.6f} == exact={dM_rep:+.6f}  PASS")

    # 4.4 ALL 7/7 Zero-Quadrature Level-1 Signed Putinar M_LB World Records
    configs = [
        (F(1, 4),  F(1, 12), F(1, 6),  F(1, 100), Decimal("1.7287135"), Decimal("1.7309204")),
        (F(1, 6),  F(1, 12), F(1, 4),  F(1, 80),  Decimal("1.8690975"), Decimal("1.8730227")),
        (F(1, 8),  F(1, 16), F(3, 16), F(1, 210), Decimal("1.9246193"), Decimal("1.9269487")),
        (F(1, 10), F(1, 20), F(3, 20), F(1, 460), Decimal("1.9512998"), Decimal("1.9524373")),
        (F(1, 12), F(1, 24), F(1, 8),  F(1, 900), Decimal("1.9660237"), Decimal("1.9666011")),
        (F(1, 16), F(1, 32), F(3, 32), F(1, 3000), Decimal("1.9808085"), Decimal("1.9809948")),
        (F(1, 20), F(1, 40), F(3, 40), F(1, 6200), Decimal("1.9876959"), Decimal("1.9877700")),
    ]
    put1_res = {}
    for c_f, a_f, b_f, phi_n, prior_flr, target_flr in configs:
        M0_q, Mc, r2, r3 = certify_put1_zero_quad(c_f, a_f, b_f, phi_n, np_g=36, ny_g=180)
        Mc_flr = Decimal(fmt_floor_dec(dec_from_float(Mc), 7))
        assert Mc_flr >= target_flr > prior_flr, f"M_LB failed at c={c_f}: {Mc_flr} < {target_flr}"
        U = c_f.denominator
        put1_res[U] = (M0_q, Mc, Mc_flr, prior_flr, r2, r3)
        print(f"    theta={U-1:2d}/{U:2d} (c=1/{U:2d}) [{str(a_f):4s},{str(b_f):4s}]: prior={prior_flr} -> NEW={Mc_flr} [D2/EB={r2:.4f}, D3/EB={r3:.4f}]")
    print(f"  [4.4] ALL 7/7 Zero-Quadrature Level-1 Putinar M_LB records CERTIFIED ({time.perf_counter()-t0:.2f}s)")
    return put1_res


# ============================================================================
# SUITE 5: SUPER-GRH PRIMAL eta=1 SHARPENING & COMPLEX-RENEWAL DICHOTOMY
# ============================================================================

def build_G_unif_contractive(M=256, Umax=20):
    h = 1.0 / M
    N = Umax * M
    e_iv = dec_exp_iv(1.0)
    em1_lo, em1_hi = dn(e_iv[0] - 1.0), up(e_iv[1] - 1.0)
    peak_hi = iv_sub(exp_iv(iv_sub(e_iv, (2.0, 2.0))), (1.0, 1.0))[1]
    G_pt = [None] * (N + 1)
    G_cell = [None] * N
    G_int = [None] * N
    for i in range(M):
        u0, u1 = i / M, (i + 1) / M
        eu0, eu1 = dec_exp_iv(u0), dec_exp_iv(u1)
        G_pt[i] = iv_sub(eu0, (1.0, 1.0))
        G_cell[i] = (iv_sub(eu0, (1.0, 1.0))[0], iv_sub(eu1, (1.0, 1.0))[1])
        G_int[i] = iv_sub(iv_sub(eu1, (u1, u1)), iv_sub(eu0, (u0, u0)))
    G_pt[M] = iv_sub(e_iv, (2.0, 2.0))
    for i in range(M + 1, 2 * M + 1):
        u = i / M
        G_pt[i] = iv_sub(iv_mul(dec_exp_iv(u - 1.0), iv_sub(e_iv, (u, u))), (1.0, 1.0))
    for i in range(M, 2 * M):
        u0, u1 = i / M, (i + 1) / M
        lo = min(G_pt[i][0], G_pt[i + 1][0])
        hi = max(G_pt[i][1], G_pt[i + 1][1])
        if u0 <= em1_hi and u1 >= em1_lo:
            hi = max(hi, peak_hi)
        G_cell[i] = (lo, hi)
        F1 = lambda t: iv_sub(iv_mul(dec_exp_iv(t - 1.0), iv_sub(iv_add(e_iv, (1.0, 1.0)), (t, t))), (t, t))
        G_int[i] = iv_sub(F1(u1), F1(u0))

    h_iv = (h, h)
    h2_iv = (0.5 * h, 0.5 * h)
    om_h_lo, om_h_hi = dn(1.0 - h), up(1.0 - h)
    om_h2_iv = iv_sub((1.0, 1.0), h2_iv)
    h3_12_iv = (dn(h * h * h / 12.0), up(h * h * h / 12.0))
    for i in range(2 * M, N):
        s_l = s_h = 0.0
        for j in range(i - M + 1, i):
            s_l = _NA(s_l + G_int[j][0], NINF)
            s_h = _NA(s_h + G_int[j][1], INF)
        S_mid = (s_l, s_h)
        g_ui = iv_add(G_int[i - M], S_mid)
        if G_pt[i] is not None:
            g_ui = (max(g_ui[0], G_pt[i][0]), min(g_ui[1], G_pt[i][1]))
        G_pt[i] = g_ui
        C = (
            min(dn(S_mid[0] + dn(h * G_cell[i - M][0])), dn(S_mid[0] / om_h_hi)),
            max(up(S_mid[1] + up(h * G_cell[i - M][1])), up(S_mid[1] / om_h_lo)),
        )
        gpp = iv_add(iv_sub(C, iv_mul((2.0, 2.0), G_cell[i - M])), G_cell[i - 2 * M])
        rhs = iv_sub(iv_mul(h2_iv, iv_add(g_ui, S_mid)), iv_mul(h3_12_iv, gpp))
        G_int[i] = iv_div(rhs, om_h2_iv)
        G_pt[i + 1] = iv_add(S_mid, G_int[i])
        gp_cell = iv_sub(C, G_cell[i - M])
        half_step = up(0.5 * h * max(abs(gp_cell[0]), abs(gp_cell[1])))
        G_cell[i] = (
            max(C[0], dn(min(G_pt[i][0], G_pt[i + 1][0]) - half_step)),
            min(C[1], up(max(G_pt[i][1], G_pt[i + 1][1]) + half_step)),
        )
    return G_pt, G_cell


def run_suite_5():
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("[SUITE 5] Super-GRH Primal eta = 1 Sharpening (ALL 9/9 M_UB) & Complex-Renewal Dichotomy")
    print("=" * 92)

    e_d = Decimal(1).exp()
    num_g_d = Decimal(4) * (e_d - Decimal(2))
    sh_g_d = Decimal(3) * e_d - Decimal(7)
    e2_d = Decimal(2).exp()
    c_exp_g_d = num_g_d / (Decimal(1) + sh_g_d / e2_d)
    assert c_exp_g_d >= Decimal("2.48477")
    print(f"  [5.1] Global Zero-Computer Law (ALL c in (0, 1/2)):")
    print(f"        4(e-2)/(e^{{1/c}} + 3e - 7) >= {fmt_floor_dec(num_g_d, 6)}/(e^{{1/c}} + {fmt_ceil_dec(sh_g_d, 6)}) >= {fmt_floor_dec(c_exp_g_d, 4)} * e^{{-1/c}}")

    M_grid = 256
    G_pt, G_cell = build_G_unif_contractive(M=M_grid, Umax=20)
    w20 = G_pt[20 * M_grid][1] - G_pt[20 * M_grid][0]
    assert w20 < 4e-8
    # Exact Decimal checks at G(2) and G(3)
    G2_ex = float(e2_d - Decimal(1) - Decimal(2) * e_d)
    G3_ex = float(Decimal(3).exp() - Decimal(1) - Decimal(3) * e2_d + Decimal("1.5") * e_d)
    assert G_pt[2 * M_grid][0] <= G2_ex <= G_pt[2 * M_grid][1]
    assert G_pt[3 * M_grid][0] <= G3_ex <= G_pt[3 * M_grid][1]

    def range_from(k_int):
        return (
            min(G_cell[i][0] for i in range(k_int * M_grid, (k_int + 1) * M_grid)),
            max(G_cell[i][1] for i in range(k_int * M_grid, (k_int + 1) * M_grid)),
        )

    r3, r5, r6 = range_from(3), range_from(5), range_from(6)
    em2_hi = up(dec_exp_iv(1.0)[1] - 2.0)
    B2_lo = dn(1.0 - max(max(0.0, up(1.0 - r3[0])), up(em2_hi * max(0.0, up(r3[1] - 1.0)))))
    B_lo = min(B2_lo, min(1.0, r5[0]))
    num6_lo = dn(2.0 * dn(r6[0] + B_lo))
    den6_hi = up(up(2.0 * r6[0]) + up(B_lo - 1.0))
    c6_lo = dn(num6_lo / up(1.0 + up(den6_hi / dec_exp_iv(6.0)[0])))
    assert num6_lo >= 3.991571 and den6_hi <= 1.995782 and c6_lo >= 3.9719
    print(f"  [5.2] Contractive O(h^3) G_Unif (M=256, U=20 width={w20:.2e}) -> c <= 1/6 Law:")
    print(f"        Delta(c) >= 3.991571 / (e^{{1/c}} + 1.995782) >= {fmt_floor_dec(dec_from_float(c6_lo), 4)} * e^{{-1/c}}")

    prior_mub = {
        3:  Decimal("1.852915912972"),
        4:  Decimal("1.942998503052"),
        5:  Decimal("1.978532286769"),
        6:  Decimal("1.992031063891"),
        8:  Decimal("1.998916505543"),
        10: Decimal("1.999853273682"),
        12: Decimal("1.999980141080"),
        16: Decimal("1.999999636267"),
        20: Decimal("1.999999993338"),
    }
    target_mub = {
        3:  Decimal("1.820301727429"),
        4:  Decimal("1.929401984321"),
        5:  Decimal("1.973408668700"),
        6:  Decimal("1.990134081036"),
        8:  Decimal("1.998659049341"),
        10: Decimal("1.999818416772"),
        12: Decimal("1.999975423454"),
        16: Decimal("1.999999549860"),
        20: Decimal("1.999999991756"),
    }
    mub_res = {}
    for U in (3, 4, 5, 6, 8, 10, 12, 16, 20):
        gU = G_pt[U * M_grid]
        d2_lo = INF
        for i in range((U * M_grid) // 2):
            v_lo = iv_sub(iv_add(gU, (1.0, 1.0)),
                          iv_mul(iv_sub((1.0, 1.0), G_cell[i]), iv_sub((1.0, 1.0), G_cell[U * M_grid - 1 - i])))[0]
            if v_lo < d2_lo:
                d2_lo = v_lo
        i_st = int(math.floor((U - 0.2818) * M_grid))
        g_near = min(G_cell[i][0] for i in range(i_st, U * M_grid))
        d_ev_lo = min(d2_lo, dn(gU[0] + min(1.0, g_near)))
        eU_hi = Decimal(U).exp() * (Decimal(1) + Decimal("1e-40"))
        d_ev_d = dec_from_float(d_ev_lo)
        gU_hi_d = dec_from_float(gU[1])
        getcontext().rounding = ROUND_FLOOR
        gap_lb_d = (Decimal(2) * d_ev_d) / (eU_hi + gU_hi_d - Decimal(1) + d_ev_d)
        getcontext().rounding = ROUND_CEILING
        mub_ceil = (Decimal(2) - gap_lb_d).quantize(Decimal("0.000000000001"), rounding=ROUND_CEILING)
        getcontext().rounding = "ROUND_HALF_EVEN"
        assert mub_ceil <= target_mub[U] < prior_mub[U]
        mub_res[U] = (mub_ceil, gap_lb_d, prior_mub[U])
    print("  [5.3] ALL 9/9 Zero-Gap 12-Decimal M_UB records strictly CERTIFIED (ROUND_CEILING)          PASS")

    # 5.4 Repaired Complex-Renewal Dichotomy: (1-z)^2(1+alpha*z), A_abs = 0.987159, true integer-k full Re(D_1)
    al = complex(0.62, 0.54)
    k4_mod = max(abs(2.0 - al), math.sqrt(abs(2.0 + al * al)))
    assert abs(k4_mod - 1.482333) < 1e-5 < 1.5
    p_opt = [-0.088, -1.312, -0.48, 0.48, 0.48, 2.5, -0.8, -0.8, 1.0971, 1.1557]
    M_c = 500
    h_c = 1.0 / M_c
    N_c = 16 * M_c
    c_re = -(p_opt[1] / 12.0 + p_opt[3] / 80.0)
    c_im = -(p_opt[6] / 12.0 + p_opt[8] / 80.0)

    def rho_c(u):
        x = u - 0.5
        return complex(
            1.0 + c_re + p_opt[0] * x + p_opt[1] * x ** 2 + p_opt[2] * x ** 3 + p_opt[3] * x ** 4 + p_opt[4] * x ** 5,
            c_im + p_opt[5] * x + p_opt[6] * x ** 2 + p_opt[7] * x ** 3 + p_opt[8] * x ** 4 + p_opt[9] * x ** 5,
        )

    rn = [rho_c(j * h_c) for j in range(M_c + 1)]
    G_c = [0j] * (N_c + 1)
    den_c = 1.0 - 0.5 * h_c * rn[0]
    for i in range(1, M_c + 1):
        G_c[i] = (i * h_c * rn[i] + h_c * sum(rn[j] * G_c[i - j] for j in range(1, i))) / den_c
    G1m = G_c[M_c]
    G_c[M_c] = G1m - rn[M_c]
    for i in range(M_c + 1, N_c + 1):
        if i < 2 * M_c:
            ks = i - M_c
            s1 = sum(rn[j] * G_c[i - j] for j in range(1, ks)) + 0.5 * rn[ks] * G_c[M_c]
            s2 = 0.5 * rn[ks] * G1m + sum(rn[j] * G_c[i - j] for j in range(ks + 1, M_c)) + 0.5 * rn[M_c] * G_c[i - M_c]
            G_c[i] = h_c * (s1 + s2) / den_c
        else:
            G_c[i] = h_c * (sum(rn[j] * G_c[i - j] for j in range(1, M_c)) + 0.5 * rn[M_c] * G_c[i - M_c]) / den_c
    A_abs = max(math.log(abs(1.0 + (G1m if i == M_c else G_c[i]))) / (i * h_c)
                for i in range(1, N_c + 1) if abs(1.0 + (G1m if i == M_c else G_c[i])) > 1.0)
    tail_16 = abs(G_c[16 * M_c] - 1.0)
    assert abs(A_abs - 0.987159) < 2e-5 and tail_16 < 1e-4
    print(f"  [5.4] Complex Renewal Dichotomy: discrete (1-z)^2(1+alpha*z) = {k4_mod:.6f} < 3/2; "
          f"A_abs = {A_abs:.6f} < 1, |G(16)-1| = {tail_16:.2e}")
    for U in (6, 10, 16):
        gU = G_c[U * M_c]
        w_ev = (INF, 0)
        w_od = (INF, 0)
        for k_int in range(U, 8 * U + 1):
            u0 = U / k_int
            pos = u0 * M_c
            i0 = min(int(pos), M_c - 1)
            t = pos - i0
            g0 = G_c[i0]
            g1 = G1m if i0 + 1 == M_c else G_c[i0 + 1]
            gv = g0 + t * (g1 - g0)
            re_D1 = (gU - 1.0 + (1.0 + gv) ** k_int - 2.0 * (gv ** k_int)).real
            if k_int % 2 == 0:
                if re_D1 < w_ev[0]:
                    w_ev = (re_D1, k_int)
            else:
                if re_D1 < w_od[0]:
                    w_od = (re_D1, k_int)
        assert w_ev[0] < -100.0 and w_od[0] < -100.0
        print(f"        Integer-k full Re(D_1) at U={U:2d}: even k={w_ev[1]:2d} ({w_ev[0]:+.3e}) | odd k={w_od[1]:2d} ({w_od[0]:+.3e})")
    # Singular double-zero collapse to Unif[0,1] (rate A = 1)
    eps_s = 1e-6
    for s_val in (0.5, 1.0, 2.0, 4.0):
        lhs = (1.0 - (math.exp(-eps_s * s_val) - eps_s * math.exp(-s_val)) / (1.0 - eps_s)) / (eps_s * s_val)
        rhs = 1.0 - (1.0 - math.exp(-s_val)) / s_val
        assert abs(lhs - rhs) < 5e-5
    print(f"Suite 5 PASSED in {time.perf_counter()-t0:.2f}s")
    return mub_res, c_exp_g_d, dec_from_float(c6_lo)


# ============================================================================
# SUITE 6: EXACT-Q EWENS(L, L-k) STRONG DUALITY, BLIND SIMPLEX, & UNIFIED TABLE
# ============================================================================

EXACT_EWENS_BASES = {
    (5, 4):  ['+2', '+4', '+1', '-6', '0+0', '+3'],
    (6, 4):  ['+4', '+6', '+2', '+1', '-7', '+9', '+10', '0+0'],
    (7, 4):  ['+2', '+4', '+1', '-12', '0+0', '+6', '+11', '-9', '-14'],
    (8, 4):  ['+2', '+13', '+7', '0+0', '+16', '+1', '-18', '+19', '+4', '+21', '-20'],
    (9, 4):  ['0+0', '+2', '-8', '-24', '+1', '-27', '+6', '+7', '+26', '+21', '+28', '-3', '+4'],
    (10, 4): ['+6', '-8', '+2', '+39', '+4', '0+0', '+41', '+36', '-33', '+30', '+35', '+7', '+1', '-40', '+12'],
    (11, 4): ['-44', '-50', '+2', '+4', '+1', '+55', '0+0', '+51', '-53', '-49', '+12', '+47', '-8', '+7', '+54', '-19', '-3'],
    (12, 4): ['-68', '+2', '-72', '-61', '-43', '+15', '+74', '-76', '+64', '+7', '+19', '+65', '-75', '+70', '0+0', '-8', '+4', '+31', '+12', '+1'],
    (13, 4): ['+36', '+19', '0+0', '+1', '+2', '+85', '+99', '+92', '+24', '+4', '+96', '+12', '-23', '+15', '-97', '-88', '-89', '-94', '-81', '-46', '+7', '+100'],
    (14, 4): ['-23', '+15', '+115', '+4', '-134', '+90', '+19', '0+0', '+67', '-119', '+66', '-50', '+128', '+7', '-126', '+131', '+12', '+37', '+2', '+33', '-130', '+122', '+30', '-133', '+123'],
    (15, 4): ['+15', '-168', '+7', '+12', '+2', '+152', '-51', '-164', '+166', '+175', '+4', '+160', '+37', '0+0', '+30', '-163', '-172', '+19', '+74', '-155', '+124', '-148', '+56', '+171', '-156', '+173', '-23', '+67'],
    (16, 4): ['+218', '0+0', '-228', '+37', '+7', '-134', '+2', '+45', '+202', '+219', '-23', '+12', '-215', '+155', '+4', '-230', '-84', '+97', '+73', '-206', '+57', '-95', '+19', '+211', '+210', '+224', '+30', '+227', '+130', '+223', '+200'],
    (17, 4): ['+19', '-284', '-267', '+281', '-283', '-293', '+4', '+2', '-268', '-138', '-256', '-285', '+280', '0+0', '-276', '+78', '+45', '-99', '-289', '+57', '-23', '-58', '+151', '+30', '+7', '+37', '+294', '+12', '+101', '-177', '+296', '+291', '+272', '-277'],
    (18, 4): ['+183', '+244', '0+0', '+377', '-369', '+364', '+57', '-384', '+355', '-248', '+226', '+365', '-123', '+4', '-360', '+199', '+7', '-305', '+371', '-241', '+104', '-86', '-379', '-382', '+383', '+67', '+354', '+85', '+19', '+12', '-97', '+339', '+373', '+45', '+302', '+2', '+30', '-378'],
    (6, 5):  ['+2', '+3', '+4', '+6', '+1', '+7', '-9', '-10', '0+0', '+5'],
    (7, 5):  ['+4', '+10', '+6', '+2', '+1', '+7', '+5', '+13', '+14', '0+0', '-9', '+12'],
    (8, 5):  ['+7', '-12', '+9', '+2', '-13', '+4', '-19', '+8', '+16', '-11', '0+0', '+1', '-21', '+15', '+18', '+17'],
    (9, 5):  ['-28', '0+0', '-15', '+7', '+1', '+2', '-12', '+19', '+4', '+21', '-26', '+23', '+20', '-16', '-22', '+27', '+6', '+29', '+10'],
    (10, 5): ['+10', '+7', '-39', '+1', '+37', '-22', '-9', '+26', '+28', '+38', '+12', '+4', '-35', '+27', '+34', '+16', '0+0', '-21', '-31', '-5', '-41', '-33', '+2', '+36'],
    (11, 5): ['+47', '+12', '+10', '+45', '+7', '-48', '+2', '+36', '+6', '+32', '+35', '-22', '+43', '-52', '-54', '-40', '+28', '-41', '+34', '0+0', '+49', '+27', '+53', '+4', '-42', '+1', '+55', '-26'],
    (12, 5): ['+10', '+61', '-68', '-39', '+69', '-70', '+52', '+31', '+75', '-41', '+12', '+76', '+4', '-64', '+72', '+60', '-56', '-55', '+1', '+7', '+63', '+49', '+58', '+43', '+19', '+67', '-74', '+2', '-53', '-57', '+50', '0+0', '+73', '-54', '+48'],
    (13, 5): ['+56', '+97', '+1', '+79', '+2', '+49', '0+0', '+98', '+12', '-72', '-33', '+78', '-46', '-96', '+65', '+100', '+66', '+10', '-73', '-71', '+80', '+93', '+77', '+16', '+86', '+67', '+81', '+57', '+19', '+7', '+4', '-5', '+92', '-82', '+88', '-90', '-43', '+94', '-91', '-87'],
    (7, 6):  ['+2', '+3', '+4', '+9', '+1', '+5', '+6', '+7', '-12', '+11', '-13', '-14', '0+0', '+8'],
    (8, 6):  ['+4', '+5', '+14', '+2', '+8', '+6', '+1', '+7', '+12', '+9', '+10', '+20', '+17', '-13', '+21', '-15', '0+0', '+18', '+19'],
    (9, 6):  ['+7', '+9', '+6', '+10', '+11', '+2', '+23', '+1', '+20', '-15', '-16', '0+0', '-18', '+4', '+12', '+17', '+26', '+21', '+8', '-25', '+24', '-27', '-28', '-29'],
    (10, 6): ['+12', '+28', '+7', '+16', '+27', '+2', '+1', '+4', '-17', '-20', '-18', '-19', '+6', '+15', '+23', '+25', '0+0', '+13', '+30', '-38', '+39', '-33', '+32', '-35', '+34', '+14', '+36', '+37', '+40', '+41', '+31'],
    (11, 6): ['+4', '+1', '+47', '-45', '+40', '+50', '+35', '+33', '+52', '0+0', '-37', '+51', '+10', '-44', '+20', '-46', '+15', '-26', '+30', '+39', '+54', '+6', '-55', '-36', '+2', '+38', '-25', '+31', '+12', '-24', '-27', '+7', '+32', '+16', '+34', '-23', '-53', '+43'],
    (12, 6): ['-61', '+10', '+69', '-60', '+19', '+24', '+53', '+4', '+63', '-75', '+1', '-29', '-47', '-36', '+62', '+66', '-73', '-33', '+52', '-37', '+67', '-59', '+12', '+43', '-56', '-68', '+41', '+2', '+74', '+42', '+49', '+46', '-35', '+26', '-30', '+58', '+57', '-34', '+76', '+45', '-27', '+44', '+7', '+15', '-50', '+16', '-70', '0+0'],
    (8, 7):  ['+2', '+3', '+4', '+5', '+6', '0+0', '+1', '+7', '+10', '+8', '-20', '+9', '+12', '+15', '+13', '-16', '-17', '-18', '-19', '+11', '-21'],
    (9, 7):  ['+4', '+5', '+6', '+27', '+26', '+2', '+1', '+7', '-18', '+13', '+8', '+15', '+12', '+10', '+9', '+11', '-16', '+17', '+20', '+21', '+22', '-19', '+24', '+25', '+28', '+29', '0+0'],
    (10, 7): ['+7', '+8', '0+0', '+35', '+26', '+12', '+2', '+16', '+1', '+13', '-40', '+32', '+19', '+11', '-20', '-21', '-17', '+9', '-24', '+22', '-38', '+6', '-34', '+30', '+28', '+15', '+14', '+31', '+33', '+4', '-39', '+27', '-41', '-37', '+10', '-23'],
}


def decode_basis(enc):
    out = []
    for s in enc:
        if s.startswith("0+"):
            out.append(("0+", int(s[2:])))
        elif s.startswith("0-"):
            out.append(("0-", int(s[2:])))
        else:
            out.append((s[0], int(s[1:])))
    return out


def build_H_triangular(L, k):
    all_pis_raw = list(partitions(L))
    small_pis = sorted([pi for pi in all_pis_raw if max(pi) <= k - 1], key=lambda p: (len(p), p))
    big_pis = [pi for pi in all_pis_raw if max(pi) >= k]
    d, n_big = len(small_pis), len(big_pis)

    p_poly = [None] * (L + 1)
    p_poly[0] = {(): 1}
    for a in range(1, L + 1):
        poly = {}
        for j in range(1, min(a - 1, k - 1) + 1):
            sgn = 1 if (j & 1) else -1
            for mon, coeff in p_poly[a - j].items():
                nmon = tuple(sorted(mon + (j,), reverse=True))
                poly[nmon] = poly.get(nmon, 0) + sgn * coeff
        if a <= k - 1:
            sgn = 1 if (a & 1) else -1
            poly[(a,)] = poly.get((a,), 0) + sgn * a
        p_poly[a] = {m: c for m, c in poly.items() if c != 0}

    mon_idx = {mu: idx for idx, mu in enumerate(small_pis)}
    H_nz = [[] for _ in range(d)]
    H_diag = [0] * d
    H_big = [[0] * n_big for _ in range(d)]

    def expand_pi(pi):
        sgn = -1 if (len(pi) & 1) else 1
        cur = {(): sgn}
        for a in pi:
            nxt = {}
            pa = p_poly[a]
            for m1, c1 in cur.items():
                for m2, c2 in pa.items():
                    nm = tuple(sorted(m1 + m2, reverse=True))
                    nxt[nm] = nxt.get(nm, 0) + c1 * c2
            cur = {m: c for m, c in nxt.items() if c != 0}
        return cur

    for col, pi in enumerate(big_pis):
        for mon, coeff in expand_pi(pi).items():
            H_big[mon_idx[mon]][col] = coeff
    for col, pi in enumerate(small_pis):
        for mon, coeff in expand_pi(pi).items():
            r = mon_idx[mon]
            assert r >= col, "H_small must be lower triangular!"
            if r == col:
                H_diag[r] = coeff
            else:
                H_nz[r].append((col, coeff))
        exp_diag = (-1 if (L & 1) else 1)
        for a in pi:
            exp_diag *= a
        assert H_diag[col] == exp_diag
    return small_pis, big_pis, H_diag, H_nz, H_big


def verify_exact_ewens_Q(L, k, basis_global):
    small_pis, big_pis, H_diag, H_nz, H_big = build_H_triangular(L, k)
    d, n_big = len(small_pis), len(big_pis)
    nrows = d + 1
    col_cache = {}

    def get_R_col(j):
        if j in col_cache:
            return col_cache[j]
        if j >= n_big:
            ti = j - n_big
            res = [ONE if t == ti else ZERO for t in range(d)]
        else:
            res = [ZERO] * d
            for r in range(d):
                val = F(H_big[r][j])
                for c, hrc in H_nz[r]:
                    if res[c]:
                        val -= hrc * res[c]
                if val:
                    res[r] = val / H_diag[r]
        col_cache[j] = res
        return res

    cols_q, c_B = [], []
    for kind, j in basis_global:
        rc = get_R_col(j)
        if kind == "0+":
            cols_q.append(rc + [ZERO])
            c_B.append(-ONE)
        elif kind == "0-" or kind == "-":
            cols_q.append([-x for x in rc] + [ZERO])
            c_B.append(ONE)
        else:
            cols_q.append(rc + [ONE])
            c_B.append(-ONE)
    AB = [[cols_q[c][r] for c in range(nrows)] for r in range(nrows)]
    x_B = exact_solve_frac(AB, [ZERO] * d + [ONE])
    y_q = exact_solve_frac([[AB[j][i] for j in range(nrows)] for i in range(nrows)], c_B)
    assert x_B is not None and y_q is not None and all(x >= ZERO for x in x_B)
    yH, yL = y_q[:d], y_q[d]
    H_T_nz = [[] for _ in range(d)]
    for r in range(d):
        for c, v in H_nz[r]:
            H_T_nz[c].append((r, v))
    z = [ZERO] * d
    for c in range(d - 1, -1, -1):
        val = yH[c]
        for r, v in H_T_nz[c]:
            val -= v * z[r]
        z[c] = val / H_diag[c]
    assert sum(z[r] * H_big[r][0] for r in range(d) if H_big[r][0]) == -ONE
    for t in range(d):
        assert ONE + yH[t] >= ZERO and -ONE - yH[t] - yL >= ZERO
    for j in range(1, n_big):
        dot = sum(z[r] * H_big[r][j] for r in range(d) if H_big[r][j])
        assert ONE + dot >= ZERO and -ONE - dot - yL >= ZERO
    obj_val = sum(c_B[i] * x_B[i] for i in range(nrows))
    assert obj_val == yL
    return -obj_val, d, n_big + d


def exact_nullspace_q(mat):
    m, n = len(mat), len(mat[0])
    A = [list(row) for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = next((i for i in range(r, m) if A[i][c] != ZERO), None)
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = ONE / A[r][c]
        ar = A[r]
        for j in range(c, n):
            if ar[j] != ZERO:
                ar[j] *= inv
        for i in range(m):
            if i != r and A[i][c] != ZERO:
                fac = A[i][c]
                ai = A[i]
                for j in range(c, n):
                    if ar[j] != ZERO:
                        ai[j] -= fac * ar[j]
        piv_cols.append(c)
        r += 1
    pset = set(piv_cols)
    null_b = []
    for fc in range(n):
        if fc in pset:
            continue
        v = [ZERO] * n
        v[fc] = ONE
        for idx, pc in enumerate(piv_cols):
            v[pc] = -A[idx][fc]
        null_b.append(v)
    return null_b


def run_two_phase_simplex_blind(A_fl, c_fl, nrows, ncols):
    ntot = ncols + nrows
    T = [A_fl[r] + [1.0 if i == r else 0.0 for i in range(nrows)] + [1.0 if r == nrows - 1 else 0.0]
         for r in range(nrows)]
    basis = [ncols + r for r in range(nrows)]

    def phase(costs, active_cols):
        m, rhs_c = nrows, ntot
        stall = 0
        prev_o = 1e30
        for _ in range(25000):
            obj = sum(costs[basis[i]] * T[i][rhs_c] for i in range(m))
            if prev_o - obj > 1e-12:
                prev_o = obj
                stall = 0
            else:
                stall += 1
            bland = stall > 25
            nz_cb = [(i, costs[basis[i]]) for i in range(m) if costs[basis[i]] != 0.0]
            bset = set(basis)
            enter = -1
            best_rc = -1e-9
            for j in range(active_cols):
                if j in bset:
                    continue
                rc = costs[j] - sum(cv * T[i][j] for i, cv in nz_cb)
                if rc < -1e-9:
                    if bland:
                        enter = j
                        break
                    if rc < best_rc:
                        best_rc = rc
                        enter = j
            if enter == -1:
                break
            leave = -1
            best_r = 1e30
            for i in range(m):
                a_ie = T[i][enter]
                if a_ie > 1e-10:
                    rat = max(0.0, T[i][rhs_c]) / a_ie
                    if rat < best_r - 1e-12 or (abs(rat - best_r) <= 1e-12 and leave != -1 and basis[i] < basis[leave]):
                        best_r = rat
                        leave = i
            assert leave != -1
            inv = 1.0 / T[leave][enter]
            prow = [v * inv for v in T[leave]]
            T[leave] = prow
            nz = [(col, v) for col, v in enumerate(prow) if abs(v) > 1e-16]
            for i in range(m):
                if i == leave:
                    continue
                fac = T[i][enter]
                if abs(fac) > 1e-16:
                    ri = T[i]
                    for col, pv in nz:
                        ri[col] -= fac * pv
                    ri[enter] = 0.0
            basis[leave] = enter

    phase([0.0] * ncols + [1.0] * nrows, ntot)
    for i in range(nrows):
        if basis[i] >= ncols:
            bset = set(basis)
            pj = max((j for j in range(ncols) if j not in bset), key=lambda j: abs(T[i][j]))
            inv = 1.0 / T[i][pj]
            T[i] = [v * inv for v in T[i]]
            for r in range(nrows):
                if r != i and abs(T[r][pj]) > 1e-16:
                    fac = T[r][pj]
                    for col in range(ntot + 1):
                        T[r][col] -= fac * T[i][col]
            basis[i] = pj
    phase(c_fl + [0.0] * nrows, ncols)
    return basis


def run_suite_6(put1_res, mub_res, c_exp_g_d, c_exp_6_d):
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("[SUITE 6] 31 Exact-Q Ewens(L, L-k) Strong-Duality Theorems, Blind Simplex, & Unified Band")
    print("=" * 92)

    exact_M = {}
    for k, Lrange in ((4, range(5, 19)), (5, range(6, 14)), (6, range(7, 13)), (7, range(8, 11))):
        for L in Lrange:
            M_q, d, n = verify_exact_ewens_Q(L, k, decode_basis(EXACT_EWENS_BASES[(L, k)]))
            exact_M[(L, k)] = M_q
    assert len(exact_M) == 31
    print(f"  [6.1] ALL 31 exact-Q Ewens(L, L-k) Strong-Duality theorems CERTIFIED ({time.perf_counter()-t0:.2f}s)")
    print(f"        Sample exact Q: (16,4)={exact_M[(16,4)]}, (13,5)={exact_M[(13,5)]}, (12,6)={exact_M[(12,6)]}")

    # 6.2 Completely BLIND exact-Q Simplex spot-checks (ZERO hardcoded bases!)
    t_bl = time.perf_counter()
    for L, k in ((7, 6), (8, 6), (9, 6), (10, 6)):
        r_cut = L - k
        pis = list(partitions(L))
        probs = [ewens_prob_frac(pi) for pi in pis]
        cnts = [Counter(pi) for pi in pis]
        S_list = [()] + [s for sz in range(1, r_cut + 1) for s in partitions(sz)]
        M_div = [[probs[j] * F(sub_mult(Counter(S), cnts[j])) for j in range(len(pis))] for S in S_list]
        H_raw = exact_nullspace_q(M_div)
        d, n = len(H_raw), len(pis)
        nrows, ncols = d + 1, 2 * n
        Hf = [[float(v) for v in row] for row in H_raw]
        A_fl = [[0.0] * ncols for _ in range(nrows)]
        c_fl = [0.0] * ncols
        for r in range(d):
            A_fl[r][0] = Hf[r][0]
            A_fl[r][1] = -Hf[r][0]
        c_fl[0], c_fl[1] = -1.0, 1.0
        for j in range(1, n):
            for r in range(d):
                A_fl[r][2 * j] = Hf[r][j]
                A_fl[r][2 * j + 1] = -Hf[r][j]
            A_fl[d][2 * j] = 1.0
            c_fl[2 * j], c_fl[2 * j + 1] = -1.0, 1.0
        basis = run_two_phase_simplex_blind(A_fl, c_fl, nrows, ncols)
        AB = [[ZERO] * nrows for _ in range(nrows)]
        cB = [ZERO] * nrows
        for ci, vid in enumerate(basis):
            j, neg = vid // 2, (vid % 2 == 1)
            for r in range(d):
                AB[r][ci] = -H_raw[r][j] if neg else H_raw[r][j]
            if j >= 1 and not neg:
                AB[d][ci] = ONE
            cB[ci] = ONE if neg else -ONE
        xB = exact_solve_frac(AB, [ZERO] * d + [ONE])
        y_q = exact_solve_frac([[AB[j][i] for j in range(nrows)] for i in range(nrows)], cB)
        assert all(x >= ZERO for x in xB)
        got_M = -sum(cB[i] * xB[i] for i in range(nrows))
        assert got_M == -y_q[d] == exact_M[(L, k)]

    for L, k in ((13, 4), (14, 4), (12, 5)):
        small_pis, big_pis, H_diag, H_nz, H_big = build_H_triangular(L, k)
        d, n_big = len(small_pis), len(big_pis)
        R_fl = [[0.0] * n_big for _ in range(d)]
        for r in range(d):
            inv_d = 1.0 / H_diag[r]
            for j in range(n_big):
                val = float(H_big[r][j])
                for c, v in H_nz[r]:
                    val -= v * R_fl[c][j]
                R_fl[r][j] = val * inv_d
        nrows, n = d + 1, n_big + d
        ncols = 2 * n
        A_fl = [[0.0] * ncols for _ in range(nrows)]
        c_fl = [0.0] * ncols
        for r in range(d):
            A_fl[r][0] = R_fl[r][0]
            A_fl[r][1] = -R_fl[r][0]
        c_fl[0], c_fl[1] = -1.0, 1.0
        for j in range(1, n_big):
            for r in range(d):
                A_fl[r][2 * j] = R_fl[r][j]
                A_fl[r][2 * j + 1] = -R_fl[r][j]
            A_fl[d][2 * j] = 1.0
            c_fl[2 * j], c_fl[2 * j + 1] = -1.0, 1.0
        for t in range(d):
            j = n_big + t
            A_fl[t][2 * j] = 1.0
            A_fl[t][2 * j + 1] = -1.0
            A_fl[d][2 * j] = 1.0
            c_fl[2 * j], c_fl[2 * j + 1] = -1.0, 1.0
        basis = run_two_phase_simplex_blind(A_fl, c_fl, nrows, ncols)
        enc_b = []
        for vid in basis:
            j, neg = vid // 2, (vid % 2 == 1)
            if j == 0:
                enc_b.append(("0-" if neg else "0+", 0))
            else:
                enc_b.append(("-" if neg else "+", j))
        got_M, _, _ = verify_exact_ewens_Q(L, k, enc_b)
        assert got_M == exact_M[(L, k)]
    print(f"  [6.2] BLIND exact-Q Simplex (raw k=6 L=7..10; R-Simplex (13,4),(14,4),(12,5)): 7/7 EXACT  PASS ({time.perf_counter()-t_bl:.2f}s)")

    # Exact-Q Liouville conservation on P_2 + c-smooth R_big (L=12, k=4)
    sm12, big12, Hd12, Hnz12, Hb12 = build_H_triangular(12, 4)
    d12 = len(sm12)
    p12_idx = [j for j, pi in enumerate(big12) if len(pi) <= 2]
    for j in p12_idx:
        col_q = [ZERO] * d12
        for r in range(d12):
            val = F(Hb12[r][j])
            for c, v in Hnz12[r]:
                val -= v * col_q[c]
            col_q[r] = val / Hd12[r]
        got_s = sum((F(-1) if (len(sm12[r]) & 1) else ONE) * col_q[r] for r in range(d12))
        assert got_s == (F(-1) if (len(big12[j]) & 1) else ONE)

    # 6.3 Unified 60-Digit Outward-Rounded Super-GRH Phase-Band Table
    prior_mlb = {
        3:  Decimal("1.5288834"),
        4:  Decimal("1.7287135"),
        5:  Decimal("1.8131473"),
        6:  Decimal("1.8690975"),
        8:  Decimal("1.9246193"),
        10: Decimal("1.9512998"),
        12: Decimal("1.9660237"),
        16: Decimal("1.9808085"),
        20: Decimal("1.9876959"),
    }
    print("\n  [6.3] UNIFIED 60-DIGIT OUTWARD-ROUNDED SUPER-GRH PHASE-BAND TABLE (c = 1 - theta):")
    print(f"    {'theta':>5s} | {'c':>4s} | {'Prior M_LB':>10s} | {'NEW M_LB':>10s} | {'Prior M_UB':>14s} | {'NEW M_UB':>14s} | {'Gap LB':>10s} | {'Gap UB':>9s}")
    print("    " + "-" * 86)
    for U in (3, 4, 5, 6, 8, 10, 12, 16, 20):
        old_lb = prior_mlb[U]
        new_lb = put1_res[U][2] if U in put1_res else old_lb
        new_ub, gap_lb_d, old_ub = mub_res[U]
        assert new_lb >= old_lb and new_ub < old_ub and new_lb < new_ub
        gap_ub_ceil = fmt_ceil_dec(Decimal(2) - new_lb, 6)
        exp10 = gap_lb_d.adjusted()
        mant_flr = (gap_lb_d.scaleb(-exp10)).quantize(Decimal("0.001"), rounding=ROUND_FLOOR)
        gap_lb_sci = f"{mant_flr}e{exp10:+03d}"
        tag = "*" if U in put1_res else " "
        print(
            f"    {U-1:2d}/{U:<2d} | 1/{U:<2d} | {str(old_lb):>10s} | {str(new_lb):>9s}{tag} | "
            f"{str(old_ub):>14s} | {str(new_ub):>14s} | {gap_lb_sci:>10s} | {gap_ub_ceil:>9s}"
        )
    print(f"    Global (0, 1/2): {fmt_floor_dec(c_exp_g_d, 4)} * e^{{-1/c}} <= Delta(c) <= 2*tan^2(pi*c/2) | "
          f"c<=1/6: {fmt_floor_dec(c_exp_6_d, 4)} * e^{{-1/c}}")


def main():
    t_all = time.perf_counter()
    print("=" * 92)
    print("SV-103: PROVED-GRH ZERO-GAP < 3/2 & SUPER-GRH TWO-SIDED EXPONENTIAL-CHASM SQUEEZE")
    print("=" * 92)
    run_suite_1()
    ub_frac, bern_leaves = run_suite_2()
    lb_12, ub_12 = run_suite_3(ub_frac)
    put1_res = run_suite_4()
    mub_res, c_exp_g_d, c_exp_6_d = run_suite_5()
    run_suite_6(put1_res, mub_res, c_exp_g_d, c_exp_6_d)
    elapsed = time.perf_counter() - t_all
    print("\n" + "=" * 92)
    print(f"ALL 6 SUITES PASSED | M_{{+,U}}^*(1/2^-) in [{lb_12}, {ub_12}] ({bern_leaves} leaves) | total = {elapsed:.2f}s")
    print("=" * 92)


if __name__ == "__main__":
    main()
