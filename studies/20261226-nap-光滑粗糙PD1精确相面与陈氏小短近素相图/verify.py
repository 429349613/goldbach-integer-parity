#!/usr/bin/env python3
"""
SV-113 Standalone Offline Verification Suite:
  Exact Smooth-vs-Rough PD(1) Phase Surface, Audited Near-Prime Chen Phase
  Diagrams & Exact-Fraction Parity Pinch, and Repaired Small-Prime /
  Short-Interval Chen & Lemoine 2-Adic Asymmetry.

Author: nap
Date: 2026-12-26
Dependencies: Pure Python 3.12+ standard library only (offline, deterministic).
Run:
  py -3 -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

from array import array
from collections import Counter
from fractions import Fraction as F
import math
import random
import time

if not __debug__:
    raise RuntimeError("Run with assertions enabled (do not pass -O).")

ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
EULER_GAMMA = 0.5772156649015328606065120900824024310422
EXP_G = math.exp(EULER_GAMMA)
EXP_NG = math.exp(-EULER_GAMMA)
SCALE = 10**14


# =============================================================================
# 0. Strict Directed Outward-Rounded Interval Arithmetic & Shared Tables
# =============================================================================

def dn(x: float) -> float:
    return math.nextafter(x, -math.inf)


def up(x: float) -> float:
    return math.nextafter(x, math.inf)


def dn2(x: float) -> float:
    return math.nextafter(math.nextafter(x, -math.inf), -math.inf)


def up2(x: float) -> float:
    return math.nextafter(math.nextafter(x, math.inf), math.inf)


def dn_log(x: float) -> float:
    return dn2(math.log(x))


def up_log(x: float) -> float:
    return up2(math.log(x))


def iv_log(a: float, b: float) -> tuple[float, float]:
    assert a > 0.0 and a <= b
    return dn_log(a), up_log(b)


def iv_rat(num: int, den: int) -> tuple[float, float]:
    if num == 0:
        return (0.0, 0.0)
    q = num / den
    return (dn(q), up(q))


def iv_sub(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return (dn(a[0] - b[1]), up(a[1] - b[0]))


def iv_div_pos(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    assert b[0] > 0.0
    return (dn(a[0] / b[1]), up(a[1] / b[0]))


def floor4(x: float) -> float:
    return math.floor(x * 10000.0) / 10000.0


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def log_enclosure_q(x: F) -> tuple[F, F]:
    """Exact rational enclosure [lo, hi] for ln(x), x > 0."""
    assert x > 0
    if x == 1:
        return ZERO, ZERO
    if x < 1:
        lo, hi = log_enclosure_q(1 / x)
        return -hi, -lo
    k32 = 0
    r = x
    while r > F(3, 2):
        r = r * F(2, 3)
        k32 += 1

    def _ln_small(z: F) -> tuple[F, F]:
        v = (z - 1) / (z + 1)
        v2 = v * v
        s = ZERO
        p = v
        K = 14
        for j in range(K):
            s += 2 * p / (2 * j + 1)
            p *= v2
        rem = 2 * p / ((2 * K + 1) * (1 - v2))
        return s, s + rem

    lr, hr = _ln_small(r)
    if k32 == 0:
        return lr, hr
    l3, h3 = _ln_small(F(3, 2))
    return lr + k32 * l3, hr + k32 * h3


def _gl_nodes_weights(n: int = 24) -> tuple[list[float], list[float]]:
    nodes, weights = [], []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(32):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3, p2 = p2, p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        nodes.append(-z)
        weights.append(w)
        if i != n + 1 - i:
            nodes.append(z)
            weights.append(w)
    return nodes, weights


GL_X, GL_W = _gl_nodes_weights(24)


def gl_quad(fn, a: float, b: float) -> float:
    if b <= a:
        return 0.0
    h = 0.5 * (b - a)
    c = 0.5 * (a + b)
    return h * sum(w * fn(c + h * x) for x, w in zip(GL_X, GL_W))


class SieveEngine:
    """
    Unified 100% convexity-free directed-integer outward-rounded tables for:
      - F_norm(s) = F(s)/(2 e^gamma), f_norm(s) = f(s)/(2 e^gamma)
      - F_tilde(s) = 2 * F_norm(s),   f_tilde(s) = 2 * f_norm(s)
      - Buchstab omega(u) on [1, s_max] via strict monotonicity of u*omega(u)
    Plus high-accuracy trapezoidal references for sanity cross-checks.
    """

    def __init__(self, den: int = 2000, s_max: int = 16):
        self.den = den
        self.s_max = s_max
        N = s_max * den
        self.N = N
        h = 1.0 / den

        sF_lo = array("q", [SCALE]) * (N + 1)
        sF_hi = array("q", [SCALE]) * (N + 1)
        sf_lo = array("q", [0]) * (N + 1)
        sf_hi = array("q", [0]) * (N + 1)
        Fn_lo = array("q", [0]) * (N + 1)
        Fn_hi = array("q", [0]) * (N + 1)
        fn_lo = array("q", [0]) * (N + 1)
        fn_hi = array("q", [0]) * (N + 1)

        sF_ref = [0.0] * (N + 1)
        sf_ref = [0.0] * (N + 1)
        Fn_ref = [0.0] * (N + 1)
        fn_ref = [0.0] * (N + 1)

        for i in range(1, 3 * den + 1):
            Fn_lo[i] = (SCALE * den) // i
            Fn_hi[i] = ceil_div(SCALE * den, i)
            sF_ref[i] = 1.0
            Fn_ref[i] = den / i
        for i in range(2 * den + 1, 4 * den + 1):
            lq_lo, lq_hi = log_enclosure_q(F(i - den, den))
            sf_lo[i] = (lq_lo.numerator * SCALE) // lq_lo.denominator
            sf_hi[i] = ceil_div(lq_hi.numerator * SCALE, lq_hi.denominator)
            fn_lo[i] = (sf_lo[i] * den) // i
            fn_hi[i] = ceil_div(sf_hi[i] * den, i)
            s = i / den
            sf_ref[i] = math.log(s - 1.0)
            fn_ref[i] = sf_ref[i] / s
        for i in range(3 * den + 1, N + 1):
            s = i / den
            sF_lo[i] = sF_lo[i - 1] + (fn_lo[i - 1 - den] // den)
            sF_hi[i] = sF_hi[i - 1] + ceil_div(fn_hi[i - den], den)
            Fn_lo[i] = (sF_lo[i] * den) // i
            Fn_hi[i] = ceil_div(sF_hi[i] * den, i)
            sF_ref[i] = sF_ref[i - 1] + 0.5 * h * (fn_ref[i - 1 - den] + fn_ref[i - den])
            Fn_ref[i] = sF_ref[i] / s
            if i >= 4 * den + 1:
                sf_lo[i] = sf_lo[i - 1] + (Fn_lo[i - den] // den)
                sf_hi[i] = sf_hi[i - 1] + ceil_div(Fn_hi[i - 1 - den], den)
                fn_lo[i] = (sf_lo[i] * den) // i
                fn_hi[i] = ceil_div(sf_hi[i] * den, i)
                sf_ref[i] = sf_ref[i - 1] + 0.5 * h * (Fn_ref[i - 1 - den] + Fn_ref[i - den])
                fn_ref[i] = sf_ref[i] / s

        self.Fn_lo, self.Fn_hi, self.Fn_ref = Fn_lo, Fn_hi, Fn_ref
        self.fn_lo, self.fn_hi, self.fn_ref = fn_lo, fn_hi, fn_ref

        # Outward-rounded Buchstab omega(u) on [1, s_max] via strict monotonicity of u*omega(u)
        uom_lo = [0.0] * (N + 1)
        uom_hi = [0.0] * (N + 1)
        om_blo = [0.0] * N
        om_bhi = [0.0] * N
        uom_ref = [0.0] * (N + 1)
        om_ref = [0.0] * (N + 1)
        h_lo, h_hi = dn(h), up(h)
        for k in range(den, 2 * den + 1):
            uom_lo[k] = uom_hi[k] = uom_ref[k] = 1.0
            om_ref[k] = den / k
        for k in range(den, 2 * den):
            om_blo[k] = dn(1.0 / up((k + 1) / den))
            om_bhi[k] = up(1.0 / dn(k / den))
        for k in range(2 * den, N):
            uom_lo[k + 1] = dn(uom_lo[k] + dn(h_lo * om_blo[k - den]))
            uom_hi[k + 1] = up(uom_hi[k] + up(h_hi * om_bhi[k - den]))
            om_blo[k] = dn(uom_lo[k] / up((k + 1) / den))
            om_bhi[k] = up(uom_hi[k + 1] / dn(k / den))
            uom_ref[k + 1] = uom_ref[k] + 0.5 * h * (om_ref[k - den] + om_ref[k + 1 - den])
            om_ref[k + 1] = uom_ref[k + 1] / ((k + 1) / den)

        self.om_blo, self.om_bhi, self.om_ref = om_blo, om_bhi, om_ref

    def Fn_iv(self, s_lo: float, s_hi: float) -> tuple[float, float]:
        assert 0.0 < s_lo <= s_hi
        lim_lo = dn(0.5 / EXP_G)
        if s_lo <= 3.0:
            hi = up(1.0 / s_lo)
        elif s_lo >= self.s_max:
            hi = up(self.Fn_hi[self.N] / SCALE)
        else:
            k_lo = max(1, min(self.N, int(math.floor(dn(s_lo * self.den)))))
            hi = up(self.Fn_hi[k_lo] / SCALE)
        if s_hi <= 3.0:
            lo = dn(1.0 / s_hi)
        elif s_hi >= self.s_max:
            lo = lim_lo
        else:
            k_hi = max(1, min(self.N, int(math.ceil(up(s_hi * self.den)))))
            lo = dn(self.Fn_lo[k_hi] / SCALE)
        return (max(0.0, lo), hi)

    def fn_iv(self, s_lo: float, s_hi: float) -> tuple[float, float]:
        assert 0.0 < s_lo <= s_hi
        lim_hi = up(0.5 / EXP_G)
        if s_hi <= 2.0:
            return (0.0, 0.0)
        if s_lo <= 2.0:
            lo = 0.0
        elif s_lo <= 4.0:
            lo = dn(dn_log(dn(s_lo - 1.0)) / s_lo)
        elif s_lo >= self.s_max:
            lo = dn(self.fn_lo[self.N] / SCALE)
        else:
            k_lo = max(1, min(self.N, int(math.floor(dn(s_lo * self.den)))))
            lo = dn(self.fn_lo[k_lo] / SCALE)
        if s_hi <= 4.0:
            hi = up(up_log(up(s_hi - 1.0)) / s_hi)
        elif s_hi >= self.s_max:
            hi = lim_hi
        else:
            k_hi = max(1, min(self.N, int(math.ceil(up(s_hi * self.den)))))
            hi = up(self.fn_hi[k_hi] / SCALE)
        return (max(0.0, lo), hi)

    def Ft_iv(self, s_lo: float, s_hi: float) -> tuple[float, float]:
        lo, hi = self.Fn_iv(s_lo, s_hi)
        return (dn(2.0 * lo), up(2.0 * hi))

    def ft_iv(self, s_lo: float, s_hi: float) -> tuple[float, float]:
        lo, hi = self.fn_iv(s_lo, s_hi)
        return (dn(2.0 * lo), up(2.0 * hi))

    def om_iv(self, u_lo: float, u_hi: float) -> tuple[float, float]:
        assert u_hi <= self.s_max
        if u_hi <= 1.0:
            return (0.0, 0.0)
        if u_lo >= 1.0 and u_hi <= 2.0:
            return (dn(1.0 / u_hi), up(1.0 / u_lo))
        k_lo = max(self.den, int(math.floor(dn(u_lo * self.den))))
        k_hi = min(self.N - 1, int(math.ceil(up(u_hi * self.den))) - 1)
        if k_hi < k_lo:
            k_hi = k_lo
        return (
            min(self.om_blo[k] for k in range(k_lo, k_hi + 1)),
            max(self.om_bhi[k] for k in range(k_lo, k_hi + 1)),
        )

    def Ft_ref(self, s: float) -> float:
        if s <= 3.0:
            return 2.0 / s
        x = s * self.den
        k = int(x)
        f = x - k
        return 2.0 * (self.Fn_ref[k] * (1.0 - f) + self.Fn_ref[k + 1] * f)

    def ft_ref(self, s: float) -> float:
        if s <= 2.0:
            return 0.0
        if s <= 4.0:
            return 2.0 * math.log(s - 1.0) / s
        x = s * self.den
        k = int(x)
        f = x - k
        return 2.0 * (self.fn_ref[k] * (1.0 - f) + self.fn_ref[k + 1] * f)

    def om_exact(self, u: float) -> float:
        if u <= 1.0:
            return 0.0
        if u <= 2.0:
            return 1.0 / u
        x = u * self.den
        k = int(x)
        f = x - k
        return self.om_ref[k] * (1.0 - f) + self.om_ref[k + 1] * f


def linear_sieve(limit: int):
    spf = array("I", [0]) * (limit + 1)
    gpf = array("I", [1]) * (limit + 1)
    lam = array("b", [0]) * (limit + 1)
    lam[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            gpf[i] = i
            primes.append(i)
            lam[i] = -1
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            gpf[ip] = gpf[i]
            lam[ip] = -lam[i]
    is_p = bytearray(limit + 1)
    for p in primes:
        is_p[p] = 1
    return primes, spf, gpf, is_p, lam


# =============================================================================
# 1. Exact Partition & Exact-Q / Simplex Helpers
# =============================================================================

def partitions(n: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def dfs(rem: int, hi: int, cur: list[int]) -> None:
        if rem == 0:
            out.append(tuple(cur))
            return
        for x in range(min(rem, hi), 0, -1):
            cur.append(x)
            dfs(rem - x, x, cur)
            cur.pop()

    dfs(n, n, [])
    return out


def ewens_prob_q(pi: tuple[int, ...]) -> F:
    den = 1
    for part, mult in Counter(pi).items():
        den *= (part ** mult) * math.factorial(mult)
    return F(1, den)


def submultiset_ways(cp: Counter[int], cs: Counter[int]) -> int:
    ans = 1
    for part, req in cs.items():
        have = cp.get(part, 0)
        if have < req:
            return 0
        ans *= math.comb(have, req)
    return ans


def smooth_prob_exact(u_max: int, s: int) -> list[F]:
    p = [ZERO] * (u_max + 1)
    p[0] = ONE
    for m in range(1, u_max + 1):
        p[m] = sum(p[m - j] for j in range(1, min(m, s) + 1)) / m
    return p


def rough_prob_exact(u_max: int, s: int) -> list[F]:
    q = [ZERO] * (u_max + 1)
    q[0] = ONE
    for m in range(1, u_max + 1):
        if m > s:
            q[m] = sum(q[m - j] for j in range(s + 1, m + 1)) / m
    return q


def exact_q_independent_rows(A_rows: list[list[F]]) -> list[int]:
    if not A_rows:
        return []
    ncols = len(A_rows[0])
    piv_cols: list[int] = []
    basis_rows: list[list[F]] = []
    kept: list[int] = []
    for idx, row in enumerate(A_rows):
        v = row[:]
        for pc, br in zip(piv_cols, basis_rows):
            fac = v[pc]
            if fac != ZERO:
                for j in range(ncols):
                    v[j] -= fac * br[j]
        piv = next((j for j in range(ncols) if v[j] != ZERO), -1)
        if piv != -1:
            inv = ONE / v[piv]
            v = [x * inv for x in v]
            piv_cols.append(piv)
            basis_rows.append(v)
            kept.append(idx)
    return kept


def exact_q_phase1_feasible(A: list[list[F]], b: list[F]) -> tuple[bool, list[F] | None, list[F] | None]:
    """Exact rational (Fraction) Phase-I simplex with Bland's rule and certified primal/Farkas output."""
    m = len(b)
    n = len(A[0])
    signs = [ONE if bi >= ZERO else -ONE for bi in b]
    A_pos = [[signs[i] * A[i][j] for j in range(n)] for i in range(m)]
    b_pos = [signs[i] * b[i] for i in range(m)]

    T = [[ZERO] * (n + m + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            T[i][j] = A_pos[i][j]
        T[i][n + i] = ONE
        T[i][n + m] = b_pos[i]
    basis = [n + i for i in range(m)]
    for j in range(n):
        T[m][j] = -sum(T[i][j] for i in range(m))
    T[m][n + m] = -sum(T[i][n + m] for i in range(m))

    ncols = n + m
    for _ in range(100000):
        enter = next((j for j in range(ncols) if T[m][j] < ZERO), -1)
        if enter == -1:
            break
        leave = -1
        best_ratio: F | None = None
        for i in range(m):
            a_ie = T[i][enter]
            if a_ie > ZERO:
                ratio = T[i][ncols] / a_ie
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        piv = T[leave][enter]
        row_l = T[leave]
        for j in range(ncols + 1):
            row_l[j] /= piv
        for i in range(m + 1):
            if i != leave:
                fac = T[i][enter]
                if fac != ZERO:
                    row_i = T[i]
                    for j in range(ncols + 1):
                        row_i[j] -= fac * row_l[j]
        basis[leave] = enter
    else:
        raise RuntimeError("Exact Phase-I simplex exceeded iteration limit")

    opt_val = -T[m][ncols]
    if opt_val == ZERO:
        x = [ZERO] * n
        for i in range(m):
            if basis[i] < n:
                x[basis[i]] = T[i][ncols]
        assert all(v >= ZERO for v in x)
        for i in range(m):
            assert sum(A[i][j] * x[j] for j in range(n)) == b[i]
        return True, x, None
    assert opt_val > ZERO
    y = [-signs[i] * (ONE - T[m][n + i]) for i in range(m)]
    for j in range(n):
        assert sum(y[i] * A[i][j] for i in range(m)) >= ZERO
    assert sum(y[i] * b[i] for i in range(m)) < ZERO
    return False, None, y


def exact_q_feasible_capped(A: list[list[F]], b: list[F], cap_C: F) -> bool:
    n = len(A[0])
    A_ext = [row + [ZERO] * n for row in A]
    b_ext = b[:]
    for j in range(n):
        r = [ZERO] * (2 * n)
        r[j] = ONE
        r[n + j] = ONE
        A_ext.append(r)
        b_ext.append(cap_C)
    feas, _, _ = exact_q_phase1_feasible(A_ext, b_ext)
    return feas


# =============================================================================
# SUITE 1: Exact Smooth-vs-Rough PD(1) Phase Surface & Four-Corner Duality
# =============================================================================

def run_suite_1(primes, gpf, is_p, lam) -> dict[str, int]:
    t0 = time.perf_counter()
    print("=" * 84)
    print("SUITE 1: Exact Smooth-vs-Rough PD(1) Surface, Ewens(L) Iff & Four-Corner Duality")
    print("=" * 84)
    se = math.sqrt(math.e)

    # 1A. Continuum Multiplicative Volterra Survivor & Brun-Titchmarsh C-Surface
    def c_exact_0_3(v: float) -> float:
        if v <= 1.0:
            return 1.0
        if v <= se:
            return -1.0
        if v <= 2.0:
            return 1.0
        if v <= 1.0 + se:
            return 1.0 - 4.0 * math.log(v - 1.0)
        if v <= 3.0:
            return 4.0 * math.log(v - se) - 1.0
        raise ValueError("v > 3")

    prev_tail = None
    for S in (120, 240):
        h = 1.0 / S
        N = int(4.2 * S)
        c = [0.0] * N
        n_y = S // 2
        ys = [1.0 + (se - 1.0) * m / n_y for m in range(n_y + 1)]
        ws = [2.0 * math.log(ys[m + 1] / ys[m]) for m in range(n_y)]
        ymids = [0.5 * (ys[m] + ys[m + 1]) for m in range(n_y)]
        assert abs(sum(ws) - 1.0) < 1e-14
        for k in range(N):
            vl, vr, v = k * h, (k + 1) * h, (k + 0.5) * h
            if vr <= 1.0 + 1e-15:
                c[k] = 1.0
            elif vl >= 1.0 - 1e-15 and vr <= se:
                c[k] = -1.0
            elif vl < se < vr:
                frac_l = (se - vl) / h
                c[k] = -frac_l + (1.0 - frac_l)
            else:
                acc = 0.0
                for ym, w in zip(ymids, ws):
                    pos = (v - ym) * S - 0.5
                    i0 = int(math.floor(pos))
                    if i0 < 0:
                        val = c[0]
                    elif i0 >= k - 1:
                        val = c[k - 1]
                    else:
                        fr = pos - i0
                        val = (1.0 - fr) * c[i0] + fr * c[i0 + 1]
                    acc += w * val
                c[k] = acc
        assert min(c) >= -1.0 - 1e-12 and max(c) <= 1.0 + 1e-12
        for vt in (0.5, 1.3, 1.85, 2.25, 2.80):
            idx = int(vt * S)
            assert abs(c[idx] - c_exact_0_3((idx + 0.5) * h)) < 2.5 / S
        M = [0.0] * (N + 1)
        M[0] = 1.0
        for m in range(1, N + 1):
            u = m * h
            rhs = 0.5 * h * c[0] * M[m - 1]
            for j in range(1, m):
                rhs += 0.5 * h * c[j] * (M[m - 1 - j] + M[m - j])
            M[m] = rhs / (u - 0.5 * h * c[0])
        tail = max(abs(M[m]) for m in range(int(se * S) + 2, N + 1))
        if prev_tail is not None:
            assert tail < prev_tail and tail < 1e-4
        prev_tail = tail

    # Sharpness of both boundaries of C in (1/ln 2, 2]:
    assert 1.0 - (2.05 - 1.0) ** 2 < -0.10  # C > 2 violates f >= 0
    C_low = 1.25
    u0_low = math.exp(1.0 / C_low)
    extra_pos = (C_low ** 2) * gl_quad(lambda t: math.log(t - 1.0) / t, 2.0, u0_low)
    assert extra_pos > 0.017  # C <= 1/ln 2 leaves M_h(u_0) > 0

    # Landmarks: first-order jump at theta=1/2 & Lichtman 17/32 floor
    a_half = 0.5 / se
    jump_half = 0.5 - a_half
    a_licht = (15.0 / 32.0) / se
    assert abs(a_half - 0.3032653298563167) < 1e-14
    assert abs(jump_half - 0.1967346701436833) < 1e-14
    assert abs(a_licht - 0.2843112467402969) < 1e-14 and 0.2844 - a_licht < 9e-5
    print(f"  [1A] Continuum PD(1) Surface: alpha_min(1/2^+)={a_half:.6f} (jump={jump_half:.6f}), "
          f"17/32->{a_licht:.6f} vs 0.2844, Volterra tail={prev_tail:.2e} PASS")

    # 1B. Exact-Q Brun-Titchmarsh C=2 cap kills Sticky-Atom for theta < 1/2 (Ewens(10), r=3 < L/2)
    #     and odd Ewens(7, 9) at r=(L-1)/2
    for L_t, r_t, exp_uncap, exp_cap2_max in ((7, 3, 4, 3), (9, 4, 5, 4), (10, 3, 7, 5)):
        parts_t = partitions(L_t)
        probs_t = [ewens_prob_q(pi) for pi in parts_t]
        cp_t = [Counter(pi) for pi in parts_t]
        rows_all, rhs_all = [], []
        for k in range(0, r_t + 1):
            for S in partitions(k):
                cs = Counter(S)
                row = [probs_t[i] * submultiset_ways(cp_t[i], cs) for i in range(len(parts_t))]
                rows_all.append(row)
                rhs_all.append(sum(row))
        kept_t = exact_q_independent_rows(rows_all)
        A_t = [rows_all[i] for i in kept_t]
        b_t = [rhs_all[i] for i in kept_t]
        # Uncapped is feasible at exp_uncap - 1, infeasible at exp_uncap
        cols_u = [i for i, pi in enumerate(parts_t) if max(pi) > exp_uncap - 1]
        feas_u, _, _ = exact_q_phase1_feasible([[A_t[ri][j] for j in cols_u] for ri in range(len(A_t))], b_t)
        assert feas_u is True
        # Capped f <= 2 is ALREADY infeasible at exp_cap2_max < exp_uncap!
        cols_c = [i for i, pi in enumerate(parts_t) if max(pi) > exp_cap2_max]
        feas_c = exact_q_feasible_capped([[A_t[ri][j] for j in cols_c] for ri in range(len(A_t))], b_t, F(2))
        assert feas_c is False
    print("  [1B] Exact-Q C=2 Cap at r < L/2 (Ewens 7, 9, 10): kills Sticky-Atom & removes jump PASS")

    # 1C. Adversarial fuzzing of W_final = W_+ - W_- - P on 250 non-smooth partitions + exact Palm on Ewens(10)
    rng = random.Random(20261226)
    fuzz_trials = 0
    for theta, alpha, delta, eta, eps in (
        (0.55, 0.28, 0.02, 0.004, 0.0005),
        (0.51, 0.30, 0.004, 0.0008, 0.0001),
        (0.75, 0.16, 0.05, 0.01, 0.002),
        (0.75, 0.35, 0.05, 0.01, 0.002),
        (0.95, 0.04, 0.05, 0.01, 0.002),
    ):
        I_R_lo = 2.0 * theta - 1.0 - 2.0 * delta - 2.0 * eps
        I_R_hi = 2.0 * theta - 1.0 - delta - 2.0 * eps
        for tr in range(50):
            tau = (0.0, eta, eta * 1.0001, eta * 0.9999)[tr] if tr < 4 else rng.uniform(0.0, 2.5 * eta)
            rem = 1.0 - tau
            x1 = rng.uniform(alpha + 1e-4, min(rem - 2 * eps, max(alpha + 0.02, 0.7 * rem)))
            if x1 <= alpha or rem - x1 < eps:
                x1 = min(rem, alpha + 0.01)
            rem2 = rem - x1
            pts_list = [x1]
            n_ex = rng.randint(2, 6)
            if rem2 >= n_ex * eps:
                cuts = sorted(rng.uniform(0.0, rem2 - n_ex * eps) for _ in range(n_ex - 1))
                bds = [0.0] + cuts + [rem2 - n_ex * eps]
                for i in range(n_ex):
                    pts_list.append(eps + bds[i + 1] - bds[i])
            elif rem2 >= eps:
                pts_list.append(rem2)
            else:
                pts_list[0] += rem2
            n_p = len(pts_list)
            Wp = Wm = 0
            for mR in range(1, 1 << n_p):
                R_v = [pts_list[i] for i in range(n_p) if (mR >> i) & 1]
                if max(R_v) > alpha:
                    continue
                sR = sum(R_v)
                if not (I_R_lo - 1e-14 <= sR <= I_R_hi + 1e-14):
                    continue
                rem_m = ((1 << n_p) - 1) ^ mR
                lo_p, hi_p = 0.5 * (1.0 - sR) - 0.5 * delta, 0.5 * (1.0 - sR) + 0.5 * delta
                lo_m = lo_p - eta
                sub = rem_m
                while sub:
                    S_v = [pts_list[i] for i in range(n_p) if (sub >> i) & 1]
                    sS, mxS = sum(S_v), max(S_v)
                    if mxS <= alpha and lo_p - 1e-14 <= sS <= hi_p + 1e-14:
                        Wp += 1
                        assert sR + sS <= theta - eps + 1e-12
                    if mxS > alpha and lo_m - 1e-14 <= sS <= hi_p + 1e-14:
                        Wm += 1
                        assert sR + sS <= theta - eps + 1e-12
                    sub = (sub - 1) & rem_m
            assert Wp - Wm - (tau / eta) * Wp <= 1e-12
            fuzz_trials += 1

    # Exact Palm cancellation on Ewens(10)
    parts10 = partitions(10)
    probs10 = [ewens_prob_q(pi) for pi in parts10]
    cp10 = [Counter(pi) for pi in parts10]
    for k_t in (1, 2):
        for s_RS in (3, 4, 5):
            for T in partitions(s_RS):
                if min(T) <= k_t:
                    continue
                cT = Counter(T)
                lhs = sum(probs10[i] * submultiset_ways(cp10[i], cT) * sum(x for x in pi if x <= k_t)
                          for i, pi in enumerate(parts10))
                et = sum(probs10[i] * submultiset_ways(cp10[i], cT) for i in range(len(parts10)))
                assert lhs == k_t * et
    print(f"  [1C] Continuum Dual W_final Fuzz ({fuzz_trials}/{fuzz_trials} non-smooth) & Ewens(10) Exact Palm PASS")

    # 1D. Exact Discrete Ewens(L) Phase Dichotomy (Exhaustive Exact-Q Simplex L=2..8 + Constructive L=2..18 + Unique Tie u0<=250)
    ties = []
    for u0 in range(1, 251):
        if u0 <= 30:
            for s in range(1, u0 + 1):
                if smooth_prob_exact(u0, s)[u0] == HALF:
                    ties.append((u0, s))
        else:
            H_tail = ZERO
            for j in range(u0, u0 // 2, -1):
                H_tail += F(1, j)
                if ONE - H_tail == HALF:
                    ties.append((u0, j - 1))
    assert ties == [(2, 1)]

    lp_checks = 0
    for L in range(2, 9):
        pts = partitions(L)
        prs = [ewens_prob_q(pi) for pi in pts]
        cps = [Counter(pi) for pi in pts]
        for r in range(1, L):
            rows_all, rhs_all = [], []
            for k in range(0, r + 1):
                for S in partitions(k):
                    cs = Counter(S)
                    row = [prs[i] * submultiset_ways(cps[i], cs) for i in range(len(pts))]
                    rows_all.append(row)
                    rhs_all.append(sum(row))
            kept = exact_q_independent_rows(rows_all)
            A_f = [rows_all[i] for i in kept]
            b_f = [rhs_all[i] for i in kept]
            for s in range(1, L + 1):
                pred_empty = (s >= L - r) if (2 * r < L) else (smooth_prob_exact(L - r, s)[L - r] > HALF)
                cols = [i for i, pi in enumerate(pts) if max(pi) > s]
                if not cols:
                    act_empty = True
                else:
                    feas, _, _ = exact_q_phase1_feasible([[A_f[ri][j] for j in cols] for ri in range(len(A_f))], b_f)
                    act_empty = not feas
                assert act_empty == pred_empty
                lp_checks += 1

    cert_checks = 0
    for L in range(2, 19):
        for r in range(1, L):
            u0 = L - r
            if 2 * r < L:
                cert_checks += L
            else:
                k0 = 2 * r - L
                p_u0_tbl = [smooth_prob_exact(u0, s)[u0] for s in range(L + 1)]
                for s in range(1, L + 1):
                    p_u0 = p_u0_tbl[s]
                    if p_u0 <= HALF:
                        s_star = max(st for st in range(1, u0) if p_u0_tbl[st] <= HALF)
                        tail_H = sum(F(1, j) for j in range(s_star + 1, u0 + 1))
                        gamma = p_u0_tbl[s_star] / tail_H
                        c = [ZERO] * (L + 1)
                        for j in range(1, s_star + 1):
                            c[j] = ONE
                        for j in range(s_star + 1, u0 + 1):
                            c[j] = -gamma
                        for m in range(u0 + 1, L + 1):
                            c[m] = sum((F(1, j) / tail_H) * c[m - j] for j in range(s_star + 1, u0 + 1))
                            assert -gamma <= c[m] <= ONE
                        M = [ZERO] * (L + 1)
                        M[0] = ONE
                        for m in range(1, L + 1):
                            M[m] = sum(c[j] * M[m - j] for j in range(1, m + 1)) / m
                        assert all(M[m] == ZERO for m in range(u0, L + 1))
                        if u0 == 2 and s == 1:
                            assert all(c[m] == F((-1) ** (m - 1)) for m in range(1, L + 1))
                    else:
                        p_k0 = ONE if k0 == 0 else smooth_prob_exact(k0, s)[k0]
                        assert p_k0 * (2 * p_u0 - ONE) > ZERO
                    cert_checks += 1
    print(f"  [1D] Discrete Ewens(L) Iff: {lp_checks}/{lp_checks} exact-Q simplex (L=2..8), "
          f"{cert_checks}/{cert_checks} constructive certs (L=2..18), unique tie {ties} PASS")

    # 1E. Four-Corner Liouville Duality (L=1..12 exact-Q, jump u=1,2, high-s omega'(u)) + Live Crucible Split & Singular Series
    fc_ok = 0
    for L in range(1, 13):
        pts = partitions(L)
        prs = [ewens_prob_q(pi) for pi in pts]
        for s in range(1, L + 2):
            p_sm = smooth_prob_exact(L, s)
            p_rg = rough_prob_exact(L, s)
            l_sm = sum(prs[i] * ((-1) ** len(pi)) for i, pi in enumerate(pts) if max(pi) <= s)
            l_rg = sum(prs[i] * ((-1) ** len(pi)) for i, pi in enumerate(pts) if min(pi) > s)
            assert l_sm == p_rg[L] - p_rg[L - 1] and l_rg == p_sm[L] - p_sm[L - 1]
            fc_ok += 1

    # Jump points at s = 80 (u=1+1/s -> +1/(s+1) = O(L^-1); u=2^- -> -1/4; u=2^+ -> +1/4)
    s_j = 80
    q_j = [0.0] * (3 * s_j + 1)
    q_j[0] = 1.0
    for m in range(s_j + 1, 3 * s_j + 1):
        q_j[m] = sum(q_j[m - j] for j in range(s_j + 1, m + 1)) / m
    assert abs((q_j[s_j + 1] - q_j[s_j]) - 1.0 / (s_j + 1)) < 1e-14
    assert abs((s_j * s_j) * (q_j[2 * s_j] - q_j[2 * s_j - 1]) + 0.25) < 0.01
    assert abs((s_j * s_j) * (q_j[2 * s_j + 2] - q_j[2 * s_j + 1]) - 0.25) < 0.01

    # Local q-adic smooth singular-series exact formula check mod q^5 + live opposite polarity at N=199996 vs 199980
    for q in (2, 3, 5, 7):
        sig = 0.42
        K = 5
        qK = q ** K
        units = [p for p in range(qK) if math.gcd(p, q) == 1]
        for N_rem in (0, 1):
            c_sh, c_rd = Counter(), Counter()
            for p in units:
                d, v = (N_rem - p) % qK, 0
                while v < K and d % q == 0:
                    d //= q
                    v += 1
                c_sh[v] += 1
            for m in range(qK):
                d, v = m, 0
                while v < K and d % q == 0:
                    d //= q
                    v += 1
                c_rd[v] += 1
            est = sum((1.0 - q ** (-sig)) * (q ** (-k * sig)) * ((c_sh[k] / len(units)) / (c_rd[k] / qK))
                      for k in range(K))
            if N_rem != 0:
                est += (q ** (-K * sig)) * (q / (q - 1.0))
            form = ((1.0 - q ** (-sig)) / (1.0 - 1.0 / q)) if N_rem == 0 else (q * (q - 2.0 + q ** (-sig)) / ((q - 1.0) ** 2))
            assert abs(est - form) < 1e-12

    # Live smooth-vs-rough bilinear vs linear separation + opposite-polarity ratio at N=200000, 199996, 199980
    N_live = 200000
    sqrtN = math.isqrt(N_live)
    rng_c = random.Random(20261226 + N_live)
    true_a = [1 if is_p[i] else 0 for i in range(N_live)]
    adark = true_a[:]
    fflip = true_a[:]
    for p in range(N_live // 2, N_live):
        if is_p[p] and is_p[N_live - p]:
            if 2 * p == N_live:
                adark[p] = fflip[p] = 0
            elif rng_c.random() < 0.5:
                adark[p] = 0
                fflip[p], fflip[N_live - p] = 2, 0
            else:
                adark[N_live - p] = 0
                fflip[p], fflip[N_live - p] = 0, 2
    wm_sh = [1 + int(lam[N_live - i]) if is_p[i] else 0 for i in range(N_live)]
    for arr in (adark, fflip):
        assert sum(arr[a] * arr[N_live - a] for a in range(1, N_live) if N_live - a > sqrtN) == 0
        lin_r = sum(arr[a] for a in range(1, N_live) if arr[a] and is_p[N_live - a] and N_live - a > sqrtN) / sum(arr)
        assert lin_r > 0.07  # linear shifted-prime roughness survives (~54% / 100%)
    assert sum(wm_sh[a] for a in range(1, N_live) if wm_sh[a] and is_p[N_live - a] and N_live - a > sqrtN) == 0
    y25 = int(N_live ** 0.25)  # 21
    obs_996 = sum(1 for p in primes if p < 199996 and gpf[199996 - p] <= y25) / sum(1 for p in primes if p < 199996)
    obs_980 = sum(1 for p in primes if p < 199980 and gpf[199980 - p] <= y25) / sum(1 for p in primes if p < 199980)
    assert obs_996 / obs_980 > 9.0
    print(f"  [1E] Four-Corner Duality ({fc_ok}/{fc_ok} exact-Q), Local q-Adic (1e-12), Linear-vs-Bilinear Split, "
          f"Opposite Polarity ({obs_996/obs_980:.2f}x) PASS [{time.perf_counter()-t0:.2f}s]\n")
    return {"exact_lp": lp_checks, "constructive": cert_checks, "four_corner": fc_ok, "fuzz": fuzz_trials}


# =============================================================================
# SUITE 2: Audited Near-Prime Chen beta_max, Lichtman Prop 6.6 Repair & Pinch
# =============================================================================

TH_KS = F(7, 32)
MU1 = F(25, 128)
PEAK_TWF = F(153, 256)
SADDLE_T = F(25, 224)
SADDLE_TH = F(249, 448)
BV_CROSS_T = F(25, 96)


def lich_vth1_exact(t: F) -> F:
    return min((1 + t) / 2, (1 - (F(3, 2) - 2 * TH_KS) * t) / (1 + TH_KS), 1 - (TH_KS + 3 * t) / 2)


def lich_psi_exact(x: F, y: F) -> F:
    return x if x >= y else ZERO


def lich_w_exact(t: F, u: F, v: F) -> F:
    m1 = ((5 - 4 * TH_KS) - (3 - 4 * TH_KS) * v) / (8 - 6 * TH_KS)
    m2 = (5 - TH_KS - 3 * v) / 8
    m3 = 1 - 2 * u
    return lich_psi_exact(min(m1, m2, m3), (1 + t) / 2)


def lich_vth3_exact(t1: F, t2: F, t3: F) -> F:
    return max(
        lich_vth1_exact(t1),
        lich_vth1_exact(t2),
        lich_vth1_exact(t1 + t2),
        lich_vth1_exact(t1 + t2 + t3),
        lich_w_exact(t1, t2, t3),
        lich_w_exact(t1, t3, t2),
        lich_psi_exact(lich_vth1_exact(t1 + t3), t1 + 2 * t2 + t3),
        lich_psi_exact(lich_vth1_exact(t2 + t3), 2 * t1 + t2 + t3),
    )


def lich_flat_prop66_iv(beta: float) -> tuple[float, float]:
    if beta <= float(SADDLE_T):
        return (dn(dn(153.0 / 256.0) - up(0.375 * up(beta))), up(up(153.0 / 256.0) - dn(0.375 * dn(beta))))
    if beta <= float(MU1):
        return iv_rat(249, 448)
    v_lo = max(0.5, dn(dn(57.0 / 64.0) - up(1.5 * up(beta))))
    v_hi = max(0.5, up(up(57.0 / 64.0) - dn(1.5 * dn(beta))))
    s_iv = iv_rat(249, 448)
    return (min(s_iv[0], v_lo), min(s_iv[1], v_hi))


def lich_vth1_iv(t0: float, t1: float) -> tuple[float, float]:
    mu = float(MU1)
    if t1 <= mu:
        return (max(0.5, dn((1.0 + t0) / 2.0)), max(0.5, up((1.0 + t1) / 2.0)))
    if t0 >= mu:
        return (max(0.5, dn(dn(57.0 / 64.0) - up(1.5 * t1))), max(0.5, up(up(57.0 / 64.0) - dn(1.5 * t0))))
    lo_l = max(0.5, dn((1.0 + t0) / 2.0))
    lo_r = max(0.5, dn(dn(57.0 / 64.0) - up(1.5 * t1)))
    return (min(lo_l, lo_r), up(153.0 / 256.0))


def _sf_rough_hi(eng: SieveEngine, b_iv: tuple[float, float], thB_iv: tuple[float, float]) -> float:
    s_iv = iv_div_pos(thB_iv, b_iv)
    if s_iv[1] <= 3.0:
        return up(2.0 / thB_iv[0])
    return iv_div_pos(eng.Ft_iv(*s_iv), b_iv)[1]


def dir_sw_lo(eng: SieveEngine, thA_iv: tuple[float, float], thB_iv: tuple[float, float], beta: float) -> float:
    b_iv = (dn(beta), up(beta))
    if b_iv[1] >= dn(thA_iv[0] / 2.0):
        return -1e9
    T1_lo = iv_div_pos(eng.ft_iv(*iv_div_pos(thA_iv, b_iv)), b_iv)[0]
    if beta >= 1.0 / 3.0:
        return T1_lo
    vol_om_hi = iv_div_pos(eng.om_iv(*iv_div_pos((1.0, 1.0), b_iv)), b_iv)[1]
    vol_12_lo = dn(1.0 + dn_log(iv_div_pos(iv_sub((1.0, 1.0), b_iv), b_iv)[0]))
    vol_3p_hi = max(0.0, up(vol_om_hi - vol_12_lo))
    sf_hi = up(2.0 / thB_iv[0]) if beta >= 0.25 else _sf_rough_hi(eng, b_iv, thB_iv)
    return dn(T1_lo - up(sf_hi * vol_3p_hi))


def dir_sw_lo_tight_p3(eng: SieveEngine, thA_iv: tuple[float, float], thB_iv: tuple[float, float], beta: float, nb: int = 240) -> float:
    assert 0.25 <= beta < 1.0 / 3.0
    b_iv = (dn(beta), up(beta))
    if b_iv[1] >= dn(thA_iv[0] / 2.0):
        return -1e9
    T1_lo = iv_div_pos(eng.ft_iv(*iv_div_pos(thA_iv, b_iv)), b_iv)[0]
    third_hi = up(1.0 / 3.0)
    I3_hi = 0.0
    for i in range(nb):
        u0 = dn(beta + (third_hi - beta) * i / nb)
        u1 = up(beta + (third_hi - beta) * (i + 1) / nb)
        arg_hi = up(up(1.0 - dn(2.0 * u0)) / u0)
        if arg_hi <= 1.0:
            continue
        dlogit = up_log(up(up(u1 * up(1.0 - u0)) / dn(u0 * dn(1.0 - u1))))
        I3_hi = up(I3_hi + up(up_log(arg_hi) * dlogit))
    return dn(T1_lo - up(up(2.0 / thB_iv[0]) * I3_hi))


def partp4_lo(eng: SieveEngine, thA_iv: tuple[float, float], thB_iv: tuple[float, float], beta: float, g1: float, nb: int = 240, np4: int = 40) -> float:
    assert 4.0 * g1 + beta >= 1.0 or 5.0 * beta >= 1.0
    b_iv = (dn(beta), up(beta))
    if b_iv[1] >= dn(thA_iv[0] / 2.0):
        return -1e9
    T1_lo = iv_div_pos(eng.ft_iv(*iv_div_pos(thA_iv, b_iv)), b_iv)[0]
    t_s3 = up(thA_iv[1] - dn(3.0 * b_iv[0]))
    T2_hi = 0.0
    hi1 = min(g1, t_s3)
    if hi1 > beta + 1e-15:
        for i in range(nb):
            t0 = dn(beta + (hi1 - beta) * i / nb)
            t1 = up(beta + (hi1 - beta) * (i + 1) / nb)
            rem_lo = dn(thA_iv[0] - t1)
            if rem_lo <= 1e-9:
                return -1e9
            Ft_u = eng.Ft_iv(*iv_div_pos((rem_lo, up(thA_iv[1] - t0)), b_iv))[1]
            T2_hi = up(T2_hi + up(0.5 * up(Ft_u / b_iv[0]) * up_log(up(t1 / t0))))
    lo2 = max(beta, t_s3)
    if g1 > lo2 + 1e-15:
        a_lo, b_hi_s = dn(lo2), up(g1)
        th_lo = thA_iv[0]
        rat_hi = up(up(b_hi_s / a_lo) * up(up(th_lo - a_lo) / dn(th_lo - b_hi_s)))
        T2_hi = up(T2_hi + up(up_log(rat_hi) / th_lo))
    I3_r1_hi = I3_r0_hi = 0.0
    g1_lo = dn(g1)
    u_lim = min(g1, 1.0 - 2.0 * g1)
    if u_lim > beta + 1e-12:
        for i in range(nb):
            u0 = dn(beta + (u_lim - beta) * i / nb)
            u1 = up(beta + (u_lim - beta) * (i + 1) / nb)
            arg_hi = up(up(1.0 - u0 - g1_lo) / g1_lo)
            if arg_hi > 1.0:
                dlogit = up_log(up(up(u1 * up(1.0 - u0)) / dn(u0 * dn(1.0 - u1))))
                I3_r1_hi = up(I3_r1_hi + up(up_log(arg_hi) * dlogit))
    third_hi = up(1.0 / 3.0)
    if g1 < third_hi - 1e-12:
        for i in range(nb):
            u0 = dn(g1 + (third_hi - g1) * i / nb)
            u1 = up(g1 + (third_hi - g1) * (i + 1) / nb)
            arg_hi = up(up(1.0 - dn(2.0 * u0)) / u0)
            if arg_hi > 1.0:
                dlogit = up_log(up(up(u1 * up(1.0 - u0)) / dn(u0 * dn(1.0 - u1))))
                I3_r0_hi = up(I3_r0_hi + up(up_log(arg_hi) * dlogit))
    I4_r1_hi = I4_r0_hi = 0.0
    if 4.0 * beta < 1.0 and 3.0 * g1 + beta < 1.0 - 1e-12:
        u1_lim = min(g1, 1.0 - 3.0 * g1)
        if u1_lim > beta + 1e-12:
            for i in range(np4):
                a1 = dn(beta + (u1_lim - beta) * i / np4)
                b1 = up(beta + (u1_lim - beta) * (i + 1) / np4)
                dlog1 = up_log(up(b1 / a1))
                u2_lo_g, u2_hi_g = max(a1, g1_lo), up((1.0 - a1) / 3.0)
                if u2_hi_g <= u2_lo_g + 1e-12:
                    continue
                inner = 0.0
                for j in range(np4):
                    a2 = dn(u2_lo_g + (u2_hi_g - u2_lo_g) * j / np4)
                    b2 = up(u2_lo_g + (u2_hi_g - u2_lo_g) * (j + 1) / np4)
                    arg_hi = up(up(1.0 - a1 - dn(2.0 * a2)) / a2)
                    if arg_hi > 1.0:
                        inner = up(inner + up(up(up_log(arg_hi) / dn(1.0 - b1 - b2)) * up_log(up(b2 / a2))))
                I4_r1_hi = up(I4_r1_hi + up(inner * dlog1))
        if 4.0 * g1 < 1.0 - 1e-12:
            for i in range(np4):
                a1 = dn(g1 + (0.25 - g1) * i / np4)
                b1 = up(g1 + (0.25 - g1) * (i + 1) / np4)
                dlog1 = up_log(up(b1 / a1))
                u2_hi_g = up((1.0 - a1) / 3.0)
                if u2_hi_g <= a1 + 1e-12:
                    continue
                inner = 0.0
                for j in range(np4):
                    a2 = dn(a1 + (u2_hi_g - a1) * j / np4)
                    b2 = up(a1 + (u2_hi_g - a1) * (j + 1) / np4)
                    arg_hi = up(up(1.0 - a1 - dn(2.0 * a2)) / a2)
                    if arg_hi > 1.0:
                        inner = up(inner + up(up(up_log(arg_hi) / dn(1.0 - b1 - b2)) * up_log(up(b2 / a2))))
                I4_r0_hi = up(I4_r0_hi + up(inner * dlog1))
    T3_hi = up(up(2.0 / thB_iv[0]) * up(up(0.5 * I3_r1_hi) + up(I3_r0_hi + up(0.5 * I4_r1_hi) + I4_r0_hi)))
    return dn(dn(T1_lo - T2_hi) - T3_hi)


def buch_sw_lo(eng: SieveEngine, thA_fn, thA_base_iv, thB_iv, alpha: float, beta: float, nb: int = 180) -> float:
    a_iv = (dn(alpha), up(alpha))
    if a_iv[1] >= dn(thA_base_iv[0] / 2.0) or alpha > beta:
        return -1e9
    T1_lo = iv_div_pos(eng.ft_iv(*iv_div_pos(thA_base_iv, a_iv)), a_iv)[0]
    T_ab_hi = 0.0
    if beta > alpha + 1e-12:
        for i in range(nb):
            t0 = dn(alpha + (beta - alpha) * i / nb)
            t1 = up(alpha + (beta - alpha) * (i + 1) / nb)
            t_iv = (t0, t1)
            th_t = thA_fn(t0, t1)
            rem_lo = dn(th_t[0] - t1)
            u_dir_hi = iv_div_pos(eng.Ft_iv(*iv_div_pos((rem_lo, up(th_t[1] - t0)), t_iv)), t_iv)[1] if rem_lo > 1e-9 else 1e18
            sf_hi = _sf_rough_hi(eng, t_iv, thB_iv)
            om_hi = eng.om_iv(*iv_div_pos(iv_sub((1.0, 1.0), t_iv), t_iv))[1]
            u_sw_hi = up(sf_hi * up(om_hi / t0))
            T_ab_hi = up(T_ab_hi + up(min(u_dir_hi, u_sw_hi) * up_log(up(t1 / t0))))
    base_lo = dn(T1_lo - T_ab_hi)
    if beta >= 1.0 / 3.0:
        return base_lo
    b_iv = (dn(beta), up(beta))
    vol_om_hi = iv_div_pos(eng.om_iv(*iv_div_pos((1.0, 1.0), b_iv)), b_iv)[1]
    vol_12_lo = dn(1.0 + dn_log(iv_div_pos(iv_sub((1.0, 1.0), b_iv), b_iv)[0]))
    vol_3p_hi = max(0.0, up(vol_om_hi - vol_12_lo))
    sf_hi = up(2.0 / thB_iv[0]) if beta >= 0.25 else _sf_rough_hi(eng, b_iv, thB_iv)
    return dn(base_lo - up(sf_hi * vol_3p_hi))


def opt_w_lo(eng: SieveEngine, thA_iv, thB_iv, alpha: float, beta: float, nb: int = 200) -> float:
    a_iv = (dn(alpha), up(alpha))
    if a_iv[1] >= dn(thA_iv[0] / 2.0) or alpha > beta or beta < 1.0 / 3.0:
        return -1e9
    T1_lo = iv_div_pos(eng.ft_iv(*iv_div_pos(thA_iv, a_iv)), a_iv)[0]
    sw_fac_hi = up(2.0 / thB_iv[0])
    b_lo = dn(beta)
    T_ab_hi = 0.0
    for i in range(nb):
        t0 = dn(alpha + (beta - alpha) * i / nb)
        t1 = up(alpha + (beta - alpha) * (i + 1) / nb)
        rem_lo = dn(thA_iv[0] - t1)
        if rem_lo <= 1e-9:
            return -1e9
        c_dir_hi = iv_div_pos(eng.Ft_iv(*iv_div_pos((rem_lo, up(thA_iv[1] - t0)), a_iv)), a_iv)[1]
        den_lo = dn(1.0 - t1)
        sw_p2_hi = up(1.0 / den_lo)
        sw_p3_hi = 0.0
        if t0 < 1.0 - 2.0 * b_lo:
            arg_hi = up(up(1.0 - t0 - b_lo) / b_lo)
            if arg_hi > 1.0:
                sw_p3_hi = up(up_log(arg_hi) / den_lo)
        c_sw_hi = up(sw_fac_hi * up(sw_p2_hi + sw_p3_hi))
        cost_hi = min(c_dir_hi, up(0.5 * up(c_dir_hi + c_sw_hi)))
        T_ab_hi = up(T_ab_hi + up(cost_hi * up_log(up(t1 / t0))))
    return dn(T1_lo - T_ab_hi)


def _fast_farkas_reduced_phase1(A_raw: list[list[float]], b_full: list[float]) -> list[float]:
    """
    Fast 1-variable reduced Gauss-Jordan Phase-I simplex for certifying infeasibility
    of {x >= 0 : A_raw x = b_full}. Returns y with y^T A_raw <= 0 and y^T b_full > 0.
    """
    m0, n = len(A_raw), len(A_raw[0])
    M = [A_raw[i][:] + [b_full[i]] for i in range(m0)]
    U = [[1.0 if i == j else 0.0 for j in range(m0)] for i in range(m0)]
    piv_cols: list[int] = []
    row = 0
    for col in range(n):
        if row >= m0:
            break
        piv = max(range(row, m0), key=lambda i: abs(M[i][col]))
        if abs(M[piv][col]) < 1e-10:
            continue
        if piv != row:
            M[row], M[piv] = M[piv], M[row]
            U[row], U[piv] = U[piv], U[row]
        inv = 1.0 / M[row][col]
        rM, rU = M[row], U[row]
        for j in range(col, n + 1):
            rM[j] *= inv
        for j in range(m0):
            rU[j] *= inv
        nzM = [(j, rM[j]) for j in range(col, n + 1) if abs(rM[j]) > 1e-15]
        nzU = [(j, rU[j]) for j in range(m0) if abs(rU[j]) > 1e-15]
        for i in range(m0):
            if i == row:
                continue
            fac = M[i][col]
            if abs(fac) > 1e-15:
                Mi, Ui = M[i], U[i]
                for j, val in nzM:
                    Mi[j] -= fac * val
                for j, val in nzU:
                    Ui[j] -= fac * val
        piv_cols.append(col)
        row += 1
    m = row
    for i in range(m, m0):
        if abs(M[i][n]) > 1e-7:
            sgn = 1.0 if M[i][n] > 0.0 else -1.0
            return [sgn * u for u in U[i]]

    piv_set = set(piv_cols)
    free_cols = [j for j in range(n) if j not in piv_set]
    d = len(free_cols)
    T = [[M[i][c] for c in free_cols] + [-1.0, M[i][n]] for i in range(m)]
    T.append([0.0] * d + [1.0, 0.0])
    basis = list(piv_cols)
    nonbasic = list(free_cols) + [n]
    leave = min(range(m), key=lambda i: T[i][d + 1])
    assert T[leave][d + 1] < -1e-9

    def pivot(r: int, c: int) -> None:
        inv = 1.0 / T[r][c]
        rr = T[r]
        for j in range(d + 2):
            if j != c:
                rr[j] *= inv
        rr[c] = inv
        nz = [(j, rr[j]) for j in range(d + 2) if j != c and abs(rr[j]) > 1e-15]
        for i in range(m + 1):
            if i == r:
                continue
            ri = T[i]
            fac = ri[c]
            if abs(fac) > 1e-15:
                for j, val in nz:
                    ri[j] -= fac * val
                ri[c] = -fac * inv
        basis[r], nonbasic[c] = nonbasic[c], basis[r]

    pivot(leave, d)
    EPS = 1e-10
    for it in range(5000):
        c = -1
        orow = T[m]
        if it >= 1000:
            for j in range(d + 1):
                if orow[j] < -EPS:
                    c = j
                    break
        else:
            best = -EPS
            for j in range(d + 1):
                if orow[j] < best:
                    best, c = orow[j], j
        if c == -1:
            break
        r, best_rat = -1, float("inf")
        for i in range(m):
            a = T[i][c]
            if a > EPS:
                rat = T[i][d + 1] / a
                if rat < best_rat - 1e-12 or (abs(rat - best_rat) <= 1e-12 and (r == -1 or basis[i] < basis[r])):
                    best_rat, r = rat, i
        assert r != -1
        pivot(r, c)
    assert -T[m][d + 1] > 1e-6
    z_var = [0.0] * n
    for j in range(d + 1):
        if nonbasic[j] < n:
            z_var[nonbasic[j]] = T[m][j]
    y = [0.0] * m0
    for i in range(m):
        zi = z_var[piv_cols[i]]
        if abs(zi) > 1e-15:
            Ui = U[i]
            for r in range(m0):
                y[r] -= zi * Ui[r]
    return y


def certify_ewens_pinch_exact_q(L: int, s_max: int, k_X: int) -> tuple[float, float, float, float]:
    """Certify 100% exact-Fraction (0 tolerance) Farkas Parity-Pinch dual & Theorem 3.2 amplification."""
    parts = partitions(L)
    ew_q = [L * ewens_prob_q(p) for p in parts]
    weights = [float(w) for w in ew_q]
    m_parts = [Counter(p) for p in parts]
    S_all = [(S, Counter(S)) for s in range(s_max + 1) for S in partitions(s)]
    allowed = [i for i, p in enumerate(parts) if not (len(p) == 1 or (len(p) == 2 and p[1] >= k_X))]
    allowed_set = set(allowed)

    if s_max == L - 2 and L % 2 == 0 and k_X == L // 2:
        D_rows = [[F(submultiset_ways(m_parts[i], mS)) for i in range(len(parts))] for _, mS in S_all]
        kept_q = exact_q_independent_rows(D_rows)
        assert len(kept_q) == len(parts) - 1
        lam_vec = [F((-1) ** len(p)) for p in parts]
        for r_idx in kept_q:
            assert sum(ew_q[i] * D_rows[r_idx][i] * lam_vec[i] for i in range(len(parts))) == ZERO
        W_q = [ZERO] * len(parts)
        W_q[parts.index((L,))] = HALF
        W_q[parts.index((L // 2, L // 2))] = F(L, 4)
        assert sum(ew_q[i] * W_q[i] * lam_vec[i] for i in range(len(parts))) == ZERO
        assert all(W_q[i] <= ZERO for i in allowed_set)
        EW_q = sum(ew_q[i] * W_q[i] for i in range(len(parts)))
        assert EW_q == ONE
        wp1_rat = W_q[parts.index((L,))] / EW_q
        s2_mass_q = sum(ew_q[i] for i, p in enumerate(parts) if len(p) == 2 and p[1] >= k_X)
        max_s2_rat = max(W_q[i] for i, p in enumerate(parts) if len(p) == 2 and p[1] >= k_X) / EW_q
        amp_lb_q = HALF / s2_mass_q
        assert wp1_rat == HALF and max_s2_rat == amp_lb_q
        return (float(EW_q), float(wp1_rat), float(max_s2_rat), float(amp_lb_q))

    M_full = [[weights[i] * submultiset_ways(m_parts[i], mS) for i in range(len(parts))] for _, mS in S_all]
    b_full = [sum(row) for row in M_full]
    A_raw = [[M_full[r][i] for i in allowed] for r in range(len(S_all))]
    y_float = _fast_farkas_reduced_phase1(A_raw, b_full)

    # Exact integer -> Fraction upgrade (ZERO tolerance!)
    scale = 1000000
    c_int = [int(round(v * scale)) for v in y_float]
    nz_c = [(r, c_int[r], S_all[r][1]) for r in range(len(S_all)) if c_int[r] != 0]
    W_int = [sum(cv * submultiset_ways(m_parts[i], mS) for _, cv, mS in nz_c) for i in range(len(parts))]
    max_all = max(W_int[i] for i in allowed_set)
    if max_all > 0:
        W_int = [w - max_all for w in W_int]
    assert all(W_int[i] <= 0 for i in allowed_set)
    EW_q = sum(ew_q[i] * W_int[i] for i in range(len(parts))) / scale
    assert EW_q > ZERO
    W_q = [F(w, scale) for w in W_int]
    wp1_rat = W_q[parts.index((L,))] / EW_q
    s2_mass_q = sum(ew_q[i] for i, p in enumerate(parts) if len(p) == 2 and p[1] >= k_X)
    max_s2_rat = max(W_q[i] for i, p in enumerate(parts) if len(p) == 2 and p[1] >= k_X) / EW_q
    amp_lb_q = HALF / s2_mass_q
    assert wp1_rat >= HALF and max_s2_rat >= amp_lb_q
    return (float(EW_q), float(wp1_rat), float(max_s2_rat), float(amp_lb_q))


def run_suite_2(eng: SieveEngine, primes, spf, is_p) -> dict[str, int]:
    t0 = time.perf_counter()
    print("=" * 84)
    print("SUITE 2: Audited Near-Prime Chen beta_max, Lichtman Prop 6.6 Repair & Exact-Q Pinch")
    print("=" * 84)

    # 2A. HR74 benchmark + Unconditional BV/Proved GRH (1/2, 1/2) PartP4 >= 0.1670 & >= 0.1680
    hr_lo = partp4_lo(eng, iv_rat(1, 2), iv_rat(1, 2), 0.10, 1.0 / 3.0, nb=1000, np4=16)
    assert 0.3435 < hr_lo < 0.3448
    for b_t, g1_t in ((0.1670, 0.242), (0.1680, 0.234)):
        assert 4.0 * g1_t + b_t >= 1.0  # forces r >= 2 on all P_{>=5} -> weight <= 0
    v1670 = partp4_lo(eng, iv_rat(1, 2), iv_rat(1, 2), 0.1670, 0.242, nb=260, np4=40)
    v1680 = partp4_lo(eng, iv_rat(1, 2), iv_rat(1, 2), 0.1680, 0.234, nb=600, np4=64)
    assert v1670 > 0.0 and v1680 > 0.0
    print(f"  [2A] Unconditional BV/GRH (1/2,1/2) PartP4: 0.1670 (g1=0.242)->{v1670:+.6f}, "
          f"0.1680 (g1=0.234)->{v1680:+.6f} (> 1/6) PASS")

    # 2B. CRITICAL REPAIR: Exact-Fraction Lichtman arXiv:2309.08522 Prop 6.6 & Honest [PUB] vs [CND]
    assert PEAK_TWF / 3 == F(51, 256)
    assert lich_vth1_exact(BV_CROSS_T) == HALF
    assert lich_vth1_exact(F(2927, 10000)) == F(18063, 40000) < HALF
    assert lich_vth3_exact(SADDLE_T, SADDLE_T, SADDLE_T) == SADDLE_TH
    assert PEAK_TWF - SADDLE_TH == F(75, 1792)
    t1_w, t2_w, t3_w = F(29, 100), F(15, 100), F(75, 1000)
    assert t1_w + t2_w + 2 * t3_w < PEAK_TWF and t1_w + t2_w + t3_w > HALF and lich_vth1_exact(t1_w) < HALF

    # Honest [PUB] DirSw >= 0.2389 (fails at 0.2500 & 0.2927)
    pub_dirsw_2389 = dir_sw_lo(eng, lich_flat_prop66_iv(0.2389), iv_rat(1, 2), 0.2389)
    assert pub_dirsw_2389 > 0.0
    assert dir_sw_lo(eng, lich_flat_prop66_iv(0.2500), iv_rat(1, 2), 0.2500) < 0.0
    assert dir_sw_lo(eng, lich_flat_prop66_iv(0.2927), iv_rat(1, 2), 0.2927) < 0.0

    # Honest [PUB] Strict Prop 6.6 1-step BuchSw >= 0.2627 (optimistic ceiling <= 0.2685)
    pub_buch_2627 = max(
        buch_sw_lo(eng, lich_vth1_iv, lich_flat_prop66_iv(a), iv_rat(1, 2), a, 0.2627, nb=180)
        for a in (0.11, 0.13, 0.15, 0.17)
    )
    assert pub_buch_2627 > 0.0

    def opt_prop66_buch_exact(b: float) -> float:
        best = -1e9
        for ia in range(10, 20):
            a = ia / 100.0
            if a >= b:
                continue
            T1 = eng.ft_ref((153.0 / 256.0) / a) / a
            def integ(t: float) -> float:
                th_t = (153.0 / 256.0) if t <= float(MU1) else max(0.5, 57.0 / 64.0 - 1.5 * t)
                u_d = eng.Ft_ref((th_t - t) / t) / t
                sf = 4.0 if 0.5 / t <= 3.0 else eng.Ft_ref(0.5 / t) / t
                u_s = sf * eng.om_exact((1.0 - t) / t) / t
                return min(u_d, u_s) / t
            sub = gl_quad(integ, a, min(b, float(MU1))) + gl_quad(integ, max(a, float(MU1)), b)
            vol3 = eng.om_exact(1.0 / b) / b - 1.0 - math.log((1.0 - b) / b) if b < 1.0 / 3.0 else 0.0
            best = max(best, T1 - sub - 4.0 * vol3)
        return best

    assert opt_prop66_buch_exact(0.2680) > 0.0 > opt_prop66_buch_exact(0.2685)

    # Conditional [CND] Flat (153/256, 1/2) DirSw >= 0.2927 & (8/13, 1/2) DirSw >= 0.3044
    cnd_2927 = dir_sw_lo_tight_p3(eng, iv_rat(153, 256), iv_rat(1, 2), 0.2927, nb=240)
    cnd_3044 = dir_sw_lo_tight_p3(eng, iv_rat(8, 13), iv_rat(1, 2), 0.3044, nb=240)
    assert cnd_2927 > 0.0 and cnd_3044 > 0.0
    print(f"  [2B] Lichtman Prop 6.6 Audit: [PUB] DirSw>=0.2389 ({pub_dirsw_2389:+.5f}), "
          f"[PUB] BuchSw>=0.2627 ({pub_buch_2627:+.5f}, ceil<=0.2685); [CND] Flat 0.2927 ({cnd_2927:+.5f}) PASS")

    # 2C. Shattering theta/2 for theta >= 2/3 & Exact Parity-Envelope Saturation
    lo_t, hi_t = 0.55, 0.58
    for _ in range(45):
        mid = 0.5 * (lo_t + hi_t)
        if eng.om_exact(2.0 / mid - 1.0) / mid > 1.0:
            lo_t = mid
        else:
            hi_t = mid
    theta_crit = 0.5 * (lo_t + hi_t)
    assert abs(theta_crit - 0.563914) < 2e-4

    shatter_milestones = [
        (iv_rat(2, 3), "OptW", 0.245, 0.3398),
        (iv_rat(3, 4), "OptW", 0.191, 0.3883),
        (iv_rat(4, 5), "OptW", 0.184, 0.4126),
        (iv_rat(9, 10), "BuchSw", 0.260, 0.4588),
    ]
    for th_iv, kind, al, b_t in shatter_milestones:
        val = opt_w_lo(eng, th_iv, th_iv, al, b_t, nb=220) if kind == "OptW" else buch_sw_lo(eng, lambda t0, t1, tv=th_iv: tv, th_iv, th_iv, al, b_t, nb=220)
        assert val > 0.0 and b_t > th_iv[0] / 2.0
    # At theta = 0.999, exact BuchSw surplus at beta = theta/2 = 0.4995 is +0.000999 > 0!
    eh_surplus_04995 = gl_quad(lambda t: (2.0 / (0.999 - t) - 2.0 / (0.999 * (1.0 - t))) / t, 1.0 / 3.0, 0.4995)
    assert abs(eh_surplus_04995 - 0.000999) < 5e-5 and dir_sw_lo(eng, iv_rat(999, 1000), iv_rat(999, 1000), 0.4994) > 0.0

    # Exact parity crossings & Full-EH saturation on [1/3, 1/2)
    b_cross = 1.0 / (1.0 + math.e)
    b_one = 1.0 / (1.0 + math.sqrt(math.e))
    assert abs((1.0 + math.log((1.0 - b_cross) / b_cross)) - 2.0 * math.log((1.0 - b_cross) / b_cross)) < 1e-15
    assert abs(2.0 * math.log((1.0 - b_one) / b_one) - 1.0) < 1e-15
    for b in (1.0 / 3.0, 0.35, 0.40, 0.45, 0.49):
        assert abs(eng.ft_ref(1.0 / b) / b - 2.0 * math.log((1.0 - b) / b)) < 1e-14
    print(f"  [2C] Shattering theta/2 (th_crit={theta_crit:.6f}; 0.3398, 0.3883, 0.4126, 0.4588, 0.4995 surplus={eh_surplus_04995:+.6f}) "
          f"& Full-EH Saturation PASS")

    # 2D. Sub-GRH Collapse (f_bar_theta), Selberg Eigenbound (beta/theta = 0.400131), & Exact-Q Ewens(8..16) Pinch
    # Exact-Q Glued-Parity primals on Ewens(8..16)
    for L in (8, 10, 12, 14, 16):
        r = L // 2 - 2
        a = r + 1
        masses: dict[tuple[int, ...], F] = {}
        for pi_rem in partitions(L - a):
            if len(pi_rem) % 2 == 0:
                fp = tuple(sorted((a,) + pi_rem, reverse=True))
                masses[fp] = masses.get(fp, ZERO) + 2 * ewens_prob_q(pi_rem)
        assert all(len(pi) >= 3 for pi in masses)
        for m in range(r + 1):
            for S in partitions(m):
                mS = Counter(S)
                assert sum(mp * submultiset_ways(Counter(fp), mS) for fp, mp in masses.items()) == ewens_prob_q(S)

    # Live integer check of explicit bounded density f_bar_theta on N = 50,000
    N_fb = 50000
    p_lo, p_hi = N_fb ** 0.35, N_fb ** 0.55
    s_mert = sum(math.log(p) / p for p in primes if p_lo < p < p_hi)
    f_bar = [0.0] * (N_fb + 1)
    for n in range(2, N_fb + 1):
        m, om_c, s_lg = n, 0, 0.0
        while m > 1:
            p = spf[m]
            om_c += 1
            if p_lo < p < p_hi:
                s_lg += math.log(p)
            m //= p
        if om_c % 2 == 1 and s_lg > 0.0:
            f_bar[n] = 2.0 * s_lg / s_mert
            assert not (om_c == 1 and n >= p_hi)
    div_rats = [sum(f_bar[d::d]) / (N_fb / d) for d in (1, 2, 3, 5, 6, 10, 15, 30)]
    assert all(0.86 < r < 1.14 for r in div_rats)

    # Continuum Selberg eigenbound (degree 6 generalized eigenproblem B c = lam A c)
    def H_harm(k: int) -> float:
        return sum(1.0 / j for j in range(1, k + 1))

    n_eig = 7
    A_m = [[1.0 / (a + b + 1) for b in range(n_eig)] for a in range(n_eig)]
    B_m = [[(H_harm(a) + H_harm(b) - H_harm(a + b) + 1.0 / (a + b + 1)) / (a + b + 1) for b in range(n_eig)] for a in range(n_eig)]
    L_c = [[0.0] * n_eig for _ in range(n_eig)]
    for i in range(n_eig):
        for j in range(i + 1):
            s = A_m[i][j] - sum(L_c[i][k] * L_c[j][k] for k in range(j))
            L_c[i][j] = math.sqrt(max(s, 1e-30)) if i == j else s / L_c[j][j]
    Linv = [[0.0] * n_eig for _ in range(n_eig)]
    for i in range(n_eig):
        Linv[i][i] = 1.0 / L_c[i][i]
        for j in range(i):
            Linv[i][j] = -sum(L_c[i][k] * Linv[k][j] for k in range(j, i)) / L_c[i][i]
    Tmp = [[sum(Linv[i][k] * B_m[k][j] for k in range(n_eig)) for j in range(n_eig)] for i in range(n_eig)]
    Mmat = [[sum(Tmp[i][k] * Linv[j][k] for k in range(n_eig)) for j in range(n_eig)] for i in range(n_eig)]
    for _ in range(120):
        p, q, mx = 0, 1, 0.0
        for i in range(n_eig):
            for j in range(i + 1, n_eig):
                if abs(Mmat[i][j]) > mx:
                    mx, p, q = abs(Mmat[i][j]), i, j
        if mx < 1e-14:
            break
        th = math.pi / 4.0 if abs(Mmat[p][p] - Mmat[q][q]) < 1e-15 else 0.5 * math.atan2(2 * Mmat[p][q], Mmat[q][q] - Mmat[p][p])
        c_r, s_r = math.cos(th), math.sin(th)
        for i in range(n_eig):
            if i != p and i != q:
                mp, mq = Mmat[i][p], Mmat[i][q]
                Mmat[i][p] = Mmat[p][i] = c_r * mp - s_r * mq
                Mmat[i][q] = Mmat[q][i] = s_r * mp + c_r * mq
        mp, mq, mpq = Mmat[p][p], Mmat[q][q], Mmat[p][q]
        Mmat[p][p] = c_r * c_r * mp - 2 * s_r * c_r * mpq + s_r * s_r * mq
        Mmat[q][q] = s_r * s_r * mp + 2 * s_r * c_r * mpq + c_r * c_r * mq
        Mmat[p][q] = Mmat[q][p] = 0.0
    lam_min = min(Mmat[i][i] for i in range(n_eig))
    r_bz = math.exp(1.0 - lam_min)
    r_bth = r_bz / (2.0 + r_bz)
    assert abs(lam_min - 0.711774) < 1e-5 and abs(r_bth - 0.400131) < 1e-5

    # Exact-Fraction (0 tolerance) Farkas Parity-Pinch Dual Amplification certificates on Ewens(8..16)
    pinch_cases = [
        (8, 6, 4), (10, 8, 5), (12, 10, 6),  # Exact double-equality saturation s = L - 2
        (14, 7, 5), (14, 9, 7),
        (16, 8, 5), (16, 10, 7), (16, 11, 8),
    ]
    for L_p, s_p, kX_p in pinch_cases:
        ew, p1r, s2r, lb = certify_ewens_pinch_exact_q(L_p, s_p, kX_p)
        if s_p == L_p - 2:
            assert abs(p1r - 0.5) < 1e-12 and abs(s2r - lb) < 1e-12
    print(f"  [2D] Sub-GRH Collapse (5/5 exact-Q + live f_bar), Selberg (beta/th={r_bth:.6f}), "
          f"Exact-Q Farkas Pinch ({len(pinch_cases)}/{len(pinch_cases)}, L=8..16) PASS")

    # 2E. Live Near-Prime Chen Crucible (N = 4096, 16384, 65536, 200000; all 40 exact counts)
    expected_s4 = {
        4096:   (106, {0.10: 204, 0.20: 96, 0.25: 71, 0.30: 57, 1.0/3.0: 45, 0.38: 23, 0.42: 15, 0.45: 7, 0.48: 0}),
        16384:  (302, {0.10: 635, 0.20: 324, 0.25: 225, 0.30: 166, 1.0/3.0: 119, 0.38: 78, 0.42: 43, 0.45: 21, 0.48: 5}),
        65536:  (870, {0.10: 1406, 0.20: 966, 0.25: 745, 0.30: 553, 1.0/3.0: 436, 0.38: 258, 0.42: 133, 0.45: 70, 0.48: 12}),
        200000: (2834, {0.10: 4183, 0.20: 3230, 0.25: 2434, 0.30: 1879, 1.0/3.0: 1500, 0.38: 887, 0.42: 485, 0.45: 214, 0.48: 51}),
    }
    live_pts = 0
    for N_val, (exp_pp, exp_s2) in expected_s4.items():
        r_pp = 0
        q1s = []
        for p in primes:
            if p >= N_val - 1:
                break
            m = N_val - p
            if is_p[m]:
                r_pp += 1
            else:
                q1 = spf[m]
                if is_p[m // q1]:
                    q1s.append(q1)
        assert r_pp == exp_pp
        live_pts += 1
        for b, e_cnt in exp_s2.items():
            assert sum(1 for q1 in q1s if q1 > N_val ** b) == e_cnt
            live_pts += 1
    print(f"  [2E] Live Near-Prime Chen Crucible ({live_pts}/40 exact prime & beta-rough counts across 4 N) PASS [{time.perf_counter()-t0:.2f}s]\n")
    return {"pinch_duals": len(pinch_cases), "live_crucible": live_pts}


# =============================================================================
# SUITE 3: Repaired Small-Prime / Short-Interval Chen, 5-Piece GRH E(X;H),
#          p_min(N) Census & Lemoine 2-Adic Asymmetry
# =============================================================================

def richert_point_iv(r: int, th: float, alpha: float, gamma: float, eng: SieveEngine, n_grid: int = 400) -> tuple[float, float]:
    if alpha <= 0.0 or alpha >= th / 2.0 or gamma <= 1.0 / (r + 1) + 1e-7 or gamma > th + 1e-15 or alpha >= gamma:
        return (-1e9, -1e9)
    lam_lo = dn(1.0 / up((r + 1.0) - dn(1.0 / gamma)))
    lam_hi = up(1.0 / dn((r + 1.0) - up(1.0 / gamma)))
    f_lo, f_hi = eng.fn_iv(dn(th / alpha), up(th / alpha))
    t1_lo, t1_hi = dn((2.0 / alpha) * f_lo), up((2.0 / alpha) * f_hi)
    u_sp = min(gamma, max(alpha, th - 3.0 * alpha))
    t2_lo = t2_hi = 0.0
    if u_sp > alpha + 1e-15:
        du = (u_sp - alpha) / n_grid
        for k in range(n_grid):
            u0 = alpha + k * du
            u1 = u_sp if k == n_grid - 1 else alpha + (k + 1) * du
            wt_lo = max(0.0, dn(dn_log(dn(u1 / u0)) - up((u1 - u0) / gamma)))
            wt_hi = max(0.0, up(up_log(up(u1 / u0)) - dn((u1 - u0) / gamma)))
            F_lo, _ = eng.Fn_iv(dn((th - u0) / alpha), up((th - u0) / alpha))
            _, F_hi = eng.Fn_iv(dn((th - u1) / alpha), up((th - u1) / alpha))
            t2_lo = dn(t2_lo + dn(F_lo * wt_lo))
            t2_hi = up(t2_hi + up(F_hi * wt_hi))
        t2_lo = dn(dn(2.0 * lam_lo / alpha) * t2_lo)
        t2_hi = up(up(2.0 * lam_hi / alpha) * t2_hi)
    if gamma > u_sp + 1e-15:
        l1_lo, l1_hi = iv_log(dn(gamma / u_sp), up(gamma / u_sp))
        p1_lo, p1_hi = dn(l1_lo / th), up(l1_hi / th)
        if abs(gamma - th) < 1e-14:
            p2_lo = p2_hi = 0.0
        else:
            c_lo = max(0.0, dn(dn(1.0 / gamma) - up(1.0 / th)))
            c_hi = max(0.0, up(up(1.0 / gamma) - dn(1.0 / th)))
            l2_lo, l2_hi = iv_log(dn((th - gamma) / (th - u_sp)), up((th - gamma) / (th - u_sp)))
            p2_lo, p2_hi = dn(c_hi * l2_lo), up(c_lo * l2_hi)
        t2_lo = dn(t2_lo + dn(2.0 * lam_lo * dn(p1_lo + p2_lo)))
        t2_hi = up(t2_hi + up(2.0 * lam_hi * up(p1_hi + p2_hi)))
    return (dn(t1_lo - t2_hi), up(t1_hi - t2_lo))


def richert_box_ub(r: int, th: float, a0: float, a1: float, g0: float, g1: float, eng: SieveEngine, n_grid: int = 36) -> float:
    """Zero-sampling-gap upper bound on alpha*(T1 - T2) for Richert P_r on [a0, a1] x [g0, g1],
    combining exact u-form enclosure with 2D centered-MVT refinement on interior boxes."""
    g_min_r = 1.0 / (r + 1) + 1e-7
    if a1 <= 0.0 or a0 >= th / 2.0 or g1 <= g_min_r or g0 > th:
        return -1e9
    a1_eff = min(a1, th / 2.0)
    g0_eff = max(g0, g_min_r)
    g1_eff = min(g1, th)
    if a0 >= g1_eff or g0_eff > g1_eff or a0 <= 0.0:
        return -1e9
    _, f_hi = eng.fn_iv(dn(th / a0), up(th / a0))
    t1_hi = up(2.0 * f_hi)
    lam_lo = dn(1.0 / up((r + 1.0) - dn(1.0 / g1_eff)))
    t2_lo = 0.0
    if g0_eff > a1_eff + 1e-15:
        u_sp = min(g0_eff, max(a1_eff, th - 3.0 * a0))
        if u_sp > a1_eff + 1e-15:
            du = (u_sp - a1_eff) / n_grid
            for k in range(n_grid):
                u0 = a1_eff + k * du
                u1 = u_sp if k == n_grid - 1 else a1_eff + (k + 1) * du
                wt_lo = max(0.0, dn(dn_log(dn(u1 / u0)) - up((u1 - u0) / g0_eff)))
                F_lo, _ = eng.Fn_iv(dn((th - u0) / a0), up((th - u0) / a0))
                t2_lo = dn(t2_lo + dn(F_lo * wt_lo))
            t2_lo = dn(2.0 * lam_lo * t2_lo)
        if g0_eff > u_sp + 1e-15:
            l1_lo, _ = iv_log(dn(g0_eff / u_sp), up(g0_eff / u_sp))
            p1_lo = dn(l1_lo / th)
            if abs(g0_eff - th) < 1e-14:
                p2_lo = 0.0
            else:
                c_hi = max(0.0, up(up(1.0 / g0_eff) - dn(1.0 / th)))
                l2_lo, _ = iv_log(dn((th - g0_eff) / (th - u_sp)), up((th - g0_eff) / (th - u_sp)))
                p2_lo = dn(c_hi * l2_lo)
            t2_lo = dn(t2_lo + dn(dn(2.0 * lam_lo * a0) * dn(p1_lo + p2_lo)))
    ub_naive = up(t1_hi - t2_lo)

    # 2D Centered-MVT refinement on interior boxes where 4*a1 <= th, 3*a0 + g0 >= th, g1 < th - 1e-6:
    if ub_naive >= 0.0 and (4.0 * a1_eff <= th - 1e-9) and (3.0 * a0 + g0_eff >= th + 1e-9) and (g1_eff < th - 1e-6):
        am, gm = 0.5 * (a0 + a1_eff), 0.5 * (g0_eff + g1_eff)
        ha, hg = 0.5 * (a1_eff - a0), 0.5 * (g1_eff - g0_eff)
        _, d_mid_hi = richert_point_iv(r, th, am, gm, eng, n_grid=max(48, n_grid))
        if -0.008 < d_mid_hi < 0.012 and n_grid < 250:
            _, d_mid_hi = richert_point_iv(r, th, am, gm, eng, n_grid=320)
        lam_hi = up(1.0 / dn((r + 1.0) - up(1.0 / g0_eff)))
        # Enclose dD/da = (2/a^2) * [ (lam*(1 - a/g) - 1)*F_norm(th/a - 1) + lam * I_f(a, g) ]
        F1_lo, _ = eng.Fn_iv(dn(th / a0 - 1.0), up(th / a0 - 1.0))
        _, F1_hi = eng.Fn_iv(dn(th / a1_eff - 1.0), up(th / a1_eff - 1.0))
        c1_lo = dn(dn(lam_lo * dn(1.0 - up(a1_eff / g0_eff))) - 1.0)
        c1_hi = up(up(lam_hi * up(1.0 - dn(a0 / g1_eff))) - 1.0)
        # c1_lo <= c1_hi <= 0 when lam_hi <= 1; handle general sign safely
        prods1 = (c1_lo * F1_lo, c1_lo * F1_hi, c1_hi * F1_lo, c1_hi * F1_hi)
        tA_lo, tA_hi = dn(min(prods1)), up(max(prods1))
        # I_f(a, g) strictly decreasing in a, strictly increasing in g:
        nf = max(20, n_grid // 2)
        us_lo = max(a1_eff, dn(th - 3.0 * a1_eff))
        us_hi = max(a0, up(th - 3.0 * a0))
        if_lo = if_hi = 0.0
        if us_lo > a1_eff + 1e-14:
            du = (us_lo - a1_eff) / nf
            for k in range(nf):
                u0 = a1_eff + k * du
                u1 = us_lo if k == nf - 1 else a1_eff + (k + 1) * du
                wt_lo = max(0.0, dn(dn_log(dn(u1 / u0)) - up((u1 - u0) / g0_eff)))
                fl, _ = eng.fn_iv(dn((th - u1) / a1_eff - 1.0), up((th - u1) / a1_eff - 1.0))
                if_lo = dn(if_lo + dn(fl * wt_lo))
        if us_hi > a0 + 1e-14:
            du = (us_hi - a0) / nf
            for k in range(nf):
                u0 = a0 + k * du
                u1 = us_hi if k == nf - 1 else a0 + (k + 1) * du
                wt_hi = max(0.0, up(up_log(up(u1 / u0)) - dn((u1 - u0) / g1_eff)))
                _, fh = eng.fn_iv(dn((th - u0) / a0 - 1.0), up((th - u0) / a0 - 1.0))
                if_hi = up(if_hi + up(fh * wt_hi))
        num_a_lo = dn(tA_lo + dn(lam_lo * if_lo))
        num_a_hi = up(tA_hi + up(lam_hi * if_hi))
        a0sq, a1sq = dn(a0 * a0), up(a1_eff * a1_eff)
        da_lo = dn(2.0 * num_a_lo / a0sq) if num_a_lo < 0.0 else dn(2.0 * num_a_lo / a1sq)
        da_hi = up(2.0 * num_a_hi / a0sq) if num_a_hi > 0.0 else up(2.0 * num_a_hi / a1sq)
        max_abs_da = max(abs(da_lo), abs(da_hi))

        # Enclose dD/dg = (2*lam^2/g^2)*I(a, g) - (2*lam/g^2)*K(a, g), both I and K dec in a, inc in g:
        # I_lo = I(a1_eff, g0_eff) lower bound; I_hi = I(a0, g1_eff) upper bound
        def _I_and_K(a_v: float, g_v: float, is_hi: bool) -> tuple[float, float]:
            us = min(g_v, max(a_v, th - 3.0 * a_v))
            Iv = Kv = 0.0
            if us > a_v + 1e-14:
                du = (us - a_v) / nf
                for k in range(nf):
                    u0 = a_v + k * du
                    u1 = us if k == nf - 1 else a_v + (k + 1) * du
                    if is_hi:
                        wt = max(0.0, up(up_log(up(u1 / u0)) - dn((u1 - u0) / g_v)))
                        _, Fv = eng.Fn_iv(dn((th - u1) / a_v), up((th - u1) / a_v))
                        Iv = up(Iv + up(Fv * wt))
                        Kv = up(Kv + up(Fv * up(u1 - u0)))
                    else:
                        wt = max(0.0, dn(dn_log(dn(u1 / u0)) - up((u1 - u0) / g_v)))
                        Fv, _ = eng.Fn_iv(dn((th - u0) / a_v), up((th - u0) / a_v))
                        Iv = dn(Iv + dn(Fv * wt))
                        Kv = dn(Kv + dn(Fv * dn(u1 - u0)))
                Iv = up(Iv / a_v) if is_hi else dn(Iv / a_v)
                Kv = up(Kv / a_v) if is_hi else dn(Kv / a_v)
            if g_v > us + 1e-14:
                l1_l, l1_h = iv_log(dn(g_v / us), up(g_v / us))
                c_l = max(0.0, dn(dn(1.0 / g_v) - up(1.0 / th)))
                c_h = max(0.0, up(up(1.0 / g_v) - dn(1.0 / th)))
                l2_l, l2_h = iv_log(dn((th - g_v) / (th - us)), up((th - g_v) / (th - us)))
                lk_l, lk_h = iv_log(dn((th - us) / (th - g_v)), up((th - us) / (th - g_v)))
                if is_hi:
                    Iv = up(Iv + up(up(l1_h / th) + up(c_l * l2_h)))
                    Kv = up(Kv + lk_h)
                else:
                    Iv = dn(Iv + dn(dn(l1_l / th) + dn(c_h * l2_l)))
                    Kv = dn(Kv + lk_l)
            return Iv, Kv

        I_lo, K_lo = _I_and_K(a1_eff, g0_eff, False)
        I_hi, K_hi = _I_and_K(a0, g1_eff, True)
        g0sq, g1sq = dn(g0_eff * g0_eff), up(g1_eff * g1_eff)
        tG1_lo = dn(dn(2.0 * dn(lam_lo * lam_lo) * I_lo) / g1sq)
        tG1_hi = up(up(2.0 * up(lam_hi * lam_hi) * I_hi) / g0sq)
        tG2_lo = dn(dn(2.0 * lam_lo * K_lo) / g1sq)
        tG2_hi = up(up(2.0 * lam_hi * K_hi) / g0sq)
        dg_lo, dg_hi = dn(tG1_lo - tG2_hi), up(tG1_hi - tG2_lo)
        max_abs_dg = max(abs(dg_lo), abs(dg_hi))

        d_box_hi = up(d_mid_hi + up(ha * max_abs_da) + up(hg * max_abs_dg))
        ub_mvt = up(a0 * d_box_hi) if d_box_hi < 0.0 else up(a1_eff * d_box_hi)
        if ub_mvt < ub_naive:
            return ub_mvt
    return ub_naive


def j1_concave_iv(a_lo: float, b_hi: float, u_max: float, n_grid: int = 160) -> tuple[float, float]:
    if u_max <= a_lo + 1e-15:
        return (0.0, 0.0)
    c = 1.0 - b_hi
    du = (u_max - a_lo) / n_grid
    lo = hi = 0.0
    for k in range(n_grid):
        u0 = a_lo + k * du
        u1 = u_max if k == n_grid - 1 else a_lo + (k + 1) * du
        um = 0.5 * (u0 + u1)
        I0 = math.log((u1 * (1.0 - u0)) / (u0 * (1.0 - u1)))
        I1 = math.log((1.0 - u0) / (1.0 - u1))
        g0 = math.log(max(1.0, (c - u0) / b_hi))
        g1 = math.log(max(1.0, (c - u1) / b_hi))
        gm = math.log(max(1.0, (c - um) / b_hi))
        m = (g1 - g0) / (u1 - u0)
        c_lo = (g0 - m * u0) * I0 + m * I1
        gp = -1.0 / (c - um)
        c_hi = (gm - gp * um) * I0 + gp * I1
        pad = 1e-12 * (abs(c_lo) + abs(c_hi) + 1.0)
        lo = dn(lo + c_lo - pad)
        hi = up(hi + c_hi + pad)
    return (max(0.0, lo), hi)


def j2_concave_iv(b_lo: float, n_grid: int = 100) -> tuple[float, float]:
    if b_lo >= 1.0 / 3.0 - 1e-15:
        return (0.0, 0.0)
    du = (1.0 / 3.0 - b_lo) / n_grid
    lo = hi = 0.0
    for k in range(n_grid):
        u0 = b_lo + k * du
        u1 = (1.0 / 3.0) if k == n_grid - 1 else b_lo + (k + 1) * du
        um = 0.5 * (u0 + u1)
        I0 = math.log((u1 * (1.0 - u0)) / (u0 * (1.0 - u1)))
        I1 = math.log((1.0 - u0) / (1.0 - u1))
        g0 = math.log(max(1.0, (1.0 - 2.0 * u0) / u0))
        g1 = 0.0 if k == n_grid - 1 else math.log(max(1.0, (1.0 - 2.0 * u1) / u1))
        gm = math.log(max(1.0, (1.0 - 2.0 * um) / um))
        m = (g1 - g0) / (u1 - u0)
        c_lo = (g0 - m * u0) * I0 + m * I1
        gp = -2.0 / (1.0 - 2.0 * um) - 1.0 / um
        c_hi = (gm - gp * um) * I0 + gp * I1
        pad = 1e-12 * (abs(c_lo) + abs(c_hi) + 1.0)
        lo = dn(lo + c_lo - pad)
        hi = up(hi + c_hi + pad)
    return (max(0.0, lo), hi)


def j4_iv(alpha: float, beta: float, n4: int = 32) -> tuple[float, float]:
    if beta >= 1.0 / 3.0 - 1e-15:
        return (0.0, 0.0)
    t1_hi4 = min(beta, 1.0 - 3.0 * beta)
    if t1_hi4 <= alpha + 1e-14:
        return (0.0, 0.0)
    j4_lo = j4_hi = 0.0
    dt1 = (t1_hi4 - alpha) / n4
    for i in range(n4):
        a0 = alpha + i * dt1
        a1 = t1_hi4 if i == n4 - 1 else alpha + (i + 1) * dt1
        lu1_lo, lu1_hi = iv_log(dn(a1 / a0), up(a1 / a0))
        for is_hi, t1v in ((True, a0), (False, a1)):
            t2_max = (1.0 - t1v) / 3.0
            if t2_max <= beta + 1e-14:
                continue
            dt2 = (t2_max - beta) / n4
            acc = 0.0
            for j in range(n4):
                b0 = beta + j * dt2
                b1 = t2_max if j == n4 - 1 else beta + (j + 1) * dt2
                tb = b0 if is_hi else b1
                rem = 1.0 - t1v - tb
                if rem > 2.0 * tb + 1e-15:
                    mu_lo, mu_hi = iv_log(
                        dn((b1 * dn(1.0 - t1v - b0)) / (b0 * up(1.0 - t1v - b1))),
                        up((b1 * up(1.0 - t1v - b0)) / (b0 * dn(1.0 - t1v - b1))),
                    )
                    if is_hi:
                        acc = up(acc + up(up_log(max(1.0, up((rem - tb) / tb))) * up(mu_hi / dn(1.0 - t1v))))
                    else:
                        acc = dn(acc + dn(max(0.0, dn_log(max(1.0, dn((rem - tb) / tb)))) * dn(mu_lo / up(1.0 - t1v))))
            if is_hi:
                j4_hi = up(j4_hi + up(acc * lu1_hi))
            else:
                j4_lo = dn(j4_lo + dn(acc * lu1_lo))
    return (max(0.0, j4_lo), j4_hi)


def chen_point_iv_raw(thA: float, thB: float, alpha: float, beta: float, eng: SieveEngine,
                      include_j2: bool = True, include_j4: bool = True, n_grid: int = 360, n4: int = 28) -> tuple[float, float]:
    f_lo, f_hi = eng.fn_iv(dn(thA / alpha), up(thA / alpha))
    t1_lo, t1_hi = dn((2.0 / alpha) * f_lo), up((2.0 / alpha) * f_hi)
    u_sp = min(beta, max(alpha, thA - 3.0 * alpha))
    t2_lo = t2_hi = 0.0
    if u_sp > alpha + 1e-15:
        du = (u_sp - alpha) / n_grid
        for k in range(n_grid):
            u0 = alpha + k * du
            u1 = u_sp if k == n_grid - 1 else alpha + (k + 1) * du
            lu_lo, lu_hi = iv_log(dn(u1 / u0), up(u1 / u0))
            F_lo, _ = eng.Fn_iv(dn((thA - u0) / alpha), up((thA - u0) / alpha))
            _, F_hi = eng.Fn_iv(dn((thA - u1) / alpha), up((thA - u1) / alpha))
            t2_lo = dn(t2_lo + dn(F_lo * lu_lo))
            t2_hi = up(t2_hi + up(F_hi * lu_hi))
        t2_lo, t2_hi = dn(t2_lo / alpha), up(t2_hi / alpha)
    if beta > u_sp + 1e-15:
        r_lo = dn((beta * dn(thA - u_sp)) / (u_sp * up(thA - beta)))
        r_hi = up((beta * up(thA - u_sp)) / (u_sp * dn(thA - beta)))
        lt_lo, lt_hi = iv_log(r_lo, r_hi)
        t2_lo = dn(t2_lo + dn(lt_lo / thA))
        t2_hi = up(t2_hi + up(lt_hi / thA))
    u_max1 = min(beta, 1.0 - 2.0 * beta)
    j1_lo, j1_hi = j1_concave_iv(alpha, beta, u_max1, n_grid=min(200, n_grid))
    j2_lo, j2_hi = j2_concave_iv(beta, n_grid=min(120, n_grid // 2)) if include_j2 else (0.0, 0.0)
    j4_lo, j4_hi = j4_iv(alpha, beta, n4=n4) if include_j4 else (0.0, 0.0)
    t3_lo = dn(dn((j1_lo + j4_lo) / thB) + dn(2.0 * j2_lo / thB))
    t3_hi = up(up((j1_hi + j4_hi) / thB) + up(2.0 * j2_hi / thB))
    return (dn(t1_lo - t2_hi - t3_hi), up(t1_hi - t2_lo - t3_lo))


def chen_box_ub(th: float, a0: float, a1: float, b0: float, b1: float, eng: SieveEngine, tier: int = 3, n_grid: int = 40) -> float:
    """Zero-sampling-gap centered-MVT upper bound on alpha*D(alpha, beta) over [a0, a1] x [b0, b1]."""
    if a0 >= th / 2.0 or b0 >= th or b0 > 1.0 / 3.0 + 1e-15:
        return -1e9
    if tier == 2 and a1 + 3.0 * b1 < 1.0 - 1e-15:
        return -1e9
    if tier == 3 and (b1 < 0.25 - 1e-15 or a1 + 4.0 * b1 < 1.0 - 1e-15):
        return -1e9
    a1_eff = min(a1, th / 2.0)
    b1_eff = min(b1, 1.0 / 3.0)
    _, f_hi = eng.fn_iv(dn(th / a0), up(th / a0))
    t1_hi = up(2.0 * f_hi)
    t2_lo = 0.0
    v_hi = dn(b0 / a1_eff)
    if v_hi > 1.0 + 1e-15:
        s0 = up(th / a0)
        v_sp = min(v_hi, max(1.0, dn(s0 - 3.0)))
        if v_sp > 1.0 + 1e-15:
            dv = (v_sp - 1.0) / n_grid
            for k in range(n_grid):
                v0 = 1.0 + k * dv
                v1 = v_sp if k == n_grid - 1 else 1.0 + (k + 1) * dv
                lv_lo, _ = iv_log(dn(v1 / v0), up(v1 / v0))
                F_lo, _ = eng.Fn_iv(dn(s0 - v0), up(s0 - v0))
                t2_lo = dn(t2_lo + dn(F_lo * lv_lo))
        if v_hi > v_sp + 1e-15 and s0 > v_hi + 1e-14:
            r_lo = dn((v_hi * dn(s0 - v_sp)) / (v_sp * up(s0 - v_hi)))
            lt_lo, _ = iv_log(r_lo, up(r_lo))
            t2_lo = dn(t2_lo + dn(lt_lo / s0))
    j1_lo, _ = j1_concave_iv(a1_eff, b1_eff, min(b0, 1.0 - 2.0 * b1_eff), n_grid=max(16, n_grid // 2))
    j2_lo, _ = j2_concave_iv(b1_eff, n_grid=max(16, n_grid // 3)) if tier >= 2 else (0.0, 0.0)
    j4_lo = j4_iv(a1_eff, b1_eff, n4=5)[0] if tier == 3 else 0.0
    t3_lo = dn(a0 * dn(dn((j1_lo + j4_lo) / th) + dn(2.0 * j2_lo / th)))
    ub_naive = up(t1_hi - t2_lo - t3_lo)

    if ub_naive >= 0.0 and (4.0 * a1_eff <= th - 1e-9) and (3.0 * a0 + b0 >= th + 1e-9) and (b1_eff < th - 1e-6):
        am, bm = 0.5 * (a0 + a1_eff), 0.5 * (b0 + b1_eff)
        ha, hb = 0.5 * (a1_eff - a0), 0.5 * (b1_eff - b0)
        _, d_mid_hi = chen_point_iv_raw(th, th, am, bm, eng, include_j2=(tier >= 2), include_j4=(tier == 3),
                                        n_grid=max(60, n_grid), n4=10)
        if -0.004 < d_mid_hi < 0.008 and n_grid < 350:
            _, d_mid_hi = chen_point_iv_raw(th, th, am, bm, eng, include_j2=(tier >= 2), include_j4=(tier == 3),
                                            n_grid=500, n4=14)
        F1_lo, _ = eng.Fn_iv(dn(th / a0 - 1.0), up(th / a0 - 1.0))
        _, F1_hi = eng.Fn_iv(dn(th / a1_eff - 1.0), up(th / a1_eff - 1.0))
        tA_lo, tA_hi = dn(-F1_hi / dn(a0 * a0)), up(-F1_lo / up(a1_eff * a1_eff))
        us_lo, us_hi = max(a1_eff, dn(th - 3.0 * a1_eff)), max(a0, up(th - 3.0 * a0))
        nf = max(24, n_grid // 2)
        if_lo = if_hi = 0.0
        if us_lo > a1_eff + 1e-14:
            du = (us_lo - a1_eff) / nf
            for k in range(nf):
                u0 = a1_eff + k * du
                u1 = us_lo if k == nf - 1 else a1_eff + (k + 1) * du
                lu_lo, _ = iv_log(dn(u1 / u0), up(u1 / u0))
                fl, _ = eng.fn_iv(dn((th - u1) / a1_eff - 1.0), up((th - u1) / a1_eff - 1.0))
                if_lo = dn(if_lo + dn(fl * lu_lo))
        if us_hi > a0 + 1e-14:
            du = (us_hi - a0) / nf
            for k in range(nf):
                u0 = a0 + k * du
                u1 = us_hi if k == nf - 1 else a0 + (k + 1) * du
                _, lu_hi = iv_log(dn(u1 / u0), up(u1 / u0))
                _, fh = eng.fn_iv(dn((th - u0) / a0 - 1.0), up((th - u0) / a0 - 1.0))
                if_hi = up(if_hi + up(fh * lu_hi))
        tB_lo, tB_hi = dn(if_lo / up(a1_eff * a1_eff)), up(if_hi / dn(a0 * a0))
        num_lo, num_hi = dn((1.0 - b1_eff - a1_eff) / b1_eff), up((1.0 - b0 - a0) / b0)
        if num_lo > 1.0:
            ln_lo, ln_hi = iv_log(num_lo, num_hi)
            tC_lo = dn(ln_lo / up(th * a1_eff * up(1.0 - a1_eff)))
            tC_hi = up(ln_hi / dn(th * a0 * dn(1.0 - a0)))
            da_lo, da_hi = dn(dn(tA_lo + tB_lo) + tC_lo), up(up(tA_hi + tB_hi) + tC_hi)
            if tier == 3:
                t2_hi = up((1.0 - a0) / 3.0)
                if t2_hi > b0 + 1e-14:
                    lg_a4 = up_log(max(1.0, up((1.0 - a0 - 2.0 * b0) / b0)))
                    mu_a4 = up(up_log(up((t2_hi * up(1.0 - a0 - b0)) / (b0 * dn(1.0 - a0 - t2_hi)))) / dn(1.0 - a0))
                    da_hi = up(da_hi + up((lg_a4 * mu_a4) / dn(th * a0)))
            max_abs_da = max(abs(da_lo), abs(da_hi))
            max_abs_db = 0.0
            if hb > 0.0 and tier >= 2:
                p_min = dn(min(b0 * (th - b0), b1_eff * (th - b1_eff)))
                p_max = up(max(b0 * (th - b0), b1_eff * (th - b1_eff), (th * th / 4.0) if (b0 <= th / 2.0 <= b1_eff) else 0.0))
                dA_lo, dA_hi = dn(-1.0 / p_min), up(-1.0 / p_max)
                r_lo, r_hi = dn((1.0 - b1_eff - a1_eff) / a1_eff), up((1.0 - b0 - a0) / a0)
                if r_lo > 1.0:
                    lr_lo, lr_hi = iv_log(r_lo, r_hi)
                    dB_lo = dn(lr_lo / up(th * b1_eff * (1.0 - b1_eff)))
                    dB_hi = up(lr_hi / dn(th * b0 * (1.0 - b0)))
                    db_lo, db_hi = dn(dA_lo + dB_lo), up(dA_hi + dB_hi)
                    if tier == 3:
                        w4 = max(0.0, up(1.0 - 3.0 * b0 - a0))
                        if w4 > 0.0 and (3.0 * b0 - b1_eff > 0.1):
                            lg4 = up_log(max(1.0, up((1.0 - a0 - 2.0 * b0) / b0)))
                            db_hi = up(db_hi + up((lg4 * w4) / dn(th * a0 * b0 * dn(3.0 * b0 - b1_eff))))
                    max_abs_db = max(abs(db_lo), abs(db_hi))
                else:
                    max_abs_db = 1e9
            d_box_hi = up(d_mid_hi + up(ha * max_abs_da) + up(hb * max_abs_db))
            ub_mvt = up(a0 * d_box_hi) if d_box_hi < 0.0 else up(a1_eff * d_box_hi)
            if ub_mvt < ub_naive:
                return ub_mvt
    return ub_naive


def prove_all_boxes_negative(box_fn_grid, init_boxes, max_splits: int = 35000) -> tuple[bool, float, int]:
    stack = list(init_boxes)
    checked = 0
    worst = -1e9
    while stack:
        box = stack.pop()
        checked += 1
        width = (box[1] - box[0]) if len(box) == 2 else max(box[1] - box[0], box[3] - box[2])
        ng = 12 if width > 0.005 else (32 if width > 0.0005 else (100 if width > 0.00008 else 300))
        ub = box_fn_grid(*box, ng)
        if ub < 0.0:
            if ub > worst:
                worst = ub
            continue
        if checked > max_splits:
            return (False, ub, checked)
        if len(box) == 2:
            x0, x1 = box
            if x1 - x0 < 1e-7:
                return (False, ub, checked)
            xm = 0.5 * (x0 + x1)
            stack.append((x0, xm))
            stack.append((xm, x1))
        else:
            x0, x1, y0, y1 = box
            if max(x1 - x0, y1 - y0) < 1e-6:
                return (False, ub, checked)
            if (x1 - x0) >= (y1 - y0):
                xm = 0.5 * (x0 + x1)
                stack.append((x0, xm, y0, y1))
                stack.append((xm, x1, y0, y1))
            else:
                ym = 0.5 * (y0 + y1)
                stack.append((x0, x1, y0, ym))
                stack.append((x0, x1, ym, y1))
    return (True, worst, checked)


def run_suite_3(eng: SieveEngine, primes, is_p, lam) -> dict[str, int]:
    t0 = time.perf_counter()
    print("=" * 84)
    print("SUITE 3: Repaired Small/Short Chen, 5-Piece GRH E(X;H), p_min & Lemoine Census")
    print("=" * 84)

    # 3A. Repaired Optimal Richert P_2 & P_3 (NO hardcoded gamma = theta!)
    # Richert P_3 counterexample to old gamma=theta LB 0.354359, plus 0-gap 2D box cert [0.353050, 0.353270]
    ref_p3_lo, _ = richert_point_iv(3, 0.354359, 0.070, 0.349, eng, 400)
    assert ref_p3_lo > 0.06
    p3_ub_lo, _ = richert_point_iv(3, 0.353270, 0.069, 0.3481, eng, 500)
    assert p3_ub_lo > 0.0
    # Analytic small-alpha cutoffs for Richert P_3 (a <= 0.03) and Richert P_2 (a <= 0.04)
    assert (1.0 / (4.0 - 1.0 / 0.353050)) * (math.log(0.25 / 0.03) - (0.25 - 0.03) / 0.25) > 1.05
    assert (1.0 / (3.0 - 1.0 / 0.53544)) * (math.log((1.0 / 3.0) / 0.04) - (1.0 / 3.0 - 0.04) / (1.0 / 3.0)) > 1.05
    ok_p3, _, nb_p3 = prove_all_boxes_negative(
        lambda a0, a1, g0, g1, ng: richert_box_ub(3, 0.353050, a0, a1, g0, g1, eng, n_grid=ng),
        [(0.03, 0.353050 / 2.0, 0.25001, 0.353050)],
        max_splits=30000,
    )
    assert ok_p3

    # Richert P_2 [0.53544, 0.53664] (beats old gamma=theta 0.54879; Lichtman -> 0.89791 < 0.90)
    p2_ub_lo, _ = richert_point_iv(2, 0.53664, 0.111, 0.502, eng, 500)
    assert p2_ub_lo > 0.0 and 0.53664 / (153.0 / 256.0) < 0.898
    ok_p2, _, nb_p2 = prove_all_boxes_negative(
        lambda a0, a1, g0, g1, ng: richert_box_ub(2, 0.53544, a0, a1, g0, g1, eng, n_grid=ng),
        [(0.04, 0.53544 / 2.0, 1.0 / 3.0 + 1e-5, 0.53544)],
        max_splits=20000,
    )
    assert ok_p2
    print(f"  [3A] Optimal Richert (gamma < theta): P_2 in [0.53544, 0.53664] ({nb_p2} boxes), "
          f"P_3 in [0.353050, 0.353270] ({nb_p3} boxes; phi in [0.853050, 0.853270]) PASS")

    # 3B. Zero-Sampling-Gap 2D Box Certification of Short-Interval Chen Tiers 1-3 & Uncapped Small-Prime S1/S2
    assert 0.5 * math.log(0.25 / 0.03) > 1.06  # Analytic a <= 0.03 cutoff
    ok1, _, nb1 = prove_all_boxes_negative(
        lambda a0, a1, ng: chen_box_ub(0.475962, a0, a1, 1.0 / 3.0, 1.0 / 3.0, eng, tier=1, n_grid=ng),
        [(0.03, 0.475962 / 2.0)],
    )
    ok2, _, nb2 = prove_all_boxes_negative(
        lambda a0, a1, b0, b1, ng: chen_box_ub(0.472739, a0, a1, b0, b1, eng, tier=2, n_grid=ng),
        [(0.03, 0.472739 / 2.0, 0.25, 1.0 / 3.0)],
    )
    ok3, _, nb3 = prove_all_boxes_negative(
        lambda a0, a1, b0, b1, ng: chen_box_ub(0.472646, a0, a1, b0, b1, eng, tier=3, n_grid=ng),
        [(0.03, 0.472646 / 2.0, 0.25, 1.0 / 3.0)],
    )
    assert ok1 and ok2 and ok3
    assert chen_point_iv_raw(0.476088, 0.476088, 0.088, 1.0 / 3.0, eng, False, False, 500, 10)[0] > 0.0
    assert chen_point_iv_raw(0.472876, 0.472876, 0.092, 0.3027, eng, True, False, 500, 10)[0] > 0.0
    assert chen_point_iv_raw(0.472802, 0.472802, 0.092, 0.2980, eng, True, True, 500, 48)[0] > 0.0

    # Uncapped Small-Prime Chen S1 (including Full-EH S1 <= 0.54665!) & S2 (0.36310)
    sp_checks = [
        ("BV S1",          0.5,       "S1", 0.000, 0.94649, 0.092, 0.298),
        ("BV S1 +0.010",   0.5,       "S1", 0.010, 0.94144, 0.092, 0.294),
        ("Lichtman S1",    153 / 256, "S1", 0.000, 0.82467, 0.094, 0.342),
        ("GL(2) 8/13 S1",  8 / 13,    "S1", 0.000, 0.80579, 0.094, 0.346),
        ("Full EH S1",     1.0,       "S1", 0.000, 0.54665, 0.102, 0.430),
        ("Kuhn 0-switch",  1.0,       "S2", 0.000, 0.55750, 0.102, 0.449),
        ("Full EH S2",     1.0,       "S2", 0.000, 0.36310, 0.064, 0.250),
    ]
    for _, th0, mode, dB, phi_t, a_t, b_t in sp_checks:
        thA = th0 * phi_t
        thBe = (phi_t - 0.5 + dB) / phi_t if mode == "S1" else th0
        vl, _ = chen_point_iv_raw(thA, thBe, a_t, b_t, eng, include_j2=(b_t < 1.0 / 3.0), include_j4=(b_t < 1.0 / 3.0), n_grid=360, n4=28)
        assert vl > 0.0
    print(f"  [3B] Short-Interval Chen 0-Gap Boxes (T1:{nb1}, T2:{nb2}, T3:{nb3} -> [0.972646, 0.972802]) "
          f"& Uncapped Small-Prime S1 (Full EH<=0.54665, S2<=0.36310) PASS")

    # 3C. Outward-Rounded PD(1) Crossovers (dedicated fine S=6000 omega on [1, 6])
    #     + 5-Piece Proved-GRH E(X; H) Exponents + MR Plancherel & Path-B Wall
    S_om = 6000
    n_om = 5 * S_om
    om_lo = [0.0] * (n_om + 1)
    om_hi = [0.0] * (n_om + 1)
    h_om = 1.0 / S_om
    for i in range(n_om + 1):
        u = 1.0 + i * h_om
        if i <= S_om:
            om_lo[i], om_hi[i] = dn(1.0 / u), up(1.0 / u)
        else:
            v0, v1 = 1.0 + (i - 1 - S_om) * h_om, 1.0 + (i - S_om) * h_om
            c_lo = dn((v0 * om_lo[i - 1 - S_om]) / v1)
            c_hi = up((v1 * om_hi[i - S_om]) / v0)
            u_prev = 1.0 + (i - 1) * h_om
            om_lo[i] = dn(dn(u_prev * om_lo[i - 1] + h_om * c_lo) / u)
            om_hi[i] = up(up(u_prev * om_hi[i - 1] + h_om * c_hi) / u)

    def om_fine_iv(u: float) -> tuple[float, float]:
        i0 = int(math.floor((u - 1.0) * S_om))
        v0, v1 = 1.0 + i0 / S_om, 1.0 + (i0 + 1) / S_om
        return (dn((v0 * om_lo[i0]) / v1), up((v1 * om_hi[i0 + 1]) / v0))

    def lr_iv(th: float) -> tuple[float, float]:
        ol, oh = om_fine_iv(1.0 / th)
        return (dn(1.0 + dn(th / oh)), up(1.0 + up(th / ol)))

    def rg_iv(th: float) -> tuple[float, float]:
        ol, oh = om_fine_iv(1.0 / th)
        return (dn(oh / up(oh - th)), up(ol / dn(ol - th)))

    # Balanced-midpoint crossovers [0.773318, 0.773428] & [0.723097, 0.723187]
    assert lr_iv(0.773318 - 0.5)[1] < 1.4873 < lr_iv(0.773428 - 0.5)[0]
    assert rg_iv(0.723097 - 0.5)[1] < 1.6595 < rg_iv(0.723187 - 0.5)[0]
    # Small-prime 6-digit outward-rounded crossovers [0.546636, 0.546856] & [0.446194, 0.446374]
    assert lr_iv(0.546636 / 2.0)[1] < 1.4873 < lr_iv(0.546856 / 2.0)[0]
    assert rg_iv(0.446194 / 2.0)[1] < 1.6595 < rg_iv(0.446374 / 2.0)[0]

    # Exact-Fraction 5-piece Proved-GRH E(X; H) exponent verification (all 9 sub-pieces)
    pieces_grh = {
        "P0a": (F(-1), F(1, 2), F(3), F(4)),
        "P0b": (F(-1, 2), F(1, 4), F(0), F(-2)),
        "P1a": (F(-1), F(0), F(5), F(0)),
        "P1b": (F(-1, 2), F(-1, 4), F(4), F(0)),
        "P2":  (F(-1), F(2), F(1), F(0)),
        "P3":  (F(-1, 2), F(5, 4), F(5), F(0)),
        "P4a": (F(-1), F(3, 2), F(0), F(6)),
        "P4b": (F(-1, 2), F(5, 4), F(4), F(0)),
        "P4c": (F(-1, 2), F(3, 4), F(4), F(2)),
    }
    for eH, eLX, eLH, eLLX in pieces_grh.values():
        lx_p = F(5, 2) * eH + eLX
        assert lx_p < 0 or (lx_p == 0 and eLH + eLLX <= 5)
        assert eH < F(-1, 2) or (eH == F(-1, 2) and eLX + eLH <= F(25, 4))

    # Exact O(N^2) DFT Plancherel-Fejer at N = 256 + Path-B Parseval conductor wall at N = 4096, q = 4099
    N0 = 256
    M0 = 2 * N0
    a0 = [float(lam[N0 - n]) if is_p[n] else 0.0 for n in range(N0)]
    pref0 = [0.0] * (N0 + 1)
    for i in range(N0):
        pref0[i + 1] = pref0[i] + a0[i]
    S_sq = []
    for k in range(M0):
        ang = 2.0 * math.pi * k / M0
        re = sum(a0[n] * math.cos(n * ang) for n in range(N0))
        im = sum(a0[n] * math.sin(n * ang) for n in range(N0))
        S_sq.append(re * re + im * im)
    for H0 in (16, 64, 256):
        lhs = sum((pref0[min(N0, x + H0)] - pref0[max(0, x)]) ** 2 for x in range(-(H0 - 1), N0)) / N0
        acc = S_sq[0] * H0 + sum(S_sq[k] * ((math.sin(math.pi * H0 * k / M0) / math.sin(math.pi * k / M0)) ** 2 / H0) for k in range(1, M0))
        assert abs(lhs - (H0 / N0) * (acc / M0)) / lhs < 1e-12
    pi_4096 = sum(1 for p in primes if p < 4096)
    q_wall = 4099  # prime > 4096 -> distinct residues mod q
    rms_ratio = math.sqrt((q_wall - 1) / (q_wall - 2) * (1.0 - pi_4096 / (q_wall - 1)))
    assert abs(rms_ratio - 0.9288) < 2e-4
    print(f"  [3C] PD(1) Crossovers, 9/9 Exact-Q GRH E(X;H) Pieces, DFT Plancherel (1e-12) & A5 Wall ({rms_ratio:.4f}) PASS")

    # 3D. Exhaustive 99,999-Even p_min(N) Census (<= 200,000), 205/205 Local Euler Factors, & 49,997-Odd Lemoine Census
    records = []
    mp = 0
    sum_m6 = {0: 0, 2: 0, 4: 0}
    cnt_m6 = {0: 0, 2: 0, 4: 0}
    max_m6 = {0: 0, 2: 0, 4: 0}
    for N in range(4, 200001, 2):
        for p in primes:
            if is_p[N - p]:
                r = N % 6
                sum_m6[r] += p
                cnt_m6[r] += 1
                if p > max_m6[r]:
                    max_m6[r] = p
                if p > mp:
                    mp = p
                    records.append((N, p))
                break
    assert len(records) == 19 and records[-1] == (194470, 383)
    assert max_m6 == {0: 113, 2: 331, 4: 383}
    assert all(N % 6 != 0 for N, _ in records if N > 30)

    checked_loc = 0
    for a, b in ((1, 1), (1, 2), (1, 3), (2, 3), (1, 5)):
        for q in (2, 3, 5, 7, 11, 13):
            for Nm in range(q):
                nu = sum(1 for r1 in range(1, q) for r2 in range(1, q) if (a * r1 + b * r2 - Nm) % q == 0)
                s_bf = F(q * nu, (q - 1) ** 2)
                s_th = (ZERO if Nm % q == 0 else F(q, q - 1)) if (a * b) % q == 0 else (F(q, q - 1) if Nm % q == 0 else F(q * (q - 2), (q - 1) ** 2))
                assert s_bf == s_th
                checked_loc += 1

    mp1 = mp2 = s1 = s2 = s2_no2 = n2_no2 = 0
    r1_last = r2_last = None
    for N in range(7, 100000, 2):
        f1 = f2 = 0
        for p in primes[1:]:
            if is_p[(N - p) // 2]:
                f1 = p
                break
        for p in primes:
            if is_p[N - 2 * p]:
                f2 = p
                break
        s1 += f1
        s2 += f2
        if f2 > 2:
            s2_no2 += f2
            n2_no2 += 1
        if f1 > mp1:
            mp1, r1_last = f1, (N, f1)
        if f2 > mp2:
            mp2, r2_last = f2, (N, f2)
    assert r1_last == (93167, 709) and r2_last == (96157, 277)
    for a, b, Nt in ((1, 2, 10007), (1, 3, 10004), (2, 3, 10007), (1, 5, 10004)):
        r_wm = sum((1 - int(lam[p1]) * int(lam[(Nt - a * p1) // b]))
                   for p1 in primes if a * p1 < Nt and (Nt - a * p1) % b == 0 and is_p[(Nt - a * p1) // b])
        assert r_wm == 0
    print(f"  [3D] 99,999-Even p_min (max={records[-1]}, mod6_means=({sum_m6[0]/cnt_m6[0]:.2f},{sum_m6[2]/cnt_m6[2]:.2f},{sum_m6[4]/cnt_m6[4]:.2f})), "
          f"{checked_loc}/205 Local Euler, 49,997-Odd Lemoine (max p1={r1_last}, p2={r2_last}, {s1/s2:.3f}x) PASS [{time.perf_counter()-t0:.2f}s]\n")
    return {"boxes_total": nb_p2 + nb_p3 + nb1 + nb2 + nb3, "local_euler": checked_loc}


def main() -> None:
    t_start = time.perf_counter()
    print("SV-113 STANDALONE OFFLINE VERIFICATION (Pure Python 3 stdlib, Author: nap)\n")
    eng = SieveEngine(den=2000, s_max=16)
    primes, spf, gpf, is_p, lam = linear_sieve(200000)
    print(f"[Init] Unified outward-rounded sieve/Buchstab tables & prime sieve (<=200,000) built in {time.perf_counter()-t_start:.2f}s.\n")
    s1 = run_suite_1(primes, gpf, is_p, lam)
    s2 = run_suite_2(eng, primes, spf, is_p)
    s3 = run_suite_3(eng, primes, is_p, lam)
    elapsed = time.perf_counter() - t_start
    print("=" * 84)
    print(f"ALL SV-113 ASSERTIONS PASSED (EXIT=0) in {elapsed:.2f}s | "
          f"s1={s1} | s2={s2} | s3={s3}")
    print("=" * 84)


if __name__ == "__main__":
    main()
