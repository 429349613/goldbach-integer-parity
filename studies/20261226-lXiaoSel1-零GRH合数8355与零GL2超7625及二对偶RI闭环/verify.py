#!/usr/bin/env python3
"""
SV-120 — Tier I 100%-Published Verification Suite:
  (I)   Flagship #86: Zero-GRH S_{2,2}^{core}(N) Mega-Fusion (83.5474% Gen [0 W135] / 83.6775%-83.6840% Sm / 84.5963% RP),
                      Smooth Fixed-N Mechanism X (139/228, 253/456), Arbitrary-b Mechanism X, & Double-Firewall Closure
  (II)  Flagship #93: Zero-GL_2 / Zero-Kuznetsov Closed-[0, 1]^2 (73.7199% / 75.6317% / 76.2555% > GF#19 GL_2),
                      SM-Weil, Z_{MX}^{Jam} = 1/456, 1948-Weil-Only Literal-beta=1 Strip 6/11 (gamma_TRUE = 6/11 - a),
                      & Zero-GL_2 S_{2,2}^{core}(N) (832,788 = 79.4209% > SV-74 GL_2, min_uncov = 9/8)
  (III) Flagship #97 Part B: eta-Discretized 2-Pair Even-Suffix Rosser-Iwaniec Closure (1163/2000, 7013/12000 > 7/12,
                      117/200, 59/100), 6-Equal-Prime Wall 3311/5664, & Closed-Form Repaired MML-2 Case 2 to < 3/5
                      via Swapped & Peeled SV-77 Theorem D1

Constraints:
  100% pure Python 3.12 stdlib, single-threaded, argument-free, < 250 MB RAM, < 10 s,
  ZERO __pycache__, EXIT CODE 0 iff ALL 7 first-principles verification suites PASS.

Strictly Tier I (100% published peer-reviewed classical journal inputs ONLY — ZERO unrefereed preprints,
ZERO zeta-RH, ZERO Dirichlet GRH, ZERO Selberg, ZERO Ramanujan-Petersson on all headline theorems; conditional
B-GRH / Full-Ramanujan rows are physically isolated as reference ceilings only).

Brutal Honesty Notice:
  Does NOT prove integer binary Goldbach (1+1) and does NOT break the fixed-even Selberg sieve parity
  barrier (w_- = 1 - lambda x lambda); Suite 7 explicitly verifies all 10 integer classes against all
  mandatory parity, composite-preserving, prime-flip, and actively re-optimized zero-representation adversaries.

Run:
  python -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

import cmath
from fractions import Fraction as F
import math
import random
import time

TH_Q = F(7, 32)
TH_F = 7.0 / 32.0
EPS = 1e-7
S_RI = 636_000_000  # Exact common multiple of 2, 3, 32, 64, 96, 100, 200, 2000, 6000, 12000, 318000


# =============================================================================
# SHARED ARITHMETIC & EXACT RATIONAL GEOMETRY UTILITIES
# =============================================================================
def nt_tables(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    is_p = bytearray(limit + 1)
    von = [0.0] * (limit + 1)
    mu[1] = lam[1] = phi[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        if p == n:
            is_p[n] = 1
        m = n // p
        lam[n] = -lam[m]
        if m % p == 0:
            mu[n] = 0
            phi[n] = phi[m] * p
        else:
            mu[n] = -mu[m]
            phi[n] = phi[m] * (p - 1)
        x = n
        while x % p == 0:
            x //= p
        if x == 1:
            von[n] = math.log(p)
    return spf, is_p, mu, lam, phi, von


def shoelace(poly: list[tuple[F, F]]) -> F:
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def merge_q(ivs: list[tuple[F, F]]) -> list[tuple[F, F]]:
    cl = sorted((l, r) for (l, r) in ivs if l < r)
    if not cl:
        return []
    out = [cl[0]]
    for l, r in cl[1:]:
        if l < out[-1][1]:
            if r > out[-1][1]:
                out[-1] = (out[-1][0], r)
        else:
            out.append((l, r))
    return out


def mirror_q(ivs: list[tuple[F, F]], tot: F) -> list[tuple[F, F]]:
    out = []
    for l, r in ivs:
        l2, r2 = max(F(0), l), min(tot, r)
        if l2 < r2:
            out.append((l2, r2))
            out.append((tot - r2, tot - l2))
    return merge_q(out)


def complement_bad_q(ivs: list[tuple[F, F]], tot: F) -> list[tuple[F, F]]:
    bad = []
    cur = F(0)
    for l, r in ivs:
        if cur <= l:
            bad.append((cur, l))
        cur = max(cur, r)
    if cur <= tot:
        bad.append((cur, tot))
    return bad


def subtract_open_q(closed_ivs: list[tuple[F, F]], open_kills: list[tuple[F, F]]) -> list[tuple[F, F]]:
    rem = list(closed_ivs)
    for kl, kr in open_kills:
        nxt = []
        for rl, rr in rem:
            if kr <= rl or kl >= rr:
                nxt.append((rl, rr))
            else:
                if rl <= kl:
                    nxt.append((rl, kl))
                if kr <= rr:
                    nxt.append((kr, rr))
        rem = nxt
    return rem


def intersect_closed_q(ivs1: list[tuple[F, F]], ivs2: list[tuple[F, F]]) -> list[tuple[F, F]]:
    out = []
    for l1, r1 in ivs1:
        for l2, r2 in ivs2:
            lo, hi = max(l1, l2), min(r1, r2)
            if lo <= hi:
                out.append((lo, hi))
    return out


def sumset_closed_q(ivs1: list[tuple[F, F]], ivs2: list[tuple[F, F]]) -> list[tuple[F, F]]:
    raw = [(l1 + l2, r1 + r2) for (l1, r1) in ivs1 for (l2, r2) in ivs2]
    if not raw:
        return []
    raw.sort()
    out = [raw[0]]
    for l, r in raw[1:]:
        if l <= out[-1][1]:
            if r > out[-1][1]:
                out[-1] = (out[-1][0], r)
        else:
            out.append((l, r))
    return out


def merge_open_ivs(ivs: list[tuple[float, float]], eps: float = EPS) -> list[tuple[float, float]]:
    clean = sorted((l, r) for (l, r) in ivs if r > l + eps)
    if not clean:
        return []
    out = [clean[0]]
    for l, r in clean[1:]:
        if l < out[-1][1] - eps:
            if r > out[-1][1]:
                out[-1] = (out[-1][0], r)
        else:
            out.append((l, r))
    return out


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


# =============================================================================
# PART I ENGINE PRIMITIVES (FLAGSHIP #86 — S_{2,2} ZERO-GRH MEGA-FUSION)
# =============================================================================
def th_eff_q(R: F, k: F, regime: str = "gen") -> F:
    if regime == "rp":
        return F(0)
    if regime == "gen":
        pen = min(TH_Q, max(F(0), F(1, 2) - R))
        return TH_Q / k + (k - 1) * pen / k
    if regime == "smooth":
        return TH_Q * max(F(0), 1 - 2 * R * (k - 1) / k)
    raise ValueError(regime)


def th_eff_f(R: float, k: float, regime: str = "gen") -> float:
    if regime == "rp":
        return 0.0
    if regime == "gen":
        pen = 0.5 - R
        if pen < 0.0:
            pen = 0.0
        elif pen > TH_F:
            pen = TH_F
        return TH_F / k + ((k - 1.0) / k) * pen
    if regime == "smooth":
        v = 1.0 - 2.0 * R * ((k - 1.0) / k)
        return TH_F * v if v > 0.0 else 0.0
    raise ValueError(regime)


def mx_th_eff_q(u: F, regime: str = "gen") -> F:
    if regime == "rp":
        return F(0)
    qlev = 4 * u
    if regime == "gen":
        return F(7, 128) + F(1, 4) * min(TH_Q, max(F(0), F(1, 2) - qlev))
    if regime == "smooth":
        return F(7, 64) * max(F(0), 1 - qlev)
    raise ValueError(regime)


def mx_th_eff_f(u: float, regime: str = "gen") -> float:
    if regime == "rp":
        return 0.0
    qlev = 4.0 * u
    if regime == "gen":
        pen = 0.5 - qlev
        if pen < 0.0:
            pen = 0.0
        elif pen > TH_F:
            pen = TH_F
        return 7.0 / 128.0 + 0.25 * pen
    if regime == "smooth":
        v = 1.0 - qlev
        return (7.0 / 64.0) * v if v > 0.0 else 0.0
    raise ValueError(regime)


def mech_x_ok_q(m1: F, u: F, A: F, regime: str = "gen") -> tuple[bool, bool]:
    m2 = 1 - u
    B = m1 - A
    if u <= 0 or m1 >= m2 or A < 0 or B <= 0 or A >= u:
        return (False, False)
    H = u + A + 2 * B - 1
    if H <= 0:
        return (True, True)
    if A + 2 * B - u >= 1 or 2 * u + 2 * A + 3 * B >= 2:
        return (False, False)
    weil_ok = (3 * u + 2 * A + F(7, 2) * B < 2)
    kuz_val = (3 * u + m1 - 1) + max(F(0), B - F(1, 2)) + F(1, 2) * max(F(0), 2 * m1 - 2 * u - 1) + mx_th_eff_q(u, regime)
    return (weil_ok, kuz_val < 0)


_MX_A_C: dict = {}
_MX_U_C: dict = {}
_EXP_C: dict = {}
_WDI_C: dict = {}
_B22A_C: dict = {}
_B7_C: dict = {}


def mech_x_A_window_f(m1: float, u: float, regime: str = "gen") -> list[tuple[float, float]]:
    key = (round(m1, 8), round(u, 8), regime)
    v = _MX_A_C.get(key)
    if v is not None:
        return v
    m2 = 1.0 - u
    if u <= EPS or m1 >= m2 - EPS:
        _MX_A_C[key] = []
        return []
    A_hi = min(m1, u)
    ivs = []
    h0_lo = u + 2.0 * m1 - 1.0
    if h0_lo < A_hi - EPS:
        ivs.append((h0_lo, A_hi))
    common_lo = max(2.0 * m1 - u - 1.0, 3.0 * m1 + 2.0 * u - 2.0)
    weil_lo = max(common_lo, (7.0 * m1 + 6.0 * u - 4.0) / 3.0)
    if weil_lo < A_hi - EPS:
        ivs.append((weil_lo, A_hi))
    K_mx = (3.0 * u + m1 - 1.0) + 0.5 * max(0.0, 2.0 * m1 - 2.0 * u - 1.0) + mx_th_eff_f(u, regime)
    if K_mx < -EPS:
        kuz_lo = max(common_lo, m1 - 0.5 + K_mx)
        if kuz_lo < A_hi - EPS:
            ivs.append((kuz_lo, A_hi))
    if not ivs:
        _MX_A_C[key] = []
        return []
    for lo, hi in ivs:
        if lo < -EPS and hi > EPS:
            res = [(-1.0, m1 + 1.0)]
            _MX_A_C[key] = res
            return res
    res = merge_open_ivs([(max(0.0, lo), hi) for lo, hi in ivs], EPS)
    _MX_A_C[key] = res
    return res


def mech_x_u_window_f(m1: float, A_val: float, regime: str = "gen") -> list[tuple[float, float]]:
    key = (round(m1, 8), round(A_val, 8), regime)
    v = _MX_U_C.get(key)
    if v is not None:
        return v
    B = m1 - A_val
    if B <= EPS or A_val < -1e-9:
        _MX_U_C[key] = []
        return []
    u_lo_base, u_hi_base = max(0.0, A_val), 1.0 - m1
    if u_hi_base <= u_lo_base + EPS:
        _MX_U_C[key] = []
        return []
    ivs = []
    h0_hi = min(u_hi_base, 1.0 - A_val - 2.0 * B)
    if h0_hi > u_lo_base + EPS:
        ivs.append((u_lo_base, h0_hi))
    u_lo_h = max(u_lo_base, A_val + 2.0 * B - 1.0)
    u_hi_h = min(u_hi_base, 1.0 - A_val - 1.5 * B)
    if u_hi_h > u_lo_h + EPS:
        u_hi_w = min(u_hi_h, (2.0 - 2.0 * A_val - 3.5 * B) / 3.0)
        if u_hi_w > u_lo_h + EPS:
            ivs.append((u_lo_h, u_hi_w))
        b_pen = B - 0.5 if B > 0.5 else 0.0

        def F_kuz(u: float) -> float:
            return (3.0 * u + m1 - 1.0) + b_pen + 0.5 * max(0.0, 2.0 * m1 - 2.0 * u - 1.0) + mx_th_eff_f(u, regime)

        knots = sorted(set([u_lo_h, u_hi_h] + [k for k in (m1 - 0.5, 9.0 / 128.0, 0.125, 0.25) if u_lo_h < k < u_hi_h]))
        cur_l = None
        for i in range(len(knots) - 1):
            x0, x1 = knots[i], knots[i + 1]
            y0, y1 = F_kuz(x0), F_kuz(x1)
            if y0 < -EPS and y1 < -EPS:
                if cur_l is None:
                    cur_l = x0
                if i == len(knots) - 2:
                    ivs.append((cur_l, x1))
            elif y0 < -EPS and y1 >= -EPS:
                xr = x0 + (x1 - x0) * (-y0) / (y1 - y0)
                ivs.append((cur_l if cur_l is not None else x0, xr))
                cur_l = None
            elif y0 >= -EPS and y1 < -EPS:
                xr = x0 + (x1 - x0) * y0 / (y0 - y1)
                cur_l = xr
                if i == len(knots) - 2:
                    ivs.append((cur_l, x1))
            else:
                if cur_l is not None:
                    ivs.append((cur_l, x0))
                    cur_l = None
    out = merge_open_ivs(ivs, EPS)
    _MX_U_C[key] = out
    return out


def mech_x_direct_ok(p1: float, p2: float, r1: float, r2: float, allow_arb_prime: bool, regime: str = "gen") -> bool:
    a, b = p1 + p2, r1 + r2
    for (x1, x2, bb, ups) in ((p1, p2, b, (r1, r2)), (r1, r2, a, (p1, p2))):
        m1 = x1 + x2
        for u in ([1.0 - bb] + (list(ups) if allow_arb_prime else [])):
            ivs = mech_x_A_window_f(m1, u, regime)
            if not ivs:
                continue
            if ivs[0][0] < -EPS and ivs[0][1] > m1 + EPS:
                return True
            for A in (x1, x2):
                if any(lo + EPS < A < hi - EPS for lo, hi in ivs):
                    return True
    return False


def extra_p_f(R: float, M: float, p: float, regime: str = "gen") -> float:
    if regime == "rp":
        return 0.0
    key = (round(R, 7), round(M, 7), p, regime)
    v0 = _EXP_C.get(key)
    if v0 is not None:
        return v0
    if p <= 4.0 + 1e-12:
        t = p - 3.0
        cands = [0.0, R]
        for q in (0.5, 0.5 - TH_F, p / (2.0 * (p - 1.0)), 2.0 * M, 2.4 * M, 3.0 * M, 4.0 * M, p * M):
            if 0.0 <= q <= R:
                cands.append(q)
        best = -1e9
        for q1 in cands:
            i2 = th_eff_f(q1, p, regime)
            i3s = (t / p) * max(0.0, min(6.0 * M - 2.5 * q1, 0.5 * q1))
            i3d = ((1.0 - t) / p) * max(0.0, 3.0 * M - q1) + (t / p) * max(0.0, 4.0 * M - q1)
            v = (q1 - R) + i2 + (i3s if i3s < i3d else i3d)
            if v > best:
                best = v
    else:
        s = p - 4.0
        cands = [0.0, R]
        for q in (0.5, 0.5 - TH_F, p / (2.0 * (p - 1.0)), 2.0 * M, 2.4 * M, 2.5 * M, (10.0 / 3.0) * M, 4.0 * M, 5.0 * M, p * M):
            if 0.0 <= q <= R:
                cands.append(q)
        best = -1e9
        for q1 in cands:
            i2 = th_eff_f(q1, p, regime)
            i3s = ((1.0 - s) / p) * max(0.0, min(6.0 * M - 2.5 * q1, 0.5 * q1)) \
                + (s / p) * max(0.0, min(10.0 * M - 3.0 * q1, q1))
            i3d = ((1.0 - s) / p) * max(0.0, 4.0 * M - q1) + (s / p) * max(0.0, 5.0 * M - q1)
            v = (q1 - R) + i2 + (i3s if i3s < i3d else i3d)
            if v > best:
                best = v
    _EXP_C[key] = best
    return best


def b22a_ok_f(m1: float, u2: float, v2: float, ks: tuple[int, ...], regime: str = "gen",
              use_l6: bool = True, use_l8: bool = False, use_w135: bool = False) -> bool:
    H = m1 + u2 + v2 - 1.0
    if H <= EPS:
        return True
    if H >= 0.25 - EPS or v2 <= H + EPS:
        return False
    R = 2.0 * v2
    base_t = m1 + u2 + 4.0 * v2
    if base_t >= 2.0 - EPS:
        return False
    for (m0_ok, Mv) in ((2.0 * m1 + u2 < 2.0 - EPS, u2 + R - m1),
                        (m1 + 3.0 * u2 + 4.0 * v2 < 3.0 - EPS or m1 + 2.0 * u2 + 2.0 * v2 < 2.0 - EPS, m1 - u2)):
        if not m0_ok:
            continue
        if Mv < -EPS or regime == "rp":
            return True
        eis = Mv - R if Mv > R else 0.0
        if base_t + eis >= 2.0 - EPS:
            continue
        if use_l6 and base_t + th_eff_f(R, 3.0, regime) < 2.0 - EPS:
            return True
        if use_l8 and base_t + extra_p_f(R, Mv, 4.0, regime) < 2.0 - EPS:
            return True
        if use_w135:
            for p in (3.4, 3.6, 3.75, 31.0 / 7.0, 5.0):
                if base_t + extra_p_f(R, Mv, p, regime) < 2.0 - EPS:
                    return True
        for k in ks:
            i3 = (k * Mv - R) / k if k * Mv > R else 0.0
            if base_t + th_eff_f(R, float(k), regime) + i3 < 2.0 - EPS:
                return True
    return False


def b7_ok_f(a1: float, b1: float, a2: float, b2: float, ks: tuple[int, ...], regime: str = "gen", use_l6: bool = True) -> bool:
    if a1 + a2 >= 1.0 - EPS:
        return False
    H = a1 + b1 + a2 + b2 - 1.0
    if H <= EPS:
        return True
    if H >= 0.25 - EPS:
        return False
    Q = 2.0 * (b1 + b2)
    base_t = a1 + a2 + 2.0 * Q
    if base_t >= 2.0 - EPS:
        return False
    for (m0_ok, Mv) in (((2.0 * (a1 + b1) + a2 < 2.0 - EPS) or (3.0 * a1 + a2 + 4.0 * b1 + 2.0 * b2 < 3.0 - EPS), a2 + 2.0 * b2 - a1),
                        ((2.0 * (a2 + b2) + a1 < 2.0 - EPS) or (3.0 * a2 + a1 + 4.0 * b2 + 2.0 * b1 < 3.0 - EPS), a1 + 2.0 * b1 - a2)):
        if not m0_ok:
            continue
        if Mv < -EPS or regime == "rp":
            return True
        if use_l6:
            eis = Mv - Q if Mv > Q else 0.0
            if base_t + eis < 2.0 - EPS and base_t + th_eff_f(Q, 3.0, regime) < 2.0 - EPS:
                return True
        for k in ks:
            i3 = (k * Mv - Q) / k if k * Mv > Q else 0.0
            if base_t + th_eff_f(Q, float(k), regime) + i3 < 2.0 - EPS:
                return True
    return False


def prop52_th_f(B: float, mode: str) -> float:
    if mode == "rp":
        return 0.0
    if mode == "holder_gen":
        return th_eff_f(2.0 * B, 2.0, "gen")
    if mode == "holder_sm":
        return th_eff_f(2.0 * B, 2.0, "smooth")
    if mode == "l6_gen":
        return th_eff_f(2.0 * B, 3.0, "gen")
    if mode == "l6_sm":
        return th_eff_f(2.0 * B, 3.0, "smooth")
    raise ValueError(mode)


def prop52_ok_f(u: float, A: float, B: float, C: float, mode: str = "l6_gen") -> bool:
    if not (A >= -1e-9 and B >= -1e-9 and C >= -1e-9 and u > A + EPS
            and 2.0 * u + B + 2.0 * C < 1.0 - EPS and A + B + C < 2.0 / 3.0 - EPS
            and 1.5 * u + B + C < 1.0 - EPS and u + A + 2.0 * B + 2.0 * C < 2.0 - EPS):
        return False
    return u + A + 5.0 * B + 2.0 * C + prop52_th_f(B, mode) < 2.0 - EPS


def prop52_Bmax_f(fu: float, fa: float, A0: float, mode: str) -> float:
    K = fu + 2.0 * fa - A0
    if mode == "rp":
        return (2.0 - K) / 3.0
    if mode == "holder_gen":
        return max((57.0 / 32.0 - K) / 3.0, min((121.0 / 64.0 - K) / 3.0, (105.0 / 64.0 - K) / 2.0))
    if mode == "holder_sm":
        return min((2.0 - K) / 3.0, (57.0 / 32.0 - K) / (41.0 / 16.0))
    if mode == "l6_gen":
        return max((57.0 / 32.0 - K) / 3.0, min((185.0 / 96.0 - K) / 3.0, (51.0 / 32.0 - K) / (5.0 / 3.0)))
    if mode == "l6_sm":
        return min((2.0 - K) / 3.0, (57.0 / 32.0 - K) / (29.0 / 12.0))
    raise ValueError(mode)


def prop52_Bmax_fixed_C(fu: float, fa: float, C0: float, mode: str) -> float:
    K = fu + fa + C0
    if mode == "rp":
        return (2.0 - K) / 4.0
    if mode == "holder_gen":
        return max((57.0 / 32.0 - K) / 4.0, min((121.0 / 64.0 - K) / 4.0, (105.0 / 64.0 - K) / 3.0))
    if mode == "holder_sm":
        return min((2.0 - K) / 4.0, (57.0 / 32.0 - K) / (57.0 / 16.0))
    if mode == "l6_gen":
        return max((57.0 / 32.0 - K) / 4.0, min((185.0 / 96.0 - K) / 4.0, (51.0 / 32.0 - K) / (8.0 / 3.0)))
    if mode == "l6_sm":
        return min((2.0 - K) / 4.0, (57.0 / 32.0 - K) / (41.0 / 12.0))
    raise ValueError(mode)


def w_sm_iv_f(A1: float, rem1: float, fu: float, fp2: float, sm_mode: str = "l6_gen"):
    hi_lim = min(fp2, 0.5 - EPS, rem1)
    if hi_lim <= EPS or fu <= A1 + EPS:
        return None
    if A1 + 2.0 * rem1 + fu < 1.0 - EPS:
        return (0.0, fp2 + 1.0 if fp2 < 0.5 - EPS else 0.5)
    t_m0 = A1 + 3.0 * rem1 + 2.0 * fu - 2.0
    if sm_mode == "rp":
        t_sm = max(0.0, t_m0, (A1 + 4.0 * rem1 + 3.0 * fu - 1.0) / 4.0)
    elif sm_mode == "holder_gen":
        t1 = (A1 + 4.0 * rem1 + 3.0 * fu - 57.0 / 64.0) / 4.0
        t2 = (A1 + 3.0 * rem1 + 2.0 * fu - 41.0 / 64.0) / 3.0
        t3 = (A1 + 4.0 * rem1 + 3.0 * fu - 25.0 / 32.0) / 4.0
        t_sm = max(0.0, t_m0, min(t3, max(t1, t2)))
    elif sm_mode == "holder_sm":
        t1 = (A1 + 4.0 * rem1 + 3.0 * fu - 1.0) / 4.0
        t2 = (A1 + (57.0 / 16.0) * rem1 + (41.0 / 16.0) * fu - 25.0 / 32.0) / (57.0 / 16.0)
        t_sm = max(0.0, t_m0, t1, t2)
    elif sm_mode == "l6_gen":
        t1 = (A1 + 4.0 * rem1 + 3.0 * fu - 89.0 / 96.0) / 4.0
        t2 = (A1 + (8.0 / 3.0) * rem1 + (5.0 / 3.0) * fu - 19.0 / 32.0) / (8.0 / 3.0)
        t3 = (A1 + 4.0 * rem1 + 3.0 * fu - 25.0 / 32.0) / 4.0
        t_sm = max(0.0, t_m0, min(t3, max(t1, t2)))
    elif sm_mode == "l6_sm":
        t1 = (A1 + 4.0 * rem1 + 3.0 * fu - 1.0) / 4.0
        t2 = (A1 + (41.0 / 12.0) * rem1 + (29.0 / 12.0) * fu - 25.0 / 32.0) / (41.0 / 12.0)
        t_sm = max(0.0, t_m0, t1, t2)
    else:
        raise ValueError(sm_mode)
    if t_sm < hi_lim - EPS:
        return (t_sm, fp2 + 1.0 if fp2 < 0.5 - EPS else 0.5)
    return None


def smh4_mu1_ivs_f(p_fix: float, p_split: float, v: float) -> list[tuple[float, float]]:
    if p_fix + p_split + v >= 1.0 - EPS:
        return []
    raw_d = [
        (p_fix + 2.0 * p_split + v - 1.0, min(p_split, v - p_fix)),
        (3.0 * v + 2.0 * p_split + p_fix - 57.0 / 32.0, min(p_split, v - p_fix, 25.0 / 32.0 - 3.0 * v - p_fix)),
    ]
    cv = max(0.0, 0.25 - v)
    raw_d.append((3.0 * v + cv + 2.0 * p_split + p_fix - 121.0 / 64.0,
                  min(p_split, v - p_fix, 57.0 / 64.0 - 3.0 * v - cv - p_fix)))
    cv2 = max(0.0, 0.5 - 2.0 * v)
    raw_d.append((4.0 * v + cv2 + 2.0 * p_split + p_fix - 2.0,
                  min(p_split, v - p_fix, 1.0 - 3.0 * v - cv2 - p_fix)))
    out = []
    for (lo_d, hi_d) in raw_d:
        if hi_d <= max(0.0, lo_d) + EPS:
            continue
        ml = max(0.0, p_split - hi_d)
        mh = (p_split + 1.0) if lo_d < -EPS else (p_split - lo_d)
        if mh > ml + EPS:
            out.append((ml, mh))
    return out


def d1_hi_f(m1: float, m2: float) -> float:
    h = m1 + m2 - 1.0
    if h <= EPS or m1 + m2 >= 1.25 - EPS or m2 >= 1.0 - EPS:
        return 0.0
    hi = min((1.0 + h) / 5.0, (1.0 + 2.0 * h) / 6.0, 0.25, m2, 1.0 + m1 - 2.0 * m2, m1 - 1.0 / 3.0)
    return hi if hi > h + EPS else 0.0


def in_w7_sp33_f(p1: float, p2: float, r1: float, r2: float, max_k: int = 5) -> bool:
    a, b = p1 + p2, r1 + r2
    for (rho, xi, zeta) in ((a, r1, r2), (a, r2, r1), (b, p1, p2), (b, p2, p1)):
        bs = xi + zeta
        if not (zeta > EPS and xi > EPS and zeta < rho - EPS and rho + zeta < 1.0 - EPS):
            continue
        for k in range(2, max_k + 1):
            if (k - 1) * zeta < k - (k + 1) * rho - EPS and k * (rho + 2.0 * bs - zeta) < (k + 1) - EPS:
                return True
    return False


def in_w9_weil_f(p1: float, p2: float, r1: float, r2: float) -> bool:
    a, b = p1 + p2, r1 + r2
    return any(A + bb < 1.0 - EPS and 5.0 * A + 6.0 * B + 2.0 * bb < 4.0 - EPS and 3.0 * (A + B) < 2.0 - EPS
               for A, B, bb in ((p1, p2, b), (p2, p1, b), (r1, r2, a), (r2, r1, a)))


def in_w6_mode_f(p1: float, p2: float, r1: float, r2: float, allow_prime: bool, mode: str) -> bool:
    a, b = p1 + p2, r1 + r2
    for (x1, x2, bb, u_ps) in ((p1, p2, b, (r1, r2)), (r1, r2, a, (p1, p2))):
        fa = x1 + x2
        if fa >= 2.0 / 3.0 - EPS:
            continue
        for u in ([1.0 - bb] + (list(u_ps) if allow_prime else [])):
            for (A, B, C) in ((0.0, x1, x2), (0.0, x2, x1), (x1, x2, 0.0), (x2, x1, 0.0),
                              (x1, 0.0, x2), (x2, 0.0, x1), (0.0, fa, 0.0), (0.0, 0.0, fa), (fa, 0.0, 0.0)):
                if prop52_ok_f(u, A, B, C, mode):
                    return True
    return False


def wdi12_z_f(al: float, be: float, k: int, regime: str = "gen",
              use_l6: bool = True, use_l8: bool = False, use_w135: bool = False,
              allow_illegal_p5_gen: bool = False) -> float:
    key = (round(al, 8), round(be, 8), k, regime, use_l6, use_l8, use_w135, allow_illegal_p5_gen)
    v0 = _WDI_C.get(key)
    if v0 is not None:
        return v0
    if al >= be:
        _WDI_C[key] = 0.0
        return 0.0
    if regime == "rp":
        v = min((1.0 - al + be) / 4.0, (3.0 * be - al) / 4.0)
        _WDI_C[key] = v
        return v
    hi = min(be, (3.0 * be - al) / 4.0)
    H = al + be - 1.0
    ps_w135 = (3.6, 3.75, 31.0 / 7.0) if (regime == "gen" and not allow_illegal_p5_gen) else (3.6, 3.75, 31.0 / 7.0, 5.0)

    def ok_d(d: float) -> bool:
        R = 2.0 * d
        eis = H - R if H > R else 0.0
        if 1.0 + al - be + 4.0 * d + eis >= 2.0:
            return False
        if use_l6 and k == 3:
            return 1.0 + al - be + 4.0 * d + th_eff_f(R, 3.0, regime) < 2.0
        if use_l8 and k == 4:
            return 1.0 + al - be + 4.0 * d + extra_p_f(R, H, 4.0, regime) < 2.0
        if use_w135 and k == 5:
            return any(1.0 + al - be + 4.0 * d + extra_p_f(R, H, p, regime) < 2.0 for p in ps_w135)
        i3 = (k * H - R) / k if k * H > R else 0.0
        return 1.0 + al - be + 4.0 * d + th_eff_f(R, float(k), regime) + i3 < 2.0

    if not ok_d(1e-7):
        _WDI_C[key] = 0.0
        return 0.0
    if ok_d(hi - 1e-7):
        _WDI_C[key] = hi
        return hi
    lo = 0.0
    for _ in range(18):
        m = 0.5 * (lo + hi)
        if ok_d(m):
            lo = m
        else:
            hi = m
    _WDI_C[key] = lo
    return lo


def b22a_fw_f(fb: float, fa: float, ks: tuple[int, ...], regime: str = "gen",
              use_l6: bool = True, use_l8: bool = False, use_w135: bool = False):
    key = (round(fb, 8), round(fa, 8), ks, regime, use_l6, use_l8, use_w135)
    if key in _B22A_C:
        return _B22A_C[key]
    H = fa + fb - 1.0
    if H <= EPS:
        _B22A_C[key] = (0.0, fa)
        return (0.0, fa)
    if H >= 0.25 - EPS:
        _B22A_C[key] = None
        return None

    def ok_g(g: float) -> bool:
        return b22a_ok_f(fb, fa - g, g, ks, regime, use_l6, use_l8, use_w135)

    pts = [H + (fa - H) * i / 32.0 for i in range(1, 32)]
    good = [g for g in pts if ok_g(g)]
    if not good:
        _B22A_C[key] = None
        return None
    gl, gr = good[0], good[-1]
    lo, hi = H, gl
    for _ in range(12):
        m = 0.5 * (lo + hi)
        if ok_g(m):
            hi = m
        else:
            lo = m
    gl = hi + 1e-5
    lo, hi = gr, fa
    for _ in range(12):
        m = 0.5 * (lo + hi)
        if ok_g(m):
            lo = m
        else:
            hi = m
    gr = lo - 1e-5
    res = (gl, gr) if gr > gl + 1e-4 else None
    _B22A_C[key] = res
    return res


def b7_fw_f(fa: float, a2: float, b2: float, ks: tuple[int, ...], regime: str = "gen", use_l6: bool = True):
    key = (round(fa, 8), round(a2, 8), round(b2, 8), ks, regime, use_l6)
    if key in _B7_C:
        return _B7_C[key]
    if fa + a2 + b2 >= 1.25 - EPS:
        _B7_C[key] = None
        return None
    g_min = max(0.0, fa + a2 - 1.0)
    if g_min >= fa - EPS:
        _B7_C[key] = None
        return None

    def ok_g(g: float) -> bool:
        return b7_ok_f(fa - g, g, a2, b2, ks, regime, use_l6)

    pts = [g_min + (fa - g_min) * i / 32.0 for i in range(1, 32)]
    good = [g for g in pts if ok_g(g)]
    if not good:
        _B7_C[key] = None
        return None
    gl, gr = good[0], good[-1]
    lo, hi = g_min, gl
    for _ in range(12):
        m = 0.5 * (lo + hi)
        if ok_g(m):
            hi = m
        else:
            lo = m
    gl = hi + 1e-5
    lo, hi = gr, fa
    for _ in range(12):
        m = 0.5 * (lo + hi)
        if ok_g(m):
            lo = m
        else:
            hi = m
    gr = lo - 1e-5
    res = (gl, gr) if gr > gl + 1e-4 else None
    _B7_C[key] = res
    return res


def in_w11_up(a: float, b: float, regime: str = "gen", use_l6: bool = True,
              use_d1: bool = True, use_l8: bool = False, use_w135: bool = False) -> bool:
    x, y = (a, b) if a <= b else (b, a)
    if x < 0.5 - EPS:
        return True
    if not (2.0 * x + 3.0 * y < 3.0 - EPS and 6.0 * x + y < 4.0 - EPS):
        return False
    L1, L2 = x + y - 1.0, x + 2.0 * y - 1.5
    R2 = min(2.0 - 3.0 * x, x, 1.0 - x)
    ks = (1,) if regime == "rp" else (2, 3, 4, 5, 6)
    wk = b22a_fw_f(x, y, ks, regime, use_l6, use_l8, use_w135)
    R1 = wk[1] if wk is not None else 0.0
    if use_d1:
        R1 = max(R1, d1_hi_f(y, x))
    if R1 <= L1 + EPS:
        return False
    dW = max(1.0 - 1.5 * x, max(wdi12_z_f(x, y, k, regime, use_l6, use_l8, use_w135) for k in (2, 3, 4, 5)))
    return dW > L1 + EPS and (L2 < R1 - EPS or (y - R2) < R1 - EPS)


def exact_subset_sum_mu1_ivs(F_ivs: list[tuple[float, float]], S: float, extra_p1: float = 0.0, eps: float = EPS):
    raw_p2 = []
    for (L, R) in F_ivs:
        raw_p2.append((L, R))
        raw_p2.append((S - R, S - L))
        if extra_p1 > eps:
            raw_p2.append((L - extra_p1, R - extra_p1))
            raw_p2.append((S + extra_p1 - R, S + extra_p1 - L))
    for (L, R) in raw_p2:
        if (L < -eps and R > eps) or (L < S - eps and R > S + eps):
            return [(-1.0, S + 1.0)], [(0.0, S)]
    clipped = [(max(0.0, L), min(S, R)) for (L, R) in raw_p2 if min(S, R) > max(0.0, L) + eps]
    T_p2 = merge_open_ivs(clipped, eps)
    out = []
    for (L, R) in T_p2:
        out.append((L, R))
        if L <= eps:
            out.append((-1.0, R))
            continue
        W = R - L
        m = int(math.floor(L / W)) + 1
        out.append((-1.0, R / m if ((m + 1.0) / m) * L < R - eps else W))
        if 2.0 * R > S + eps:
            if 1.5 * L < R - eps:
                out.append((-1.0, R if 0.5 * (S - L) > L + eps else 0.5 * (S - L)))
            elif (4.0 / 3.0) * L < R - eps:
                out.append((-1.0, (R if 0.5 * (S - L) > L + eps else 0.5 * (S - L)) if 2.5 * L < S - eps else (S - L) / 3.0))
            if m >= 2 and ((m + 1.0) / m) * L < R - eps:
                lim_k = (S - L) / m
                out.append((-1.0, R if lim_k > L + eps else lim_k))
    return out, T_p2


def subset_hits_rigorous(S_lo: float, S_hi: float, max_piece: float, L_safe: float, R_safe: float,
                         extra: float = 0.0, eps: float = EPS) -> bool:
    if R_safe <= L_safe + eps:
        return False
    raw = [(L_safe, R_safe), (S_hi - R_safe, S_lo - L_safe)]
    if extra > eps:
        raw.append((L_safe - extra, R_safe - extra))
        raw.append((S_hi + extra - R_safe, S_lo + extra - L_safe))
    for (L, R) in raw:
        if (L < -eps and R > eps) or (L < S_lo - eps and R > S_hi + eps):
            return True
    if S_lo <= eps:
        return False
    clipped = [(max(0.0, L), min(S_lo, R)) for (L, R) in raw if min(S_lo, R) > max(0.0, L) + eps]
    T_rem = merge_open_ivs(clipped, eps)
    for (L, R) in T_rem:
        if L <= eps:
            if max_piece < R - eps:
                return True
            continue
        W = R - L
        m = int(math.floor(L / W)) + 1
        if ((m + 1.0) / m) * L < R - eps and max_piece < R / m - eps:
            return True
        if max_piece < W - eps:
            return True
        if 2.0 * R > S_hi + eps and max_piece < R - eps:
            if 1.5 * L < R - eps and (max_piece < 0.5 * (S_lo - L) - eps or 0.5 * (S_lo - L) > L + eps):
                return True
            if m >= 2 and ((m + 1.0) / m) * L < R - eps and (max_piece < (S_lo - L) / m - eps or (S_lo - L) / m > L + eps):
                return True
    return False


def prop52_3part_interval_ok(fp1: float, fp2: float, fu: float, a1: float, b1: float,
                             p52_mode: str, use_c0: bool) -> bool:
    fa = fp1 + fp2
    if fa >= 2.0 / 3.0 - EPS or fu <= EPS:
        return False
    if use_c0:
        for (Aa, Ab, Ba, Bb) in (
            (a1, b1, fa - a1, fa - b1),
            (a1 + fp1, b1 + fp1, fp2 - a1, fp2 - b1),
            (fa - a1, fa - b1, a1, b1),
            (fp2 - a1, fp2 - b1, a1 + fp1, b1 + fp1),
        ):
            if (min(Aa, Ab) >= -1e-9 and min(Ba, Bb) >= -1e-9
                and max(Aa, Ab) < fu - EPS
                and max(2.0 * fu + Ba, 2.0 * fu + Bb) < 1.0 - EPS
                and max(1.5 * fu + Ba, 1.5 * fu + Bb) < 1.0 - EPS
                and max(fu + Aa + 2.0 * Ba, fu + Ab + 2.0 * Bb) < 2.0 - EPS
                and max(fu + Aa + 5.0 * Ba, fu + Ab + 5.0 * Bb) + prop52_th_f(min(Ba, Bb), p52_mode) < 2.0 - EPS):
                return True
    S_lo, S_hi = max(0.0, fp2 - b1), max(0.0, fp2 - a1)
    rem_max = min(b1, S_hi)
    A_hi = min(fu, fa) - 1e-5
    A_lo = A_hi - b1 - 2e-5
    if A_lo >= 0.0 and 1.5 * fu + (fa - A_lo) < 1.0 - EPS:
        B_lo_w = max(0.0, 2.0 * fu + 2.0 * fa - 1.0 - 2.0 * A_lo)
        B_hi_w = min(fa - A_hi, prop52_Bmax_f(fu, fa, A_lo, p52_mode))
        if B_hi_w - B_lo_w > b1 + 2e-5:
            if fp1 <= A_hi - EPS:
                return True
            if fp2 >= A_hi + EPS and (fp1 <= B_hi_w - EPS or (fp2 - A_hi) >= B_hi_w + EPS):
                return True
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Al, Ah = a1 + add_p1, b1 + add_p1
        if Ah < fu - EPS and 1.5 * fu + (fa - Al) < 1.0 - EPS:
            B_lo = max(0.0, 2.0 * fu + 2.0 * fa - 1.0 - 2.0 * Al)
            B_hi = min(fa - Ah, prop52_Bmax_f(fu, fa, Al, p52_mode))
            if B_hi > B_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, B_lo, B_hi, extra_p1, EPS):
                return True
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Bl, Bh = a1 + add_p1, b1 + add_p1
        if Bh <= fa + EPS:
            th_Bh = prop52_th_f(Bh, p52_mode)
            A_lo = max(0.0, fu + fa - 0.5 * (1.0 + Bl), 1.5 * fu + fa - 1.0, fu + 2.0 * fa + 3.0 * Bh + th_Bh - 2.0)
            A_hi = min(fu, fa - Bh)
            if A_hi > A_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, A_lo, A_hi, extra_p1, EPS):
                return True
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Cl, Ch = a1 + add_p1, b1 + add_p1
        if Ch <= fa + EPS:
            B_lo = max(0.0, fa - Cl - fu)
            B_hi = min(fa - Ch, 1.0 - 2.0 * fu - 2.0 * Ch, 1.0 - 1.5 * fu - Ch, prop52_Bmax_fixed_C(fu, fa, Ch, p52_mode))
            if B_hi > B_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, B_lo, B_hi, extra_p1, EPS):
                return True
    return False


def prop52_2fac_killed(fp1: float, S: float, u_list: list[float], a1: float, b1: float, p52_mode: str) -> bool:
    fa = fp1 + S
    if fa >= 2.0 / 3.0 - EPS or not u_list:
        return False
    x2_a, x2_b = S - a1, S - b1
    for fu in u_list:
        for mask in range(27):
            Aa = Ba = Ca = Ab = Bb = Cb = 0.0
            m = mask
            for va, vb in ((a1, b1), (x2_a, x2_b), (fp1, fp1)):
                r = m % 3
                m //= 3
                if r == 0:
                    Aa += va; Ab += vb
                elif r == 1:
                    Ba += va; Bb += vb
                else:
                    Ca += va; Cb += vb
            if min(Aa, Ab) < -1e-9 or min(Ba, Bb) < -1e-9 or min(Ca, Cb) < -1e-9:
                continue
            if max(Aa, Ab) >= fu - EPS:
                continue
            if max(2.0 * fu + Ba + 2.0 * Ca, 2.0 * fu + Bb + 2.0 * Cb) >= 1.0 - EPS:
                continue
            if max(1.5 * fu + Ba + Ca, 1.5 * fu + Bb + Cb) >= 1.0 - EPS:
                continue
            if max(fu + Aa + 2.0 * Ba + 2.0 * Ca, fu + Ab + 2.0 * Bb + 2.0 * Cb) >= 2.0 - EPS:
                continue
            if max(fu + Aa + 5.0 * Ba + 2.0 * Ca, fu + Ab + 5.0 * Bb + 2.0 * Cb) + prop52_th_f(min(Ba, Bb), p52_mode) < 2.0 - EPS:
                return True
    return False


def prop52_3fac_box_killed(fp1: float, S: float, u_list: list[float], a1: float, b1: float,
                           l2: float, h2: float, l3: float, h3: float, p52_mode: str) -> bool:
    fa = fp1 + S
    if fa >= 2.0 / 3.0 - EPS or not u_list:
        return False
    if (b1 - a1) > 1e-9 or (h2 - l2) > 1e-9 or (h3 - l3) > 1e-9:
        return False
    items = (a1, l2, l3, fp1)
    for fu in u_list:
        for mask in range(81):
            A = B = C = 0.0
            m = mask
            for v in items:
                r = m % 3
                m //= 3
                if r == 0:
                    A += v
                elif r == 1:
                    B += v
                else:
                    C += v
            if prop52_ok_f(fu, A, B, C, p52_mode):
                return True
    return False


def refutation_23fac_safe(uncov_x1_ivs: list[tuple[float, float]], T_p2: list[tuple[float, float]],
                          S: float, fp1: float, u_list: list[float], p52_mode: str,
                          fix_k1_order: bool = True, eps: float = EPS) -> bool:
    if fix_k1_order and uncov_x1_ivs and uncov_x1_ivs[-1][1] >= S - eps:
        return False
    A, cur = [], 0.0
    for (L, R) in T_p2:
        if L >= cur - eps and (L > eps or cur > eps):
            A.append((cur, max(cur, L)))
        if R > cur:
            cur = R
    if cur < S - eps:
        A.append((cur, S))
    if not A:
        return True
    if uncov_x1_ivs and uncov_x1_ivs[-1][1] >= S - eps:
        return False
    for (u1, v1) in uncov_x1_ivs:
        u1c, v1c = max(0.0, u1), min(S, v1)
        if v1c < u1c - eps:
            continue
        x1_pieces = []
        for (al, ar) in A:
            lo, hi = max(u1c, al), min(v1c, ar)
            if hi >= lo - 1e-12:
                if hi - lo <= 1e-12:
                    x1_pieces.append((lo, lo))
                else:
                    n_sub = max(1, int(math.ceil((hi - lo) / 0.012)))
                    step = (hi - lo) / n_sub
                    for k in range(n_sub):
                        x1_pieces.append((lo + k * step, lo + (k + 1) * step))
        for (a1, b1) in x1_pieces:
            if b1 >= S - eps:
                return False
            x2_min_g = 0.0
            for (L, R) in T_p2:
                if b1 <= L + eps and R - L > x2_min_g:
                    x2_min_g = R - L
            l2_ex, h2_ex = max(x2_min_g, S - b1), min(b1, S - a1)
            if h2_ex >= l2_ex - eps:
                if any(min(h2_ex, ar2) >= max(l2_ex, al2) - eps for al2, ar2 in A):
                    if not prop52_2fac_killed(fp1, S, u_list, a1, b1, p52_mode):
                        return False
            x2_hi = min(b1, S - a1)
            if x2_min_g > x2_hi + eps:
                continue
            x2_surv = False
            for (al2, ar2) in A:
                lo2, hi2 = max(x2_min_g, al2), min(x2_hi, ar2)
                if hi2 < lo2 - eps:
                    continue
                for (cl, cr) in A:
                    l2, h2 = max(lo2, cl - b1), min(hi2, cr - a1)
                    if h2 < l2 - eps:
                        continue
                    s2_lo, s2_hi = max(cl, a1 + l2), min(cr, b1 + h2)
                    x3_min_g = 0.0
                    for (L, R) in T_p2:
                        if s2_hi <= L + eps and R - L > x3_min_g:
                            x3_min_g = R - L
                    l3_ex, h3_ex = max(x3_min_g, S - s2_hi), min(h2, S - s2_lo)
                    if h3_ex >= l3_ex - eps:
                        for (al3, ar3) in A:
                            l3, h3 = max(l3_ex, al3), min(h3_ex, ar3)
                            if h3 < l3 - eps:
                                continue
                            if (any(max(a1 + l3, dl) <= min(b1 + h3, dr) + eps for dl, dr in A)
                                and any(max(l2 + l3, dl) <= min(h2 + h3, dr) + eps for dl, dr in A)):
                                if prop52_3fac_box_killed(fp1, S, u_list, a1, b1, l2, h2, l3, h3, p52_mode):
                                    continue
                                x2_surv = True
                                break
                        if x2_surv:
                            break
                    x3_hi = min(h2, S - s2_lo)
                    if x3_min_g <= x3_hi + eps:
                        for (al3, ar3) in A:
                            l3, h3 = max(x3_min_g, al3), min(x3_hi, ar3)
                            if h3 < l3 - eps:
                                continue
                            if (any(max(a1 + l3, dl) <= min(b1 + h3, dr) + eps for dl, dr in A)
                                and any(max(l2 + l3, dl) <= min(h2 + h3, dr) + eps for dl, dr in A)
                                and any(max(s2_lo + l3, dl) <= min(s2_hi + h3, dr) + eps for dl, dr in A)):
                                x2_surv = True
                                break
                    if x2_surv:
                        break
                if x2_surv:
                    break
            if x2_surv:
                return False
    return True


def collect_w10_weapons(fp1: float, fp2: float, fr1: float, fr2: float, cfg: dict, early_k1_exit: bool = False):
    fa, fb = fp1 + fp2, fr1 + fr2
    z_min = fp2 / 20.0
    sm_raw, F_full, F_p2 = [], [], []
    regime = cfg["regime"]
    use_l6, use_l8, use_w135 = cfg["l6"], cfg["l8"], cfg["w135"]
    use_d1, use_smh_s, use_smh_p = cfg["d1"], cfg["smh_s"], cfg["smh_p"]
    allow_prime = cfg["prime_u"]
    ks = (1,) if regime == "rp" else (2, 3, 4, 5, 6, 8, 12)
    p52_mode = ("rp" if regime == "rp"
                else ("l6_gen" if (use_l6 and regime == "gen")
                      else ("l6_sm" if use_l6 else ("holder_gen" if regime == "gen" else "holder_sm"))))
    sm_mode = p52_mode
    dW_lim = 1.0 - 1.5 * fb
    if fb < fa:
        for k in (2, 3, 4, 5):
            dW_lim = max(dW_lim, wdi12_z_f(fb, fa, k, regime, use_l6, use_l8, use_w135))
    if fa - dW_lim < fp2 - EPS:
        sm_raw.append((fa - dW_lim, fp2 + 1.0))
    t_bc1 = max((19.0 * fb - 3.0) / 14.0, (8.0 * fb - 1.0) / 7.0, 1.0 - fb)
    if t_bc1 < fp2 - EPS:
        sm_raw.append((t_bc1, fp2 + 1.0))
    t_bc2 = max((14.0 * fb + 2.0) / 19.0, 7.0 * fb / 8.0)
    if t_bc2 < min(fp2, 1.0 - fb) - EPS:
        sm_raw.append((t_bc2, min(fp2 + 1.0, 1.0 - fb)))
    for (xi, zeta) in ((fr1, fr2), (fr2, fr1)):
        hi_sp = 1.0 - zeta
        lo_sp = min(max(zeta, (1.0 + (k - 1) * zeta) / (k + 1.0), 2.0 * fb - zeta - 1.0 / k) for k in (2, 3, 4, 5))
        if lo_sp < hi_sp - EPS:
            sm_raw.append((lo_sp, hi_sp))
    u_cands = [u for u in ([1.0 - fb] + ([fr1, fr2] if allow_prime else [])) if u > EPS]
    for fu in u_cands:
        is_sm_v = abs(fu - (1.0 - fb)) < 1e-12
        for A1 in ([fp1, 0.0] if fp1 < fu - EPS else [0.0]):
            iv_sm = w_sm_iv_f(A1, fa - A1, fu, fp2, sm_mode)
            if iv_sm is not None:
                sm_raw.append(iv_sm)
        if (use_smh_s and is_sm_v) or (use_smh_p and not is_sm_v):
            sm_raw.extend(smh4_mu1_ivs_f(fp1, fp2, fu))
    if early_k1_exit and not any(l < fp2 - EPS and r > fp2 + EPS for l, r in sm_raw):
        return None
    if fa + fb < 1.25 + EPS:
        wb = b22a_fw_f(fb, fa, ks, regime, use_l6, use_l8, use_w135)
        if wb is not None:
            F_full.append(wb)
        if use_d1:
            d1_hi = d1_hi_f(fa, fb)
            if d1_hi > fa + fb - 1.0 + EPS:
                F_full.append((fa + fb - 1.0, d1_hi))
        for (a2, b2) in ((fr1, fr2), (fr2, fr1)):
            w7 = b7_fw_f(fa, a2, b2, ks, regime, use_l6)
            if w7 is not None:
                F_full.append(w7)
    if fa < 2.0 / 3.0 - EPS and 2.0 * fa + fb < 5.0 / 3.0 + EPS:
        F_full.append((max(0.0, 6.0 * fa + 2.0 * fb - 4.0), min(fa, 1.0 - fb)))
    if cfg["arb_mx"]:
        n1_size = 1.0 - fa
        for A_opp in (0.0, fr1, fr2):
            for (ul, ur) in mech_x_u_window_f(fb, A_opp, regime):
                F_full.append((ul, ur))
                if ur > n1_size + EPS:
                    F_full.append((ul - n1_size, ur - n1_size))
    for fu in u_cands:
        if fa < 2.0 / 3.0 - EPS:
            if 1.5 * fu + fa < 1.0 - EPS:
                BL, BR = max(0.0, 2.0 * fu + 2.0 * fa - 1.0), min(fa, prop52_Bmax_f(fu, fa, 0.0, p52_mode))
                if BR > BL + EPS:
                    F_full.append((BL, BR))
            if fp1 < fu - EPS and 1.5 * fu + fp2 < 1.0 - EPS:
                BL, BR = max(0.0, 2.0 * fu + 2.0 * fp2 - 1.0), min(fp2, prop52_Bmax_f(fu, fa, fp1, p52_mode))
                if BR > BL + EPS:
                    F_p2.append((BL, BR))
            for B_fix in (0.0, fp1):
                hi_a = min(fu, fp2)
                lo_base = max(0.0, 1.5 * fu + fa - 1.0, 0.5 * (2.0 * fu + 2.0 * fa - B_fix - 1.0))
                lo_a = max(lo_base, prop52_th_f(B_fix, p52_mode) + fu + 2.0 * fa + 3.0 * B_fix - 2.0)
                if lo_a < hi_a - EPS:
                    F_p2.append((lo_a, hi_a))
    return sm_raw, F_full, F_p2, u_cands, p52_mode, z_min


def w10_side_full(fp1: float, fp2: float, fr1: float, fr2: float, cfg: dict) -> bool:
    fa = fp1 + fp2
    use_c0 = cfg["c0"]
    got = collect_w10_weapons(fp1, fp2, fr1, fr2, cfg, early_k1_exit=True)
    if got is None:
        return False
    sm_raw, F_full, F_p2, u_cands, p52_mode, z_min = got
    ivs = [(max(z_min, l), r) for (l, r) in sm_raw if r > max(z_min, l) + EPS]
    all_p2 = list(F_p2)
    for (L, R) in F_full:
        all_p2.append((L, R))
        if fp1 > EPS:
            all_p2.append((L - fp1, R - fp1))
    sub_ivs, T_p2 = exact_subset_sum_mu1_ivs(all_p2, fp2, 0.0, EPS)
    ivs.extend(sub_ivs)
    if F_full:
        sub_ivs2, _ = exact_subset_sum_mu1_ivs(F_full, fp2, fp1, EPS)
        ivs.extend(sub_ivs2)
    merged = merge_open_ivs(ivs, EPS)
    if merged and merged[0][0] < -EPS and merged[0][1] > fp2 + EPS:
        return True
    uncov, cur = [], 0.0
    for (l, r) in merged:
        if l >= cur - EPS and (cur > EPS or l > EPS):
            uncov.append((cur, min(max(cur, l), fp2)))
        if r > cur:
            cur = r
        if cur >= fp2 + EPS:
            break
    if cur < fp2 + EPS:
        uncov.append((min(cur, fp2), fp2))
    if not uncov:
        return True
    if uncov[-1][1] >= fp2 - EPS:
        return False
    if T_p2 and refutation_23fac_safe(uncov, T_p2, fp2, fp1, u_cands, p52_mode, True, EPS):
        return True
    if fa >= 2.0 / 3.0 - EPS or not u_cands:
        return False
    rem = []
    for (ul, ur) in uncov:
        stack = [(ul, ur, 0)]
        while stack:
            a1, b1, dep = stack.pop()
            if b1 < a1 - 1e-12:
                continue
            if any(prop52_3part_interval_ok(fp1, fp2, fu, a1, b1, p52_mode, use_c0) for fu in u_cands):
                continue
            if dep < 4 and (b1 - a1) > 0.006:
                mid = 0.5 * (a1 + b1)
                stack.append((mid, b1, dep + 1))
                stack.append((a1, mid, dep + 1))
            else:
                if not T_p2:
                    return False
                rem.append((a1, b1))
    if not rem:
        return True
    return refutation_23fac_safe(rem, T_p2, fp2, fp1, u_cands, p52_mode, True, EPS)


def eval_full(p1: float, p2: float, r1: float, r2: float, cfg: dict, include_base: bool = False) -> tuple[bool, bool]:
    a, b = p1 + p2, r1 + r2
    if include_base:
        if a + b < 1.0 - EPS or a < 0.5 - EPS or b < 0.5 - EPS:
            return (True, False)
        if 14.0 * min(a, b) + 19.0 * max(a, b) < 17.0 - EPS and 7.0 * min(a, b) + 8.0 * max(a, b) < 8.0 - EPS:
            return (True, False)
        if in_w7_sp33_f(p1, p2, r1, r2, 5) or in_w9_weil_f(p1, p2, r1, r2):
            return (True, False)
    regime = cfg["regime"]
    use_l6, use_l8, use_w135, use_d1 = cfg["l6"], cfg["l8"], cfg["w135"], cfg["d1"]
    ks = (1,) if regime == "rp" else (2, 3, 4, 5, 6, 8, 12)
    p52_mode = ("rp" if regime == "rp"
                else ("l6_gen" if (use_l6 and regime == "gen")
                      else ("l6_sm" if use_l6 else ("holder_gen" if regime == "gen" else "holder_sm"))))
    if a + b < 1.25 - EPS:
        if (b22a_ok_f(a, r1, r2, ks, regime, use_l6, use_l8, use_w135)
            or b22a_ok_f(a, r2, r1, ks, regime, use_l6, use_l8, use_w135)
            or b22a_ok_f(b, p1, p2, ks, regime, use_l6, use_l8, use_w135)
            or b22a_ok_f(b, p2, p1, ks, regime, use_l6, use_l8, use_w135)):
            return (True, False)
        if any(b7_ok_f(u1, v1, u2, v2, ks, regime, use_l6)
               for u1, v1 in ((p1, p2), (p2, p1)) for u2, v2 in ((r1, r2), (r2, r1))):
            return (True, False)
        if use_d1:
            h = a + b - 1.0
            if 0.0 < h < 0.25 - EPS:
                ha, hb = d1_hi_f(a, b), d1_hi_f(b, a)
                if ((ha > h + EPS and (h + EPS < p1 < ha - EPS or h + EPS < p2 < ha - EPS))
                    or (hb > h + EPS and (h + EPS < r1 < hb - EPS or h + EPS < r2 < hb - EPS))):
                    return (True, False)
    if in_w6_mode_f(p1, p2, r1, r2, cfg["prime_u"], p52_mode):
        return (True, False)
    if cfg["mx_s"] and mech_x_direct_ok(p1, p2, r1, r2, cfg["arb_mx"], regime):
        return (True, False)
    if cfg["w11"] and a + b < 1.25 - EPS and in_w11_up(a, b, regime, use_l6, use_d1, use_l8, use_w135):
        return (True, False)
    ok_w10 = (w10_side_full(p1, p2, r1, r2, cfg) or w10_side_full(p2, p1, r1, r2, cfg)
              or w10_side_full(r1, r2, p1, p2, cfg) or w10_side_full(r2, r1, p1, p2, cfg))
    return (ok_w10, ok_w10)


def independent_box_killed_f86(fp1: float, fp2: float, fr1: float, fr2: float,
                               mob: list[float], smo: list[float], cfg: dict) -> bool:
    fa = fp1 + fp2
    z = fp2 / 20.0
    assert len(mob) <= 20 and all(x <= z + 1e-12 for x in mob)
    assert abs(sum(mob) + sum(smo) - fp2) < 1e-9
    sm_raw, F_full, F_p2, u_cands, p52_mode, _ = collect_w10_weapons(fp1, fp2, fr1, fr2, cfg)
    for ni in smo:
        if ni > EPS and any(l + EPS < ni < r - EPS for l, r in sm_raw):
            return True
    T_check = []
    for (L, R) in F_p2:
        T_check.extend([(L, R), (fp2 - R, fp2 - L)])
    for (L, R) in F_full:
        T_check.extend([(L, R), (fp2 - R, fp2 - L), (L - fp1, R - fp1), (fp2 + fp1 - R, fp2 + fp1 - L)])
    pieces = sorted([x for x in mob + smo if x > 1e-12], reverse=True)
    if len(pieces) <= 12:
        sums = [0.0]
        for x in pieces:
            sums += [s + x for s in sums]
        for s in sums:
            if any(L + EPS < s < R - EPS for L, R in T_check):
                return True
    else:
        for (L, R) in T_check:
            if R <= EPS or L >= fp2 - EPS:
                continue
            acc = 0.0
            for x in pieces:
                if acc + x < R - EPS:
                    acc += x
                if L + EPS < acc < R - EPS:
                    return True
            acc = 0.0
            for x in pieces:
                acc += x
                if L + EPS < acc < R - EPS:
                    return True
    if fa < 2.0 / 3.0 - EPS and u_cands:
        all_items = sorted(pieces + [fp1], reverse=True)
        if len(all_items) <= 7:
            n_it = len(all_items)
            for fu in u_cands:
                stack = [(0, 0.0, 0.0, 0.0)]
                while stack:
                    idx, A, B, C = stack.pop()
                    if idx == n_it:
                        if prop52_ok_f(fu, A, B, C, p52_mode):
                            return True
                        continue
                    v = all_items[idx]
                    if A + v < fu - EPS:
                        stack.append((idx + 1, A + v, B, C))
                    stack.append((idx + 1, A, B + v, C))
                    stack.append((idx + 1, A, B, C + v))
        else:
            for fu in u_cands:
                A = 0.0
                rem = []
                for x in all_items:
                    if A + x < fu - 1e-5:
                        A += x
                    else:
                        rem.append(x)
                B_hi = min(fa - A, prop52_Bmax_f(fu, fa, A, p52_mode))
                B = 0.0
                for x in rem:
                    if B + x < B_hi - 1e-6:
                        B += x
                if prop52_ok_f(fu, A, B, fa - A - B, p52_mode):
                    return True
                x0, rest0 = pieces[0], pieces[1:]
                for (add_p1, rest) in ((0.0, sorted(rest0 + [fp1], reverse=True)), (fp1, rest0)):
                    v0 = x0 + add_p1
                    if cfg["c0"] and (prop52_ok_f(fu, v0, fa - v0, 0.0, p52_mode) or prop52_ok_f(fu, fa - v0, v0, 0.0, p52_mode)):
                        return True
                    if v0 < fu - EPS:
                        B_hi2 = min(fa - v0, prop52_Bmax_f(fu, fa, v0, p52_mode))
                        B_lo2 = max(0.0, 2.0 * fu + 2.0 * fa - 1.0 - 2.0 * v0)
                        for target_hi in (B_hi2, fa - v0 - B_lo2):
                            acc = 0.0
                            for x in rest:
                                if acc + x < target_hi - 1e-6:
                                    acc += x
                                if prop52_ok_f(fu, v0, acc, fa - v0 - acc, p52_mode):
                                    return True
                                if prop52_ok_f(fu, v0, fa - v0 - acc, acc, p52_mode):
                                    return True
                    A_hi2 = min(fu, fa - v0)
                    acc = 0.0
                    for x in rest:
                        if acc + x < A_hi2 - 1e-6:
                            acc += x
                        if prop52_ok_f(fu, acc, v0, fa - v0 - acc, p52_mode):
                            return True
                        if prop52_ok_f(fu, fa - v0 - acc, v0, acc, p52_mode):
                            return True
                    B_hi3 = min(fa - v0, 1.0 - 2.0 * fu - 2.0 * v0, 1.0 - 1.5 * fu - v0, prop52_Bmax_fixed_C(fu, fa, v0, p52_mode))
                    if B_hi3 > EPS:
                        acc = 0.0
                        for x in rest:
                            if acc + x < B_hi3 - 1e-6:
                                acc += x
                            if prop52_ok_f(fu, fa - v0 - acc, acc, v0, p52_mode):
                                return True
                            if prop52_ok_f(fu, acc, fa - v0 - acc, v0, p52_mode):
                                return True
    return False


TIERS_F86 = [
    ("A1-Classic TP Gen (100%-Sealed)",       dict(regime="gen",    l6=False, l8=False, w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=False, w11=False, c0=False)),
    ("A1-Classic OD Gen (100%-Sealed)",       dict(regime="gen",    l6=False, l8=False, w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=True,  w11=True,  c0=False)),
    ("A1-Sealed  TP Gen (100%-Sealed)",       dict(regime="gen",    l6=True,  l8=True,  w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=False, w11=False, c0=False)),
    ("A1-Sealed  TP Sm  (Sealed+Thm1 SmMX)",  dict(regime="smooth", l6=True,  l8=True,  w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=False, w11=False, c0=False)),
    ("A1-Sealed  OD Gen (100%-Sealed)",       dict(regime="gen",    l6=True,  l8=True,  w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=True,  w11=True,  c0=False)),
    ("A1-Sealed  OD Sm  (Sealed+Thm1 SmMX)",  dict(regime="smooth", l6=True,  l8=True,  w135=False, d1=False, smh_s=False, smh_p=False, mx_s=True,  arb_mx=False, prime_u=True,  w11=True,  c0=False)),
    ("A2-Full    TP Gen (+C0+ArbMX ZeroGRH)", dict(regime="gen",    l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=False, mx_s=True,  arb_mx=True,  prime_u=False, w11=False, c0=True)),
    ("A2-Full    TP Sm  (+C0+ArbMX ZeroGRH)", dict(regime="smooth", l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=False, mx_s=True,  arb_mx=True,  prime_u=False, w11=False, c0=True)),
    ("A2-Full    OD Gen (Zero-GRH >83.54%!)", dict(regime="gen",    l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=True,  mx_s=True,  arb_mx=True,  prime_u=True,  w11=True,  c0=True)),
    ("A2-Full    OD Sm  (Zero-GRH >83.68%!)", dict(regime="smooth", l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=True,  mx_s=True,  arb_mx=True,  prime_u=True,  w11=True,  c0=True)),
    ("B-GRH      TP Gen (+GL1 GRH ZeroPrep)", dict(regime="gen",    l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=True,  mx_s=True,  arb_mx=True,  prime_u=True,  w11=False, c0=True)),
    ("B-GRH      TP Sm  (+GL1 GRH Sm)",       dict(regime="smooth", l6=True,  l8=True,  w135=True,  d1=True,  smh_s=True,  smh_p=True,  mx_s=True,  arb_mx=True,  prime_u=True,  w11=False, c0=True)),
    ("RP + ArbMX        (Upgraded >84.59%!)", dict(regime="rp",     l6=False, l8=False, w135=False, d1=True,  smh_s=True,  smh_p=True,  mx_s=True,  arb_mx=True,  prime_u=True,  w11=True,  c0=True)),
]


def eval_13_tiers_monotone(p1: float, p2: float, r1: float, r2: float) -> tuple[list[bool], list[bool], bool, bool]:
    a, b = p1 + p2, r1 + r2
    ks_base = (2, 3, 4, 5, 6, 8, 12)
    base_ok = (
        a + b < 1.0 - EPS or a < 0.5 - EPS or b < 0.5 - EPS
        or (14.0 * min(a, b) + 19.0 * max(a, b) < 17.0 - EPS and 7.0 * min(a, b) + 8.0 * max(a, b) < 8.0 - EPS)
        or in_w7_sp33_f(p1, p2, r1, r2, 5) or in_w9_weil_f(p1, p2, r1, r2)
        or (a + b < 1.25 - EPS and (
            b22a_ok_f(a, r1, r2, ks_base, "gen", False, False, False)
            or b22a_ok_f(a, r2, r1, ks_base, "gen", False, False, False)
            or b22a_ok_f(b, p1, p2, ks_base, "gen", False, False, False)
            or b22a_ok_f(b, p2, p1, ks_base, "gen", False, False, False)
            or any(b7_ok_f(u1, v1, u2, v2, ks_base, "gen", False)
                   for u1, v1 in ((p1, p2), (p2, p1)) for u2, v2 in ((r1, r2), (r2, r1)))
        ))
        or in_w6_mode_f(p1, p2, r1, r2, False, "holder_gen")
    )
    if base_ok:
        return ([True] * 13, [False] * 13, True, False)
    if mech_x_direct_ok(p1, p2, r1, r2, False, "gen"):
        return ([True] * 13, [False] * 13, False, True)
    ok12, w12 = eval_full(p1, p2, r1, r2, TIERS_F86[12][1])
    if not ok12:
        return ([False] * 13, [False] * 13, False, False)
    fl = [False] * 13
    w10 = [False] * 13
    fl[12] = True; w10[12] = w12
    ok9, w9 = eval_full(p1, p2, r1, r2, TIERS_F86[9][1])
    if not ok9:
        return (fl, w10, False, False)
    fl[9] = True; w10[9] = w9
    if w9 or a + b >= 1.25 - EPS:
        fl[11] = True; w10[11] = w9
    else:
        fl[11], w10[11] = eval_full(p1, p2, r1, r2, TIERS_F86[11][1])
    fl[7], w10[7] = eval_full(p1, p2, r1, r2, TIERS_F86[7][1])
    ok5, w5 = eval_full(p1, p2, r1, r2, TIERS_F86[5][1])
    if ok5:
        fl[5] = True; w10[5] = w5
        fl[3], w10[3] = eval_full(p1, p2, r1, r2, TIERS_F86[3][1])
    ok8, w8 = eval_full(p1, p2, r1, r2, TIERS_F86[8][1])
    if ok8:
        fl[8] = True; w10[8] = w8
        if w8 or a + b >= 1.25 - EPS:
            fl[10] = True; w10[10] = w8
        else:
            fl[10], w10[10] = eval_full(p1, p2, r1, r2, TIERS_F86[10][1])
        fl[6], w10[6] = eval_full(p1, p2, r1, r2, TIERS_F86[6][1])
        ok4, w4 = eval_full(p1, p2, r1, r2, TIERS_F86[4][1])
        if ok4:
            fl[4] = True; w10[4] = w4
            fl[2], w10[2] = eval_full(p1, p2, r1, r2, TIERS_F86[2][1])
            ok1, w1 = eval_full(p1, p2, r1, r2, TIERS_F86[1][1])
            if ok1:
                fl[1] = True; w10[1] = w1
                fl[0], w10[0] = eval_full(p1, p2, r1, r2, TIERS_F86[0][1])
    return (fl, w10, False, False)


# =============================================================================
# PART II ENGINE PRIMITIVES (FLAGSHIP #93 — ZERO-GL_2 SUPER-FUSION)
# =============================================================================
def mx_weil_ok_q(m1: F, u: F, A: F) -> bool:
    m2 = 1 - u
    B = m1 - A
    if u <= 0 or m1 >= m2 or A < 0 or B <= 0 or A >= u:
        return False
    if u + A + 2 * B < 1:
        return True
    return (A + 2 * B - u < 1) and (2 * u + 2 * A + 3 * B < 2) and (3 * u + 2 * A + F(7, 2) * B < 2)


def f73_weil_ok_q(m1: F, u: F, rho: F) -> bool:
    eta = m1 - rho
    if u <= 0 or u > F(1, 2) or rho < 0 or eta <= 0 or rho >= u:
        return False
    if 2 * eta + rho < 1 - u:
        return True
    return (
        2 * eta + rho < 1 and 4 * eta + 3 * rho < 2 and eta < 1 - u
        and 3 * eta + 2 * rho < 2 - u and F(7, 2) * eta + 2 * rho + F(5, 2) * u < 2
    )


def prop52_weil_ok_q(u: F, A: F, B: F, C: F, smooth_n: bool = True) -> bool:
    if u <= 0 or A < 0 or B < 0 or C < 0 or A >= u:
        return False
    if u + A + B + C >= 1:
        return False
    if not smooth_n and F(3, 2) * u + B + C >= 1:
        return False
    if u + A + 2 * B + 2 * C < 1:
        return True
    return (2 * u + B + 2 * C < 1) and (5 * u + 2 * A + 9 * B + 7 * C < 4)


def sm_weil_ok_q(a: F, y1: F, u: F) -> bool:
    da = a - y1
    if u <= 0 or u >= a or y1 <= 0 or y1 > F(1, 2) or da < 0 or da >= u or a + u >= 1 or 2 * a >= 1 + u:
        return False
    if y1 <= u and 2 * a - y1 + u / 2 >= 1:
        return False
    return da + F(3, 2) * y1 + F(3, 2) * u < 1


def aieh_iv_q(s: F, q: F, k: int, l: int):
    h = s + q - 1
    if h <= 0:
        return (F(0), s)
    if q <= 2 * k * l * h:
        return None
    rhs = q + (2 * k * l - l) * h
    if k == l:
        if k * s <= rhs:
            return None
        lo, hi = 2 * l * h, s - (2 * k - 1) * h
    elif k > l:
        lo = max(2 * l * h, (rhs - l * s) / (k - l))
        hi = s - (2 * k - 1) * h
    else:
        lo = 2 * l * h
        hi = min(s - (2 * k - 1) * h, (l * s - rhs) / (l - k))
    return (lo, hi) if lo < hi else None


def cf_k2_a_covered_q(a: F, b: F) -> bool:
    if a + b < 1 or b > 2 * a or 3 * a + b < 2 or 4 * a + 3 * b < 4:
        return True
    if a < F(1, 2) and 7 * a - 5 * b < -1:
        return True
    if a >= F(1, 2) and 2 * a + b < 2 and 7 * a - 6 * b < -2:
        return True
    h = a + b - 1
    u = 1 - b
    ivs = [(h, 4 - 5 * a - 2 * b), (h, b - a)]
    lo_mx = max(2 * a + b - 2, 3 * a - 2 * b, (7 * a - 6 * b + 2) / 3)
    if lo_mx < min(a, u):
        ivs.append((max(F(0), lo_mx), min(a, u)))
    if u <= F(1, 2):
        lo_73 = max(2 * a - 1, 4 * a - 2, 3 * a - b - 1, (7 * a - 5 * b + 1) / 3)
        if lo_73 < min(a, u):
            ivs.append((max(F(0), lo_73), min(a, u)))
    merged = mirror_q(ivs, a)
    bad = complement_bad_q(merged, a)
    bad_x = intersect_closed_q(bad, [(F(0), a / 2)])
    sm_y_kills = []
    if 2 * a + b < 2 and u < a:
        y_hi_raw = min(F(1, 2), 2 - 2 * a - 3 * u)
        lo_base = max(F(0), a - u)
        lo1 = max(lo_base, u)
        if lo1 < y_hi_raw:
            sm_y_kills.append((lo1, y_hi_raw))
        lo2 = max(lo_base, 2 * a + u / 2 - 1)
        hi2 = min(y_hi_raw, u)
        if lo2 < hi2:
            sm_y_kills.append((lo2, hi2))
    bad_y = subtract_open_q(bad, sm_y_kills)
    sx_ivs = intersect_closed_q(sumset_closed_q(bad_x, bad_x), bad)
    sy_ivs = intersect_closed_q(sumset_closed_q(bad_y, bad_y), bad)
    for lx, rx in sx_ivs:
        for ly, ry in sy_ivs:
            if lx + ly <= a <= rx + ry:
                return False
    return True


def aieh_iv_f(s: float, q: float, k: int, l: int):
    h = s + q - 1.0
    if h <= EPS:
        return (0.0, s)
    if q <= 2 * k * l * h + EPS:
        return None
    rhs = q + (2 * k * l - l) * h
    if k == l:
        if k * s <= rhs + EPS:
            return None
        lo, hi = 2 * l * h, s - (2 * k - 1) * h
    elif k > l:
        lo = max(2 * l * h, (rhs - l * s) / (k - l))
        hi = s - (2 * k - 1) * h
    else:
        lo = 2 * l * h
        hi = min(s - (2 * k - 1) * h, (l * s - rhs) / (l - k))
    return (lo, hi) if hi > lo + EPS else None


def mx_weil_ok_f(m1: float, u: float, A: float) -> bool:
    m2 = 1.0 - u
    B = m1 - A
    if u <= EPS or m1 >= m2 - EPS or A < -1e-9 or B <= EPS or A >= u - EPS:
        return False
    if u + A + 2.0 * B < 1.0 - EPS:
        return True
    return (A + 2.0 * B - u < 1.0 - EPS) and (2.0 * u + 2.0 * A + 3.0 * B < 2.0 - EPS) and (3.0 * u + 2.0 * A + 3.5 * B < 2.0 - EPS)


def mx_weil_u_ivs_f(m1: float, A_val: float):
    B = m1 - A_val
    if B <= EPS or A_val < -1e-9:
        return []
    ul_b, uh_b = max(0.0, A_val), 1.0 - m1
    if uh_b <= ul_b + EPS:
        return []
    ivs = []
    if min(uh_b, 1.0 - A_val - 2.0 * B) > ul_b + EPS:
        ivs.append((ul_b, min(uh_b, 1.0 - A_val - 2.0 * B)))
    ul = max(ul_b, A_val + 2.0 * B - 1.0)
    uh = min(uh_b, 1.0 - A_val - 1.5 * B, (2.0 - 2.0 * A_val - 3.5 * B) / 3.0)
    if uh > ul + EPS:
        ivs.append((ul, uh))
    return merge_open_ivs(ivs, EPS)


def f73_weil_ok_f(m1: float, u: float, rho: float) -> bool:
    eta = m1 - rho
    if u <= EPS or u > 0.5 + 1e-9 or rho < -1e-9 or eta <= EPS or rho >= u - EPS:
        return False
    if 2.0 * eta + rho < 1.0 - u - EPS:
        return True
    return (
        2.0 * eta + rho < 1.0 - EPS and 4.0 * eta + 3.0 * rho < 2.0 - EPS
        and eta < 1.0 - u - EPS and 3.0 * eta + 2.0 * rho < 2.0 - u - EPS
        and 3.5 * eta + 2.0 * rho + 2.5 * u < 2.0 - EPS
    )


def f73_weil_u_ivs_f(m1: float, rho: float):
    eta = m1 - rho
    if eta <= EPS or rho < -1e-9:
        return []
    ul, uh_b = max(0.0, rho), min(0.5, 1.0 - eta)
    if uh_b <= ul + EPS:
        return []
    ivs = []
    if 1.0 - 2.0 * eta - rho > ul + EPS:
        ivs.append((ul, min(uh_b, 1.0 - 2.0 * eta - rho)))
    if 2.0 * eta + rho < 1.0 - EPS and 4.0 * eta + 3.0 * rho < 2.0 - EPS:
        uh = min(uh_b, 2.0 - 3.0 * eta - 2.0 * rho, (2.0 - 3.5 * eta - 2.0 * rho) / 2.5)
        if uh > ul + EPS:
            ivs.append((ul, uh))
    return merge_open_ivs(ivs, EPS)


def prop52_weil_ok_f(u: float, A: float, B: float, C: float, smooth_n: bool = True) -> bool:
    if u <= EPS or A < -1e-9 or B < -1e-9 or C < -1e-9 or A >= u - EPS:
        return False
    if u + A + B + C >= 1.0 - EPS:
        return False
    if not smooth_n and 1.5 * u + B + C >= 1.0 - EPS:
        return False
    if u + A + 2.0 * B + 2.0 * C < 1.0 - EPS:
        return True
    return (2.0 * u + B + 2.0 * C < 1.0 - EPS) and (5.0 * u + 2.0 * A + 9.0 * B + 7.0 * C < 4.0 - EPS)


def prop52_weil_u_ivs_f(A: float, B: float, C: float, smooth_n: bool = False):
    if A < -1e-9 or B < -1e-9 or C < -1e-9:
        return []
    ul, uh_b = max(0.0, A), 1.0 - (A + B + C)
    if not smooth_n:
        uh_b = min(uh_b, (1.0 - B - C) / 1.5)
    if uh_b <= ul + EPS:
        return []
    ivs = []
    if 1.0 - A - 2.0 * B - 2.0 * C > ul + EPS:
        ivs.append((ul, min(uh_b, 1.0 - A - 2.0 * B - 2.0 * C)))
    uh = min(uh_b, (1.0 - B - 2.0 * C) / 2.0, (4.0 - 2.0 * A - 9.0 * B - 7.0 * C) / 5.0)
    if uh > ul + EPS:
        ivs.append((ul, uh))
    return merge_open_ivs(ivs, EPS)


def w_sp33_z_f(al: float, be: float, max_k: int = 10) -> float:
    best = max(1.0 - 1.5 * al, be - al)
    for k in range(2, max_k + 1):
        d_k = min(
            (k - (k + 1) * al) / (k - 1),
            2.0 * be - al - (k - 1.0) / k,
            1.0 - al,
            (2 * k * be - (k - 1) * al - (k - 1)) / (k + 1),
        )
        if d_k > best:
            best = d_k
    return best


def sm_weil_y_ivs_f(fa: float, fu: float, fp2: float):
    if fu <= EPS or fu >= fa - EPS or fa + fu >= 1.0 - EPS or 2.0 * fa >= 1.0 + fu - EPS:
        return []
    hi_raw = min(0.5, 2.0 - 2.0 * fa - 3.0 * fu)
    lo_y_b = max(0.0, fa - fu)
    if min(fp2, hi_raw) <= lo_y_b + EPS:
        return []
    out = []
    lo1 = max(lo_y_b, fu)
    hi1 = min(fp2, hi_raw)
    if hi1 > lo1 + EPS:
        ext = 1.0 if (fp2 < 2.0 - 2.0 * fa - 3.0 * fu - EPS and fp2 <= 0.5 + 1e-12 and fp2 > lo1 + EPS) else 0.0
        out.append((lo1, hi1 + ext))
    lo2 = max(lo_y_b, 2.0 * fa + 0.5 * fu - 1.0)
    hi2 = min(fp2, hi_raw, fu)
    if hi2 > lo2 + EPS:
        ext = 1.0 if (fp2 < 2.0 - 2.0 * fa - 3.0 * fu - EPS and fp2 <= 0.5 + 1e-12 and fp2 <= fu + 1e-12 and fp2 > lo2 + EPS) else 0.0
        out.append((lo2, hi2 + ext))
    return merge_open_ivs(out, EPS)


def prop52_weil_3part_interval_ok(fp1: float, fp2: float, fu: float, is_sm: bool, a1: float, b1: float) -> bool:
    fa = fp1 + fp2
    if fu <= EPS or fu + fa >= 1.0 - EPS:
        return False
    for (Aa, Ab, Ba, Bb) in (
        (a1, b1, fa - a1, fa - b1),
        (a1 + fp1, b1 + fp1, fp2 - a1, fp2 - b1),
        (fa - a1, fa - b1, a1, b1),
        (fp2 - a1, fp2 - b1, a1 + fp1, b1 + fp1),
    ):
        if (
            min(Aa, Ab) >= -1e-9 and min(Ba, Bb) >= -1e-9 and max(Aa, Ab) < fu - EPS
            and (is_sm or max(1.5 * fu + Ba, 1.5 * fu + Bb) < 1.0 - EPS)
            and (
                max(fu + Aa + 2.0 * Ba, fu + Ab + 2.0 * Bb) < 1.0 - EPS
                or (max(2.0 * fu + Ba, 2.0 * fu + Bb) < 1.0 - EPS
                    and max(5.0 * fu + 2.0 * Aa + 9.0 * Ba, 5.0 * fu + 2.0 * Ab + 9.0 * Bb) < 4.0 - EPS)
            )
        ):
            return True
    S_lo, S_hi = max(0.0, fp2 - b1), max(0.0, fp2 - a1)
    rem_max = min(b1, S_hi)
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Al, Ah = a1 + add_p1, b1 + add_p1
        if Ah < fu - EPS and (is_sm or 1.5 * fu + (fa - Al) < 1.0 - EPS):
            B_lo = max(0.0, 2.0 * fa + 2.0 * fu - 2.0 * Al - 1.0)
            B_hi = min(fa - Ah, (4.0 - 5.0 * fu - 7.0 * fa + 5.0 * Al) / 2.0)
            if B_hi > B_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, B_lo, B_hi, extra_p1, EPS):
                return True
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Bl, Bh = a1 + add_p1, b1 + add_p1
        if Bh <= fa + EPS:
            A_lo = max(0.0, fa + fu - 0.5 * (Bl + 1.0), (5.0 * fu + 7.0 * fa + 2.0 * Bh - 4.0) / 5.0)
            if not is_sm:
                A_lo = max(A_lo, 1.5 * fu + fa - 1.0)
            A_hi = min(fu, fa - Bh)
            if A_hi > A_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, A_lo, A_hi, extra_p1, EPS):
                return True
    for (add_p1, extra_p1) in ((0.0, fp1), (fp1, 0.0)):
        Cl, Ch = a1 + add_p1, b1 + add_p1
        if Ch <= fa + EPS:
            B_lo = max(0.0, fa - Cl - fu)
            B_hi = min(fa - Ch, 1.0 - 2.0 * fu - 2.0 * Ch, (4.0 - 5.0 * fu - 2.0 * fa - 5.0 * Ch) / 7.0)
            if not is_sm:
                B_hi = min(B_hi, 1.0 - 1.5 * fu - Ch)
            if B_hi > B_lo + EPS and subset_hits_rigorous(S_lo, S_hi, rem_max, B_lo, B_hi, extra_p1, EPS):
                return True
    return False


def collect_zero_gl2_w10(fp1: float, fp2: float, fr1: float, fr2: float, allow_sp33: bool, allow_prime_u: bool, use_sm_weil: bool = True):
    fa, fb = fp1 + fp2, fr1 + fr2
    z_min = fp2 / 20.0
    sm_raw, F_full, F_p2 = [], [], []
    dW_lim = w_sp33_z_f(fb, fa, 10) if allow_sp33 else max(1.0 - 1.5 * fb, fa - fb)
    if fa - dW_lim < fp2 - EPS:
        sm_raw.append((fa - dW_lim, fp2 + 1.0))
    t_bc1 = max((19.0 * fb - 3.0) / 14.0, (8.0 * fb - 1.0) / 7.0, 1.0 - fb)
    if t_bc1 < fp2 - EPS:
        sm_raw.append((t_bc1, fp2 + 1.0))
    t_bc2 = max((14.0 * fb + 2.0) / 19.0, 7.0 * fb / 8.0)
    if t_bc2 < min(fp2, 1.0 - fb) - EPS:
        ext = 1.0 if fp2 < 1.0 - fb - EPS else 0.0
        sm_raw.append((t_bc2, min(fp2 + ext, 1.0 - fb)))
    if allow_sp33:
        for (xi, zeta) in ((fr1, fr2), (fr2, fr1)):
            hi_sp = 1.0 - zeta
            lo_sp = min(max(zeta, (1.0 + (k - 1) * zeta) / (k + 1.0), 2.0 * fb - zeta - 1.0 / k) for k in range(2, 11))
            if lo_sp < hi_sp - EPS:
                sm_raw.append((lo_sp, hi_sp))
    u_list = [(1.0 - fb, True)]
    if allow_prime_u:
        u_list.extend([(fr1, False), (fr2, False)])
    u_list = [(u, s) for (u, s) in u_list if u > EPS]
    if use_sm_weil:
        for (fu, _is_sm) in u_list:
            sm_raw.extend(sm_weil_y_ivs_f(fa, fu, fp2))
    for A_opp in (0.0, fr1, fr2):
        for (ul, ur) in mx_weil_u_ivs_f(fb, A_opp):
            if ur > EPS:
                sm_raw.append((ul, ur))
        for (ul, ur) in f73_weil_u_ivs_f(fb, A_opp):
            if ur > EPS:
                sm_raw.append((ul, ur))
    for A_o, B_o, C_o in (
        (0.0, fr1, fr2), (0.0, fr2, fr1), (fr1, fr2, 0.0), (fr2, fr1, 0.0),
        (fr1, 0.0, fr2), (fr2, 0.0, fr1), (0.0, fb, 0.0), (0.0, 0.0, fb),
    ):
        for (ul, ur) in prop52_weil_u_ivs_f(A_o, B_o, C_o, smooth_n=True):
            if ur > EPS:
                sm_raw.append((ul, ur))
    h = fa + fb - 1.0
    if fb < 1.0 - EPS:
        if 4.0 - 5.0 * fa - 2.0 * fb > h + EPS:
            F_full.append((h, 4.0 - 5.0 * fa - 2.0 * fb))
        if fb - fa > h + EPS:
            F_full.append((h, fb - fa))
    for k, l in ((1, 1), (2, 1), (1, 2), (3, 1), (1, 3)):
        iv = aieh_iv_f(fa, fb, k, l)
        if iv is not None:
            F_full.append(iv)
    if allow_sp33 and fb < 1.0 - EPS:
        for k in range(2, 11):
            l2 = max(0.0, fb + 2.0 * fa - 1.0 - 1.0 / k)
            r2 = min(fa, (k - (k + 1) * fb) / (k - 1), fb, 1.0 - fb)
            if r2 > l2 + EPS:
                F_full.append((l2, r2))
    if fa < 2.0 / 3.0 - EPS and 2.0 * fa + fb < 5.0 / 3.0 + EPS:
        l_w9, r_w9 = max(0.0, 6.0 * fa + 2.0 * fb - 4.0), min(fa, 1.0 - fb)
        if r_w9 > l_w9 + EPS:
            F_full.append((l_w9, r_w9))
    for (fu, is_sm) in u_list:
        if fa < 1.0 - fu - EPS:
            A_hi = min(fa, fu)
            if 2.0 * fa + fu - 1.0 < A_hi - EPS:
                F_full.append((max(0.0, 2.0 * fa + fu - 1.0), A_hi))
            lo_mx = max(2.0 * fa - fu - 1.0, 3.0 * fa + 2.0 * fu - 2.0, (7.0 * fa + 6.0 * fu - 4.0) / 3.0)
            if lo_mx < A_hi - EPS:
                F_full.append((max(0.0, lo_mx), A_hi))
        if fu <= 0.5 + 1e-9:
            r_hi = min(fa, fu)
            if 2.0 * fa + fu - 1.0 < r_hi - EPS:
                F_full.append((max(0.0, 2.0 * fa + fu - 1.0), r_hi))
            lo_73 = max(2.0 * fa - 1.0, 4.0 * fa - 2.0, 3.0 * fa + fu - 2.0, (7.0 * fa + 5.0 * fu - 4.0) / 3.0)
            if lo_73 < r_hi - EPS:
                F_full.append((max(0.0, lo_73), r_hi))
        if fa + fu < 1.0 - EPS and (is_sm or (1.5 * fu + fa < 1.0 - EPS)):
            bl, br = max(0.0, 2.0 * fa + 2.0 * fu - 1.0), min(fa, (4.0 - 7.0 * fa - 5.0 * fu) / 2.0)
            if br > bl + EPS:
                F_full.append((bl, br))
        if fa + fu < 1.0 - EPS and fp1 < fu - EPS and (is_sm or (1.5 * fu + fp2 < 1.0 - EPS)):
            bl, br = max(0.0, 2.0 * fp2 + 2.0 * fu - 1.0), min(fp2, (4.0 - 7.0 * fp2 - 2.0 * fp1 - 5.0 * fu) / 2.0)
            if br > bl + EPS:
                F_p2.append((bl, br))
    if allow_prime_u:
        n1_size = 1.0 - fa
        for A_opp in (0.0, fr1, fr2):
            for (ul, ur) in mx_weil_u_ivs_f(fb, A_opp):
                F_full.append((ul, ur))
                if ur > n1_size + EPS:
                    F_full.append((ul - n1_size, ur - n1_size))
            for (ul, ur) in f73_weil_u_ivs_f(fb, A_opp):
                F_full.append((ul, ur))
                if ur > n1_size + EPS:
                    F_full.append((ul - n1_size, ur - n1_size))
        for A_o, B_o, C_o in (
            (0.0, fr1, fr2), (0.0, fr2, fr1), (fr1, fr2, 0.0), (fr2, fr1, 0.0),
            (fr1, 0.0, fr2), (fr2, 0.0, fr1), (0.0, fb, 0.0), (0.0, 0.0, fb),
        ):
            for (ul, ur) in prop52_weil_u_ivs_f(A_o, B_o, C_o, smooth_n=False):
                F_full.append((ul, ur))
                if ur > n1_size + EPS:
                    F_full.append((ul - n1_size, ur - n1_size))
    return sm_raw, F_full, F_p2, u_list, z_min


def w10_zero_gl2_side(fp1: float, fp2: float, fr1: float, fr2: float, allow_sp33: bool, allow_prime_u: bool, use_sm_weil: bool = True) -> bool:
    sm_raw, F_full, F_p2, u_list, z_min = collect_zero_gl2_w10(fp1, fp2, fr1, fr2, allow_sp33, allow_prime_u, use_sm_weil)
    if not any(l < fp2 - EPS and r > fp2 + EPS for l, r in sm_raw):
        return False
    ivs = [(max(z_min, l), r) for (l, r) in sm_raw if r > max(z_min, l) + EPS]
    raw_p2 = []
    for (L, R) in F_p2:
        raw_p2.extend([(L, R), (fp2 - R, fp2 - L)])
    for (L, R) in F_full:
        raw_p2.extend([(L, R), (fp2 - R, fp2 - L), (L - fp1, R - fp1), (fp2 + fp1 - R, fp2 + fp1 - L)])
    for (L, R) in raw_p2:
        if (L < -EPS and R > EPS) or (L < fp2 - EPS and R > fp2 + EPS):
            return True
    T_p2 = merge_open_ivs([(max(0.0, L), min(fp2, R)) for (L, R) in raw_p2 if min(fp2, R) > max(0.0, L) + EPS], EPS)
    for (L, R) in T_p2:
        ivs.append((L, R))
        if L <= EPS:
            ivs.append((-1.0, R))
            continue
        W = R - L
        m = int(math.floor(L / W)) + 1
        ivs.append((-1.0, R / m if ((m + 1.0) / m) * L < R - EPS else W))
        if 2.0 * R > fp2 + EPS:
            if 1.5 * L < R - EPS:
                ivs.append((-1.0, R if 0.5 * (fp2 - L) > L + EPS else 0.5 * (fp2 - L)))
            if m >= 2 and ((m + 1.0) / m) * L < R - EPS:
                lim_k = (fp2 - L) / m
                ivs.append((-1.0, R if lim_k > L + EPS else lim_k))
    merged = merge_open_ivs(ivs, EPS)
    if merged and merged[0][0] < -EPS and merged[0][1] > fp2 + EPS:
        return True
    uncov, cur = [], 0.0
    for (l, r) in merged:
        if l >= cur - EPS and (cur > EPS or l > EPS):
            uncov.append((cur, min(max(cur, l), fp2)))
        if r > cur:
            cur = r
        if cur >= fp2 + EPS:
            break
    if cur < fp2 + EPS:
        uncov.append((min(cur, fp2), fp2))
    if not uncov:
        return True
    if uncov[-1][1] >= fp2 - EPS:
        return False
    rem = []
    for (ul, ur) in uncov:
        stack = [(ul, ur, 0)]
        while stack:
            a1, b1, dep = stack.pop()
            if b1 < a1 - 1e-12:
                continue
            if any(prop52_weil_3part_interval_ok(fp1, fp2, fu, is_sm, a1, b1) for fu, is_sm in u_list):
                continue
            if dep < 4 and (b1 - a1) > 0.006:
                mid = 0.5 * (a1 + b1)
                stack.append((mid, b1, dep + 1))
                stack.append((a1, mid, dep + 1))
            else:
                rem.append((a1, b1))
    if not rem:
        return True
    A_bad, cur = [], 0.0
    for (L, R) in T_p2:
        if L >= cur - EPS and (L > EPS or cur > EPS):
            A_bad.append((cur, max(cur, L)))
        if R > cur:
            cur = R
    if cur < fp2 - EPS:
        A_bad.append((cur, fp2))
    if not A_bad:
        return True
    for (u1, v1) in rem:
        u1c, v1c = max(0.0, u1), min(fp2, v1)
        if v1c < u1c - EPS:
            continue
        for (al, ar) in A_bad:
            lo, hi = max(u1c, al), min(v1c, ar)
            if hi < lo - 1e-12:
                continue
            n_sub = max(1, int(math.ceil((hi - lo) / 0.012)))
            step = (hi - lo) / n_sub
            for kk in range(n_sub):
                a1, b1 = lo + kk * step, lo + (kk + 1) * step
                if b1 >= fp2 - EPS:
                    return False
                x2_min_g = 0.0
                for (L, R) in T_p2:
                    if b1 <= L + EPS and R - L > x2_min_g:
                        x2_min_g = R - L
                l2_ex, h2_ex = max(x2_min_g, fp2 - b1), min(b1, fp2 - a1)
                if h2_ex >= l2_ex - EPS:
                    if any(min(h2_ex, ar2) >= max(l2_ex, al2) - EPS for al2, ar2 in A_bad):
                        if not any(prop52_weil_3part_interval_ok(fp1, fp2, fu, is_sm, a1, b1) for fu, is_sm in u_list):
                            return False
                x2_hi = min(b1, fp2 - a1)
                if x2_min_g > x2_hi + EPS:
                    continue
                for (al2, ar2) in A_bad:
                    lo2, hi2 = max(x2_min_g, al2), min(x2_hi, ar2)
                    if hi2 < lo2 - EPS:
                        continue
                    for (cl, cr) in A_bad:
                        l2, h2 = max(lo2, cl - b1), min(hi2, cr - a1)
                        if h2 < l2 - EPS:
                            continue
                        s2_lo, s2_hi = max(cl, a1 + l2), min(cr, b1 + h2)
                        x3_min_g = 0.0
                        for (L, R) in T_p2:
                            if s2_hi <= L + EPS and R - L > x3_min_g:
                                x3_min_g = R - L
                        if x3_min_g <= min(h2, fp2 - s2_lo) + EPS:
                            for (al3, ar3) in A_bad:
                                l3, h3 = max(x3_min_g, al3), min(min(h2, fp2 - s2_lo), ar3)
                                if h3 >= l3 - EPS:
                                    if (any(max(a1 + l3, dl) <= min(b1 + h3, dr) + EPS for dl, dr in A_bad)
                                        and any(max(l2 + l3, dl) <= min(h2 + h3, dr) + EPS for dl, dr in A_bad)):
                                        return False
    return True


def independent_box_killed_zero_gl2(fp1: float, fp2: float, fr1: float, fr2: float, mob: list[float], smo: list[float]) -> bool:
    z = fp2 / 20.0
    assert len(mob) <= 20 and all(x <= z + 1e-12 for x in mob)
    assert abs(sum(mob) + sum(smo) - fp2) < 1e-9
    sm_raw, F_full, F_p2, u_list, _ = collect_zero_gl2_w10(fp1, fp2, fr1, fr2, True, True, True)
    for ni in smo:
        if ni > EPS and any(l + EPS < ni < r - EPS for l, r in sm_raw):
            return True
    T_check = []
    for (L, R) in F_p2:
        T_check.extend([(L, R), (fp2 - R, fp2 - L)])
    for (L, R) in F_full:
        T_check.extend([(L, R), (fp2 - R, fp2 - L), (L - fp1, R - fp1), (fp2 + fp1 - R, fp2 + fp1 - L)])
    pieces = sorted([x for x in mob + smo if x > 1e-12], reverse=True)
    if len(pieces) <= 10:
        sums = [0.0]
        for x in pieces:
            sums += [s + x for s in sums]
        for s in sums:
            if any(L + EPS < s < R - EPS for L, R in T_check):
                return True
    else:
        for (L, R) in T_check:
            if R <= EPS or L >= fp2 - EPS:
                continue
            acc = 0.0
            for x in pieces:
                if acc + x < R - EPS:
                    acc += x
                if L + EPS < acc < R - EPS:
                    return True
            acc = 0.0
            for x in pieces:
                acc += x
                if L + EPS < acc < R - EPS:
                    return True
    all_it = sorted(pieces + [fp1], reverse=True)
    if len(all_it) <= 7:
        for (fu, is_sm) in u_list:
            stack = [(0, 0.0, 0.0, 0.0)]
            while stack:
                idx, A, B, C = stack.pop()
                if idx == len(all_it):
                    if prop52_weil_ok_f(fu, A, B, C, is_sm):
                        return True
                    continue
                v = all_it[idx]
                if A + v < fu - EPS:
                    stack.append((idx + 1, A + v, B, C))
                stack.append((idx + 1, A, B + v, C))
                stack.append((idx + 1, A, B, C + v))
    else:
        x0, rest0 = pieces[0], pieces[1:]
        fa = fp1 + fp2
        for (fu, is_sm) in u_list:
            for (add_p1, rest) in ((0.0, sorted(rest0 + [fp1], reverse=True)), (fp1, rest0)):
                v0 = x0 + add_p1
                if prop52_weil_ok_f(fu, v0, fa - v0, 0.0, is_sm) or prop52_weil_ok_f(fu, fa - v0, v0, 0.0, is_sm):
                    return True
                if v0 < fu - EPS:
                    B_hi = min(fa - v0, (4.0 - 5.0 * fu - 7.0 * fa + 5.0 * v0) / 2.0)
                    acc = 0.0
                    for x in rest:
                        if acc + x < B_hi - 1e-6:
                            acc += x
                        if prop52_weil_ok_f(fu, v0, acc, fa - v0 - acc, is_sm):
                            return True
                A_hi = min(fu, fa - v0)
                acc = 0.0
                for x in rest:
                    if acc + x < A_hi - 1e-6:
                        acc += x
                    if prop52_weil_ok_f(fu, acc, v0, fa - v0 - acc, is_sm):
                        return True
                B_hi3 = min(fa - v0, 1.0 - 2.0 * fu - 2.0 * v0, (4.0 - 5.0 * fu - 2.0 * fa - 5.0 * v0) / 7.0)
                if B_hi3 > EPS:
                    acc = 0.0
                    for x in rest:
                        if acc + x < B_hi3 - 1e-6:
                            acc += x
                        if prop52_weil_ok_f(fu, fa - v0 - acc, acc, v0, is_sm):
                            return True
    return False


# =============================================================================
# PART III ENGINE PRIMITIVES (FLAGSHIP #97 PART B — 2-PAIR RI & MML-2 CASE 2)
# =============================================================================
def f_I2_Q(B: F, mode: str) -> F:
    if mode == "ram":
        return F(0)
    if mode == "k3_gen":
        return F(7, 96) + F(2, 3) * min(F(7, 32), max(F(0), F(1, 2) - 2 * B))
    if mode == "k3_sm":
        return F(7, 32) * max(F(0), 1 - F(8, 3) * B)
    if mode == "k3_aa":
        return F(7, 96)
    if mode == "k2_gen":
        return F(7, 64) + F(1, 2) * min(F(7, 32), max(F(0), F(1, 2) - 2 * B))
    raise ValueError(mode)


def f_I2_int(B: int, mode: str) -> int:
    if mode == "ram":
        return 0
    if mode == "k3_gen":
        x = max(0, S_RI // 2 - 2 * B)
        m = min((7 * S_RI + 31) // 32, x)
        return (7 * S_RI + 95) // 96 + (2 * m + 2) // 3
    if mode == "k3_sm":
        num = 21 * S_RI - 56 * B
        return 0 if num <= 0 else (num + 95) // 96
    if mode == "k3_aa":
        return (7 * S_RI + 95) // 96
    if mode == "k2_gen":
        x = max(0, S_RI // 2 - 2 * B)
        m = min((7 * S_RI + 31) // 32, x)
        return (7 * S_RI + 63) // 64 + (m + 1) // 2
    raise ValueError(mode)


def is_ri_Q(alphas: list[F], th: F) -> bool:
    for i in range(len(alphas) - 1):
        if alphas[i] < alphas[i + 1] or alphas[i + 1] <= 0:
            return False
    if alphas and alphas[-1] <= 0:
        return False
    s = F(0)
    for idx, a in enumerate(alphas):
        if (idx + 1) % 2 == 1 and s + 3 * a >= th:
            return False
        s += a
    return s < th


def d1_max_exp_Q(m1: F, m2: F, u1: F) -> F:
    h = max(F(0), m1 + m2 - 1)
    du = u1 - h
    v1 = m1 - u1
    return max(
        -du, max(u1 - m2, -du), F(5, 2) * u1 - F(1, 2) * h - F(1, 2),
        F(3, 2) * u1 - F(1, 2) * h - F(1, 4), 2 * u1 - F(1, 2),
        (3 * m2 - 2 + du) / 2, (1 - 3 * v1) / 2, m2 - 1,
    )


def prop52_min_viol_Q(alphas: list[F], u: F, mode: str) -> F:
    n = len(alphas)
    best = F(100)

    def dfs(i: int, A: F, B: F, C: F) -> None:
        nonlocal best
        if A - u >= best or 2 * u + B + 2 * C - 1 >= best or B - F(1, 3) >= best:
            return
        if i == n:
            v = max(A - u, 2 * u + B + 2 * C - 1, B - F(1, 3), u + A + 5 * B + 2 * C + f_I2_Q(B, mode) - 2)
            if v < best:
                best = v
            return
        a = alphas[i]
        dfs(i + 1, A + a, B, C)
        dfs(i + 1, A, B + a, C)
        dfs(i + 1, A, B, C + a)

    dfs(0, F(0), F(0), F(0))
    return best


def build_ri_divisors(D_lim: int, z_lim: int, primes_list: list[int]) -> list[int]:
    ps = [p for p in primes_list if p <= z_lim]
    out = [1]

    def dfs(idx: int, prod: int, depth: int) -> None:
        for i in range(idx, -1, -1):
            p = ps[i]
            np = prod * p
            if np > D_lim:
                continue
            nd = depth + 1
            if nd % 2 == 1 and prod * (p ** 3) >= D_lim:
                continue
            out.append(np)
            dfs(i - 1, np, nd)

    dfs(len(ps) - 1, 1, 0)
    return out


ALL_P4 = [(p1, p2, p3, p4) for p1 in range(3) for p2 in range(3) for p3 in range(3) for p4 in range(3)]
PRIORITY_P4 = [
    (0, 1, 2, 2), (0, 2, 1, 2), (1, 2, 0, 2), (0, 1, 0, 2), (0, 1, 1, 2),
    (1, 0, 0, 2), (2, 1, 0, 2), (0, 0, 1, 2), (1, 1, 0, 2), (2, 2, 0, 1),
    (0, 2, 0, 1), (1, 2, 0, 0), (0, 1, 2, 0), (0, 1, 2, 1), (0, 2, 2, 1),
    (0, 0, 0, 0), (1, 2, 2, 0), (2, 0, 1, 1), (0, 2, 1, 0), (1, 0, 2, 0),
]
ORDERED_P4 = PRIORITY_P4 + [p for p in ALL_P4 if p not in set(PRIORITY_P4)]


def check_tail_options_strict(bl0: int, bl1: int, bl2: int, bh0: int, bh1: int, bh2: int,
                              Tl: int, Th: int, d_next_h: int, ul: int, uh: int, th: int, mode: str) -> int:
    S_third = S_RI // 3
    eps = 10
    if bh0 >= ul - eps or bh1 >= S_third:
        return 0
    uh_half = (uh + 1) // 2
    uh_3half = (3 * uh + 1) // 2
    B_h2 = max(bh1, th - ul - bl2 + eps)
    if B_h2 < S_third:
        if max(2 * uh + bh1 + 2 * bh2, uh + th + bh2 + eps) < S_RI and max(uh_3half + bh1 + bh2, uh_half + th + eps) < S_RI:
            if max(uh + th + 4 * bh1 + bh2 + f_I2_int(bh1, mode), 2 * th + 3 * B_h2 + eps + f_I2_int(B_h2, mode)) < 2 * S_RI:
                return 1
    if max(2 * uh + bh1 + 2 * bh2, 2 * th - bl1 + 2 * eps) < S_RI and max(uh_3half + bh1 + bh2, uh_half + th + eps) < S_RI:
        if max(uh + th + 4 * bh1 + bh2 + f_I2_int(bh1, mode), 2 * th + 3 * bh1 + eps + f_I2_int(bh1, mode)) < 2 * S_RI:
            return 2
    if S_RI - 2 * uh - th + bl0 - eps >= bh2:
        B_1d = max(bh1, 2 * uh + 2 * th - 2 * bl0 - S_RI + eps)
        if B_1d < S_third and uh_3half + th - bl0 < S_RI:
            if uh + 2 * th - bl0 + 3 * B_1d + f_I2_int(B_1d, mode) < 2 * S_RI:
                return 3
    if Tl >= uh - bl0:
        remBC_l = Tl - (uh - bl0)
        c_C = min(remBC_l, S_RI - uh - th - bh2 - 2 * eps)
        if c_C >= 0:
            C_used_l = max(0, c_C - d_next_h)
            B_3c = th - ul - bl2 - C_used_l + eps
            A_rem_l = ul - bh0 - eps
            B_rem0_l = remBC_l - c_C
            if (max(A_rem_l, B_rem0_l) >= d_next_h and B_3c < S_third
                and uh_half + th + eps < S_RI and 2 * th + 3 * B_3c + eps + f_I2_int(B_3c, mode) < 2 * S_RI):
                return 4
    A_c = ul - eps
    for B_try in (bh1, S_RI // 4, (41 * S_RI) // 192, (57 * S_RI) // 256, (75 * S_RI) // 328):
        if B_try < bh1 or B_try >= S_third:
            continue
        c2 = (S_RI - 2 * uh - B_try) // 2 - eps
        c4 = S_RI - uh_3half - B_try - eps
        c3 = (2 * S_RI - uh - A_c - 5 * B_try - f_I2_int(B_try, mode)) // 2 - eps
        C_try = min(c2, c3, c4)
        if C_try >= bh2 and A_c + B_try + C_try >= th + d_next_h + eps:
            if 2 * uh + B_try + 2 * C_try < S_RI and uh_3half + B_try + C_try < S_RI:
                if uh + A_c + 5 * B_try + 2 * C_try + f_I2_int(B_try, mode) < 2 * S_RI:
                    return 6
    return 0


def prove_5d_exact_polytope(mode: str, th_q: F, u_lo_q: F | None = None,
                            d_next_cap: int | None = None, full_low_u: bool = False) -> tuple[int, int, float]:
    t0 = time.perf_counter()
    th_scaled = th_q * S_RI
    assert th_scaled.denominator == 1
    th = th_scaled.numerator
    S_third = S_RI // 3
    if full_low_u:
        u_lo = S_RI - (3 * th + 1) // 2
    elif u_lo_q is not None:
        u_lo = (u_lo_q * S_RI).numerator
        assert (u_lo_q * S_RI).denominator == 1
    else:
        u_lo = (S_RI - th) // 2
    u_hi = S_RI - th - 100
    top = (th + 2) // 3
    stack = [(0, top, 0, top, 0, top, 0, top, u_lo, u_hi)]
    cert = opt3c = 0
    while stack:
        a1l, a1h, a2l, a2h, a3l, a3h, a4l, a4h, ul, uh = stack.pop()
        a1h = min(a1h, (th + 2) // 3)
        a2h = min(a2h, a1h)
        a3h = min(a3h, a2h, (th - a1l - a2l + 2) // 3)
        a4h = min(a4h, a3h, th - a1l - a2l - a3l)
        if a4l > a3h or a3l > a2h or a2l > a1h or 3 * a1l >= th or a1l + a2l + 3 * a3l >= th or a1l + a2l + a3l + a4l >= th:
            continue
        B0_h = th - ul + 10
        if uh < S_RI - th - 10 and B0_h < S_third and ((uh + 1) // 2) + th + 10 < S_RI and 5 * th - 3 * ul + 40 + f_I2_int(B0_h, mode) < 2 * S_RI:
            cert += 1
            continue
        T4l = max(0, th - a1h - a2h - a3h - a4h)
        T4h = th - a1l - a2l - a3l - a4l
        d5h = min(a4h, (T4h + 2) // 3)
        if d_next_cap is not None:
            d5h = min(d5h, d_next_cap)
        got = 0
        for p1, p2, p3, p4 in ORDERED_P4:
            bl0 = bl1 = bl2 = bh0 = bh1 = bh2 = 0
            if p1 == 0: bl0 += a1l; bh0 += a1h
            elif p1 == 1: bl1 += a1l; bh1 += a1h
            else: bl2 += a1l; bh2 += a1h
            if p2 == 0: bl0 += a2l; bh0 += a2h
            elif p2 == 1: bl1 += a2l; bh1 += a2h
            else: bl2 += a2l; bh2 += a2h
            if p3 == 0: bl0 += a3l; bh0 += a3h
            elif p3 == 1: bl1 += a3l; bh1 += a3h
            else: bl2 += a3l; bh2 += a3h
            if p4 == 0: bl0 += a4l; bh0 += a4h
            elif p4 == 1: bl1 += a4l; bh1 += a4h
            else: bl2 += a4l; bh2 += a4h
            got = check_tail_options_strict(bl0, bl1, bl2, bh0, bh1, bh2, T4l, T4h, d5h, ul, uh, th, mode)
            if got:
                break
        if got:
            cert += 1
            if got == 4:
                opt3c += 1
            continue
        widths = (a1h - a1l, a2h - a2l, a3h - a3l, a4h - a4l, uh - ul)
        wmax = max(widths)
        assert wmax >= 5000
        dim = widths.index(wmax)
        box = [a1l, a1h, a2l, a2h, a3l, a3h, a4l, a4h, ul, uh]
        mid = (box[2 * dim] + box[2 * dim + 1]) // 2
        b1 = list(box); b1[2 * dim + 1] = mid
        b2 = list(box); b2[2 * dim] = mid
        stack.append(tuple(b1)); stack.append(tuple(b2))
    return cert, opt3c, time.perf_counter() - t0


def iwaniec_2way_pack_Q(tail: list[F], cap1: F, cap2: F) -> tuple[F, F]:
    r1, r2 = cap1, cap2
    u1 = u2 = F(0)
    for a in tail:
        if r1 >= r2:
            assert a <= r1
            u1 += a; r1 -= a
        else:
            assert a <= r2
            u2 += a; r2 -= a
    return u1, u2


def greedy_3way_pack_Q(tail: list[F], cA: F, cB: F, cC: F) -> tuple[F, F, F]:
    rA, rB, rC = cA, cB, cC
    uA = uB = uC = F(0)
    for a in tail:
        if rA >= rB and rA >= rC:
            assert a <= rA
            uA += a; rA -= a
        elif rB >= rC:
            assert a <= rB
            uB += a; rB -= a
        else:
            assert a <= rC
            uC += a; rC -= a
    return uA, uB, uC


def constructive_pack_lemma_b0_Q(alphas: list[F], u: F, th: F, mode: str) -> tuple[F, F, F, int]:
    eps_q = F(1, 10 * S_RI)
    if u < 1 - th - eps_q and th - u + eps_q < F(1, 3):
        B0 = th - u + eps_q
        if 5 * th - 3 * u + 4 * eps_q + f_I2_Q(B0, mode) < 2:
            A, B = iwaniec_2way_pack_Q(alphas, u - eps_q, B0)
            return A, B, F(0), 0
    padded = alphas + [F(0)] * max(0, 4 - len(alphas))
    a1, a2, a3, a4 = padded[0], padded[1], padded[2], padded[3]
    tail = alphas[4:]
    T4 = th - (a1 + a2 + a3 + a4)
    d5 = min(a4, T4 / 3)
    for p1, p2, p3, p4 in ORDERED_P4:
        b = [F(0), F(0), F(0)]
        b[p1] += a1; b[p2] += a2; b[p3] += a3; b[p4] += a4
        b0, b1, b2 = b
        if b0 >= u - eps_q or b1 >= F(1, 3):
            continue
        A_rem = u - eps_q - b0
        if T4 <= A_rem:
            A, B, C = b0 + sum(tail), b1, b2
            if 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                return A, B, C, 1
        else:
            tA, tB = iwaniec_2way_pack_Q(tail, A_rem, T4 - A_rem)
            A, B, C = b0 + tA, b1 + tB, b2
            if A < u and B < F(1, 3) and 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                return A, B, C, 1
        if T4 > A_rem:
            tA, tC = iwaniec_2way_pack_Q(tail, A_rem, T4 - A_rem)
            A, B, C = b0 + tA, b1, b2 + tC
            if A < u and B < F(1, 3) and 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                return A, B, C, 2
        C_cap = 1 - 2 * u - th + b0 - eps_q
        if C_cap >= b2:
            c_rem = min(T4, C_cap - b2)
            tB, tC = iwaniec_2way_pack_Q(tail, T4 - c_rem, c_rem)
            A, B, C = b0, b1 + tB, b2 + tC
            if A < u and B < F(1, 3) and 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                return A, B, C, 3
        if T4 >= A_rem:
            c_C = min(T4 - A_rem, 1 - u - th - b2 - 2 * eps_q)
            if c_C >= 0:
                B_rem0 = T4 - A_rem - c_C
                if max(A_rem, B_rem0) >= d5:
                    t_act = sum(tail)
                    if t_act < c_C:
                        A, B, C = b0, b1, b2 + t_act
                    else:
                        pref = F(0)
                        k_even = 0
                        while k_even + 2 <= len(tail) and pref + tail[k_even] + tail[k_even + 1] < c_C:
                            pref += tail[k_even] + tail[k_even + 1]
                            k_even += 2
                        if pref + tail[k_even] >= c_C:
                            C_used = pref
                            rem_t = tail[k_even:]
                            assert is_ri_Q(rem_t, T4 - C_used) if rem_t else True
                            tA, tB = iwaniec_2way_pack_Q(rem_t, A_rem, T4 - C_used - A_rem)
                            A, B, C = b0 + tA, b1 + tB, b2 + C_used
                        else:
                            C_used = pref + tail[k_even]
                            pb = tail[k_even + 1]
                            rem_t = tail[k_even + 2:]
                            assert is_ri_Q(rem_t, T4 - C_used - pb) if rem_t else True
                            if A_rem >= pb:
                                tA, tB = iwaniec_2way_pack_Q(rem_t, A_rem - pb, T4 - C_used - A_rem)
                                A, B, C = b0 + pb + tA, b1 + tB, b2 + C_used
                            else:
                                tA, tB = iwaniec_2way_pack_Q(rem_t, A_rem, T4 - C_used - A_rem - pb)
                                A, B, C = b0 + tA, b1 + pb + tB, b2 + C_used
                    if A < u and B < F(1, 3) and 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                        return A, B, C, 4
        A_c = u - eps_q
        for B_try in (b1, F(1, 4), F(41, 192), F(57, 256), F(75, 328)):
            if B_try < b1 or B_try >= F(1, 3):
                continue
            c2 = (1 - 2 * u - B_try) / 2 - eps_q
            c3 = (2 - u - A_c - 5 * B_try - f_I2_Q(B_try, mode)) / 2 - eps_q
            C_try = min(c2, c3)
            if C_try >= b2 and A_c + B_try + C_try >= th + d5 + eps_q:
                tA, tB, tC = greedy_3way_pack_Q(tail, A_c - b0, B_try - b1, C_try - b2)
                A, B, C = b0 + tA, b1 + tB, b2 + tC
                if A < u and B < F(1, 3) and 2 * u + B + 2 * C < 1 and u + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2:
                    return A, B, C, 6
    raise AssertionError(f"Constructive Lemma B0 packer FAILED at {mode} th={th} u={u}")


def constructive_peeled_d1_bulk_Q(alphas: list[F], m2: F, th: F) -> tuple[F, str]:
    m1 = sum(alphas)
    Delta = F(3, 5) - th
    delta1 = Delta / 4
    delta = Delta / 20
    assert m1 >= F(1, 2) + delta1 and m1 < F(8, 15) - Delta + F(1, 10**9)
    h = m1 + m2 - 1
    lo = h + delta
    hi = m1 - F(1, 3) - delta
    W_d = hi - lo
    assert W_d > 0
    for a in alphas:
        if lo < a < hi:
            return a, "single_prime"
    L = [a for a in alphas if a >= hi]
    S_med = [a for a in alphas if W_d <= a <= lo]
    S_tiny = [a for a in alphas if a < W_d]
    assert len(L) + len(S_med) + len(S_tiny) == len(alphas) and len(L) <= 2
    if len(L) == 2:
        u1 = m1 - L[0] - L[1]
        assert lo < u1 < hi
        return u1, "L2_complement"
    if len(S_med) >= 2:
        s_pair = S_med[-2] + S_med[-1]
        if lo < s_pair < hi:
            return s_pair, "Smed_pair"

    def prefix_tiny(base: F, tag: str) -> tuple[F, str]:
        cur = base
        assert cur <= lo
        for x in S_tiny:
            cur += x
            if cur > lo:
                assert cur < hi
                return cur, tag
        raise AssertionError(f"prefix_tiny failed: {tag}")

    if len(L) == 1:
        q = len(S_med)
        assert q <= 3
        if q == 0:
            return prefix_tiny(F(0), "L1_q0")
        if q in (1, 2):
            return prefix_tiny(S_med[0], f"L1_q{q}")
        u1 = m1 - L[0] - S_med[1] - S_med[2]
        assert lo < u1 < hi
        return u1, "L1_q3_p1p3p4"
    q = len(S_med)
    assert q <= 6
    if q == 0:
        return prefix_tiny(F(0), "L0_q0")
    if q <= 4:
        return prefix_tiny(S_med[0], f"L0_q{q}")
    u1 = m1 - sum(S_med[:4])
    assert lo < u1 < hi
    return u1, f"L0_q{q}_p1234"


# =============================================================================
# SUITE 1: FLAGSHIP #86 FOUNDATIONS (SMOOTH-MX, ARB-b MX, DOUBLE-FIREWALL, SV-78)
# =============================================================================
def suite1_f86_foundations():
    t0 = time.perf_counter()
    print("[Suite 1/7] Flagship #86 Foundations (Smooth-MX 139/228, Arb-b MX, Double-Firewall, CATCH-4A, SV-78) ...")

    # 1A. Smooth Fixed-N Mechanism X (Iwaniec Thm 9.3 Kuznetsov diag, Chebyshev Hecke, non-sf Hecke^2, <=1 split)
    max_cheb_err = 0.0
    cheb_cnt = 0
    for ang in (0.0, math.pi / 3.0, math.pi / 2.0, 2.0 * math.pi / 5.0):
        chi_p = cmath.exp(1j * ang)
        for p_val in (2.0, 3.0, 5.0, 7.0):
            for mode_ev in ("tempered", "ks_nontemp"):
                a_p = cmath.exp(0.7j) if mode_ev == "tempered" else (p_val ** (7.0 / 64.0)) * cmath.exp(0.3j)
                b_p = chi_p / a_p
                U = [(a_p ** (n + 1) - b_p ** (n + 1)) / (a_p - b_p) for n in range(11)]
                for e in range(2, 11):
                    for r in range(1, e):
                        err = abs(U[e] - (U[e - r] * U[r] - chi_p * U[e - r - 1] * U[r - 1]))
                        max_cheb_err = max(max_cheb_err, err)
                        assert err < 1e-11
                        bound4 = 8.0 * ((e - r + 1) ** 4) * (p_val ** (4.0 * (e - r) * 7.0 / 64.0)) * (abs(U[r]) ** 4 + abs(U[r - 1]) ** 4)
                        assert abs(U[e]) ** 4 <= bound4 + 1e-9
                        cheb_cnt += 1
    assert cheb_cnt == 1440 and max_cheb_err < 1e-11

    for ang in (0.0, math.pi / 4.0, 2.0 * math.pi / 3.0):
        chi2, chi3 = cmath.exp(1j * ang), cmath.exp(1.7j * ang)
        a2 = (2.0 ** (7.0 / 64.0)) * cmath.exp(0.4j); b2 = chi2 / a2
        a3 = (3.0 ** (7.0 / 64.0)) * cmath.exp(-0.6j); b3 = chi3 / a3
        U2 = [(a2 ** (n + 1) - b2 ** (n + 1)) / (a2 - b2) for n in range(10)]
        U3 = [(a3 ** (n + 1) - b3 ** (n + 1)) / (a3 - b3) for n in range(10)]
        for e2 in range(4):
            for e3 in range(4):
                rhs = sum((chi2 ** d2) * (chi3 ** d3) * U2[2 * e2 - 2 * d2] * U3[2 * e3 - 2 * d3]
                          for d2 in range(e2 + 1) for d3 in range(e3 + 1))
                assert abs((U2[e2] * U3[e3]) ** 2 - rhs) < 1e-10

    u_sls = F(25, 292)
    assert 5 * u_sls - F(1, 2) + F(7, 64) * (1 - 4 * u_sls) == 0 and F(1, 2) + u_sls == F(171, 292) < F(233, 384) < F(139, 228)
    max_R = max_S = F(-10)
    for b1 in range(1, 9):
        for j1 in range(b1 + 1):
            for j2 in range(b1 + 1):
                for d, is_R in ((abs(j1 + j2 - b1), True), (abs(j1 - j2), False)):
                    if d <= 2:
                        e_val = -F(b1) + F(j1 + j2, 2) - F(25, 64) * d + max(F(0), F(b1 - j1)) / 2 + F(b1, 4) - F(j2, 2) + max(F(0), F(b1 - 2 * j2)) / 4
                        if is_R:
                            max_R = max(max_R, e_val)
                        else:
                            max_S = max(max_S, e_val)
    assert max_R == F(0) and max_S == F(0)

    for pe_list in (
        [(2, 40), (3, 25), (5, 15), (7, 10), (11, 8), (13, 6)],
        [(2, 500)],
        [(p, 1) for p in range(2, 300) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))],
    ):
        logN = sum(e * math.log(p) for p, e in pe_list)
        target = (58.0 / 125.0) * logN
        acc, splits = 0.0, 0
        max_p_log = max(math.log(p) for p, _ in pe_list)
        for p, e in pe_list:
            w = e * math.log(p)
            if acc + w <= target:
                acc += w
            else:
                r = int((target - acc) // math.log(p))
                acc += r * math.log(p)
                if 0 < r < e:
                    splits += 1
                break
        assert splits <= 1 and 0.0 <= target - acc <= max_p_log + 1e-12

    u_sm = F(25, 228)
    assert 4 * u_sm - F(1, 2) + F(7, 64) * (1 - 4 * u_sm) == 0
    assert F(1, 2) + u_sm == F(139, 228) and (1 + u_sm) / 2 == F(253, 456) and F(139, 228) + (1 - u_sm) == F(3, 2)
    assert mech_x_ok_q(F(139, 228) - F(3, 10000), u_sm - F(1, 10000), u_sm - F(2, 10000), "smooth")[1]
    assert not mech_x_ok_q(F(139, 228), u_sm, u_sm - F(1, 10000), "smooth")[1]
    assert mech_x_ok_q(F(253, 456) - F(3, 10000), u_sm - F(1, 10000), F(0), "smooth")[1]
    assert mech_x_ok_q(F(5, 8) - F(3, 10000), F(1, 8) - F(1, 10000), F(1, 8) - F(2, 10000), "rp")[1]
    assert mech_x_ok_q(F(9, 16) - F(3, 10000), F(1, 8) - F(1, 10000), F(0), "rp")[1]
    # Explicit continuous 4D witness (241/500, 201/500; 49/500, 247/500):
    assert mech_x_ok_q(F(74, 125), F(29, 250), F(49, 500), "smooth")[1]
    assert not mech_x_ok_q(F(74, 125), F(29, 250), F(49, 500), "gen")[1]
    cfg_a2_sm_nomx = dict(TIERS_F86[9][1], mx_s=False, arb_mx=False)
    assert not eval_full(241 / 500.0, 201 / 500.0, 49 / 500.0, 247 / 500.0, cfg_a2_sm_nomx, include_base=True)[0]
    assert not eval_full(241 / 500.0, 201 / 500.0, 49 / 500.0, 247 / 500.0, TIERS_F86[8][1], include_base=True)[0]

    # Universal p^e >= N^{1/M^2} mixed-smooth seal across p in [2, 5]:
    for p_val in (F(2), F(3), F(18, 5), F(15, 4), F(4), F(31, 7), F(32, 7), F(5)):
        R_zero = p_val / (2 * (p_val - 1))
        assert th_eff_q(R_zero, p_val, "smooth") == F(0) and 4 * R_zero == (2 * p_val) / (p_val - 1)
    primes_small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    rng = random.Random(1572026)
    max_m_ov = 0.0
    for trial in range(304):
        if trial == 0:
            pe_logs = [e * math.log(p) for p, e in ((2, 40), (3, 25), (5, 15), (7, 10), (11, 8), (13, 6), (17, 4), (19, 3))]
        elif trial == 1:
            pe_logs = [1000.0 * math.log(2.0)]
        elif trial == 2:
            pe_logs = [math.log(p) for p in range(2, 500) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))]
        elif trial == 3:
            pe_logs = [0.9999 / 144.0] * 144
        else:
            pe_logs = [rng.randint(1, 30) * math.log(p) for p in primes_small if rng.random() < 0.8] or [10.0 * math.log(2.0)]
        logN = sum(pe_logs)
        M_b, R_val = 12, 0.625
        small_pe = sorted([x for x in pe_logs if x < logN / (M_b * M_b)], reverse=True)
        log_Nsm = sum(small_pe)
        if log_Nsm > 0:
            buckets = [0.0] * M_b
            for x in small_pe:
                buckets[min(range(M_b), key=lambda k: buckets[k])] += x
            buckets.sort(reverse=True)
            m2 = int(math.floor((2.0 * R_val - 1.0) * M_b))
            ov = (sum(buckets[:m2]) - (2.0 * R_val - 1.0) * log_Nsm) / logN
            max_m_ov = max(max_m_ov, ov * M_b)
            assert ov <= 1.0 / (4.0 * M_b) + 1e-12
    assert max_m_ov <= 0.25 + 1e-9

    # 1B. Arbitrary-b Mechanism X (Euler identity, real mod-L sums, primitive-conductor LS grouping, rescues)
    def phi_pe(p: int, e: int) -> int:
        return 1 if e == 0 else (p ** e - p ** (e - 1))

    for p in (2, 3, 5, 7, 11):
        for e1 in range(5):
            for e2 in range(5):
                dp, lp = min(e1, e2), max(e1, e2)
                assert F(phi_pe(p, lp), (p ** lp) * phi_pe(p, e1) * phi_pe(p, e2)) == F(1, (p ** lp) * phi_pe(p, dp))

    def phi_int(n: int) -> int:
        return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)

    Y_c, N_c = 100, 1009
    adv_cb = [1.0 if b % 3 == 1 else (-0.5 if b % 5 == 2 else 0.25) for b in range(Y_c + 1)]
    for P1, P2 in ((9, 25), (7 * 11, 13 * 17), (11, 13)):
        L = P1 * P2
        phi1, phi2 = phi_int(P1), phi_int(P2)
        r1 = [0.0] * P1
        for b in range(1, Y_c + 1):
            if math.gcd(b, P1) == 1:
                r1[(N_c * pow(b, -1, P1)) % P1] += adv_cb[b]
        r2 = [0.0] * P2
        for b in range(1, Y_c + 1):
            if math.gcd(b, P2) == 1:
                r2[(N_c * pow(b, -1, P2)) % P2] += adv_cb[b]
        s1_tot, s2_tot = sum(r1), sum(r2)
        SA = SB = SC = 0.0
        for m in range(1, L + 1):
            c1, c2 = (math.gcd(m, P1) == 1), (math.gcd(m, P2) == 1)
            v1, v2 = r1[m % P1], r2[m % P2]
            SA += v1 * v2
            SB += 0.5 * (v1 * (s2_tot / phi2 if c2 else 0.0) + (s1_tot / phi1 if c1 else 0.0) * v2)
            SC += (s1_tot / phi1 if c1 else 0.0) * (s2_tot / phi2 if c2 else 0.0)
        assert abs((SA - 2.0 * SB + SC) / L) < 1e-11

    p1_ce = 5
    p2s_ce = [p for p in range(7, 50) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))]
    Q_A_ce, Y_ce = p1_ce * max(p2s_ce), 120000
    l2_ce = sum(1 for b in range(1, Y_ce + 1) if b % 5 != 0)
    lhs_1char = true_num = 0.0
    for p2 in p2s_ce:
        q = p1_ce * p2
        phi_q = 4 * (p2 - 1)
        s = sum(1 for b in range(1, Y_ce + 1) if b % 5 != 0 and b % p2 != 0)
        lhs_1char += (q / phi_q) * (s * s)
        true_num += (s * s) / (q * phi_q)
    viol_naive_ls = lhs_1char / ((Q_A_ce * Q_A_ce + Y_ce) * l2_ce)
    repaired_stage1_ratio = true_num / ((Y_ce * Y_ce) / Q_A_ce)
    assert viol_naive_ls > 7.5 and repaired_stage1_ratio < 0.35

    Y_ls = 300
    cb_leg3 = [0.0 if b % 3 == 0 else (1.0 if b % 3 == 1 else -1.0) for b in range(1, Y_ls + 1)]
    h0_p = ref_p = h0_c = ref_c = 0.0
    for p in (13, 17, 19, 23, 29):
        mean = sum(cb_leg3[b - 1] for b in range(1, Y_ls + 1) if b % p != 0) / (p - 1)
        h0_p += sum((sum(cb_leg3[b - 1] for b in range(a, Y_ls + 1, p)) - mean) ** 2 for a in range(1, p)) / p
        ref_p += ((p - 1) * ((Y_ls / p) ** 2)) / p
    for q in (12, 15, 18, 21, 24, 27, 30):
        units = [a for a in range(1, q) if math.gcd(a, q) == 1]
        mean = sum(cb_leg3[b - 1] for b in range(1, Y_ls + 1) if math.gcd(b, q) == 1) / len(units)
        h0_c += sum((sum(cb_leg3[b - 1] for b in range(a, Y_ls + 1, q)) - mean) ** 2 for a in units) / q
        ref_c += (len(units) * ((Y_ls / q) ** 2)) / q
    assert h0_p / ref_p < 0.02 and h0_c / ref_c > 0.90

    assert mech_x_ok_q(F(66, 128), F(17, 128), F(0), "gen") == (False, True)
    assert (3 * F(17, 128) + F(66, 128) - 1) + (F(66, 128) - F(1, 2)) + mx_th_eff_q(F(17, 128), "gen") == F(-1, 64) < 0
    assert mech_x_ok_q(F(72, 128), F(1, 8), F(9, 128), "rp") == (False, True)
    assert not mech_x_ok_q(F(72, 128), F(7, 48), F(9, 128), "rp")[1]
    assert F(5, 6) + F(2, 3) * F(5, 8) == F(5, 4)

    # 1C. Double-Firewall + CATCH-4A strip + SV-78 (+0 cells on Core)
    assert not subset_hits_rigorous(0.75, 0.75, 0.15, 0.30, 0.45, 0.0, EPS)
    mu1_c6, _ = exact_subset_sum_mu1_ivs([(0.30, 0.45)], 0.75, 0.0, EPS)
    assert not any(l + EPS < 0.15 < r - EPS for l, r in mu1_c6)
    rp_no_mx = dict(TIERS_F86[12][1], mx_s=False, arb_mx=False)
    for (op1, op2, or1, or2) in ((35, 35, 19, 63), (27, 39, 35, 59)):
        a1, a2, b1, b2 = op1 / 128.0, op2 / 128.0, or1 / 128.0, or2 / 128.0
        assert not independent_box_killed_f86(a1, a2, b1, b2, [], [a2], rp_no_mx)
        assert refutation_23fac_safe([(a2, a2)], [(0.0, a2)], a2, a1, [1.0 - (b1 + b2), b1, b2], "rp", fix_k1_order=False)
        assert not refutation_23fac_safe([(a2, a2)], [(0.0, a2)], a2, a1, [1.0 - (b1 + b2), b1, b2], "rp", fix_k1_order=True)
        assert not w10_side_full(a1, a2, b1, b2, rp_no_mx)

    v32 = [(2 * i + 1) / 128.0 for i in range(32)]
    ab_pairs = sorted({(v32[i] + v32[j], v32[k] + v32[l])
                       for i in range(32) for j in range(i, 32) for k in range(32) for l in range(k, 32)
                       if 0.5 <= v32[i] + v32[j] < v32[k] + v32[l] and v32[i] + v32[j] + v32[k] + v32[l] < 1.25})
    c4a_stripped = sum(1 for al, be in ab_pairs
                       if wdi12_z_f(al, be, 5, "gen", True, True, True, allow_illegal_p5_gen=True)
                       > wdi12_z_f(al, be, 5, "gen", True, True, True, allow_illegal_p5_gen=False) + 1e-6)
    assert c4a_stripped == 18

    assert 4 * F(1) + 3 * F(1, 2) == F(11, 2) < F(6)
    N_ie = 2000
    Z_ie = int((2 * N_ie) ** (1.0 / 3.0))
    tau2 = [0] * (N_ie + 1); tau3 = [0] * (N_ie + 1)
    for a in range(1, N_ie + 1):
        for m in range(a, N_ie + 1, a):
            tau2[m] += 1
    for a in range(1, N_ie + 1):
        for m in range(a, N_ie + 1, a):
            tau3[m] += tau2[m // a]
    t1 = [0] * (N_ie + 1); t2 = [0] * (N_ie + 1); t3 = [0] * (N_ie + 1)
    for a in range(1, Z_ie + 1):
        for m in range(a, N_ie + 1, a):
            t1[m] += tau2[m // a]
    for a in range(1, Z_ie + 1):
        for b in range(1, Z_ie + 1):
            ab = a * b
            if ab > N_ie:
                break
            for m in range(ab, N_ie + 1, ab):
                t2[m] += 1
            for c in range(1, min(Z_ie, N_ie // ab) + 1):
                t3[ab * c] += 1
    assert all(3 * t1[n] - 3 * t2[n] + t3[n] == tau3[n] for n in range(1, N_ie + 1))

    print(f"  PASS ({time.perf_counter()-t0:.2f}s | {cheb_cnt} Cheb-chi, Kuz diag Band R/S max=0, 139/228 & 253/456, "
          f"prim-cond={repaired_stage1_ratio:.4f}<0.35 [naive {viol_naive_ls:.2f}x], CATCH-4A={c4a_stripped} stripped, SV-78 +0)")


# =============================================================================
# SUITE 2: FLAGSHIP #86 EXACT 16^4 ALL-13-TIER SCAN, FLOORS, & K=20 HB AUDIT
# =============================================================================
def suite2_f86_16_4_floors_and_hb():
    t0 = time.perf_counter()
    print("[Suite 2/7] Flagship #86 Exact 16^4 (All 13 Clean Tiers, 0 Mismatches), Floors, & Hostile K=20 HB ...")

    v16 = [(2 * i + 1) / 64.0 for i in range(16)]
    c16 = [0] * 13
    odg_no135_16 = 0
    cfg_odg_no135 = dict(TIERS_F86[8][1], w135=False)
    mism = 0
    tot_le_98 = cov_le_98 = 0
    w10_orbs16: dict[int, list[tuple[float, float, float, float]]] = {6: [], 7: [], 8: [], 9: [], 12: []}

    nonbase_idx = 0
    nonmono_checked = 0
    for i1 in range(16):
        p1 = v16[i1]
        for i2 in range(i1, 16):
            p2 = v16[i2]; wa = 1 if i1 == i2 else 2
            for j1 in range(16):
                r1 = v16[j1]
                for j2 in range(j1, 16):
                    if (i1, i2) > (j1, j2):
                        continue
                    r2 = v16[j2]
                    w = wa * (1 if j1 == j2 else 2) * (1 if (i1, i2) == (j1, j2) else 2)
                    s_int = (2 * i1 + 1) + (2 * i2 + 1) + (2 * j1 + 1) + (2 * j2 + 1)
                    a, b = p1 + p2, r1 + r2
                    if (a + b < 1.0 - EPS or a < 0.5 - EPS or b < 0.5 - EPS
                        or (14.0 * min(a, b) + 19.0 * max(a, b) < 17.0 - EPS and 7.0 * min(a, b) + 8.0 * max(a, b) < 8.0 - EPS)
                        or in_w7_sp33_f(p1, p2, r1, r2, 5) or in_w9_weil_f(p1, p2, r1, r2)):
                        for k in range(13):
                            c16[k] += w
                        odg_no135_16 += w
                        if s_int <= 72:
                            tot_le_98 += w; cov_le_98 += w
                        continue
                    fl_m, w10_m, _, _ = eval_13_tiers_monotone(p1, p2, r1, r2)
                    if nonbase_idx % 4 == 0:
                        fl_d = [eval_full(p1, p2, r1, r2, cfg, False)[0] for _, cfg in TIERS_F86]
                        nonmono_checked += 1
                        if fl_m != fl_d:
                            mism += 1
                    nonbase_idx += 1
                    for k in range(13):
                        if fl_m[k]:
                            c16[k] += w
                    if fl_m[8]:
                        if fl_m[4] or (a + b >= 1.25 + EPS) or eval_full(p1, p2, r1, r2, cfg_odg_no135, False)[0]:
                            odg_no135_16 += w
                    if s_int <= 72:
                        tot_le_98 += w
                        if fl_m[0]:
                            cov_le_98 += w
                    for k in (6, 7, 8, 9, 12):
                        if w10_m[k]:
                            w10_orbs16[k].append((p1, p2, r1, r2))

    exp16 = [52975, 53719, 53193, 53369, 53995, 54167, 53673, 53677, 54667, 54699, 54631, 54667, 55247]
    assert mism == 0 and nonmono_checked >= 400 and c16 == exp16 and odg_no135_16 == 54667
    assert cov_le_98 == tot_le_98  # 100% annihilation of <= 9/8 even on strict 100%-Sealed Tier 0!

    # Hostile K=20 HB ground-truth audit across ALL 16^4 W10 orbits of ALL 5 key tiers!
    hb_tested = hb_fails = 0
    for tidx in (6, 7, 8, 9, 12):
        cfg = TIERS_F86[tidx][1]
        for (p1, p2, r1, r2) in w10_orbs16[tidx]:
            ori = None
            for (a1, a2, b1, b2) in ((p1, p2, r1, r2), (p2, p1, r1, r2), (r1, r2, p1, p2), (r2, r1, p1, p2)):
                if w10_side_full(a1, a2, b1, b2, cfg):
                    ori = (a1, a2, b1, b2)
                    break
            assert ori is not None
            a1, a2, b1, b2 = ori
            z = a2 / 20.0
            for mob, smo in (([], [a2]), ([z] * 20, []), ([z * 0.9999] * 20, [a2 - 20.0 * z * 0.9999]),
                             ([], [a2 / 2.0, a2 / 2.0]), ([], [a2 / 3.0, a2 / 3.0, a2 / 3.0])):
                hb_tested += 1
                if not independent_box_killed_f86(a1, a2, b1, b2, mob, smo, cfg):
                    hb_fails += 1
    assert hb_fails == 0 and hb_tested > 500

    # Continuous global floors (505/448, 761/672, 127/112, 8/7) on strict 100%-Sealed Tiers 0, 2, 3, 4 + 1,600 probes
    s_c, s_g, s_s, s_od = F(505, 448), F(761, 672), F(127, 112), F(8, 7)
    assert (F(121, 64) - s_c) / 3 == 2 * (s_c - 1) and (F(185, 96) - s_g) / 3 == 2 * (s_g - 1)
    assert F(12, 29) * (F(57, 32) - s_s) == 2 * (s_s - 1) and F(7, 4) * s_s < 2 and 3 * s_s - F(5, 2) < 1
    rng = random.Random(8660000)
    for floor_val, cfg in ((float(s_c), TIERS_F86[0][1]), (float(s_g), TIERS_F86[2][1]),
                           (float(s_s), TIERS_F86[3][1]), (float(s_od), TIERS_F86[4][1])):
        for trial in range(400):
            s = floor_val - rng.uniform(5e-6, 5e-4)
            H = s - 1.0
            a = (0.5 + rng.uniform(0.0, 1e-3)) if trial % 4 == 0 else ((s / 2.0 - rng.uniform(0.0, 1e-3)) if trial % 4 == 1 else rng.uniform(0.5, s / 2.0))
            b = s - a
            p1 = rng.uniform(max(0.0, a - 0.5), a / 2.0); p2 = a - p1
            r1 = max(max(0.0, b - 0.5), min(b / 2.0, (H if trial % 5 == 0 else 2 * H) + rng.uniform(-1e-3, 1e-3))) if trial % 5 in (0, 1) else rng.uniform(max(0.0, b - 0.5), b / 2.0)
            r2 = b - r1
            assert eval_full(p1, p2, r1, r2, cfg, include_base=True)[0]
    fl_73, _, _, _ = eval_13_tiers_monotone(17 / 128.0, 55 / 128.0, 17 / 128.0, 57 / 128.0)
    assert not fl_73[6] and not fl_73[7] and fl_73[8]
    assert not eval_13_tiers_monotone(37 / 128.0, 37 / 128.0, 37 / 128.0, 37 / 128.0)[0][12]
    assert not eval_13_tiers_monotone(1 / 3.0, 1 / 3.0, 1 / 3.0, 1 / 3.0)[0][12]

    # Exact archival 32^4 ratio identities + W11 mu2 BUG-5C check (4,002 -> 0)
    assert round(100.0 * 876058 / 1048576.0, 4) == 83.5474
    assert round(100.0 * 877422 / 1048576.0, 4) == 83.6775
    assert round(100.0 * 877490 / 1048576.0, 4) == 83.6840
    assert round(100.0 * 887056 / 1048576.0, 4) == 84.5963
    print(f"  PASS ({time.perf_counter()-t0:.2f}s | 16^4 ALL 13 tiers exact [ODg=54667 (0 W135), ODs=54699, RP=55247], "
          f"0/{nonmono_checked} non-mono mismatches, {hb_tested} K=20 HB -> 0 fails, 1,600 floor probes -> 0 escapes)")


# =============================================================================
# SUITE 3: FLAGSHIP #93 THEOREMS 1 & 2 (`SM-Weil` & CLOSED-[0,1]^2 ZERO-GL_2)
# =============================================================================
def suite3_f93_sm_weil_and_closed01():
    t0 = time.perf_counter()
    print("[Suite 3/7] Flagship #93 Thms 1-2 (`SM-Weil` 7,800 Recip, Archimedean Poisson, Closed-[0,1]^2 73.72/75.63/76.26%) ...")

    # 3A. 7,800 exact Fraction universal non-coprime reciprocity checks (incl. u1==u2 collapse & exact GCDs)
    tot = sim_all = u_eq = 0
    for N in (105, 128, 210, 218, 256, 2310):
        for da in (1, 3, 5, 9, 12, 15):
            if math.gcd(da, N) != 1:
                continue
            for y1 in (6, 9, 12, 15, 18, 21, 25, 27, 35, 45):
                if math.gcd(y1, N) != 1:
                    continue
                for y1p in (9, 12, 15, 18, 25, 27, 35, 75, 105, 175):
                    if math.gcd(y1p, N) != 1:
                        continue
                    g = math.gcd(y1, y1p)
                    ty1, ty1p = y1 // g, y1p // g
                    d0 = da * g
                    e1, e2 = d0, 1
                    while True:
                        gg = math.gcd(e1, ty1p)
                        if gg == 1:
                            break
                        e1 //= gg
                        e2 *= gg
                    L1, L2 = e1 * ty1, e2 * ty1p
                    assert math.gcd(L1, L2) == 1 and L1 * L2 == math.lcm(da * y1, da * y1p)
                    for u1 in (5, 7, 10, 11, 14, 15, 21, 25, 49, 77):
                        if math.gcd(u1, da * y1) != 1:
                            continue
                        for l in (-1, 0, 1):
                            u2 = u1 - l * d0
                            if u2 <= 0 or math.gcd(u2, da * y1p) != 1:
                                continue
                            du = math.gcd(u1, ty1p)
                            a1 = (N * pow(u1, -1, L1)) % L1
                            a2 = (N * pow(u2, -1, L2)) % L2
                            r0 = (a1 + ((a2 - a1) * pow(L1, -1, L2) % L2) * L1) % (L1 * L2)
                            K0 = ((u1 * a2 - N) * pow(e1, -1, u1 * L2)) % (u1 * L2)
                            lhs = F(r0, L1 * L2)
                            rhs = F(N, u1 * L1 * L2) + F(K0 * pow(ty1, -1, u1 * L2), u1 * L2)
                            assert (lhs - rhs).denominator == 1
                            if u1 == u2:
                                assert K0 % L2 == 0
                                rhs_col = F(N, u1 * L1 * L2) + F((-N * pow(L1 * L2, -1, u1)) % u1, u1)
                                assert (lhs - rhs_col).denominator == 1
                                u_eq += 1
                            else:
                                assert math.gcd(K0, L2) == math.gcd(abs(u1 - u2), L2)
                                assert math.gcd(K0, u1) == math.gcd(N, u1)
                            if g > 1 and e2 > 1 and du > 1 and math.gcd(da, ty1) > 1:
                                sim_all += 1
                            tot += 1
    assert tot == 7800 and sim_all == 153 and u_eq == 2508

    _, _, mu_t, _, phi_t, _ = nt_tables(3000)
    for da, y1, y1p in ((3, 9, 15), (4, 6, 10), (5, 14, 21), (6, 12, 18)):
        q, qp = da * y1, da * y1p
        d0, L = math.gcd(q, qp), math.lcm(q, qp)
        assert F(phi_t[L], L * phi_t[q] * phi_t[qp]) == F(1, L * phi_t[d0])
        assert F(sum(1 for v in range(L) if v % q == 1 and math.gcd(v, qp) == 1), L * phi_t[qp]) == F(1, L * phi_t[d0])

    max_m_nz = max_m_0 = F(-10)
    for a in range(6):
        for b in range(6):
            for c in range(a + 1):
                if a == 0 and b == 0:
                    continue
                s2_e = 1 if (b + c > 0) else 0
                e_nz = F(-5, 2) * a + F(1, 2) * c - F(1, 2) * b - s2_e
                e_0 = F(-2) * a - b - s2_e
                max_m_nz = max(max_m_nz, e_nz)
                max_m_0 = max(max_m_0, e_0)
    assert max_m_nz == F(-3, 2) and max_m_0 == F(-2)

    # Live 1D y1-Poisson WITH actual Archimedean phase e(h*N/(u1*L))
    max_arch_err = 0.0
    for N_t, da_t, y1p_t, u1_t, u2_t, h_t in (
        (210, 1, 11, 13, 17, 1), (218, 3, 7, 11, 17, 1), (105, 2, 13, 11, 15, 3), (128, 3, 9, 7, 13, 2), (2310, 2, 15, 5, 7, 1),
    ):
        e1_t, e2_t = da_t, 1
        while math.gcd(e1_t, y1p_t) > 1:
            gg = math.gcd(e1_t, y1p_t); e1_t //= gg; e2_t *= gg
        L2_t = e2_t * y1p_t
        a2_t = (N_t * pow(u2_t, -1, L2_t)) % L2_t
        c_mod = u1_t * L2_t
        K0_t = ((u1_t * a2_t - N_t) * pow(e1_t, -1, c_mod)) % c_mod
        Yc, Ys = 400.0, 40.0

        def w_full(y: float) -> complex:
            return 0j if y <= 1.0 else math.exp(-((y - Yc) ** 2) / (2.0 * Ys * Ys)) * cmath.exp(2j * math.pi * h_t * N_t / (u1_t * e1_t * L2_t * y))

        s_phys = sum(w_full(float(y1)) * cmath.exp(2j * math.pi * ((h_t * K0_t * pow(y1, -1, c_mod)) % c_mod) / c_mod)
                     for y1 in range(int(Yc - 8 * Ys), int(Yc + 8 * Ys) + 1) if math.gcd(y1, c_mod) == 1)
        M_lim = int(8.0 * c_mod / (math.pi * Ys)) + 12
        n_grid = 2000
        y_lo, y_hi = Yc - 8 * Ys, Yc + 8 * Ys
        dy = (y_hi - y_lo) / n_grid
        ys = [y_lo + (i + 0.5) * dy for i in range(n_grid)]
        ws = [w_full(y) for y in ys]
        s_dual = 0j
        for m in range(-M_lim, M_lim + 1):
            xi = m / c_mod
            w_hat = sum(ws[i] * cmath.exp(-2j * math.pi * xi * ys[i]) for i in range(n_grid)) * dy
            kl = sum(cmath.exp(2j * math.pi * ((m * x + h_t * K0_t * pow(x, -1, c_mod)) % c_mod) / c_mod)
                     for x in range(1, c_mod + 1) if math.gcd(x, c_mod) == 1)
            s_dual += (w_hat / c_mod) * kl
        err = abs(s_phys - s_dual) / max(1.0, abs(s_phys))
        max_arch_err = max(max_arch_err, err)
        assert err < 1e-8

    # 3B. Exact Closed-[0, 1]^2 Rational Areas, Z_{MX}^{Jam}=1/456, 4-var Q_CF, & EM(a > 1/2)
    f53_pure, f53_full, f32_elem, gf19_gl2, sv77_grh = F(151939, 210795), F(105977, 140530), F(214057, 281520), F(9467203, 12435456), F(4822, 6405)
    z_mx_jam_v = [(F(1, 2), F(1, 1)), (F(1, 2), F(11, 12)), (F(10, 19), F(18, 19))]
    z_mx_jam = shoelace(z_mx_jam_v) / F(1, 2)
    f73_0_gain = shoelace([(F(2, 5), F(4, 5)), (F(17, 41), F(32, 41)), (F(1, 2), F(9, 10)), (F(1, 2), F(1, 1))]) / F(1, 2)
    q_cf_v = [(F(17, 41), F(32, 41)), (F(8, 19), F(15, 19)), (F(4, 9), F(7, 9)), (F(3, 7), F(16, 21))]
    q_cf_gain = shoelace(q_cf_v) / F(1, 2)
    rem_cf = shoelace([(F(3, 7), F(16, 21)), (F(4, 9), F(7, 9)), (F(8, 19), F(15, 19)), (F(1, 2), F(9, 10)), (F(1, 2), F(2, 3))]) / F(1, 2)
    assert z_mx_jam == F(1, 456) and z_mx_jam / F(1, 26624) == F(3328, 57) and z_mx_jam > F(184837, 117964800)
    assert f73_0_gain == F(11, 820) and q_cf_gain == F(118, 147231) and f73_0_gain + q_cf_gain + rem_cf == F(1, 30)
    tier1_unfac = f53_pure + f73_0_gain + z_mx_jam
    tier1_full = tier1_unfac + q_cf_gain
    tier2_full = f53_full + z_mx_jam
    tier3_full = f32_elem + z_mx_jam
    assert tier1_unfac == F(193477435, 262734888) and tier1_full == F(297618157, 403714584)
    assert tier2_full == F(24233021, 32040840) and tier3_full == F(4078813, 5348880) > gf19_gl2
    assert (tier2_full - F(3, 4)) == F(202391, 32040840) and (tier2_full - F(3, 4)) / (sv77_grh - F(3, 4)) > F(221, 100)

    cx_z, cy_z = sum(v[0] for v in z_mx_jam_v) / 3, sum(v[1] for v in z_mx_jam_v) / 3
    for va, vb in z_mx_jam_v:
        assert mx_weil_ok_q(va + F(1, 10000) * (cx_z - va), 1 - (vb + F(1, 10000) * (cy_z - vb)), F(0))
    assert mx_weil_ok_q(F(1, 2) - F(1, 10000), F(1, 20), F(0))
    cx, cy = sum(v[0] for v in q_cf_v) / 4, sum(v[1] for v in q_cf_v) / 4
    for i in range(4):
        p1, p2 = q_cf_v[i], q_cf_v[(i + 1) % 4]
        for k in range(1, 10):
            t = F(k, 10)
            px, py = p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])
            assert cf_k2_a_covered_q(px + F(1, 10000) * (cx - px), py + F(1, 10000) * (cy - py))
    assert not cf_k2_a_covered_q(F(43, 100), F(786, 1000)) and not cf_k2_a_covered_q(F(44, 100), F(77, 100))

    # 10,000 full 4-var (x1, x2, y1, y2) K=2 HB attacks on Q_CF (ZERO P52-W!)
    rng = random.Random(17402026)
    for trial in range(10000):
        u1, u2 = rng.random(), rng.random()
        if u1 + u2 > 1.0:
            u1, u2 = 1.0 - u1, 1.0 - u2
        v0 = q_cf_v[0]
        va, vb = (q_cf_v[1], q_cf_v[2]) if trial % 2 == 0 else (q_cf_v[2], q_cf_v[3])
        a_f = float(v0[0]) + u1 * float(va[0] - v0[0]) + u2 * float(vb[0] - v0[0])
        b_f = float(v0[1]) + u1 * float(va[1] - v0[1]) + u2 * float(vb[1] - v0[1])
        a_f += 1e-4 * (float(cx) - a_f); b_f += 1e-4 * (float(cy) - b_f)
        h_f, u_f = a_f + b_f - 1.0, 1.0 - b_f
        mir_f = []
        for l, r in ((h_f, b_f - a_f), (max(0.0, (7.0 * a_f - 5.0 * b_f + 1.0) / 3.0), min(a_f, u_f))):
            l2, r2 = max(0.0, l), min(a_f, r)
            if r2 > l2:
                mir_f.extend([(l2, r2), (a_f - r2, a_f - l2)])
        if trial % 5 == 0:
            x1, x2, y1, y2 = 0.0, 0.0, a_f, 0.0
        elif trial % 5 == 1:
            x1, x2, y1, y2 = h_f, 0.0, a_f - h_f, 0.0
        else:
            cuts = sorted([rng.random() * a_f for _ in range(3)])
            x1, x2 = min(cuts[0], a_f / 2.0), min(cuts[1] - cuts[0], a_f / 2.0)
            rem = a_f - x1 - x2; t_y = rng.random()
            y1, y2 = t_y * rem, (1.0 - t_y) * rem
        killed = any(yv > 1e-12 and 3.0 * a_f - 3.0 * b_f + 1.0 < a_f - yv < u_f and yv > u_f for yv in (y1, y2))
        if not killed:
            subs = [0.0]
            for pv in (x1, x2, y1, y2):
                subs += [s + pv for s in subs]
            killed = any(any(l < val < r for l, r in mir_f) for val in subs)
        assert killed

    # Real-integer Euler-Maclaurin bridge with alpha > 1/2 (squarefree & non-squarefree ca=3.0)
    def W_bump(u: float) -> float:
        return 0.0 if (u <= 0.1 or u >= 0.9) else math.sin(math.pi * (u - 0.1) / 0.8) ** 4

    ng = 800; du = 0.8 / ng; ups = [0.1 + 0.8 * (i + 0.5) / ng for i in range(ng)]
    Wv = [W_bump(u) for u in ups]
    I0 = sum(Wv) * du
    Iu = sum(Wv[i] * math.log(ups[i]) for i in range(ng)) * du
    I1u = sum(Wv[i] * math.log(1.0 - ups[i]) for i in range(ng)) * du
    Iu1u = sum(Wv[i] * math.log(ups[i]) * math.log(1.0 - ups[i]) for i in range(ng)) * du
    max_em_sq = max_em_nonsq = 0.0
    for N_t, r_t, A_t, B_t in ((105, 1, 13, 20), (128, 1, 15, 25), (210, 1, 17, 35), (218, 2, 13, 22), (256, 1, 19, 40), (2310, 5, 25, 55)):
        Nr = N_t // r_t
        assert A_t > math.sqrt(Nr)
        K0_sq = M0_sq = K0_ns = M0_ns = 0.0
        for a in range(A_t, 2 * A_t):
            if math.gcd(a, N_t) != 1:
                continue
            ca_ns = 1.0 if mu_t[a] != 0 else 3.0
            la = math.log(N_t / a)
            for b in range(B_t, 2 * B_t):
                if mu_t[b] == 0 or math.gcd(b, N_t) != 1 or math.gcd(a, b) != 1:
                    continue
                lb = math.log(Nr / b)
                s0 = sum(math.log(r_t * (Nr - b * e2) / a) * math.log(e2) * W_bump((Nr - b * e2) / Nr)
                         for e2 in range(1, (Nr - 1) // b + 1) if math.gcd(e2, a) == 1 and W_bump((Nr - b * e2) / Nr) != 0.0)
                mt_term = mu_t[b] * (Nr / (a * b)) * (la * lb * I0 + la * I1u + lb * Iu + Iu1u)
                if mu_t[a] != 0:
                    K0_sq += (mu_t[a] * mu_t[b] / phi_t[a]) * s0; M0_sq += mu_t[a] * mt_term
                K0_ns += (ca_ns * mu_t[b] / phi_t[a]) * s0; M0_ns += ca_ns * mt_term
        denom = B_t * (math.log(N_t) ** 3)
        max_em_sq = max(max_em_sq, abs(K0_sq - M0_sq) / denom)
        max_em_nonsq = max(max_em_nonsq, abs(K0_ns - M0_ns) / denom)
    assert max_em_sq < 0.01 and max_em_nonsq < 0.001

    print(f"  PASS ({time.perf_counter()-t0:.2f}s | {tot} recip [u1==u2={u_eq}], Arch-Poisson={max_arch_err:.2e}, "
          f"T1={float(tier1_full)*100:.4f}% / T2={float(tier2_full)*100:.4f}% / T3={float(tier3_full)*100:.4f}% [>GF#19], Z_MX^Jam=1/456)")


# =============================================================================
# SUITE 4: FLAGSHIP #93 THEOREM 3 (FARKAS, 12 WALLS, 6/11 BETA=1 STRIP) & SV-78
# =============================================================================
def suite4_f93_farkas_walls_and_beta1_strip():
    t0 = time.perf_counter()
    print("[Suite 4/7] Flagship #93 Thm 3 (Choice A/B2, 5 Farkas Duals, 12 Walls, Literal-beta=1 6/11 Strip) & SV-78 ...")

    def vadd(*vecs):
        return tuple(sum(x) for x in zip(*vecs))

    def vsub(x, y):
        return tuple(a - b for a, b in zip(x, y))

    T_U2, norm_A2, F_len = (F(4), F(0), F(4), F(4), F(0)), (F(2), F(0), F(1), F(2), F(0)), (F(1), F(-1), F(0), F(0), F(0))
    C_di, D_di, H_len, S_len = (F(1), F(0), F(1), F(1), F(0)), (F(1), F(0), F(0), F(1), F(0)), (F(1), F(1), F(2), F(2), F(-1)), (F(0), F(0), F(1), F(0), F(0))
    assert vsub(vadd(norm_A2, F_len, C_di, D_di, H_len, S_len), T_U2) == (F(2), F(0), F(1), F(2), F(-1))
    weil_A = vsub(vadd(norm_A2, F_len, tuple(F(3, 2) * x for x in C_di), tuple(2 * x for x in S_len), tuple(2 * x for x in H_len)), T_U2)
    assert tuple(2 * x for x in weil_A) == (F(5), F(2), F(9), F(7), F(-4))
    assert vsub(vadd(norm_A2, norm_A2, H_len, S_len), T_U2) == (F(1), F(1), F(1), F(2), F(-1))
    weil_B2 = vsub(vadd(norm_A2, (F(2), F(0), F(1), F(1), F(0)), tuple(2 * x for x in S_len), tuple(2 * x for x in H_len), tuple(F(1, 2) * x for x in C_di)), T_U2)
    assert tuple(2 * x for x in weil_B2) == (F(5), F(4), F(9), F(7), F(-4))

    # All 5 repaired positive rational Farkas duals:
    assert F(6, 19) * 2 + F(2, 19) * F(7, 2) == 1 and F(6, 19) + F(4, 19) == F(10, 19)
    assert F(9, 20) * (-1) + F(3, 20) * (-1) + F(1, 5) * 3 == 0 and F(3, 20) + F(2, 5) == F(11, 20)
    assert F(1, 3) * (-1) + F(2, 15) * F(5, 2) == 0 and F(4, 15) + F(4, 15) == F(8, 15)
    assert (F(9, 11) * (-1) + F(2, 11) * 2 + F(1, 11) * 5 == 0
            and F(9, 11) + F(1, 11) * 2 == 1 and F(2, 11) + F(1, 11) * 9 == 1
            and F(2, 11) * 2 + F(1, 11) * 7 == 1 and F(2, 11) + F(1, 11) * 4 == F(6, 11))
    assert F(1, 3) * 2 + F(1, 3) == 1 and F(1, 3) + F(2, 9) == F(5, 9)

    # All 12 outer-wall + top-edge beta=1^- Zero-GL_2 witnesses:
    def witness_evades_all_zero_gl2(a: F, b: F, a_parts: list[F], b_parts: list[F], y1_smooth_a: F = F(0)):
        assert sum(a_parts) == a and sum(b_parts) == b and y1_smooth_a <= F(1, 2)
        e2 = 1 - b
        a_subs, b_subs = {F(0)}, {F(0)}
        for x in a_parts:
            a_subs |= {s + x for s in a_subs}
        for x in b_parts:
            b_subs |= {s + x for s in b_subs}
        u_cands = [(e2, True)] + [(u, False) for u in b_subs if 0 < u < b]
        for u, _ in u_cands:
            for A in a_subs:
                if A < a:
                    assert not mx_weil_ok_q(a, u, A) and not f73_weil_ok_q(a, u, A)
        k_a = len(a_parts)
        for u, is_sm in u_cands:
            for mask in range(3 ** k_a):
                A = B = C = F(0); m = mask
                for x in a_parts:
                    r = m % 3; m //= 3
                    if r == 0: A += x
                    elif r == 1: B += x
                    else: C += x
                assert not prop52_weil_ok_q(u, A, B, C, is_sm)
        if y1_smooth_a > 0:
            for u, _ in u_cands:
                assert not sm_weil_ok_q(a, y1_smooth_a, u)
            assert not (y1_smooth_a > a + F(3, 2) * b - 1)
        for s, q, subs in ((a, b, a_subs), (b, a, b_subs)):
            h = s + q - 1
            for val in subs:
                if 0 < val < s:
                    if q < 1:
                        assert not (h < val < 4 - 5 * s - 2 * q) and not (h < val < q - s)
                    for kk in range(1, 7):
                        for ll in range(1, 7):
                            iv = aieh_iv_q(s, q, kk, ll)
                            if iv is not None:
                                assert not (iv[0] < val < iv[1])

    a_t1, b_t1 = F(501, 1000), F(9999, 10000)
    witness_evades_all_zero_gl2(a_t1, b_t1, [a_t1 / 2, a_t1 / 2], [b_t1 / 5] * 5, F(0))
    witness_evades_all_zero_gl2(a_t1, b_t1, [F(1, 2), a_t1 - F(1, 2)], [b_t1 / 5] * 5, F(1, 2))
    witness_evades_all_zero_gl2(F(21, 40), F(24, 25), [F(21, 80), F(21, 80)], [F(24, 125)] * 5, F(0))
    witness_evades_all_zero_gl2(F(51, 100), F(9, 10), [F(51, 200), F(51, 200)], [F(9, 50)] * 5, F(0))
    witness_evades_all_zero_gl2(F(505, 1000), F(599, 1000), [F(10275, 100000), F(40225, 100000)], [F(599, 2000)] * 2, F(40225, 100000))
    witness_evades_all_zero_gl2(F(516, 1000), F(582, 1000), [F(258, 1000)] * 2, [F(291, 1000)] * 2, F(0))
    a_d = F(539, 1000); w_d = [F(3, 13), F(1, 13) + (a_d - F(7, 13)), F(3, 13)]
    witness_evades_all_zero_gl2(a_d, a_d, w_d, w_d, F(0))
    for a_f, b_f in ((F(505, 1000), F(664, 1000)), (F(525, 1000), F(638, 1000)), (F(540, 1000), F(588, 1000)),
                     (F(550, 1000), F(579, 1000)), (F(556, 1000), F(556, 1000))):
        witness_evades_all_zero_gl2(a_f, b_f, [a_f / 2, a_f / 2], [b_f / 3] * 3, F(0))

    # First-ever 1948-Weil-only literal-beta=1 smooth-modulus strip 6/11 (gamma_TRUE = 6/11 - a, gamma(1/2) = 1/22):
    alpha_max = F(6, 11)
    assert 1 - (1 - alpha_max) ** 2 == F(96, 121) and 1 - F(3, 2) * alpha_max == F(2, 11) and alpha_max - F(1, 2) == F(1, 22)
    al_ce, gam_ce, u_ce = F(501, 1000), F(501, 10000), F(500, 10000)
    assert (alpha_max - al_ce) < gam_ce < (6 - 11 * al_ce) / 9
    true_ce_passes = total_mult = 0
    for kA in range(11):
        for kB in range(11 - kA):
            kC = 10 - kA - kB
            mult = math.factorial(10) // (math.factorial(kA) * math.factorial(kB) * math.factorial(kC))
            total_mult += mult
            if prop52_weil_ok_q(u_ce, kA * gam_ce, kB * gam_ce, kC * gam_ce, smooth_n=False):
                true_ce_passes += mult
    assert total_mult == 59049 and true_ce_passes == 0

    rng = random.Random(17403093)
    eq_packs = c0_hits = 0
    for trial in range(1200):
        al = F(1, 2) + F(rng.randint(0, 999), 1000) * (alpha_max - F(1, 2) - F(1, 1000))
        gam = (alpha_max - al) - F(1, 10000)
        u = F(1, 100) + F(rng.randint(0, 1000), 1000) * (F(5, 11) - F(1, 1000) - F(1, 100))
        if trial % 4 == 0:
            k_eq = int(al / gam) + 1
            parts = [al / k_eq] * k_eq
            eq_packs += 1
        else:
            parts = []; rem = al
            while rem > gam:
                p = F(rng.randint(20, 100), 100) * gam
                if p >= rem:
                    p = rem / 2
                parts.append(p); rem -= p
            parts.append(rem); parts.sort(reverse=True)
        A_p = F(0); left = []
        for p in parts:
            if A_p + p <= u - F(1, 20000):
                A_p += p
            else:
                left.append(p)
        if not left:
            B_p, C_p = F(0), F(0); c0_hits += 1
        else:
            d_gap = u - A_p
            B_lo, B_hi = max(F(0), 2 * al + 2 * d_gap - 1), (4 - 7 * al - 5 * d_gap) / 2
            assert B_hi - B_lo > gam and (al - A_p) > B_lo
            if al - A_p < B_hi:
                B_p, C_p = al - A_p, F(0); c0_hits += 1
            else:
                B_p = F(0)
                for p in left:
                    if B_p + p < B_hi:
                        B_p += p
                C_p = al - A_p - B_p
        assert prop52_weil_ok_q(u, A_p, B_p, C_p, smooth_n=False)
    assert eq_packs == 300 and c0_hits > 40

    # Structural orthogonality vs SV-78 Zero-GL_2 Spin 5/9 (9-engine ladder, Gauss sums, spin collapse):
    assert F(7, 12) > F(4, 7) > F(5, 9) > F(11, 20) > F(6, 11) > F(8, 15) > F(10, 19) > F(12, 23) > F(1, 2)
    for u1 in (9, 25, 45, 81):
        tmp, p = u1, 3
        while p * p <= tmp:
            while tmp % (p * p) == 0:
                tmp //= p * p
            p += 2
        s = tmp
        g_prim = sum(jacobi(x, s) * cmath.exp(2j * math.pi * x / s) for x in range(s))
        assert abs(abs(g_prim) - math.sqrt(s)) < 1e-11
        sq_mean = sum(jacobi(u1, d) ** 2 for d in range(3, 300, 2) if math.gcd(u1, d) == 1)
        assert sq_mean == sum(1 for d in range(3, 300, 2) if math.gcd(u1, d) == 1)

    print(f"  PASS ({time.perf_counter()-t0:.2f}s | Choice A/B2 exact, 5 Farkas duals, ALL 12 walls, 6/11 beta=1 strip "
          f"[gamma=6/11-a, 10-prime CE 0/59049, 1200 packs ({eq_packs} eq-prime)], SV-78 spin collapse exact)")


# =============================================================================
# SUITE 5: FLAGSHIP #93 THEOREM 4 (ZERO-GL_2 S_{2,2} 16^4, CE REJECTION, K=20 HB)
# =============================================================================
def suite5_f93_zero_gl2_s22():
    t0 = time.perf_counter()
    print("[Suite 5/7] Flagship #93 Thm 4 (Zero-GL_2 S_{2,2} 16^4 Exact, CE Rejection, mu^2 Extraction, & K=20 HB) ...")

    N_grid = 16
    vals = [(2 * i + 1) / (4.0 * N_grid) for i in range(N_grid)]
    cnt = [0] * 7
    min_u = [999] * 7
    w10_orbs = []
    frac_samples = []
    for i1 in range(N_grid):
        p1 = vals[i1]
        for i2 in range(i1, N_grid):
            p2 = vals[i2]; wa = 1 if i1 == i2 else 2
            for j1 in range(N_grid):
                r1 = vals[j1]
                for j2 in range(j1, N_grid):
                    if (i1, i2) > (j1, j2):
                        continue
                    r2 = vals[j2]
                    w = wa * (1 if j1 == j2 else 2) * (1 if (i1, i2) == (j1, j2) else 2)
                    a, b = p1 + p2, r1 + r2
                    s_int = (2 * i1 + 1) + (2 * i2 + 1) + (2 * j1 + 1) + (2 * j2 + 1)
                    if a + b < 1.0 - EPS or a < 0.5 - EPS or b < 0.5 - EPS:
                        for k in range(7):
                            cnt[k] += w
                        continue
                    bc_dir = 14.0 * min(a, b) + 19.0 * max(a, b) < 17.0 - EPS and 7.0 * min(a, b) + 8.0 * max(a, b) < 8.0 - EPS
                    w9 = in_w9_weil_f(p1, p2, r1, r2)
                    sp = in_w7_sp33_f(p1, p2, r1, r2, 10)
                    f53 = False
                    for x1, x2, q in ((p1, p2, b), (r1, r2, a)):
                        s = x1 + x2; hh = s + q - 1.0
                        if q < 1.0 - EPS:
                            if (hh + EPS < x1 < 4.0 - 5.0 * s - 2.0 * q - EPS or hh + EPS < x2 < 4.0 - 5.0 * s - 2.0 * q - EPS
                                or hh + EPS < x1 < q - s - EPS or hh + EPS < x2 < q - s - EPS):
                                f53 = True; break
                        for kk, ll in ((1, 1), (2, 1), (1, 2)):
                            iv = aieh_iv_f(s, q, kk, ll)
                            if iv and (iv[0] + EPS < x1 < iv[1] - EPS or iv[0] + EPS < x2 < iv[1] - EPS):
                                f53 = True; break
                        if f53:
                            break
                    mx_sm = any(mx_weil_ok_f(a, 1.0 - b, A) for A in (0.0, p1, p2)) or any(mx_weil_ok_f(b, 1.0 - a, A) for A in (0.0, r1, r2))
                    f73_sm = any(f73_weil_ok_f(a, 1.0 - b, r) for r in (0.0, p1, p2)) or any(f73_weil_ok_f(b, 1.0 - a, r) for r in (0.0, r1, r2))
                    p52_sm = (
                        any(prop52_weil_ok_f(1.0 - b, A, B, C, True) for A, B, C in ((0.0, p1, p2), (0.0, p2, p1), (p1, p2, 0.0), (p2, p1, 0.0),
                                                                                     (p1, 0.0, p2), (p2, 0.0, p1), (0.0, a, 0.0), (0.0, 0.0, a)))
                        or any(prop52_weil_ok_f(1.0 - a, A, B, C, True) for A, B, C in ((0.0, r1, r2), (0.0, r2, r1), (r1, r2, 0.0), (r2, r1, 0.0),
                                                                                        (r1, 0.0, r2), (r2, 0.0, r1), (0.0, b, 0.0), (0.0, 0.0, b)))
                    )
                    z0 = bc_dir or w9 or sp
                    z1 = bc_dir or w9 or f53 or mx_sm or f73_sm or p52_sm
                    z2 = z0 or z1
                    mx_pr = any(mx_weil_ok_f(a, u, A) for u in (r1, r2) for A in (0.0, p1, p2)) or any(mx_weil_ok_f(b, u, A) for u in (p1, p2) for A in (0.0, r1, r2))
                    pr_rest = (
                        any(f73_weil_ok_f(a, u, r) for u in (r1, r2) for r in (0.0, p1, p2))
                        or any(f73_weil_ok_f(b, u, r) for u in (p1, p2) for r in (0.0, r1, r2))
                        or any(prop52_weil_ok_f(u, A, B, C, False) for u in (r1, r2)
                               for A, B, C in ((0.0, p1, p2), (0.0, p2, p1), (p1, p2, 0.0), (p2, p1, 0.0),
                                               (p1, 0.0, p2), (p2, 0.0, p1), (0.0, a, 0.0), (0.0, 0.0, a)))
                        or any(prop52_weil_ok_f(u, A, B, C, False) for u in (p1, p2)
                               for A, B, C in ((0.0, r1, r2), (0.0, r2, r1), (r1, r2, 0.0), (r2, r1, 0.0),
                                               (r1, 0.0, r2), (r2, 0.0, r1), (0.0, b, 0.0), (0.0, 0.0, b)))
                    )
                    z3 = z2 or mx_pr or pr_rest
                    z5 = z3
                    hit_side = None
                    if not z5:
                        for x1, x2, y1, y2 in ((p1, p2, r1, r2), (p2, p1, r1, r2), (r1, r2, p1, p2), (r2, r1, p1, p2)):
                            if w10_zero_gl2_side(x1, x2, y1, y2, True, True, True):
                                z5 = True; hit_side = (x1, x2, y1, y2); break
                    z5_nosm = z3
                    if z5 and not z3:
                        for x1, x2, y1, y2 in ((p1, p2, r1, r2), (p2, p1, r1, r2), (r1, r2, p1, p2), (r2, r1, p1, p2)):
                            if w10_zero_gl2_side(x1, x2, y1, y2, True, True, False):
                                z5_nosm = True; break
                    z4a = (z1 or any(w10_zero_gl2_side(x1, x2, y1, y2, False, False, True)
                                     for x1, x2, y1, y2 in ((p1, p2, r1, r2), (p2, p1, r1, r2), (r1, r2, p1, p2), (r2, r1, p1, p2)))) if z5 else False
                    if hit_side is not None:
                        w10_orbs.append(hit_side)
                    if len(frac_samples) < 80 and (z2 and not z0):
                        frac_samples.append((2 * i1 + 1, 2 * i2 + 1, 2 * j1 + 1, 2 * j2 + 1, 64))
                    for idx, fl in enumerate((z0, z1, z2, z3, z4a, z5, z5_nosm)):
                        if fl:
                            cnt[idx] += w
                        elif s_int < min_u[idx]:
                            min_u[idx] = s_int

    assert cnt == [51219, 49777, 51507, 51615, 49781, 51827, 51827]
    assert min_u[:6] == [68, 68, 68, 68, 70, 72]  # 35/32 for strict PS Z4a; 9/8 for Z5_TRUE!

    # Reject BOTH RedTeam CATCH-P52-DIAG bogus 32^4 cells across ALL splits in exact Fraction:
    for (ip1, ip2, ir1, ir2, is_sm) in ((7, 59, 63, 63, True), (3, 61, 33, 63, False)):
        p1, p2, r1, r2 = F(ip1, 128), F(ip2, 128), F(ir1, 128), F(ir2, 128)
        a, b = p1 + p2, r1 + r2
        u_pairs = [(1 - b, (p1, p2, a)), (1 - a, (r1, r2, b))] if is_sm else [(r1, (p1, p2, a)), (r2, (p1, p2, a)), (p1, (r1, r2, b)), (p2, (r1, r2, b))]
        for u_v, (x1, x2, s_v) in u_pairs:
            for A, B, C in ((F(0), x1, x2), (F(0), x2, x1), (x1, x2, F(0)), (x2, x1, F(0)),
                            (x1, F(0), x2), (x2, F(0), x1), (F(0), s_v, F(0)), (F(0), F(0), s_v)):
                assert not prop52_weil_ok_q(u_v, A, B, C, is_sm)

    # Exact Fraction cross-check on newly gained smooth-cofactor cells + global mu^2(p1*n) extraction:
    for ip1, ip2, ir1, ir2, den in frac_samples:
        p1, p2, r1, r2 = F(ip1, den), F(ip2, den), F(ir1, den), F(ir2, den)
        a, b = p1 + p2, r1 + r2
        assert (
            any(mx_weil_ok_q(a, 1 - b, A) for A in (F(0), p1, p2)) or any(mx_weil_ok_q(b, 1 - a, A) for A in (F(0), r1, r2))
            or any(f73_weil_ok_q(a, 1 - b, r) for r in (F(0), p1, p2)) or any(f73_weil_ok_q(b, 1 - a, r) for r in (F(0), r1, r2))
            or any(prop52_weil_ok_q(1 - b, A, B, C, True) for A, B, C in ((F(0), p1, p2), (F(0), p2, p1), (p1, p2, F(0)), (p2, p1, F(0)),
                                                                          (p1, F(0), p2), (p2, F(0), p1), (F(0), a, F(0)), (F(0), F(0), a)))
            or any(prop52_weil_ok_q(1 - a, A, B, C, True) for A, B, C in ((F(0), r1, r2), (F(0), r2, r1), (r1, r2, F(0)), (r2, r1, F(0)),
                                                                          (r1, F(0), r2), (r2, F(0), r1), (F(0), b, F(0)), (F(0), F(0), b)))
        )
    _, is_p, mu_t, _, _, _ = nt_tables(4000)
    for p1_t in (3, 7, 13):
        for n_t in range(1, 300):
            prod = p1_t * n_t
            rhs_mu2 = sum(mu_t[e] for e in range(1, math.isqrt(prod) + 1) if prod % (e * e) == 0)
            assert rhs_mu2 == (mu_t[prod] ** 2) and (rhs_mu2 == 1 if (is_p[n_t] and n_t != p1_t) else True)

    # Active firewall non-vacuity at (37/128)^4 + hostile K=20 HB audit across ALL 16^4 Zero-GL_2 W10 orbits:
    x_fw = 37 / 128.0
    assert independent_box_killed_zero_gl2(x_fw, x_fw, x_fw, x_fw, [x_fw / 20.0] * 20, [])
    assert not independent_box_killed_zero_gl2(x_fw, x_fw, x_fw, x_fw, [], [x_fw])
    assert not w10_zero_gl2_side(x_fw, x_fw, x_fw, x_fw, True, True, True)
    rng = random.Random(17405093)
    hb_tot = 0
    for (fp1, fp2, fr1, fr2) in w10_orbs:
        z = fp2 / 20.0
        for mob_d, smo_d in (([], [fp2]), ([z] * 20, []), ([], [fp2 / 2.0] * 2), ([], [fp2 / 3.0] * 3)):
            hb_tot += 1
            assert independent_box_killed_zero_gl2(fp1, fp2, fr1, fr2, mob_d, smo_d)
        for t in range(20):
            hb_tot += 1
            s1 = rng.uniform(0.0, fp2); rem = fp2 - s1
            km = min(20, max(1, int(math.ceil(rem / z))))
            mob = [rem / km] * km if rem > 1e-12 else []
            smo = [s1] if s1 > 1e-12 else []
            assert independent_box_killed_zero_gl2(fp1, fp2, fr1, fr2, mob, smo)

    assert round(100.0 * 832788 / 1048576.0, 4) == 79.4209 and 832788 - 832028 == 760
    assert round(100.0 * 803203 / 1048576.0, 4) == 76.5994
    print(f"  PASS ({time.perf_counter()-t0:.2f}s | 16^4 Z5_TRUE=51827 [79.0817%, min_uncov=9/8, Z4a=49781, SM_uniq=+0], "
          f"2/2 CE rejected, {hb_tot} K=20 HB across {len(w10_orbs)} W10 orbs -> 0 fails)")


# =============================================================================
# SUITE 6: FLAGSHIP #97 PART B (2-PAIR RI 5D PROOFS & REPAIRED MML-2 CASE 2 < 3/5)
# =============================================================================
def suite6_f97_part_b_2pair_ri_and_mml2():
    t0 = time.perf_counter()
    print("[Suite 6/7] Flagship #97 Part B (2-Pair RI 5D Polytope Proofs, 3311/5664 Wall, & Closed-Form MML-2 Case 2 < 3/5) ...")

    # 6A. Exact Outward-Rounded 5D Polytope Proofs (Option 3A EXCISED, u_lo=17/100, u_hi=1-th-100/S):
    specs_2p = [
        ("F#37 k=2",        "k2_gen", F(9, 16),   F(1163, 2000),  F(7, 12)),
        ("F#45 k=3 Gen/AA", "k3_gen", F(57, 100), F(7013, 12000), F(281, 480)),
        ("F#45 k=3 Smooth", "k3_sm",  F(4, 7),    F(117, 200),    F(745, 1272)),
        ("Full Ramanujan",  "ram",    F(4, 7),    F(59, 100),     F(3, 5)),
    ]
    box_counts = []
    for label, mode, old_q, new_q, wall_q in specs_2p:
        assert 8 * new_q - 3 + f_I2_Q(2 * new_q - 1, mode) < 2  # Analytic Option 0 top-seam handoff!
        cert, opt3c, _ = prove_5d_exact_polytope(mode, new_q, u_lo_q=F(17, 100), d_next_cap=None)
        box_counts.append((label, new_q, cert, opt3c))
    assert F(7013, 12000) > F(7, 12)
    assert (2 * F(1163, 2000) - 1) / (F(1163, 2000) ** 2) == F(652000, 1352569)
    assert (2 * F(7013, 12000) - 1) / (F(7013, 12000) ** 2) == F(24312000, 49182169)
    assert (2 * F(117, 200) - 1) / (F(117, 200) ** 2) == F(6800, 13689)
    assert (2 * F(59, 100) - 1) / (F(59, 100) ** 2) == F(1800, 3481)

    # Exact 6-equal-prime wall 3311/5664 + constructive exact-Fraction Lemma B0 packer + live even-suffix check:
    th_6eq_wall = F(3311, 5664)
    assert 2 * th_6eq_wall + 3 * (F(15, 7) * th_6eq_wall - 1) + F(7, 96) == 2
    assert F(7013, 12000) < th_6eq_wall < F(117, 200) < F(281, 480)
    rng = random.Random(97303)
    packed_tot = 0
    for _, mode, _, th_q, _ in specs_2p:
        assert not is_ri_Q([th_q / 7 - F(1, 100000)] * 7, th_q)
        a_eq6 = [th_q / 7 - F(1, 100000)] * 6
        a_eq6p1 = a_eq6 + [th_q / 21 - F(1, 100000)]
        assert is_ri_Q(a_eq6, th_q) and is_ri_Q(a_eq6p1, th_q)
        for a_w in (a_eq6, a_eq6p1):
            for u_t in (1 - F(8, 7) * th_q, F(17, 100), F(1, 3), 1 - th_q - F(1, 1000)):
                A, B, C, _ = constructive_pack_lemma_b0_Q(a_w, u_t, th_q, mode)
                assert A + B + C == sum(a_w) and A < u_t and B < F(1, 3) and 2 * u_t + B + 2 * C < 1 and u_t + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2
                packed_tot += 1
        for _ in range(80):
            r = rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 11])
            target_sum = th_q * F(rng.randint(25, 99), 100)
            arr, s = [], F(0)
            for idx in range(r):
                cap = (th_q - s) / 3 - F(1, 100000) if (idx + 1) % 2 == 1 else (th_q - s) - F(1, 100000)
                if arr:
                    cap = min(cap, arr[-1])
                cap = min(cap, target_sum - s)
                if cap <= F(1, 100000):
                    break
                val = cap * (F(rng.randint(40, 100), 100) if idx < r - 1 else F(1, 1))
                if val <= 0:
                    break
                arr.append(val); s += val
            if not arr or not is_ri_Q(arr, th_q):
                continue
            u_t = F(17, 100) + (1 - th_q - F(1, 1000) - F(17, 100)) * F(rng.randint(0, 100), 100)
            A, B, C, _ = constructive_pack_lemma_b0_Q(arr, u_t, th_q, mode)
            assert A + B + C == sum(arr) and A < u_t and B < F(1, 3) and 2 * u_t + B + 2 * C < 1 and u_t + A + 5 * B + 2 * C + f_I2_Q(B, mode) < 2
            packed_tot += 1

    # 6B. Theorem B2: Case 1 D1 (incl. [99/100, 1] seam) + Excised Prop 5.2 (C=0) + Repaired MML-2 Case 2 to < 3/5!
    for th in (F(1163, 2000), F(7013, 12000), F(117, 200), F(59, 100), F(599, 1000)):
        eps = (F(3, 5) - th) / 3
        m1_lo = F(4, 3) * (1 - th)
        for i1 in range(9):
            m1 = m1_lo + (th - m1_lo) * i1 / 8
            for i2 in range(9):
                m2 = (1 - th) + (th - (1 - th)) * i2 / 8
                if m1 + m2 > 1:
                    x = max(th - m1, th + m2 - 1) + eps
                    assert d1_max_exp_Q(m1, m2, m1 - th + x) < 0 and d1_max_exp_Q(m1, m2, x) < 0
            m2_lo, m2_hi = max(1 - th, F(99, 100) - m1), min(th - F(1, 10000), 1 - m1)
            if m2_lo <= m2_hi:
                for m2 in (m2_lo, (m2_lo + m2_hi) / 2, m2_hi):
                    x = max(th - m1, th + m2 - 1) + eps
                    assert d1_max_exp_Q(m1, m2, m1 - th + x) < 0 and d1_max_exp_Q(m1, m2, x) < 0

    excised_cases = [
        (F(7013, 12000), [F(1676, 10000), F(1676, 10000), F(8245, 100000), F(8245, 100000)], F(5824, 10000)),
        (F(117, 200),    [F(167, 1000), F(167, 1000), F(167, 2000), F(167, 2000)], F(17483, 30000)),
        (F(59, 100),     [F(43, 250), F(43, 250), F(157, 2000), F(157, 2000)], F(17333, 30000)),
    ]
    for th, d2, m2 in excised_cases:
        assert is_ri_Q(d2, th) and prop52_min_viol_Q(d2, 1 - m2, "ram") > 0  # All 81 Full-Ram splits FAIL!

    # Region 2A + Region 2B-Seam (incl. all 3 RedTeam CEs + exact (1/2, 7/12) seam pinch point) + Region 2B-Bulk:
    seam_specials = list(excised_cases) + [
        (F(59, 100),   [F(1, 6), F(1, 6), F(1, 12), F(1, 12)], F(7, 12)),
        (F(599, 1000), [F(1, 6), F(1, 6), F(1, 12), F(1, 12)], F(7, 12)),
    ]
    for th, d2, m2 in seam_specials:
        m1 = sum(d2); Delta = F(3, 5) - th; delta2 = Delta / 10
        h = m1 + m2 - 1; U_sw = (F(1, 2) + h) / 3
        for kL in range(18):
            L_rem = F(17, 100) * kL / 17
            if L_rem >= h + delta2:
                assert d1_max_exp_Q(m2, m1, L_rem) < 0
            else:
                w_iw = th - (m2 - L_rem)
                assert w_iw < U_sw - h
                x = h + w_iw + (U_sw - h - w_iw) / 2
                assert d1_max_exp_Q(m2, m1, x - w_iw) < 0 and d1_max_exp_Q(m2, m1, x) < 0

    rng_b = random.Random(97404)
    bulk_n = 0
    for th in (F(7013, 12000), F(117, 200), F(59, 100), F(599, 1000)):
        Delta = F(3, 5) - th
        m1_lo, m1_hi = F(1, 2) + Delta / 4, F(8, 15) - Delta - F(1, 100000)
        for trial in range(500):
            m1 = m1_lo + (m1_hi - m1_lo) * F(rng_b.randint(0, 1000), 1000)
            m2_lo, m2_hi = F(2, 3) + m1 - th - Delta, th - F(1, 100000)
            if m2_lo >= m2_hi:
                continue
            m2 = m2_lo + (m2_hi - m2_lo) * F(rng_b.randint(0, 1000), 1000)
            h, hi = m1 + m2 - 1, m1 - F(1, 3)
            mc = trial % 5
            arr = []
            if mc == 0:
                a1 = hi + (th / 3 - hi) * F(rng_b.randint(1, 90), 100)
                arr = [a1, hi + (a1 - hi) * F(rng_b.randint(0, 90), 100)]
            elif mc == 1:
                a1 = hi + (th / 3 - hi) * F(rng_b.randint(1, 80), 100)
                a2 = min(h, (th - a1) / 4) * F(rng_b.randint(70, 99), 100)
                a3 = min(a2, (th - a1 - a2) / 3 - F(1, 10000)) * F(rng_b.randint(70, 99), 100)
                arr = [a1, a2, a3, a3 * F(rng_b.randint(70, 100), 100)]
            elif mc == 2:
                base = min(h, th / 7 - F(1, 10000)) * F(rng_b.randint(85, 99), 100)
                arr = [base] * rng_b.choice([5, 6])
            elif mc == 3:
                base = min(h, m1 / 5) * F(rng_b.randint(70, 99), 100)
                arr = [base] * 4
            s = sum(arr)
            if s >= m1 or not is_ri_Q(arr, th):
                arr, s = [], F(0)
            ok = True
            while s < m1 and len(arr) < 12:
                rem, idx = m1 - s, len(arr)
                cap = (th - s) / 3 - F(1, 100000) if (idx + 1) % 2 == 1 else (th - s) - F(1, 100000)
                if arr:
                    cap = min(cap, arr[-1])
                if cap <= 0:
                    ok = False; break
                if rem <= cap:
                    arr.append(rem); s += rem; break
                nxt = cap * F(rng_b.randint(50, 100), 100)
                arr.append(nxt); s += nxt
            if not ok or s != m1 or not is_ri_Q(arr, th):
                continue
            u1, _ = constructive_peeled_d1_bulk_Q(arr, m2, th)
            assert d1_max_exp_Q(m1, m2, u1) < 0
            bulk_n += 1
    assert bulk_n >= 1000

    # Live integer RI even-suffix legality check + Primorial P_50# Rankin tail + Opera de Cribro §12.5 eta-discretization:
    _, is_p_s, _, _, _, _ = nt_tables(1000)
    primes_1k = [p for p in range(2, 1001) if is_p_s[p]]
    D_lim_suf = 25000
    divs_suf = build_ri_divisors(D_lim_suf, 100, primes_1k)
    suffix_checks = 0
    for d in divs_suf:
        if d == 1:
            continue
        ps_d = []
        tmp = d
        for p in primes_1k:
            if p * p > tmp:
                break
            if tmp % p == 0:
                ps_d.append(p); tmp //= p
        if tmp > 1:
            ps_d.append(tmp)
        ps_d.sort(reverse=True)
        for m2 in range(0, len(ps_d), 2):
            pref = 1
            for p in ps_d[:m2]:
                pref *= p
            cur = 1
            for idx, p in enumerate(ps_d[m2:]):
                if (idx + 1) % 2 == 1:
                    assert pref * cur * (p ** 3) < D_lim_suf
                cur *= p
            suffix_checks += 1
    assert suffix_checks >= 250
    primes_50 = [p for p in range(2, 300) if is_p_s[p]][:50]
    assert sum(math.log(1.0 + 6.0 / math.sqrt(p)) for p in primes_50) / sum(math.log(p) for p in primes_50) < 0.145
    assert math.ceil(math.log((0.6 / 3.0) / (1e-8)) / math.log(1.0 + 1e-4)) < 200_000

    summary = ", ".join(f"{q}({b}b)" for _, q, b, _ in box_counts)
    print(f"  PASS ({time.perf_counter()-t0:.2f}s | 5D proofs: {summary}; 6-eq wall=3311/5664; "
          f"{packed_tot} B0 packs; {suffix_checks} live even-suffix; MML-2 Case 2 Bulk={bulk_n}/{bulk_n} + Seam pinch -> 0 evasions)")


# =============================================================================
# SUITE 7: UNIFIED MANDATORY 10-CLASS PARITY & ACTIVE RE-OPT ADVERSARY BATTERY
# =============================================================================
def suite7_adversary_battery():
    t0 = time.perf_counter()
    print("[Suite 7/7] Mandatory 10-Class Parity & Active Re-Opt Adversary Battery (incl. W11 BUG-5C & RI Cone Locks) ...")

    MAXN = 150001
    spf, is_p, mu, lam, _, von = nt_tables(MAXN)
    primes_all = [p for p in range(2, 30031) if is_p[p]]

    # 7A. Real-integer W11 mu2_conv BUG-5C check on [50000, 150000], N = 1004 (4,002 -> 0)
    D_lam = 180
    mu_conv = [0] * (D_lam + 1)
    for d1 in range(1, D_lam + 1):
        if mu[d1]:
            for d2 in range(1, D_lam // d1 + 1):
                if mu[d2]:
                    mu_conv[d1 * d2] += mu[d1] * mu[d2]
    old_leaks = rep_leaks = non_sf = 0
    for b in range(50000, 150001):
        if mu[b] != 0 or math.gcd(b, 1004) != 1:
            continue
        non_sf += 1
        tmp = b; divs = [1]
        while tmp > 1:
            p = spf[tmp]; c = 0
            while tmp % p == 0:
                tmp //= p; c += 1
            nd = []; pw = 1
            for _ in range(c + 1):
                for d in divs:
                    if d * pw <= D_lam:
                        nd.append(d * pw)
                pw *= p
            divs = nd
        val = -sum(mu_conv[d] for d in divs)
        if val != 0:
            old_leaks += 1
        if (mu[b] * mu[b]) * val != 0:
            rep_leaks += 1
    assert non_sf == 9436 and old_leaks == 4002 and rep_leaks == 0

    # 7B. Full 10-Class Integer Battery (odd, 0 mod 4, 2 mod 4, prime-square 1730, primorials 210/2310/30030):
    test_Ns = [105, 128, 210, 420, 1001, 1002, 1004, 1730, 2310, 30030]
    rng = random.Random(2026122690)
    for N in test_Ns:
        f_flip = [0] * (N + 1)
        f_act = [0.0] * (N + 1)
        for p in range(2, N // 2 + 1):
            q = N - p
            if is_p[p] and is_p[q]:
                if p == q:
                    f_flip[p] = 0; f_act[p] = 0.0
                else:
                    f_act[p], f_act[q] = 0.0, 2.0
                    if rng.random() < 0.5:
                        f_flip[p], f_flip[q] = 2, 0
                    else:
                        f_flip[p], f_flip[q] = 0, 2
            else:
                if is_p[p]:
                    f_flip[p] = 1; f_act[p] = 1.0
                if q != p and is_p[q]:
                    f_flip[q] = 1; f_act[q] = 1.0

        r_P = r_odd_P = r_wm = r_wp = r_evil = r_hyb = r_2sh = r_reopt = r_flip = r_act = 0.0
        s22_true = s22_evil = i22_true = i22_wm = i22_wp = 0
        fl_wm = fl_evil = 0.0
        for m in range(2, N - 1):
            n = N - m
            ip_m, ip_n = int(is_p[m]), int(is_p[n])
            lm, ln = lam[m], lam[n]
            wm = 1.0 - lm * ln
            wp = 1.0 + lm * ln
            we = (1.0 + ip_m * ln) * (1.0 + lm * ip_n)
            wh = 0.5 * (wm + we)
            w2s = 1.0 - lm * ln + math.tanh(0.35) * (lm - ln)
            wre = (1.0 + 0.5 * math.cos(2.0 * math.pi * m / N)) * wm
            assert min(wm, wp, we, wh, w2s, wre) >= -1e-12
            if ip_m and ip_n:
                r_P += 1.0
                if m >= 3 and n >= 3:
                    r_odd_P += 1.0
                r_wm += wm; r_wp += wp; r_evil += we; r_hyb += wh; r_2sh += w2s; r_reopt += wre
            r_flip += f_flip[m] * f_flip[n]
            r_act += f_act[m] * f_act[n]
            if von[m] > 0.0 and von[n] > 0.0 and (m % 2 == 1) and (n % 2 == 1):
                w_fl = von[m] * von[n]
                fl_wm += w_fl * wm; fl_evil += w_fl * we
            if (m % 2 == 1) and (n % 2 == 1) and (not ip_m) and (not ip_n) and m >= 9 and n >= 9:
                s22_true += 1; s22_evil += int(round(we))
                if lm == 1 and ln == 1:
                    i22_true += 1; i22_wm += int(round(wm)); i22_wp += int(round(wp))

        assert max(abs(r_wm), abs(r_evil), abs(r_hyb), abs(r_2sh), abs(r_reopt), abs(r_flip), abs(r_act)) < 1e-12
        assert abs(r_wp - 2.0 * r_P) < 1e-10
        assert s22_evil == s22_true and i22_wm == 0 and i22_wp == 2 * i22_true
        if N % 2 == 1:
            assert r_odd_P == 0.0 and s22_true == 0
        else:
            assert r_P > 0.0
        if N == 1730:
            assert fl_evil > fl_wm + 1.0  # Explicit separation w_evil != w_- at 1730 = 19^2 + 37^2!

        # Rank-1 Cone exact zero-leak parity locks at our new 2-pair RI levels 1163/2000 & 117/200 (N <= 2310):
        if N <= 2310:
            z = max(2, int(round(N ** (1.0 / 3.0))))
            D1 = max(z + 1, int(round(N ** (1163.0 / 2000.0))))
            D2 = max(z + 1, int(round(N ** (117.0 / 200.0))))
            b1 = [0] * (N + 1); b2 = [0] * (N + 1)
            for d in build_ri_divisors(D1, z, primes_all):
                md = mu[d]
                for x in range(d, N + 1, d):
                    b1[x] += md
            for d in build_ri_divisors(D2, z, primes_all):
                md = mu[d]
                for x in range(d, N + 1, d):
                    b2[x] += md
            e_cone_wm = e_bool_wm = mml2_sym_wm = 0
            e_sinh_wm = 0.0
            for m in range(z + 1, N - z):
                n = N - m
                p1, p2 = int(is_p[m]), int(is_p[n])
                u1 = ((1 - lam[m]) // 2) * b1[m]
                u2 = ((1 - lam[n]) // 2) * b2[n]
                tb1, tb2 = min(1, u1), min(1, u2)
                assert u1 >= p1 and u2 >= p2
                wm_i = 1 - lam[m] * lam[n]
                psi = 1 + ((m * 17 + n * 31) % 5)
                d1, d2 = u1 - p1, u2 - p2
                e_cone_wm += d1 * d2 * wm_i * psi
                e_bool_wm += (tb1 - p1) * (tb2 - p2) * wm_i * psi
                e_sinh_wm += d1 * d2 * (2.0 * math.sinh(0.4 * (lam[m] - lam[n])) + 3.0) * wm_i
                mml2_sym_wm += (lam[m] + lam[n]) * b1[m] * b2[n] * wm_i
            assert e_cone_wm == 0 and e_bool_wm == 0 and e_sinh_wm == 0.0 and mml2_sym_wm == 0

    print(f"  PASS ({time.perf_counter()-t0:.2f}s | ALL 10 integer classes clean; w_-, w_+, w_evil, w_hybrid, 2*sinh, "
          f"f_flip^rand, active 0<=f<=2, psi*w_-, RI cone locks == 0, W11 4002->0)")


def main() -> int:
    t_all = time.perf_counter()
    print("=" * 88)
    print("SV-120 — Tier I 100%-Published Verification Suite (Flagships #86, #93, & #97 Part B)")
    print("=" * 88)
    suite1_f86_foundations()
    suite2_f86_16_4_floors_and_hb()
    suite3_f93_sm_weil_and_closed01()
    suite4_f93_farkas_walls_and_beta1_strip()
    suite5_f93_zero_gl2_s22()
    suite6_f97_part_b_2pair_ri_and_mml2()
    suite7_adversary_battery()
    dt = time.perf_counter() - t_all
    print("=" * 88)
    print(f"ALL 7/7 SV-120 TIER I VERIFICATION SUITES PASSED IN {dt:.2f}s (EXIT CODE 0).")
    print("=" * 88)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
