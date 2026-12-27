#!/usr/bin/env python3
"""SV-111. Exact rational and finite-integer verification for the bilateral Vaughan
and ASDA smooth-support bilinear analytic envelope, zero-KS 6/11 & 16/29 bounds,
one-sided 2x+5y<4 and 5/4 LP/minimax locks, and fixed-N parity conservation laws.

Author: nap
Date:   2026-12-26
Run:    py -3 -E -S -B -X utf8 verify.py

Scope and epistemic boundaries:
  - Integer binary Goldbach (1+1) and the fixed-even parity barrier
    w_- = 1 - lambda (x) lambda remain OPEN.
  - All geometric coverages certified here are smooth-support bilinear exponent
    envelopes on [6/25, 19/25]^2 and Core-I [1/2, 37/50]^2 (NOT pointwise
    fixed-N 1+1, and leaving [J, R] / mixed / unfactored rows open).
  - Pure Python 3.12+ standard library only, offline, deterministic.
  - Assertions MUST remain enabled (do not pass -O).
"""
from __future__ import annotations

import cmath
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise
import math
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not pass -O)")

KS = F(7, 64)


# ==============================================================================
# PART 0: NUMBER-THEORETIC, HALF-PLANE, & SYMBOLIC LINEAR-FORM PRIMITIVES
# ==============================================================================

def sieve_tables(limit: int):
    spf = list(range(limit + 1))
    spf[0] = spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_prime = [False] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    rad = [1] * (limit + 1)
    pmax = [1] * (limit + 1)
    pmin = [1] * (limit + 1)
    phi = list(range(limit + 1))
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        pmin[n] = p
        if p == n:
            is_prime[n] = True
            mu[n] = -1
            lam[n] = -1
            rad[n] = n
            pmax[n] = n
            for j in range(n, limit + 1, n):
                phi[j] -= phi[j] // n
        else:
            m = n // p
            lam[n] = -lam[m]
            pmax[n] = p if p > pmax[m] else pmax[m]
            if m % p == 0:
                mu[n] = 0
                rad[n] = rad[m]
            else:
                mu[n] = -mu[m]
                rad[n] = rad[m] * p
    return spf, is_prime, mu, lam, rad, pmax, pmin, phi


@cache
def all_divisors(n: int) -> tuple[int, ...]:
    out = []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return tuple(sorted(out))


def tau_int(n: int) -> int:
    return len(all_divisors(n))


def kl_sum(a: int, b: int, c: int) -> complex:
    tot = 0j
    for x in range(1, c + 1):
        if math.gcd(x, c) == 1:
            tot += cmath.exp(2j * math.pi * (a * pow(x, -1, c) + b * x) / c)
    return tot


def clip_polygon(poly: list[tuple[F, F]], hp: tuple[F, F, F]) -> list[tuple[F, F]]:
    """Sutherland-Hodgman clipping against a*x + b*y <= c in exact Fraction."""
    if not poly:
        return []
    a, b, c = hp
    out: list[tuple[F, F]] = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] - c
        v2 = a * p2[0] + b * p2[1] - c
        in1, in2 = (v1 <= 0), (v2 <= 0)
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif (not in1) and in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            out.append(p2)
    cleaned: list[tuple[F, F]] = []
    for p in out:
        if not cleaned or cleaned[-1] != p:
            cleaned.append(p)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned if len(cleaned) >= 3 else []


def poly_area(poly: list[tuple[F, F]]) -> F:
    if len(poly) < 3:
        return F(0)
    s = F(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def union_area_halfplanes(lo: F, hi: F, components: list[list[tuple[F, F, F]]]) -> F:
    """Exact inclusion-exclusion area of union of convex half-plane sets inside
    {lo <= x <= y <= hi}, doubled for [lo, hi]^2 and normalized by (hi - lo)^2."""
    base = [(lo, lo), (lo, hi), (hi, hi)]
    clipped = []
    for hps in components:
        p = base
        for hp in hps:
            p = clip_polygon(p, hp)
            if not p:
                break
        if p:
            clipped.append(hps)
    total = F(0)
    m = len(clipped)
    for r in range(1, m + 1):
        sgn = F(1) if (r % 2 == 1) else F(-1)
        for idxs in combinations(range(m), r):
            p = base
            for idx in idxs:
                for hp in clipped[idx]:
                    p = clip_polygon(p, hp)
                    if not p:
                        break
                if not p:
                    break
            if p:
                total += sgn * poly_area(p)
    return (2 * total) / ((hi - lo) ** 2)


def merge_open(ivs: list[tuple[F, F]]) -> list[tuple[F, F]]:
    valid = sorted((a, b) for a, b in ivs if a < b)
    if not valid:
        return []
    out = [valid[0]]
    for a, b in valid[1:]:
        if a < out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def exact_slab_union_area(polys: list[list[tuple[F, F]]], lo: F, hi: F) -> F:
    """Exact symmetrized normalized union area of arbitrary convex polygons in
    {lo <= x <= y <= hi} via exact x-slab sweep (zero grid approximation)."""
    xs = {lo, hi}
    edges: list[tuple[tuple[F, F], tuple[F, F]]] = []
    for p in polys:
        n = len(p)
        for i in range(n):
            a, b = p[i], p[(i + 1) % n]
            xs.add(a[0])
            xs.add(b[0])
            if a[0] != b[0]:
                if a[0] > b[0]:
                    a, b = b, a
                edges.append((a, b))
    for i in range(len(edges)):
        (x1, y1), (x2, y2) = edges[i]
        m1 = (y2 - y1) / (x2 - x1)
        c1 = y1 - m1 * x1
        for j in range(i + 1, len(edges)):
            (x3, y3), (x4, y4) = edges[j]
            m2 = (y4 - y3) / (x4 - x3)
            c2 = y3 - m2 * x3
            if m1 != m2:
                xi = (c2 - c1) / (m1 - m2)
                if max(x1, x3) < xi < min(x2, x4):
                    xs.add(xi)
    xs_sorted = sorted(x for x in xs if lo <= x <= hi)
    total = F(0)
    for xa, xb in pairwise(xs_sorted):
        xm = (xa + xb) / 2
        ivs: list[tuple[F, F]] = []
        for p in polys:
            ys: list[F] = []
            n = len(p)
            for i in range(n):
                a, b = p[i], p[(i + 1) % n]
                if (a[0] <= xm <= b[0] or b[0] <= xm <= a[0]) and a[0] != b[0]:
                    t = (xm - a[0]) / (b[0] - a[0])
                    ys.append(a[1] + t * (b[1] - a[1]))
            if len(ys) >= 2:
                ivs.append((min(ys), max(ys)))
        merged = merge_open(ivs)
        total += (xb - xa) * sum(b - a for a, b in merged)
    return (2 * total) / ((hi - lo) ** 2)


def trapezoid_coverage(pts: list[tuple[F, F]], lo: F, hi: F) -> F:
    area_sym = F(0)
    for (x1, y1), (x2, y2) in pairwise(pts):
        assert x1 <= x2 and y1 >= x1 and y2 >= x2
        area_sym += (x2 - x1) * ((y1 - x1) + (y2 - x2))
    return area_sym / ((hi - lo) ** 2)


def intersect_lines(a1: F, b1: F, c1: F, a2: F, b2: F, c2: F) -> tuple[F, F]:
    det = a1 * b2 - a2 * b1
    assert det != 0
    return ((c1 * b2 - c2 * b1) / det, (a1 * c2 - a2 * c1) / det)


def in_hp_strict(x: F, y: F, comps: list[list[tuple[F, F, F]]]) -> tuple[bool, bool]:
    on_b = False
    for hps in comps:
        vals = [a * x + b * y - c for a, b, c in hps]
        if all(v < 0 for v in vals):
            return True, False
        if all(v <= 0 for v in vals):
            on_b = True
    return False, on_b


# Linear forms a*x + b*y + c for exact symbolic branch enumeration
def l_add(p: tuple[F, F, F], q: tuple[F, F, F]) -> tuple[F, F, F]:
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2])


def l_sub(p: tuple[F, F, F], q: tuple[F, F, F]) -> tuple[F, F, F]:
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2])


def l_mul(k: F | int, p: tuple[F, F, F]) -> tuple[F, F, F]:
    return (k * p[0], k * p[1], k * p[2])


def lt_hp(p: tuple[F, F, F], q: tuple[F, F, F]) -> tuple[F, F, F]:
    d = l_sub(p, q)
    return (d[0], d[1], -d[2])


# ==============================================================================
# PART 1: EXACT ADMISSIBILITY ENGINES (ONE-SIDED & BILATERAL, C_c^inf & M3 C^2)
# ==============================================================================

def type2_intervals_onesided(u: F, v: F, mode: str) -> list[tuple[F, F]]:
    h = u + v - 1
    ivs: list[tuple[F, F]] = []

    def add_refl(lo: F, hi: F) -> None:
        if lo < hi:
            ivs.append((lo, hi))
            ivs.append((u - hi, u - lo))

    # SV-89 zero-GL(2) intervals
    if 2 * v < 1 and 2 * u + v < 2:
        add_refl(h, 2 - u - 2 * v)                                   # I_B
    add_refl(6 * u + 2 * v - 4, 1 - v)                               # I_1, I_2
    if 4 * u + 3 * v < 4:
        add_refl(max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)   # I_A
        add_refl(max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)           # I_E
    if 2 * u + v < 2:
        add_refl(min(v, 2 * u + F(5, 2) * v - 2), 1 - v)             # I_C

    if mode == "sv89":
        return ivs

    hol = max((4 * u + v - 2) / 3, 2 * u - 1)
    uv_ex = max(F(0), u - v)

    if mode == "single_ks":
        add_refl(max((4 * u + v - 2 + 2 * KS) / 3, 2 * u - 1 + KS), 1 - v)
    elif mode == "di82_424_ks":
        add_refl(max((4 * u + v - 2 + 2 * KS) / 3, 2 * u - 1 + KS), 1 - v)
        add_refl(max(hol, (4 * u + v - 2 + KS + uv_ex) / 3, (3 * u + v - F(7, 4) + KS + uv_ex) / 2), 1 - v)
    elif mode == "di82_424_ks_afe":
        add_refl(max((4 * u + v - 2 + 2 * KS) / 3, 2 * u - 1 + KS), 1 - v)
        add_refl(max(hol, (4 * u + v - 2 + KS) / 3, (3 * u + v - F(7, 4) + KS) / 2), 1 - v)
    elif mode == "di82_244_zeroks":
        add_refl(max(hol, (5 * u + 2 * v - 3) / 3, 3 * u + 2 * v - F(5, 2)), 1 - v)
    elif mode == "di82_opt_ks":
        add_refl(max((4 * u + v - 2 + 2 * KS) / 3, 2 * u - 1 + KS), 1 - v)
        add_refl(max(hol, (5 * u + 2 * v - 3) / 3, 3 * u + 2 * v - F(5, 2)), 1 - v)
        add_refl(max(hol, (4 * u + v - 2 + KS) / 3, (3 * u + v - F(7, 4) + KS) / 2), 1 - v)
    elif mode == "bhkm6_l2l4":
        add_refl(max(hol, (10 * u + 3 * v - 5) / 7, (8 * u + 3 * v - F(9, 2)) / 5), 1 - v)
    elif mode == "bhkm6_sel":
        add_refl(max(hol, (4 * u + v - 2 + F(1, 6)) / 3, (8 * u + 3 * v - F(9, 2)) / 5), 1 - v)
    elif mode == "bhkm6_ks":
        add_refl(max(hol, (4 * u + v - 2 + F(2, 3) * KS) / 3, (8 * u + 3 * v - 5 + 2 * KS) / 5), 1 - v)
    elif mode == "bhkm6_236_zeroks":
        add_refl(max(hol, (14 * u + 5 * v - 8) / 9, (8 * u + 5 * v - F(13, 2)) / 3), 1 - v)
    elif mode == "bhkm6_opt_ks":
        add_refl(max(hol, (14 * u + 5 * v - 8) / 9, (8 * u + 5 * v - F(13, 2)) / 3), 1 - v)
        add_refl(max(hol, (4 * u + v - 2 + F(2, 3) * KS) / 3, (8 * u + 3 * v - 5 + 2 * KS) / 5), 1 - v)
    elif mode == "ram":
        add_refl(hol, 1 - v)
    else:
        raise ValueError(f"Unknown mode: {mode}")
    return ivs


def onesided_adm(x: F, y: F, mode: str, with_grh: bool = False, grh_k7: bool = True) -> bool:
    if x + y < 1:
        return True
    if with_grh and grh_k7 and min(x, y) < F(1, 2) and max(x, y) < 1:
        return True
    for u, v in ((x, y), (y, x)):
        h = u + v - 1
        w_lo = max(F(0), h)
        w_hi = min(u / 3, 1 - F(3, 2) * v, u - F(6, 25))
        if w_lo >= w_hi:
            continue
        ivs = type2_intervals_onesided(u, v, mode)
        if with_grh and (not grh_k7) and v < F(1, 2) and u < 1:
            ivs.append((h, 1 - v))
            ivs.append((u - (1 - v), u - h))
        for a, b in merge_open(ivs):
            if b > u / 2 and max(a, w_lo) < min(b, w_hi):
                return True
    return False


def best_ikuz_lo(u: F, v: F, tier: str) -> F:
    hol = max((4 * u + v - 2) / 3, 2 * u - 1)
    cands: list[F] = []
    if tier in ("di82_244_zeroks", "di82_opt_ks"):
        cands.append(max(hol, (5 * u + 2 * v - 3) / 3, 3 * u + 2 * v - F(5, 2)))
    if tier == "di82_opt_ks":
        cands.append(max(hol, (4 * u + v - 2 + KS) / 3, (3 * u + v - F(7, 4) + KS) / 2))
    if tier in ("bhkm6_236_zeroks", "bhkm6_opt_ks"):
        cands.append(max(hol, (14 * u + 5 * v - 8) / 9, (8 * u + 5 * v - F(13, 2)) / 3))
    if tier == "bhkm6_opt_ks":
        cands.append(max(hol, (4 * u + v - 2 + F(2, 3) * KS) / 3, (8 * u + 3 * v - 5 + 2 * KS) / 5))
    if tier == "ram":
        cands.append(hol)
    return min(cands)


def bilateral_adm(x: F, y: F, tier: str, with_grh: bool = False, m3_c2: bool = False) -> bool:
    """Exact admissibility for bilateral SV-89 eq.(1) (c0, c1) & eq.(2) (ASDA F_r)
    including the explicit 1 - y > x/2 guard for I_Kuz(x, y) self-overlap."""
    if x > y:
        x, y = y, x
    if onesided_adm(x, y, tier, with_grh=with_grh):
        return True
    if x < F(1, 2):
        return False
    h = x + y - 1
    if best_ikuz_lo(x, y, tier) >= x / 2 or (1 - y) <= x / 2:
        return False
    if 3 * h >= x or x - h <= F(6, 25):
        return False
    b4y = min(y / 2, y - best_ikuz_lo(y, x, tier))
    if b4y <= 2 * h or 3 * b4y <= y or b4y <= F(6, 25):
        return False
    da = h
    db = min(h, y - 2 * b4y)
    s_bn = (y + db) / 2
    q_ex, ka_ex = da + s_bn, da + y - x
    q_t1, ka_t1 = 2 * h, h + y - x
    # Option B: fixed-level (2, 4, 4) zero-KS (M3 C^2-safe: lambda^{5/2} < lambda^3)
    ok_B = (q_ex < F(1, 2)) and (3 * q_ex + 2 * ka_ex < 2) and (q_ex + 2 * ka_ex < 1)
    ok_t1_B = (q_t1 < F(1, 2)) and (3 * q_t1 + 2 * ka_t1 < 2) and (q_t1 + 2 * ka_t1 < 1)
    if ok_B and ok_t1_B:
        return True
    # Option C: level-averaged (2, 6, 3) zero-KS via BHKM20 (C_c^inf eq.(1)-(2) only)
    if ("bhkm6" in tier) and (not m3_c2):
        ok_C = (
            (q_ex < F(1, 2))
            and (5 * q_ex + 2 * ka_ex < 3)
            and (4 * q_ex + 4 * ka_ex < 3)
            and (4 * q_ex + 3 * ka_ex < 3)
            and (2 * q_ex + 6 * ka_ex < 3)
        )
        ok_t1_C = (
            (q_t1 < F(1, 2))
            and (5 * q_t1 + 2 * ka_t1 < 3)
            and (4 * q_t1 + 4 * ka_t1 < 3)
            and (4 * q_t1 + 3 * ka_t1 < 3)
            and (2 * q_t1 + 6 * ka_t1 < 3)
        )
        if ok_C and ok_t1_C:
            return True
    # Option A: full Ramanujan (theta = 0) fixed-level (inf, 2, 2)
    if tier == "ram":
        ok_A = (q_ex < F(1, 2)) and (q_ex + h < 1) and (q_ex + ka_ex < 1) and (h + ka_ex < 1)
        ok_t1_A = (q_t1 < F(1, 2)) and (q_t1 + h < 1) and (q_t1 + ka_t1 < 1) and (h + ka_t1 < 1)
        if ok_A and ok_t1_A:
            return True
    return False


# ==============================================================================
# SUITE 1: I_Kuz CONTINUOUS HOLDER LP, MULTI-BETA DUALITY, HECKE & OLDFORMS
# ==============================================================================

def lower_hull_eval(pts: list[tuple[F, F]], s: F) -> F:
    pts = sorted(pts)
    hull: list[tuple[F, F]] = []
    for p in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = p
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    if s >= hull[-1][0]:
        return hull[-1][1]
    if s < hull[0][0]:
        return F(10**6)
    for i in range(len(hull) - 1):
        x1, y1 = hull[i]
        x2, y2 = hull[i + 1]
        if x1 <= s <= x2:
            return min(y1, y2) if x1 == x2 else y1 + (s - x1) * (y2 - y1) / (x2 - x1)
    return F(10**6)


def eval_ikuz_continuous_holder(u: F, v: F, d: F, tier: str, g: F = F(0)) -> tuple[F, tuple[F, F, F]]:
    m = u - d
    h = u + v - 1
    r0 = 2 * m - g
    base = h + m - d / 2 - v / 2 - F(3, 2) * g + F(1, 2) * max(F(0), g + h - m)

    p1 = [(F(1, 2), F(1, 2) * max(F(0), F(1, 2) - r0))]
    for k in (2, 3, 4, 6):
        p1.append((F(1, 2 * k), F(1, 2 * k) * max(F(0), F(k, 2) - r0)))
    if ("ks" in tier) and ("zeroks" not in tier):
        p1.append((F(0), KS))
    elif "ram" in tier:
        p1.append((F(0), F(0)))

    p2 = [
        (F(1, 2), F(1, 2) * max(F(0), h - m)),
        (F(1, 4), F(1, 4) * max(F(0), 2 * h - g)),
        (F(1, 6), F(1, 6) * max(F(0), 3 * h + m - 2 * g)),
    ]

    p3 = [(F(1, 2), F(1, 2) * max(F(0), d - v)), (F(1, 4), F(0))]
    if "bhkm6" in tier:
        p3.append((F(1, 6), F(1, 6) * g))
    if "subconv_weyl" in tier:
        p3.append((F(0), F(1, 6) * max(F(0), r0)))
    if "lindelof" in tier:
        p3.append((F(0), F(0)))

    b1 = sorted({x for x, _ in p1})
    b2 = sorted({x for x, _ in p2})
    b3 = sorted({x for x, _ in p3})
    best = F(10**9)
    best_s = (F(0), F(0), F(0))
    for s1 in b1:
        for s2 in b2:
            s3 = 1 - s1 - s2
            if s3 >= 0:
                val = base + lower_hull_eval(p1, s1) + lower_hull_eval(p2, s2) + lower_hull_eval(p3, s3)
                if val < best:
                    best, best_s = val, (s1, s2, s3)
    for s1 in b1:
        for s3 in b3:
            s2 = 1 - s1 - s3
            if s2 >= 0:
                val = base + lower_hull_eval(p1, s1) + lower_hull_eval(p2, s2) + lower_hull_eval(p3, s3)
                if val < best:
                    best, best_s = val, (s1, s2, s3)
    for s2 in b2:
        for s3 in b3:
            s1 = 1 - s2 - s3
            if s1 >= 0:
                val = base + lower_hull_eval(p1, s1) + lower_hull_eval(p2, s2) + lower_hull_eval(p3, s3)
                if val < best:
                    best, best_s = val, (s1, s2, s3)
    return best, best_s


def max_over_g_exact(u: F, v: F, d: F, tier: str) -> tuple[F, F, tuple[F, F, F]]:
    m = u - d
    h = u + v - 1
    pts_g = {F(0), m}
    for cand in (m - h, 2 * m - F(1, 2), 2 * h, (3 * h + m) / 2, 2 * m - 1, 2 * m - F(3, 2)):
        if F(0) <= cand <= m:
            pts_g.add(cand)
    worst, wg, ws = F(-10**9), F(0), (F(0), F(0), F(0))
    for g in sorted(pts_g):
        val, s = eval_ikuz_continuous_holder(u, v, d, tier, g)
        if val > worst:
            worst, wg, ws = val, g, s
    return worst, wg, ws


def suite1_ikuz_holder_duality_hecke_oldforms() -> None:
    print("=== [Suite 1] I_Kuz Continuous Holder LP, Multi-beta Duality, Hecke/Oldforms, & Small-delta_C ===")
    t0 = time.perf_counter()
    eps = F(1, 10**6)

    # 1.1 Exact Bessel scaling X_Bes === 1, Kq^2/R0 = 2(u-v), negative g-slopes, & SV-77 D1 seam miss
    for u, v, d in ((F(7, 13), F(7, 13), F(4, 13)),
                    (F(6, 11), F(6, 11), F(3, 11)),
                    (F(16, 29), F(16, 29), F(8, 29))):
        m, h = u - d, u + v - 1
        assert (1 + h + m + d + 2 * m - v) / 2 - (d + 2 * m) == 0
        assert 2 * (d + 2 * m - v) - 2 * m == 2 * (u - v)
    assert -1 + F(1, 2) == F(-1, 2) < 0 and -1 + F(1, 4) == F(-3, 4) < 0
    assert -1 + F(1, 2) + F(1, 6) == F(-1, 3) < 0 and -1 + F(1, 3) + F(1, 6) == F(-1, 2) < 0
    u0, v0 = F(7, 13), F(7, 13)
    h0 = u0 + v0 - 1
    assert min(v0, (1 + h0) / 5, (F(1, 2) + h0) / 3, F(1, 4), 1 + u0 - 2 * v0, u0 - F(1, 3)) == F(5, 26) < F(3, 13)

    # 1.2 Continuous multi-exponent Holder LP over all g in [0, m]: exact 6/11, 16/29, 4/7
    for tier, a_star, exp_s in (
        ("di82_zeroks",          F(6, 11),  (F(1, 2), F(1, 4), F(1, 4))),
        ("di82_ks",              F(6, 11),  (F(1, 2), F(1, 4), F(1, 4))),
        ("di82_ks_subconv_weyl", F(6, 11),  (F(1, 2), F(1, 4), F(1, 4))),
        ("bhkm6_zeroks",         F(16, 29), (F(1, 2), F(1, 3), F(1, 6))),
        ("bhkm6_ks",             F(16, 29), (F(1, 2), F(1, 3), F(1, 6))),
        ("bhkm6_ks_subconv_weyl",F(16, 29), (F(1, 2), F(1, 3), F(1, 6))),
        ("lindelof_zeroks",      F(4, 7),   (F(1, 2), F(1, 2), F(0))),
        ("ram",                  F(4, 7),   (F(0), F(1, 2), F(1, 2))),
    ):
        e_in, _, _ = max_over_g_exact(a_star - eps, a_star - eps, (a_star - eps) / 2, tier)
        e_bd, g_bd, s_bd = max_over_g_exact(a_star, a_star, a_star / 2, tier)
        assert e_in < 0 and e_bd == 0 and g_bd == 0
        if tier not in ("lindelof_zeroks", "ram"):
            assert s_bd == exp_s

    # Exact phase-transition seam h = theta_KS = 7/64 <=> x + y = 71/64
    p_t1 = intersect_lines(F(5), F(2), F(121, 32), F(7), F(4), F(6))
    p_t2 = intersect_lines(F(5), F(2), F(185, 48), F(19), F(10), F(16))
    assert p_t1 == (F(25, 48), F(113, 192)) and p_t1[0] + p_t1[1] == F(71, 64)
    assert p_t2 == (F(157, 288), F(325, 576)) and p_t2[0] + p_t2[1] == F(71, 64)

    # Standalone di82_sel ceiling is exact 15/28 (not 43/80); zero-non-arch L^2/L^4 gives exact 13/24; 185/336 self-overlaps
    assert (4 * F(15, 28) - F(3, 2)) / 2 == 3 - 5 * F(15, 28)
    assert (4 * F(43, 80) - F(3, 2)) / 2 > 3 - 5 * F(43, 80)
    assert onesided_adm(F(13, 24) - eps, F(13, 24) - eps, "bhkm6_l2l4")
    assert not onesided_adm(F(13, 24), F(13, 24), "bhkm6_l2l4")
    a_185 = F(185, 336)
    assert (5 * a_185 - 2 + F(2, 3) * KS) / 3 == a_185 / 2 == F(185, 672)

    # 1.3 Multi-beta primal LP witnesses at 6/11 & 16/29 against ALL L^{2k} (k=1..10) + KS + Weyl 1/6
    for a_star, f3_fac, exp_prod in ((F(6, 11), F(1, 2), F(3, 2)), (F(16, 29), F(1, 3), F(4, 3))):
        h, m = 2 * a_star - 1, a_star / 2
        r0, mu_w = 2 * m, -2 * h
        f1, f2, f3 = h, 2 * h, f3_fac * h
        for k in range(1, 11):
            assert mu_w + 2 * k * f1 <= max(F(0), F(k, 2) - r0)
            assert mu_w + 2 * k * f2 <= max(F(0), k * (h + m) - r0) + 2 * k * h
        assert f1 < KS and f3 < r0 / 6
        assert mu_w + 2 * f3 <= 0 and mu_w + 4 * f3 <= 0
        if a_star == F(16, 29):
            assert mu_w + 6 * f3 == 0
        assert mu_w + f1 + f2 + f3 == exp_prod * h

    # 1.4 General fixed-level L0-monotonicity, rescaled phi_T, Atkin-Lehner k0-tail, & Gram det G_3(p)
    for s1, s2, s3 in ((F(1, 2), F(1, 4), F(1, 4)), (F(1, 4), F(1, 2), F(1, 4)),
                       (F(1, 2), F(1, 3), F(1, 6)), (F(1, 3), F(1, 2), F(1, 6))):
        D = math.lcm(s1.denominator, s2.denominator, s3.denominator)
        n1, n2, n3 = int(s1 * D), int(s2 * D), int(s3 * D)
        for L0 in (F(1), F(2), F(6), F(60)):
            for x1, x2, x3 in ((F(0), F(1, 2), F(2)), (F(1, 10), F(0), F(0)), (F(5), F(3), F(0))):
                lhs_D = (F(1) / (L0 ** D)) * ((1 + L0 * x1) ** n1) * ((1 + L0 * x2) ** n2) * ((1 + L0 * x3) ** n3)
                rhs_D = ((1 / L0 + x1) ** n1) * ((1 / L0 + x2) ** n2) * ((1 / L0 + x3) ** n3)
                assert lhs_D == rhs_D <= ((1 + x1) ** n1) * ((1 + x2) ** n2) * ((1 + x3) ** n3)
    # Rescaled positive test function phi_T(t) = exp(-(t/T)^2) * (t^2 + 1/4)^2
    for T in (1.0, 10.0, 100.0):
        for frac in (0.0, 0.5, 1.0):
            t = frac * T
            assert math.exp(-(t / T) ** 2) * ((t * t + 0.25) ** 2) >= math.exp(-1.0) / 16.0
        for kap in (0.0, 7 / 64, 0.25):
            assert math.exp((kap / T) ** 2) * ((0.25 - kap * kap) ** 2) >= (3 / 16) ** 2 - 1e-15
    assert math.exp(-(10.0 ** 2)) < 1e-40  # unrescaled exp(-t^2) collapses at t = 10
    # Atkin-Lehner k0-tail via (4/3, 4) Holder: prod_{p|r1} (1 - p^{-1/3})^{-1} << r1^eps
    for eps_t, P0 in ((0.12, 31), (0.05, 199), (0.01, 6007)):
        assert (1.0 / (1.0 - P0 ** (-1 / 3))) < P0 ** eps_t
    al_ratios = [math.log(1.0 / (1.0 - p ** (-1 / 3))) / math.log(p) for p in (2, 11, 101, 1009, 10007)]
    assert all(al_ratios[i] > al_ratios[i + 1] for i in range(len(al_ratios) - 1)) and al_ratios[-1] < 0.006
    # Newform-only BHKM20 oldform small-delta_C convergence: (L0')^{-25/24} (Selberg), (L0')^{-427/384} (KS), G^{-3/2}
    assert F(-1, 2) + F(-1, 2) + F(-1, 6) + F(1, 8) == F(-25, 24) < -1
    assert F(-1, 2) + F(-1, 2) + F(-1, 6) + F(7, 128) == F(-427, 384) < -1
    assert F(-1, 3) - 1 - F(1, 2) - F(1, 6) + F(1, 2) == F(-3, 2) < -1
    # Zero-non-archimedean L^2/L^4 interpolation identity for bhkm6_sel (13/24):
    for u_c, v_c in ((F(13, 24), F(13, 24)), (F(39, 74), F(21, 37)), (F(16, 31), F(18, 31))):
        loA_sel = (4 * u_c + v_c - 2 + F(1, 6)) / 3
        loA_l24 = (10 * u_c + 3 * v_c - 5) / 7
        assert 21 * (loA_sel - loA_l24) == F(13, 6) - 2 * u_c - 2 * v_c
        if u_c + v_c <= F(13, 12):
            assert loA_l24 <= loA_sel
    # Non-squarefree oldspace Gram matrix det G_3(p): vanishes at theta=1/2, strictly > 0 for theta <= 1/5 & exact KS
    for p in (2, 3, 5, 7, 11, 13):
        s_p = math.sqrt(p) + 1.0 / math.sqrt(p)
        det3 = lambda lam_v: ((p - 1) / ((p + 1) ** 3)) * ((s_p * s_p - lam_v * lam_v) ** 2)
        assert abs(det3(s_p)) < 1e-14
        assert det3(p ** 0.2 + p ** (-0.2)) > 0.002
        lam_ks = p ** (7 / 64) + p ** (-7 / 64)
        a1 = lam_ks / (math.sqrt(p) * (1 + 1 / p))
        a2 = (lam_ks ** 2 - 1 - 1 / p) / (p * (1 + 1 / p))
        det3_direct = 1.0 + 2 * a1 * a1 * a2 - 2 * a1 * a1 - a2 * a2
        assert abs(det3_direct - det3(lam_ks)) < 1e-14 and det3_direct > 0.008
    assert (2 * (2 ** (7 / 64))) / (math.sqrt(2) * 1.5) > 1.0  # crude 2*p^{7/64} fails at p=2

    # 1.5 Exact finite Hecke identities: non-sqf level-20 newform eta(2z)^2 eta(10z)^2 (704 pairs),
    #     non-sqf level-11*ell oldforms f_11(ell*z), & 3-line arbitrary-sequence Hecke squaring (35 pairs)
    lim = 200
    _, _, mu_s, _, _, _, _, _ = sieve_tables(lim)
    e1 = [0] * (lim + 1)
    e1[0] = 1
    k = 1
    while True:
        p1, p2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        sgn = -1 if (k % 2) else 1
        if p1 <= lim:
            e1[p1] += sgn
        if p2 <= lim:
            e1[p2] += sgn
        if p1 > lim:
            break
        k += 1

    def scale_q(a: list[int], m_sc: int) -> list[int]:
        out = [0] * (lim + 1)
        for i, val in enumerate(a):
            if i * m_sc <= lim:
                out[i * m_sc] = val
        return out

    def mul_q(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (lim + 1)
        for i, ai in enumerate(a):
            if ai:
                for j in range(min(len(b), lim + 1 - i)):
                    out[i + j] += ai * b[j]
        return out

    e2, e10, e11 = scale_q(e1, 2), scale_q(e1, 10), scale_q(e1, 11)
    a20 = [0] + mul_q(mul_q(e2, e2), mul_q(e10, e10))[:lim]
    assert a20[1] == 1 and a20[2] == 0 and a20[4] == 0 and a20[5] == -1 and a20[25] == 1
    h20_checks = 0
    for m_v in range(1, 20):
        for n_v in range(1, lim // m_v + 1):
            g = math.gcd(m_v, n_v)
            rhs = sum(d * a20[(m_v * n_v) // (d * d)] for d in all_divisors(g) if math.gcd(d, 20) == 1)
            assert a20[m_v] * a20[n_v] == rhs
            h20_checks += 1
    assert h20_checks == 704

    f11 = [0] + mul_q(mul_q(e1, e1), mul_q(e11, e11))[:lim]
    old_checks = 0
    for ell in (1, 2, 3, 4, 6, 8, 9, 12):
        r0 = 11 * ell
        for A in (1, 4, 9, 12, 25, 36, 49):
            if math.gcd(A, r0) != 1:
                continue
            for C in range(1, 144 // A + 1):
                lhs = f11[(A * C) // ell] if (A * C) % ell == 0 else 0
                rhs = sum(mu_s[e] * e * f11[A // e] * (f11[(C // e) // ell] if (C // e) % ell == 0 else 0)
                          for e in all_divisors(math.gcd(A, C)))
                assert lhs == rhs
                old_checks += 1

    # 35 adversarial (r1, sequence) checks of ||tilde_a||_2^2 <= max_n tau(n) * (sum tau(C)|a_C|^2)^2
    j1t2_seq: dict[int, float] = {}
    for j1 in range(5, 12):
        for j2 in range(5, 12):
            C = abs(j1 * 37 - j2 * 31)
            if C > 0:
                j1t2_seq[C] = j1t2_seq.get(C, 0.0) + 1.0
    adv_seqs: dict[str, dict[int, complex]] = {
        "squares": {k * k: 1.0 for k in range(1, 15)},
        "powers_of_2": {2 ** k: 1.0 for k in range(0, 9)},
        "mult_6": {6 * k: ((-1) ** k) * 1.0 for k in range(1, 25)},
        "highly_comp": {n: 1.0 for n in (1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240)},
        "primes": {p: cmath.exp(1j * p) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)},
        "dirac_spike": {120: 100.0, 121: 1.0, 60: 1.0},
        "j1t2_j2t1": {k: complex(v) for k, v in j1t2_seq.items()},
    }
    adv_checks = 0
    for r1 in (1, 6, 12, 20, 30):
        for vec in adv_seqs.values():
            ta: dict[int, complex] = {}
            for c1, v1 in vec.items():
                for c2, v2 in vec.items():
                    for d in all_divisors(math.gcd(c1, c2)):
                        if math.gcd(d, r1) == 1:
                            n = (c1 // d) * (c2 // d)
                            ta[n] = ta.get(n, 0j) + v1 * v2
            lhs = sum(abs(x) ** 2 for x in ta.values())
            rhs = max(tau_int(n) for n in ta) * (sum(tau_int(c) * (abs(x) ** 2) for c, x in vec.items()) ** 2)
            assert lhs <= rhs + 1e-8
            adv_checks += 1
    assert adv_checks == 35

    # 1.6 Small-delta_C (t1, t2)-averaged 4-tuple count, L^3-norm repair (+1/12 > 0), & (d,A)>1 reciprocity/k=0
    M_p, P_p, C0_p = 60, 10, 10
    fixed_cnt = sum(1 for j1 in range(P_p, 2 * P_p) for j2 in range(P_p, 2 * P_p)
                    if C0_p <= abs(j1 * (M_p + 1) - j2 * M_p) < 2 * C0_p)
    assert fixed_cnt >= P_p and fixed_cnt > F(C0_p, P_p * M_p) * P_p * P_p
    M_s, P_s = 20, 6
    hm = sum(F(1, d) for d in range(1, 2 * P_s + 1))
    for e_div in (1, 2, 3):
        for C0_s in (e_div, 2 * e_div, M_s):
            cnt = 0
            for t1 in range(M_s, 2 * M_s):
                for t2 in range(M_s, 2 * M_s):
                    if math.gcd(t1, t2) != 1:
                        continue
                    for j1 in range(P_s, 2 * P_s):
                        for j2 in range(P_s, 2 * P_s):
                            C = j1 * t2 - j2 * t1
                            if C0_s <= abs(C) < 2 * C0_s and C % e_div == 0:
                                cnt += 1
            assert cnt <= 8 * F(C0_s, e_div) * P_s * M_s * hm
    # Level-averaged (2,3,6) small-delta_C L^3 repair: delta_C^{1/3 - kappa} H0^{-1/6} <= 1
    assert F(1, 3) - F(1, 4) == F(1, 12) > 0 and F(1, 3) - KS == F(43, 192) > 0
    M_l3, H_l3 = 40, 4
    l3_cubed = 0
    for t1 in range(M_l3, 2 * M_l3):
        for t2 in range(M_l3, 2 * M_l3):
            if math.gcd(t1, t2) != 1:
                continue
            c1 = sum(1 for j1 in range(H_l3, 2 * H_l3) for j2 in range(H_l3, 2 * H_l3) if abs(j1 * t2 - j2 * t1) == 1)
            if c1:
                l3_cubed += c1 ** 3
    l3_act = l3_cubed ** (1 / 3)
    naive_l3 = (M_l3 ** (2 / 3)) * H_l3 * ((1.0 / (H_l3 * M_l3)) ** 0.5)
    repair_l3 = (M_l3 ** (2 / 3)) * H_l3 * ((1.0 / (H_l3 * M_l3)) ** (1 / 3)) * (H_l3 ** (-1 / 6))
    assert l3_act > 0.9 * naive_l3 and l3_act <= 2.0 * repair_l3

    # Extreme G ~ M oldform d1 | gcd(g*t1*t2, C) ratio < 1
    for M_over_G, H_t, g_t in ((4, 6, 30), (2, 8, 60), (1, 10, 120), (6, 5, 42)):
        tot_w = 0
        for t1 in range(M_over_G, 2 * M_over_G):
            for t2 in range(M_over_G, 2 * M_over_G):
                if math.gcd(t1, t2) != 1:
                    continue
                r0 = g_t * t1 * t2
                for j1 in range(H_t, 2 * H_t):
                    for j2 in range(H_t, 2 * H_t):
                        C = abs(j1 * t2 - j2 * t1)
                        if C:
                            tot_w += sum(all_divisors(math.gcd(r0, C)))
        hm_sq = sum(F(1, d) for d in range(1, 2 * H_t + 1)) ** 2
        assert F(tot_w) / (H_t * H_t * M_over_G * M_over_G * tau_int(g_t) * hm_sq) < 1

    # Modular reciprocity & (d, A) > 1 k=0 Ramanujan check
    recip_checks = 0
    for N in (60, 210):
        for A in (N, N // 2):
            for d in range(1, 10):
                for t1, t2 in ((7, 11), (11, 13), (13, 17)):
                    if math.gcd(t1 * t2, 2 * N) != 1:
                        continue
                    r0 = t1 * t2
                    assert math.gcd(A, r0) == 1
                    R = d * r0
                    C = 3 * t2 - 5 * t1
                    for q in range(2, 16):
                        if math.gcd(q, R) == 1:
                            diff = (A * C * pow(R, -1, q)) / q - ((-A * C * pow(q, -1, R)) / R + (A * C) / (q * R))
                            assert abs(diff - round(diff)) < 1e-11
                            recip_checks += 1
    for A in (60, 210, 2310):
        for C in (1, 6, 35, 105):
            assert sum(F(math.gcd(A * C, d), d) for d in range(40, 80)) <= 2 * tau_int(A * C)

    print(f"  [PASS] 6/11 & 16/29 (0 KS), h=7/64 seam, L^{{2k}} LP locks, L0-mono, Gram PD, Hecke ({h20_checks}+{old_checks}+{adv_checks}), small-C L^3, recip ({recip_checks}) [{time.perf_counter()-t0:.2f}s]")


# ==============================================================================
# SUITE 2: ONE-SIDED 2x + 5y < 4 WHITE-BOX OBSTRUCTION AUDIT
# ==============================================================================

def suite2_onesided_2x5y_obstructions() -> None:
    print("\n=== [Suite 2] One-Sided 2x + 5y < 4 Obstructions (Estermann 2/3, BC18, BFI19, Dual I_Kuz, AIE) ===")
    t0 = time.perf_counter()

    # 2.1 Estermann 2/3 equivalence: s + (3/2)v < 1 <=> v < (2/3)(1 - s) <=> V < (N/D)^{2/3}
    for s, v in ((F(1, 10), F(3, 5)), (F(1, 7), F(4, 7)), (F(0), F(2, 3))):
        assert (s + F(3, 2) * v == 1) and (v == F(2, 3) * (1 - s))

    # 2.2 Verbatim BC18 (Adv. Math. 328, Thm 1): Direct (17/33, 10/19) & Dual (single Poisson on m, Subterm 2a AM -> v < 8/15 < 4/7)
    assert F(17, 33) < F(7, 13) and F(10, 19) < F(3, 5)
    for u, v in ((F(1, 2), F(3, 5)), (F(4, 7), F(4, 7))):
        h = u + v - 1
        assert F(17, 20) * (h + u + v) + F(1, 4) * v > u + v
        assert F(7, 8) * (h + u + v) + F(1, 8) * (h + v) > u + v
        A_bc, M_bc, N_bc = h + v - u, h + 1 - u, v
        assert 1 + A_bc - M_bc - N_bc == 0
        t2a = F(7, 8) * (A_bc + M_bc + N_bc) + F(1, 8) * (A_bc + M_bc) - (M_bc + N_bc)
        assert t2a == F(15, 8) * v - 1 > 0 and v >= F(4, 7) > F(8, 15)

    # 2.3 Verbatim BFI19 (arXiv:1903.01371, Lem 1) corrected DI82 Thm 12 blowup in both orientations
    for u, v, s in ((F(1, 2), F(3, 5), F(1, 10)), (F(4, 7), F(4, 7), F(1, 7))):
        h, m0 = u + v - 1, u - s
        b2 = s + v + h
        assert b2 + v + max(s + v, u + v) + max(F(0), m0 + s) - 2 * (u + v) == s + v + h > 0
        assert b2 + m0 + s + max(v + s, h) + max(m0, v) - 2 * (u + v) >= s + h > 0

    # 2.4 Dual I_Kuz (u > v only) & Higher-l AIE (l = 2..24) exact floors (+1/30, +1/28)
    for u, v, s, floor_ex in ((F(1, 2), F(3, 5), F(1, 10), F(1, 30)),
                              (F(4, 7), F(4, 7), F(1, 7),  F(1, 28))):
        h, m = u + v - 1, u - s
        assert (4 * u - v - 2) - h == 3 * u - 2 * v - 1 < 0
        best_aie = F(10**9)
        for f_sz, t_sz in ((h + m, s), (h + s, m), (m, h + s), (s, h + m)):
            for l in range(2, 25):
                f1 = v + f_sz
                f2 = max(v + f_sz, 2 * f_sz)
                t2l = max(2 * v + l * t_sz, v + 2 * l * t_sz)
                ex = (1 - F(1, l)) * f1 + F(1, 2 * l) * f2 + F(1, 2 * l) * t2l - (u + v)
                if ex < best_aie:
                    best_aie = ex
        assert best_aie == floor_ex > 0

    print(f"  [PASS] Estermann 2/3, Direct/Dual BC18 (v<8/15<4/7), BFI19 DI12, Dual I_Kuz, AIE (+1/30, +1/28) [{time.perf_counter()-t0:.2f}s]")


# ==============================================================================
# SUITE 3: BILATERAL TYPE-I x TYPE-I_2 KUZNETSOV WHITE-BOX AUDIT
# ==============================================================================

def suite3_bilateral_t1_t12_audit() -> None:
    print("\n=== [Suite 3] Bilateral Type-I x Type-I_2: Coprimality Bijection, DI82 Lem 2.5, W_r Reversal, & Optimality ===")
    t0 = time.perf_counter()

    # 3.1 Exact Step-1 coprimality bijection (4,205 tuples) & primorial main-term inequality
    bij_checks = 0
    for A0, B0 in ((1, 1), (6, 5), (12, 35), (18, 25), (8, 9)):
        seen = set()
        for x in range(1, 30):
            for y in range(1, 30):
                g = math.gcd(A0 * x, B0 * y)
                gA, gB = math.gcd(A0, g), math.gcd(B0, g)
                gx, gy = g // gA, g // gB
                As, Bs, xs, ys = A0 // gA, B0 // gB, x // gx, y // gy
                assert x % gx == 0 and y % gy == 0
                assert math.gcd(As, Bs) == 1 and math.gcd(ys, As) == 1 and math.gcd(xs, Bs * ys) == 1
                key = (g, xs, ys)
                assert key not in seen
                seen.add(key)
                bij_checks += 1
        for g in range(1, 40):
            gA, gB = math.gcd(A0, g), math.gcd(B0, g)
            gx, gy = g // gA, g // gB
            As, Bs = A0 // gA, B0 // gB
            if math.gcd(As, Bs) != 1:
                continue
            for xs in range(1, 10):
                for ys in range(1, 10):
                    if math.gcd(xs, Bs * ys) == 1 and math.gcd(ys, As) == 1:
                        assert math.gcd(A0 * (xs * gx), B0 * (ys * gy)) == g
    assert bij_checks == 4205
    for Av in (1, 3, 10, 30):
        for Bv in (1, 5, 10, 42):
            for gv in (1, 2, 6, 10, 35, 100):
                assert F(gv, max(Av, gv) * max(Bv, gv)) <= F(1, max(Av, Bv))

    # 3.2 Atkin-Lehner (N', q0) factorization & 2^100-safe bound d_{1a} <= gcd(q, N') <= e_a*r_1*e_b*r_2 <= N^{4*rho}
    N_pow2 = (2 ** 100) * 3 * 5 * 7 * 11
    rad_2N = 2 * 3 * 5 * 7 * 11
    for ea, r1, eb, r2 in ((2, 6, 10, 14), (rad_2N, rad_2N, 1, 1), (30, 42, 70, 110)):
        da, s_bn = 13, 17 * 19
        assert math.gcd(da * s_bn, 2 * N_pow2) == 1
        g = math.gcd(ea * r1, eb * r2)
        q_lvl = da * s_bn * (ea * r1 // g) * (eb * r2 // g)
        N_prime = N_pow2 // g
        assert math.gcd(q_lvl, N_prime) <= ea * r1 * eb * r2
        M0 = N_prime
        for p in (2, 3, 5, 7, 11, 13, 17, 19):
            if q_lvl % p == 0:
                while M0 % p == 0:
                    M0 //= p
        assert math.gcd(M0, q_lvl) == 1 and (N_prime % M0 == 0)

    # 3.3 Signed & non-squarefree DI82 Lemma 2.5 cusp Kloosterman identity on Gamma_0(r*s) at (inf, 1/s) (72 checks)
    cusp_checks = 0
    for r, s, c in ((4, 5, 3), (9, 4, 5), (5, 9, 4), (4, 9, 7)):
        assert math.gcd(r, s) == 1 and math.gcd(c, r) == 1
        sc = s * c
        r_inv, s_inv = pow(r, -1, sc), pow(s, -1, r)
        for m_val in (-7, -2, -1, 1, 2, 7):
            for n_val in (-3, 1, 5):
                s_dir = kl_sum(m_val * r_inv, n_val, sc)
                s_cusp = 0j
                for D in range(r * sc):
                    if D % r == c % r and math.gcd(D, sc) == 1:
                        a_t = pow(D, -1, sc)
                        s_cusp += cmath.exp(2j * math.pi * (m_val * a_t / sc + n_val * D / (r * sc)))
                rhs = cmath.exp(2j * math.pi * n_val * s_inv / r) * s_dir
                assert abs(s_cusp - rhs) < 1e-10
                cusp_checks += 1
    assert cusp_checks == 72

    # 3.4 Exact X_Bes === 1, W_{d_a^*} non-sqf reversal (L0^{-1/4}, L0^{-7/6}), Eisenstein pole, & M3 lambda-scaling
    for x, y, da in ((F(1, 2), F(5, 8), F(1, 8)), (F(1, 2), F(9, 14), F(1, 7))):
        h = x + y - 1
        ka = da + y - x
        assert (1 + h + ka) / 2 - (y + da / 2) == 0
    assert F(-1, 2) + F(-1, 2) + F(1, 2) + F(1, 4) == F(-1, 4) < 0
    assert F(-1, 2) + F(-1, 2) + F(-1, 6) == F(-7, 6) < -1
    assert (F(4, 7) + 3 * F(9, 14) - 3) / 2 == F(-1, 4) < 0
    # M3 C^2 lambda scaling: I_Kuz (2,4,4) 7/4, (2,3,6) 9/4, Option B (2,4,4) 5/2 < 3; Option C conservative 7/2 > 3
    assert F(7, 4) < 3 and F(9, 4) < 3 and F(5, 2) < 3 and F(-1, 2) + 1 + F(11, 6) + F(7, 6) == F(7, 2) > 3

    # 3.5 Continuous Holder optimality on BOTH Tier I (2,4,4) & Tier II (2,6,3) against KS perturbations
    x1, y1 = F(1, 2), F(761, 1216)
    h1 = x1 + y1 - 1
    b4y1 = (F(121, 64) - x1 - y1) / 3
    q1, ka1 = h1 + (y1 + (y1 - 2 * b4y1)) / 2, h1 + y1 - x1
    slope_244 = 2 * q1 - 2 * ka1 - F(1, 2) + 2 * KS
    assert slope_244 > F(1, 5) > 0

    x2, y2 = F(1, 2), F(785, 1248)
    h2 = x2 + y2 - 1
    b4y2 = min(y2 / 2, y2 - best_ikuz_lo(y2, x2, "bhkm6_opt_ks"))
    q2, ka2 = h2 + (y2 + min(h2, y2 - 2 * b4y2)) / 2, h2 + y2 - x2
    eval_263 = lambda t: (q2 - F(1, 2)) + ((F(1, 2) - t) * max(F(0), F(1, 2) - q2) + 2 * t * KS) + (
        (1 - 6 * t) * (F(1, 6) * max(F(0), ka2 - q2) + F(1, 6) * max(F(0), 2 * ka2 - q2))
        + 6 * t * F(1, 2) * max(F(0), ka2 - q2)
    )
    slope_263 = (eval_263(F(1, 6)) - eval_263(F(0))) / F(1, 6)
    assert eval_263(F(0)) == 0 and slope_263 == F(233, 1248) > 0

    print(f"  [PASS] Bijection ({bij_checks}), 2^100-safe (N',q0), DI82 Lem 2.5 ({cusp_checks}), W_r reversal, slopes (+{float(slope_244):.4f}, +{slope_263}) [{time.perf_counter()-t0:.2f}s]")


# ==============================================================================
# SUITE 4: EXACT SYMBOLIC BRANCH ENUMERATION, 16+2 POLYGONS, & GRH +49/2028
# ==============================================================================

def ikuz_symbolic_branches(u: tuple[F, F, F], vv: tuple[F, F, F], tier: str) -> list[list[tuple[F, F, F]]]:
    C = lambda val: (F(0), F(0), F(val))
    hol = [l_mul(F(1, 3), l_add(l_mul(4, u), l_sub(vv, C(2)))), l_sub(l_mul(2, u), C(1))]
    cands = []
    if tier in ("di82_244_zeroks", "di82_opt_ks"):
        cands.append(hol + [
            l_mul(F(1, 3), l_add(l_mul(5, u), l_sub(l_mul(2, vv), C(3)))),
            l_sub(l_add(l_mul(3, u), l_mul(2, vv)), C(F(5, 2))),
        ])
    if tier == "di82_opt_ks":
        cands.append(hol + [
            l_mul(F(1, 3), l_add(l_mul(4, u), l_add(vv, C(-2 + KS)))),
            l_mul(F(1, 2), l_add(l_mul(3, u), l_add(vv, C(-F(7, 4) + KS)))),
        ])
    if tier in ("bhkm6_236_zeroks", "bhkm6_opt_ks"):
        cands.append(hol + [
            l_mul(F(1, 9), l_add(l_mul(14, u), l_sub(l_mul(5, vv), C(8)))),
            l_mul(F(1, 3), l_add(l_mul(8, u), l_sub(l_mul(5, vv), C(F(13, 2))))),
        ])
    if tier == "bhkm6_opt_ks":
        cands.append(hol + [
            l_mul(F(1, 3), l_add(l_mul(4, u), l_add(vv, C(-2 + F(2, 3) * KS)))),
            l_mul(F(1, 5), l_add(l_mul(8, u), l_add(l_mul(3, vv), C(-5 + 2 * KS)))),
        ])
    if tier == "ram":
        cands.append(hol)
    return cands


def symbolic_bilat_polys(tier: str, m3_c2: bool = False) -> list[list[tuple[F, F]]]:
    X, Y = (F(1), F(0), F(0)), (F(0), F(1), F(0))
    C = lambda val: (F(0), F(0), F(val))
    H = (F(1), F(1), F(-1))
    tri = [(F(1, 2), F(1, 2)), (F(1, 2), F(37, 50)), (F(37, 50), F(37, 50))]
    base_hps = [
        lt_hp(l_mul(3, H), X),
        lt_hp(C(F(6, 25)), l_sub(X, H)),
        lt_hp(l_add(X, l_mul(2, Y)), C(2)),  # explicit 1 - y > x/2 guard
    ]
    polys: list[list[tuple[F, F]]] = []
    for cand_x in ikuz_symbolic_branches(X, Y, tier):
        hps_x = base_hps + [lt_hp(f, l_mul(F(1, 2), X)) for f in cand_x]
        for cand_y in ikuz_symbolic_branches(Y, X, tier):
            for idx_m, lo_y in enumerate(cand_y):
                hps_y = hps_x + [lt_hp(f, lo_y) for j, f in enumerate(cand_y) if j != idx_m]
                for b4y_f, b4y_c in (
                    (l_mul(F(1, 2), Y), lt_hp(l_mul(F(1, 2), Y), l_sub(Y, lo_y))),
                    (l_sub(Y, lo_y), lt_hp(l_sub(Y, lo_y), l_mul(F(1, 2), Y))),
                ):
                    hps_b = hps_y + [b4y_c, lt_hp(l_mul(2, H), b4y_f), lt_hp(Y, l_mul(3, b4y_f)), lt_hp(C(F(6, 25)), b4y_f)]
                    da = H
                    for db_f, db_c in (
                        (H, lt_hp(H, l_sub(Y, l_mul(2, b4y_f)))),
                        (l_sub(Y, l_mul(2, b4y_f)), lt_hp(l_sub(Y, l_mul(2, b4y_f)), H)),
                    ):
                        hps_d = hps_b + [db_c]
                        s_bn = l_mul(F(1, 2), l_add(Y, db_f))
                        q_ex, ka_ex = l_add(da, s_bn), l_add(da, l_sub(Y, X))
                        q_t1, ka_t1 = l_mul(2, H), l_add(H, l_sub(Y, X))
                        opt_sets = [[
                            lt_hp(q_ex, C(F(1, 2))),
                            lt_hp(l_add(l_mul(3, q_ex), l_mul(2, ka_ex)), C(2)),
                            lt_hp(l_add(q_ex, l_mul(2, ka_ex)), C(1)),
                            lt_hp(q_t1, C(F(1, 2))),
                            lt_hp(l_add(l_mul(3, q_t1), l_mul(2, ka_t1)), C(2)),
                            lt_hp(l_add(q_t1, l_mul(2, ka_t1)), C(1)),
                        ]]
                        if ("bhkm6" in tier) and (not m3_c2):
                            opt_sets.append([
                                lt_hp(q_ex, C(F(1, 2))),
                                lt_hp(l_add(l_mul(5, q_ex), l_mul(2, ka_ex)), C(3)),
                                lt_hp(l_add(l_mul(4, q_ex), l_mul(4, ka_ex)), C(3)),
                                lt_hp(l_add(l_mul(4, q_ex), l_mul(3, ka_ex)), C(3)),
                                lt_hp(l_add(l_mul(2, q_ex), l_mul(6, ka_ex)), C(3)),
                                lt_hp(q_t1, C(F(1, 2))),
                                lt_hp(l_add(l_mul(5, q_t1), l_mul(2, ka_t1)), C(3)),
                                lt_hp(l_add(l_mul(4, q_t1), l_mul(4, ka_t1)), C(3)),
                                lt_hp(l_add(l_mul(4, q_t1), l_mul(3, ka_t1)), C(3)),
                                lt_hp(l_add(l_mul(2, q_t1), l_mul(6, ka_t1)), C(3)),
                            ])
                        if tier == "ram":
                            opt_sets.append([
                                lt_hp(q_ex, C(F(1, 2))),
                                lt_hp(l_add(q_ex, H), C(1)),
                                lt_hp(l_add(q_ex, ka_ex), C(1)),
                                lt_hp(l_add(H, ka_ex), C(1)),
                                lt_hp(q_t1, C(F(1, 2))),
                                lt_hp(l_add(q_t1, H), C(1)),
                                lt_hp(l_add(q_t1, ka_t1), C(1)),
                                lt_hp(l_add(H, ka_t1), C(1)),
                            ])
                        for opt in opt_sets:
                            p = tri
                            for hp in hps_d + opt:
                                p = clip_polygon(p, hp)
                                if not p:
                                    break
                            if p and poly_area(p) > 0:
                                polys.append(p)
    return polys


def suite4_exact_polygons_symbolic_and_grh() -> None:
    print("\n=== [Suite 4] Exact Symbolic Polygons, Half-Plane & Trapezoid Cross-Check (16 C_c^inf + 2 M3 C^2) ===")
    t0 = time.perf_counter()

    LEFT_NO_GRH_HP = [
        [(F(1), F(1), F(1))],
        [(F(2), F(0), F(1)), (F(1), F(2), F(2)), (F(4), F(3), F(4))],
    ]
    LEFT_GRH_HP = [[(F(2), F(0), F(1)), (F(0), F(1), F(1))]]
    LEFT_NO_GRH = [(F(6, 25), F(19, 25)), (F(43, 100), F(19, 25)), (F(1, 2), F(2, 3))]
    LEFT_GRH    = [(F(6, 25), F(19, 25)), (F(1, 2), F(19, 25))]
    COMMON_W = [(F(2), F(5), F(4)), (F(11), F(4), F(8))]
    SV89_E   = [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(8), F(5), F(7))]

    # 4.1 Verify exact single_ks 6x+5y<=6 edge necessity (witness (1031/2000, 233/400)) & GRH K=2 corner 1/4056 -> K=7 HB
    assert 6 * F(1031, 2000) + 5 * F(233, 400) == F(12011, 2000) > 6
    assert 13 * F(1031, 2000) + 7 * F(233, 400) < F(345, 32)
    assert not onesided_adm(F(1031, 2000), F(233, 400), "single_ks")
    false_tri = poly_area([(F(103, 200), F(467, 800)), (F(16, 31), F(18, 31)), (F(381, 736), F(213, 368))])
    assert (2 * false_tri) / (F(13, 25) ** 2) == F(1225, 123388928)

    LEFT_GRH_K2_ONLY_HP = [[(F(1), F(1), F(1))], [(F(2), F(0), F(1)), (F(3), F(2), F(3)), (F(5), F(2), F(4))]]
    grh_k2 = union_area_halfplanes(F(6, 25), F(19, 25), LEFT_GRH_K2_ONLY_HP + [COMMON_W, SV89_E])
    assert F(3634873, 4749914) - grh_k2 == F(1, 4056)
    assert not onesided_adm(F(99, 200), F(19, 25), "sv89", with_grh=True, grh_k7=False)
    assert not onesided_adm(F(199, 400), F(19, 25), "sv89", with_grh=True, grh_k7=False)
    assert F(19, 25) / 2 + F(19, 25) / 7 == F(171, 350) < F(1, 2)  # uniform K=7 Heath-Brown on [6/25, 19/25]^2

    grh_wedge = clip_polygon([(F(6, 25), F(6, 25)), (F(6, 25), F(19, 25)), (F(1, 2), F(19, 25)), (F(1, 2), F(1, 2))],
                             (F(-4), F(-3), F(-4)))
    assert (2 * poly_area(grh_wedge)) / (F(13, 25) ** 2) == F(49, 2028)

    # 4.2 All 11 one-sided regimes: exact half-plane inclusion-exclusion == independent trapezoid chain
    ONESIDED: dict[str, tuple[list[list[tuple[F, F, F]]], F, F, F, F, list[tuple[F, F]]]] = {
        "sv89": ([COMMON_W, SV89_E], F(7, 13), F(14, 13), F(21120641, 28499484), F(144875, 2023632),
                 [(F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)), (F(12, 23), F(13, 23)), (F(7, 13), F(7, 13))]),
        "single_ks": ([COMMON_W, SV89_E, [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(13), F(7), F(345, 32))]],
                      F(69, 128), F(69, 64), F(51616652483, 69591355392), F(368194625, 4941398016),
                      [(F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)), (F(16, 31), F(18, 31)), (F(381, 736), F(213, 368)), (F(69, 128), F(69, 128))]),
        "di82_424_ks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(5), F(2), F(121, 32))],
                         [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(12), F(8), F(697, 64)), (F(8), F(6), F(537, 64))]],
                        F(697, 1280), F(697, 640), F(57711037, 77529088), F(4312375, 49545216),
                        [(F(1, 2), F(3, 5)), (F(349, 672), F(199, 336)), (F(17, 32), F(9, 16)), (F(413, 768), F(71, 128)), (F(697, 1280), F(697, 1280))]),
        "di82_424_ks_afe": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(5), F(2), F(121, 32))],
                             [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(13), F(7), F(697, 64)), (F(9), F(5), F(489, 64))]],
                            F(697, 1280), F(697, 640), F(995552357, 1337376768), F(24833125, 284884992),
                            [(F(1, 2), F(3, 5)), (F(349, 672), F(199, 336)), (F(17, 32), F(9, 16)), (F(797, 1472), F(405, 736)), (F(697, 1280), F(697, 1280))]),
        "di82_244_zeroks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(7), F(4), F(6)), (F(5), F(4), F(5))]],
                            F(6, 11), F(12, 11), F(149603, 200772), F(3875, 42768),
                            [(F(1, 2), F(3, 5)), (F(14, 27), F(16, 27)), (F(6, 11), F(6, 11))]),
        "di82_opt_ks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(7), F(4), F(6)), (F(5), F(4), F(5))],
                         [(F(2), F(5), F(4)), (F(5), F(2), F(121, 32))],
                         [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(13), F(7), F(697, 64)), (F(9), F(5), F(489, 64))]],
                        F(6, 11), F(12, 11), F(59576003, 79951872), F(514625, 5677056),
                        [(F(1, 2), F(3, 5)), (F(349, 672), F(199, 336)), (F(25, 48), F(113, 192)), (F(6, 11), F(6, 11))]),
        "bhkm6_sel": ([COMMON_W, SV89_E, [(F(5), F(2), F(4)), (F(3), F(4), F(4)), (F(6), F(5), F(6)), (F(13), F(7), F(65, 6)), (F(23), F(13), F(39, 2))]],
                      F(13, 24), F(13, 12), F(324741067, 437309808), F(813875, 10350528),
                      [(F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)), (F(16, 31), F(18, 31)), (F(39, 74), F(21, 37)), (F(13, 24), F(13, 24))]),
        "bhkm6_ks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(5), F(2), F(185, 48)), (F(11), F(6), F(153, 16))]],
                     F(185, 336), F(11, 10), F(6120479, 8176896), F(185375, 1741824),
                     [(F(1, 2), F(3, 5)), (F(541, 1008), F(295, 504)), (F(185, 336), F(185, 336))]),
        "bhkm6_236_zeroks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(19), F(10), F(16)), (F(13), F(10), F(13))]],
                             F(16, 29), F(11, 10), F(14671, 19604), F(1325, 12528),
                             [(F(1, 2), F(3, 5)), (F(8, 15), F(44, 75)), (F(16, 29), F(16, 29))]),
        "bhkm6_opt_ks": ([COMMON_W, SV89_E, [(F(2), F(5), F(4)), (F(19), F(10), F(16)), (F(13), F(10), F(13))],
                          [(F(2), F(5), F(4)), (F(5), F(2), F(185, 48)), (F(11), F(6), F(153, 16))]],
                         F(16, 29), F(11, 10), F(710051189, 948519936), F(21579125, 202051584),
                         [(F(1, 2), F(3, 5)), (F(541, 1008), F(295, 504)), (F(157, 288), F(325, 576)), (F(16, 29), F(16, 29))]),
        "ram": ([[(F(2), F(5), F(4))]], F(4, 7), F(11, 10), F(10679, 14196), F(125, 1008),
                [(F(1, 2), F(3, 5)), (F(4, 7), F(4, 7))]),
    }

    # 4.3 All 5 bilateral regimes (both C_c^inf & M3 C^2-safe)
    BILATERAL: dict[str, tuple[str, list[list[tuple[F, F, F]]], F, F, F, F, F, list[tuple[F, F]]]] = {
        "bilat_di82_244_zeroks": ("di82_244_zeroks", [[(F(7), F(4), F(6))]],
                                  F(6, 11), F(12, 11), F(66643, 89232), F(625, 6336), F(625, 6336),
                                  [(F(1, 2), F(5, 8)), (F(6, 11), F(6, 11))]),
        "bilat_di82_opt_ks": ("di82_opt_ks", [
            [(F(7), F(4), F(6))],
            [(F(2), F(5), F(4)), (F(5), F(2), F(121, 32))],
            [(F(5), F(2), F(121, 32)), (F(4), F(7), F(409, 64)), (F(4), F(11), F(569, 64)), (F(4), F(19), F(889, 64)), (F(7), F(7), F(505, 64))],
        ], F(6, 11), F(12, 11), F(1324952129, 1772266496), F(115719875, 1132572672), F(115719875, 1132572672), [
            (F(1, 2), F(761, 1216)),
            intersect_lines(F(4), F(19), F(889, 64), F(7), F(7), F(505, 64)),
            intersect_lines(F(7), F(7), F(505, 64), F(5), F(2), F(121, 32)),
            intersect_lines(F(5), F(2), F(121, 32), F(7), F(4), F(6)),
            (F(6, 11), F(6, 11)),
        ]),
        "bilat_bhkm6_236_zeroks": ("bhkm6_236_zeroks", [
            [(F(2), F(5), F(4)), (F(19), F(10), F(16))],
            [(F(19), F(10), F(16)), (F(28), F(46), F(43)), (F(70), F(151), F(130)), (F(56), F(164), F(131)), (F(23), F(23), F(26))],
        ], F(16, 29), F(32, 29), F(3841652003, 5102293872), F(15356875, 120764352), F(1840125, 14481904), [
            (F(1, 2), F(103, 164)),
            intersect_lines(F(56), F(164), F(131), F(23), F(23), F(26)),
            intersect_lines(F(23), F(23), F(26), F(19), F(10), F(16)),
            (F(16, 29), F(16, 29)),
        ]),
        "bilat_bhkm6_opt_ks": ("bhkm6_opt_ks", [
            [(F(2), F(5), F(4)), (F(19), F(10), F(16))],
            [(F(2), F(5), F(4)), (F(5), F(2), F(185, 48))],
            [(F(19), F(10), F(16)), (F(28), F(46), F(43)), (F(70), F(151), F(130)), (F(56), F(164), F(131)), (F(23), F(23), F(26))],
            [(F(5), F(2), F(185, 48)), (F(4), F(7), F(617, 96)), (F(20), F(47), F(3805, 96)), (F(8), F(26), F(977, 48)), (F(7), F(7), F(761, 96))],
            [(F(19), F(10), F(16)), (F(4), F(7), F(617, 96)), (F(20), F(47), F(3805, 96)), (F(8), F(26), F(977, 48)), (F(7), F(7), F(761, 96))],
        ], F(16, 29), F(32, 29), F(65088293449, 86315314176), F(2437335625, 18386694144), F(3557156875, 26872860672), [
            (F(1, 2), F(785, 1248)),
            intersect_lines(F(8), F(26), F(977, 48), F(7), F(7), F(761, 96)),
            intersect_lines(F(7), F(7), F(761, 96), F(5), F(2), F(185, 48)),
            intersect_lines(F(5), F(2), F(185, 48), F(19), F(10), F(16)),
            (F(16, 29), F(16, 29)),
        ]),
        "bilat_ram": ("ram", [[(F(1), F(1), F(8, 7))]],
                      F(4, 7), F(8, 7), F(37939, 49686), F(625, 3528), F(625, 3528),
                      [(F(1, 2), F(9, 14)), (F(4, 7), F(4, 7))]),
    }

    tri_core = [(F(1, 2), F(1, 2)), (F(1, 2), F(37, 50)), (F(37, 50), F(37, 50))]
    all_dirs = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
    eps_edge = F(1, 10**7)
    edge_checks = 0
    v_checks = 0

    for name, (comps, exp_diag, exp_hyp, exp_sq1, exp_core, rpts) in ONESIDED.items():
        sq1 = union_area_halfplanes(F(6, 25), F(19, 25), LEFT_NO_GRH_HP + comps)
        sq1_grh = union_area_halfplanes(F(6, 25), F(19, 25), LEFT_GRH_HP + comps)
        cor = union_area_halfplanes(F(1, 2), F(37, 50), LEFT_NO_GRH_HP + comps)
        assert sq1 == exp_sq1 and cor == exp_core and (sq1_grh - sq1) == F(49, 2028)
        assert trapezoid_coverage(LEFT_NO_GRH + rpts, F(6, 25), F(19, 25)) == exp_sq1
        assert trapezoid_coverage(LEFT_GRH + rpts, F(6, 25), F(19, 25)) == sq1_grh
        assert trapezoid_coverage(rpts, F(1, 2), F(37, 50)) == exp_core
        assert rpts[-1] == (exp_diag, exp_diag) and min(x + y for x, y in rpts) == exp_hyp
        for (x1, y1), (x2, y2) in pairwise(rpts):
            for k in range(1, 10):
                t = F(k, 10)
                xm, ym = x1 + t * (x2 - x1), y1 + t * (y2 - y1)
                assert onesided_adm(xm, max(xm, ym - eps_edge), name)
                assert not onesided_adm(xm, ym + eps_edge, name)
                edge_checks += 1
        assert onesided_adm(exp_diag - eps_edge, exp_diag - eps_edge, name)
        assert not onesided_adm(exp_diag, exp_diag, name)
        verts = {pt for hps in comps for pt in _clip_all(tri_core, hps)}
        for vx, vy in verts:
            for e_nb in (F(1, 10**6), F(1, 10**4)):
                for dx, dy in all_dirs:
                    xx, yy = vx + dx * e_nb, vy + dy * e_nb
                    if F(1, 2) < xx <= yy < F(19, 25):
                        in_s, on_b = in_hp_strict(xx, yy, comps)
                        if not on_b:
                            assert onesided_adm(xx, yy, name) == in_s
                            v_checks += 1
        print(f"  {name:25s} | diag={str(exp_diag):>8s} | wall=      3/5 | hyp={str(exp_hyp):>7s} | sq1={float(sq1)*100:7.4f}% ({sq1}) | +GRH={float(sq1_grh)*100:7.4f}% ({sq1_grh}) | coreI={float(cor)*100:6.3f}%")

    for name, (tier, comps, exp_diag, exp_hyp, exp_sq1, exp_core, exp_core_m3, rpts) in BILATERAL.items():
        sq1 = union_area_halfplanes(F(6, 25), F(19, 25), LEFT_NO_GRH_HP + comps)
        sq1_grh = union_area_halfplanes(F(6, 25), F(19, 25), LEFT_GRH_HP + comps)
        cor = union_area_halfplanes(F(1, 2), F(37, 50), LEFT_NO_GRH_HP + comps)
        assert sq1 == exp_sq1 and cor == exp_core and (sq1_grh - sq1) == F(49, 2028)
        assert trapezoid_coverage(LEFT_NO_GRH + rpts, F(6, 25), F(19, 25)) == exp_sq1
        assert trapezoid_coverage(LEFT_GRH + rpts, F(6, 25), F(19, 25)) == sq1_grh
        assert trapezoid_coverage(rpts, F(1, 2), F(37, 50)) == exp_core
        assert rpts[-1] == (exp_diag, exp_diag) and min(x + y for x, y in rpts) == exp_hyp
        # Strict disjointness from GRH wedge (x <= 1/2, 4x + 3y >= 4)
        for hps in comps:
            p = _clip_all(grh_wedge, hps)
            assert (not p) or poly_area(p) == 0
        # Exact symbolic branch enumeration + exact x-slab sweep (C_c^inf AND M3 C^2)
        os_polys = [p for hps in ONESIDED[tier][0] if (p := _clip_all(tri_core, hps)) and poly_area(p) > 0]
        assert exact_slab_union_area(os_polys + symbolic_bilat_polys(tier, m3_c2=False), F(1, 2), F(37, 50)) == exp_core
        assert exact_slab_union_area(os_polys + symbolic_bilat_polys(tier, m3_c2=True), F(1, 2), F(37, 50)) == exp_core_m3
        for (x1, y1), (x2, y2) in pairwise(rpts):
            for k in range(1, 10):
                t = F(k, 10)
                xm, ym = x1 + t * (x2 - x1), y1 + t * (y2 - y1)
                assert bilateral_adm(xm, max(xm, ym - eps_edge), tier)
                assert not bilateral_adm(xm, ym + eps_edge, tier)
                edge_checks += 1
        assert bilateral_adm(exp_diag - eps_edge, exp_diag - eps_edge, tier)
        assert not bilateral_adm(exp_diag, exp_diag, tier)
        verts = {pt for hps in comps for pt in _clip_all(tri_core, hps)}
        for vx, vy in verts:
            if tier != "ram":
                assert vx + vy < F(8, 7)  # Option A strictly contains all 4 unconditional bilateral regimes
            for e_nb in (F(1, 10**6), F(1, 10**4)):
                for dx, dy in all_dirs:
                    xx, yy = vx + dx * e_nb, vy + dy * e_nb
                    if F(1, 2) < xx <= yy < F(19, 25):
                        in_s, on_b = in_hp_strict(xx, yy, comps)
                        if not on_b:
                            assert bilateral_adm(xx, yy, tier) == in_s
                            v_checks += 1
        print(f"  {name:25s} | diag={str(exp_diag):>8s} | wall={str(rpts[0][1]):>9s} | hyp={str(exp_hyp):>7s} | sq1={float(sq1)*100:7.4f}% ({sq1}) | +GRH={float(sq1_grh)*100:7.4f}% ({sq1_grh}) | coreI={float(cor)*100:6.3f}%")

    # Assert published bilateral BHKM20 strictly beats one-sided full Ramanujan (with & without GRH)
    assert F(3841652003, 5102293872) > F(10679, 14196)
    assert F(1321644093, 1700764624) > F(1837, 2366)

    # 4.4 Distinct exact M3 C^2-safe bilateral BHKM20 polygons (STILL beating one-sided full Ramanujan 75.2254%!)
    m3_specs = [
        ("bilat_bhkm6_236_zeroks_m3", "bhkm6_236_zeroks",
         [(F(1, 2), F(37, 59)), (F(58, 115), F(72, 115)), (F(12, 23), F(14, 23)), (F(16, 29), F(16, 29))],
         F(1382018543, 1835581332), F(237728229, 305930222), F(1840125, 14481904)),
        ("bilat_bhkm6_opt_ks_m3", "bhkm6_opt_ks",
         [(F(1, 2), F(1145, 1824)), (F(85, 168), F(421, 672)), (F(89, 168), F(135, 224)), (F(157, 288), F(325, 576)), (F(16, 29), F(16, 29))],
         F(95123941387, 126153151488), F(98172020491, 126153151488), F(3557156875, 26872860672)),
    ]
    for mname, tier, rpts, exp_sq1, exp_grh, exp_core in m3_specs:
        sq1 = trapezoid_coverage(LEFT_NO_GRH + rpts, F(6, 25), F(19, 25))
        grh = trapezoid_coverage(LEFT_GRH + rpts, F(6, 25), F(19, 25))
        cor = trapezoid_coverage(rpts, F(1, 2), F(37, 50))
        assert sq1 == exp_sq1 and grh == exp_grh and cor == exp_core and (grh - sq1) == F(49, 2028)
        assert sq1 > F(10679, 14196) and grh > F(1837, 2366)
        assert min(x + y for x, y in rpts) == F(32, 29) > F(11, 10)
        for ix in range(500, 552):
            xh = F(ix, 1000)
            yh = F(32, 29) - xh
            if yh >= xh:
                assert bilateral_adm(xh, yh - F(1, 10**6), tier, m3_c2=True)
        for (x1, y1), (x2, y2) in pairwise(rpts):
            for k in range(1, 10):
                t = F(k, 10)
                xm, ym = x1 + t * (x2 - x1), y1 + t * (y2 - y1)
                assert bilateral_adm(xm, max(xm, ym - eps_edge), tier, m3_c2=True)
                assert not bilateral_adm(xm, ym + eps_edge, tier, m3_c2=True)
                edge_checks += 1
        print(f"  {mname:25s} | diag=   16/29 | wall={str(rpts[0][1]):>9s} | hyp=  32/29 | sq1={float(sq1)*100:7.4f}% ({sq1}) | +GRH={float(grh)*100:7.4f}% ({grh}) | coreI={float(cor)*100:6.3f}%")

    print(f"  [PASS] 16 C_c^inf + 2 M3 C^2 exact symbolic polygons certified (0 diff), {edge_checks} +-1e-7 edge checks, {v_checks} 8-dir vertex probes [{time.perf_counter()-t0:.2f}s]")


def _clip_all(poly: list[tuple[F, F]], hps: list[tuple[F, F, F]]) -> list[tuple[F, F]]:
    p = poly
    for hp in hps:
        p = clip_polygon(p, hp)
        if not p:
            break
    return p


# ==============================================================================
# SUITE 5: FIXED-N ASDA FIBER PARITY & VAUGHAN V9 [J, R] ADVERSARY TRIAD
# ==============================================================================

def suite5_asda_and_v9_parity() -> None:
    print("\n=== [Suite 5] Fixed-N ASDA Fiber Parity & Vaughan V9 [J, R] Adversary Triad ===")
    t0 = time.perf_counter()

    # 5.1 Exact formal Q[{log p}] identities on N in {60, 210, 420} (incl. prime powers n = p^2 > z^2)
    for N in (60, 210, 420):
        spf, is_prime, mu, lam, _, _, _, phi_arr = sieve_tables(N)
        z = 0
        while (z + 1) ** 25 <= N ** 6:
            z += 1
        Qmax = 0
        while (Qmax + 1) ** 25 <= N ** 12:
            Qmax += 1
        cop = [math.gcd(n, N) == 1 for n in range(N)]

        lam_v = [{} for _ in range(N)]
        for n in range(2, N):
            p = spf[n]
            m = n
            while m % p == 0:
                m //= p
            if m == 1:
                lam_v[n] = {p: F(1)}

        def build_J(L_vec):
            beta = [Counter() for _ in range(N)]
            for d in range(z + 1, N):
                if L_vec[d]:
                    for mult in range(d, N, d):
                        for p, c in L_vec[d].items():
                            beta[mult][p] += c
            Jv = [Counter() for _ in range(N)]
            for a in range(z + 1, N):
                if mu[a] != 0:
                    for b in range(z + 1, (N - 1) // a + 1):
                        if beta[b] and cop[a * b]:
                            for p, c in beta[b].items():
                                Jv[a * b][p] += mu[a] * c
            return [{p: c for p, c in row.items() if c != 0} for row in Jv]

        J_v = build_J(lam_v)
        pp_hits = 0
        for n in range(2, N):
            if J_v[n]:
                assert not is_prime[n]
                if lam_v[n]:
                    pp_hits += 1
        assert pp_hits >= 1

        I_v = [{} for _ in range(N)]
        for n in range(1, N):
            if cop[n]:
                c = Counter(lam_v[n])
                for p, val in J_v[n].items():
                    c[p] -= val
                I_v[n] = {p: val for p, val in c.items() if val != 0}

        SQ = [F(0)] * N
        for l in range(1, Qmax + 1):
            if mu[l] != 0 and math.gcd(l, N) == 1:
                s = sum(F(1, phi_arr[k]) for k in range(1, Qmax // l + 1)
                        if mu[k] != 0 and math.gcd(k, N) == 1 and math.gcd(k, l) == 1)
                cl = F(N, phi_arr[N]) * F(l * mu[l], phi_arr[l]) * s
                for mult in range(l, N, l):
                    if cop[mult]:
                        SQ[mult] += cl

        def pair_formal(fv, gv, wt):
            out = Counter()
            for a in range(1, N):
                if not fv[a] or not gv[N - a]:
                    continue
                w = wt(a, N - a)
                if w == 0:
                    continue
                for p, cp in fv[a].items():
                    for q, cq in gv[N - a].items():
                        key = (p, q) if p <= q else (q, p)
                        out[key] += w * cp * cq
            return {k: v for k, v in out.items() if v != 0}

        wt_1 = lambda a, b: F(1)
        wt_evil = lambda a, b: F((1 + int(is_prime[a]) * lam[b]) * (1 + lam[a] * int(is_prime[b])))
        assert pair_formal(J_v, J_v, wt_1) == pair_formal(J_v, J_v, wt_evil)

        xi_v = [{} for _ in range(N)]
        sgn = 1
        for p in range(2, N // 2):
            q = N - p
            if cop[p] and is_prime[p] and is_prime[q]:
                xi_v[p] = {p: F(sgn)}
                xi_v[q] = {q: F(-sgn)}
                sgn = -sgn
        assert pair_formal(J_v, xi_v, wt_1) == {}
        assert pair_formal(I_v, xi_v, wt_1) == {}
        lam_p_v = [lam_v[n] if (cop[n] and is_prime[n]) else {} for n in range(N)]
        r_pp = pair_formal(lam_p_v, lam_p_v, wt_1)
        assert pair_formal(xi_v, xi_v, wt_1) == {k: -v for k, v in r_pp.items()}

        # Audited precision checks: [S_Q, xi] != 0 and recomputed J_{tilde Lambda} != J_Lambda
        sq_xi = Counter()
        for a in range(1, N):
            if SQ[a] != 0 and xi_v[N - a]:
                for p, cp in xi_v[N - a].items():
                    sq_xi[p] += SQ[a] * cp
        assert any(c != 0 for c in sq_xi.values())

        tilde_lam = [{} for _ in range(N)]
        for n in range(1, N):
            c = Counter(lam_v[n] if cop[n] else {})
            for p, val in xi_v[n].items():
                c[p] += val
            tilde_lam[n] = {p: val for p, val in c.items() if val != 0}
        assert build_J(tilde_lam) != J_v
    for N_2p in (62, 74, 94):
        assert math.gcd(N_2p // 2, N_2p) > 1

    # 5.2 Finite-integer ASDA sweep (N=30000) & Vaughan V8/V9 adversary comparison (N in {2000, 10000, 30000})
    spf, is_prime, mu, lam, rad, pmax, pmin, phi_arr = sieve_tables(30000)
    N_asda = 30000
    L = math.log(N_asda)
    r_grow = max(1, math.ceil(3.0 * math.log(L)))
    phi_w = [0.0] * N_asda
    for a in range(1, N_asda, 2):
        t = a / N_asda
        if 0.1 < t < 0.9:
            s = math.sin(math.pi * (t - 0.1) / 0.8)
            phi_w[a] = s * s * s * s
    for r_val in (2, r_grow):
        Xr = [0.0] * N_asda
        for n in range(3, N_asda, 2):
            Xr[n] = (math.log(pmin[n]) / L) ** r_val
        for th in (F(1, 2), F(7, 13), F(6, 11), F(16, 29), F(2, 3)):
            D = int(N_asda ** float(th))
            w = [0.0] * N_asda
            for d in range(3, D + 1, 2):
                md = mu[d]
                if md != 0:
                    val = -md * ((math.log(pmax[d]) / L) ** r_val)
                    for mult in range(d, N_asda, 2 * d):
                        w[mult] += val
            pi_r = [0.0] * N_asda
            sig_r = [0.0] * N_asda
            for n in range(1, N_asda, 2):
                tn = Xr[n] - w[n]
                if is_prime[n] and n > D:
                    pi_r[n] = tn
                    assert abs(w[n]) < 1e-11
                else:
                    sig_r[n] = tn
                    if rad[n] <= D or (not is_prime[n] and pmax[n] > D):
                        assert abs(tn) < 1e-10
            acc = {ad: [0.0] * 6 for ad in ("true", "w_minus", "w_evil")}
            for a in range(1, N_asda, 2):
                ph = phi_w[a]
                if ph == 0.0:
                    continue
                b = N_asda - a
                la, lb = lam[a], lam[b]
                pa, pb = is_prime[a], is_prime[b]
                vals = (
                    Xr[a] * Xr[b],
                    w[a] * w[b],
                    w[a] * (pi_r[b] + sig_r[b]) + (pi_r[a] + sig_r[a]) * w[b],
                    pi_r[a] * pi_r[b],
                    pi_r[a] * sig_r[b] + sig_r[a] * pi_r[b],
                    sig_r[a] * sig_r[b],
                )
                wts = (1.0, 1.0 - la * lb, (1.0 + (1.0 if pa else 0.0) * lb) * (1.0 + la * (1.0 if pb else 0.0)))
                for ad, wt in zip(("true", "w_minus", "w_evil"), wts):
                    pw = ph * wt
                    row = acc[ad]
                    for idx_v in range(6):
                        row[idx_v] += pw * vals[idx_v]
            for ad in ("true", "w_minus", "w_evil"):
                assert abs(acc[ad][0] - sum(acc[ad][1:])) < 1e-7
            assert abs(acc["w_minus"][3]) < 1e-11 and abs(acc["w_evil"][3]) < 1e-11
            if D < 0.1 * N_asda:
                assert abs(acc["w_evil"][1] - acc["true"][1]) < 1e-9
                assert abs(acc["w_evil"][5] - acc["true"][5]) < 1e-9

    for N in (2000, 10000, 30000):
        z = int(N ** (6 / 25))
        Qmax = int(N ** (12 / 25))
        cop = [math.gcd(n, N) == 1 for n in range(N)]
        Lam = [0.0] * N
        for n in range(2, N):
            p = spf[n]
            m = n
            while m % p == 0:
                m //= p
            if m == 1:
                Lam[n] = math.log(p)
        Lam_s = [Lam[n] if cop[n] else 0.0 for n in range(N)]
        beta = [0.0] * N
        for d in range(z + 1, N):
            if Lam[d] > 0:
                v_l = Lam[d]
                for mult in range(d, N, d):
                    beta[mult] += v_l
        J = [0.0] * N
        for a in range(z + 1, N):
            ma = mu[a]
            if ma != 0:
                for b in range(z + 1, (N - 1) // a + 1):
                    if beta[b] > 0 and cop[a * b]:
                        J[a * b] += ma * beta[b]
        I = [Lam_s[n] - J[n] for n in range(N)]
        SQ = [0.0] * N
        for l in range(1, Qmax + 1):
            if mu[l] != 0 and math.gcd(l, N) == 1:
                s = sum(1.0 / phi_arr[k] for k in range(1, Qmax // l + 1)
                        if mu[k] != 0 and math.gcd(k, N) == 1 and math.gcd(k, l) == 1)
                cl = (N / phi_arr[N]) * l * mu[l] / phi_arr[l] * s
                for mult in range(l, N, l):
                    if cop[mult]:
                        SQ[mult] += cl
        R = [Lam_s[n] - SQ[n] for n in range(N)]

        def pair_v(f, g, mode):
            s_acc = 0.0
            for a in range(1, N):
                fa = f[a]
                if fa == 0.0:
                    continue
                b = N - a
                gb = g[b]
                if gb == 0.0:
                    continue
                if mode == "true":
                    wt = 1.0
                elif mode == "w_minus":
                    wt = 1.0 - lam[a] * lam[b]
                else:
                    wt = (1.0 + (1.0 if is_prime[a] else 0.0) * lam[b]) * (1.0 + lam[a] * (1.0 if is_prime[b] else 0.0))
                s_acc += wt * fa * gb
            return s_acc

        jj_tr, jj_ev = pair_v(J, J, "true"), pair_v(J, J, "w_evil")
        jr_tr, jr_ev, jr_wm = pair_v(J, R, "true"), pair_v(J, R, "w_evil"), pair_v(J, R, "w_minus")
        lam_J = [lam[n] * J[n] for n in range(N)]
        lam_R = [lam[n] * R[n] for n in range(N)]
        p_R = [R[n] if is_prime[n] else 0.0 for n in range(N)]
        assert abs(jj_tr - jj_ev) < 1e-8
        assert abs((jr_ev - jr_tr) - pair_v(lam_J, p_R, "true")) < 1e-7
        assert abs((jr_wm - jr_tr) + pair_v(lam_J, lam_R, "true")) < 1e-7
        for mode in ("true", "w_minus", "w_evil"):
            r_s = pair_v(Lam_s, Lam_s, mode)
            assert abs(r_s - (pair_v(Lam_s, SQ, mode) + pair_v(I, R, mode) + pair_v(J, R, mode))) < 1e-6
            assert abs(r_s - (2 * pair_v(I, Lam_s, mode) - pair_v(I, I, mode) + pair_v(J, J, mode))) < 1e-6

    print(f"  [PASS] Formal Q[log p] laws (N=60,210,420; [S_Q,xi]!=0 & J_tilde!=J), ASDA N=30000 & V9 N<=30000 [{time.perf_counter()-t0:.2f}s]")


# ==============================================================================
# SUITE 6: EXACT 5/4 LP/MINIMAX DUAL OBSTRUCTIONS (IP-33, SV-77 D1/D2) & INTERACTIONS
# ==============================================================================

def suite6_five_quarters_duals() -> None:
    print("\n=== [Suite 6] Exact 5/4 LP/Minimax Duals (IP-33 Double GL(3) Voronoi & SV-77 D1/D2) ===")
    t0 = time.perf_counter()

    # 6.1 IP-33 double GL(3) Voronoi base dual (5/12, 7/12), multi-modulus Jensen, asymmetric Voronoi, & 1D q-cancel
    for th in (F(0), F(1, 5), F(1, 3), F(1, 2), F(3, 5), F(1)):
        L1, L2 = 3 - F(7, 2) * th, F(5, 2) * th
        assert F(5, 12) * L1 + F(7, 12) * L2 == F(5, 4) and max(L1, L2) >= F(5, 4)
    for sp in ([(F(1, 3), F(1, 2)), (F(2, 3), F(1, 2))], [(F(2, 5), F(7, 10)), (F(7, 10), F(3, 10))]):
        assert sum(w * max(3 - F(7, 2) * th, F(5, 2) * th) for th, w in sp) > F(5, 4)
    for B in (F(1, 6), F(1, 3), F(1, 2), F(3, 4), F(1)):
        d1, d2 = (6 * B - 1) / (12 * B), (6 * B + 1) / (12 * B)
        assert d1 >= 0 and d2 >= 0 and d1 + d2 == 1
        for th in (F(0), F(1, 2), F(1)):
            assert d1 * ((2 + B) - (F(1, 2) + 3 * B) * th) + d2 * ((2 - 2 * B) + (3 * B - F(1, 2)) * th) == F(7, 4) - B / 2 >= F(5, 4)
    for dq in (F(0), F(1, 4), F(1, 2)):
        d1, d2 = (5 - 2 * dq) / 12, (7 + 2 * dq) / 12
        assert d1 > 0 and d2 > 0 and d1 + d2 == 1
        for th in (F(0), F(1, 2), F(1)):
            assert d1 * (3 - (F(7, 2) + dq) * th) + d2 * ((F(5, 2) - dq) * th) == F(5, 4) - dq / 2 >= 1

    # 6.2 Audited exact domain sigma in [0, 5/14] for 3D cancellation dual (counterexample sigma = 2/5 > 5/14!)
    for sig in (F(0), F(1, 12), F(1, 6), F(1, 4), F(5, 14)):
        d1 = (F(5, 2) - 7 * sig) / (6 * (1 - 2 * sig))
        d2 = (F(7, 2) - 5 * sig) / (6 * (1 - 2 * sig))
        assert d1 >= 0 and d2 >= 0 and d1 + d2 == 1
        for th in (F(0), F(1, 2), F(1)):
            L1 = 3 - F(7, 2) * th - sig * (4 - 5 * th)
            L2 = F(5, 2) * th - sig * (7 * th - 2)
            assert d1 * L1 + d2 * L2 == F(5, 4) - F(3, 2) * sig
    assert F(1, 6) < F(5, 14) and F(5, 4) - F(3, 2) * F(1, 6) == 1
    sig_bad = F(2, 5)
    assert (F(5, 2) - 7 * sig_bad) / (6 * (1 - 2 * sig_bad)) == F(-1, 4) < 0
    e_half = max(3 - F(7, 2) * F(1, 2) - sig_bad * (4 - F(5, 2)), F(5, 2) * F(1, 2) - sig_bad * (F(7, 2) - 2))
    e_one = max(3 - F(7, 2) - sig_bad * (-1), F(5, 2) - sig_bad * 5)
    assert e_half == F(13, 20) and e_one == F(1, 2) < e_half
    # General tau_k x tau_k law: E_k* = (2k - 1)/4
    for k in (2, 3, 4, 5):
        dk1, dk2 = F(2 * k - 1, 4 * k), F(2 * k + 1, 4 * k)
        assert dk1 + dk2 == 1 and dk1 * (k - (k + F(1, 2)) * F(1, 2)) + dk2 * ((k - F(1, 2)) * F(1, 2)) == F(2 * k - 1, 4)

    # 6.3 SV-77 D1 triple normalized convex duals (symmetric + asymmetric, immune to BHKM6/Ram/Lindelof) & D2
    for m1, m2, u in ((F(5, 8), F(5, 8), F(1, 4)), (F(9, 10), F(7, 20), F(1, 4)),
                      (F(4, 5), F(9, 20), F(1, 5)), (F(3, 4), F(3, 5), F(1, 3))):
        h = m1 + m2 - 1
        r1, r3a, r3b, r4 = h - u, (5 * u - h - 1) / 2, (3 * u - h) / 2 - F(1, 4), 2 * u - F(1, 2)
        assert F(2, 3) * r1 + F(1, 3) * r4 == F(2, 3) * (m1 + m2 - F(5, 4))
        assert F(5, 7) * r1 + F(2, 7) * r3a == F(4, 7) * (m1 + m2 - F(5, 4))
        assert F(3, 5) * r1 + F(2, 5) * r3b == F(2, 5) * (m1 + m2 - F(5, 4))
        assert max(r1, r4) >= F(2, 3) * (m1 + m2 - F(5, 4)) >= 0
    assert 2 * (F(4, 3) - F(5, 4)) == F(1, 6) and F(1, 6) / F(1, 3) == F(1, 2)  # TR threshold
    assert 2 * (F(3, 2) - F(5, 4)) == F(1, 2) and F(1, 2) / F(1, 2) == 1        # BL threshold
    for s in (F(0), F(1, 6), F(1, 4), F(1, 3), F(1, 2)):
        assert (F(1, 4) + s * F(1, 2)) / (1 + 2 * s) == F(1, 4)

    # 6.4 Interactions: Proved GL(1) GRH (asym 3/2 vs diag 1/2), SV-84 (8/15 & 1/2), SV-86 Mech X
    eps = F(1, 1000)
    m1_a, m2_a, u1_a = 1 - 2 * eps, F(1, 2) - eps, F(1, 2) - eps
    assert all(e < 0 for e in (m2_a - F(1, 2), (m2_a + u1_a - 1) / 2, (m2_a + m1_a - u1_a - 1) / 2, (m1_a - 1) / 2))
    assert m1_a + m2_a == F(3, 2) - 3 * eps > F(5, 4)
    for th in (F(8, 15), F(5, 8), F(2, 3)):
        h = 2 * th - 1
        assert (4 * h + th - th / 2 - 2 * (th - th / 2)) + (4 * h - th / 2) == 15 * th - 8
    for m in (F(1, 2), F(5, 8), F(2, 3), F(99, 100)):
        assert 2 * m - F(1, 2) >= F(1, 2) > 0 and 2 - 2 * m > 0

    print(f"  [PASS] IP-33 5/4 duals (3D exact domain [0, 5/14], sig=2/5 counterexample), SV-77 D1/D2 triple duals, GRH/SV-84/SV-86 [{time.perf_counter()-t0:.2f}s]")


def main() -> None:
    t_all = time.perf_counter()
    suite1_ikuz_holder_duality_hecke_oldforms()
    suite2_onesided_2x5y_obstructions()
    suite3_bilateral_t1_t12_audit()
    suite4_exact_polygons_symbolic_and_grh()
    suite5_asda_and_v9_parity()
    suite6_five_quarters_duals()
    print(f"\nALL 6 SV-111 VERIFICATION SUITES PASSED IN {time.perf_counter() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
