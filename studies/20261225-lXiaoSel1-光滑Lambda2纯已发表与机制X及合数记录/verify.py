#!/usr/bin/env python3
"""SV-86 finite checks for the exponent models and arithmetic examples.

The eight suites use exact arithmetic where possible and label numerical
quadrature and samples separately. They do not certify a spectral estimate,
a four-dimensional grid total, a dependency tier, or a Goldbach bound.
For the continuous rational certificates see certificates/finite/sv86/check.py.
"""
from __future__ import annotations

import cmath
from fractions import Fraction as F
import math
import random
import time

THETA = F(7, 32)      # 2 * theta_KS = 7/32 (Kim-Sarnak 2003)
VTHETA = F(7, 64)     # theta_KS = 7/64
EULER_GAMMA = 0.57721566490153286060651209008240243104215933593992
T_UR = [(F(1, 2), F(1, 2)), (F(1, 2), F(1, 1)), (F(1, 1), F(1, 1))]


# =============================================================================
# SHARED EXACT ARITHMETIC, POLYGON, & SPECIAL-FUNCTION PRIMITIVES
# =============================================================================
def sieve_arith(limit: int):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    phi = [0] * (limit + 1)
    tau3 = [1] * (limit + 1)
    mang = [0.0] * (limit + 1)
    mu[1] = phi[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            phi[i] = i - 1
            tau3[i] = 3
            pw, lp = i, math.log(i)
            while pw <= limit:
                mang[pw] = lp
                pw *= i
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            if p == spf[i]:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                e, x = 0, ip
                while x % p == 0:
                    x //= p
                    e += 1
                tau3[ip] = tau3[x] * ((e + 1) * (e + 2) // 2)
            else:
                mu[ip] = -mu[i]
                phi[ip] = phi[i] * (p - 1)
                tau3[ip] = tau3[i] * 3
    is_prime = [n >= 2 and spf[n] == n for n in range(limit + 1)]
    return primes, is_prime, mu, lam, phi, tau3, mang


def euler_phi(n: int) -> int:
    res, x, d = n, n, 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res = res // d * (d - 1)
        d += 1
    if x > 1:
        res = res // x * (x - 1)
    return res


def factorize(n: int) -> list[tuple[int, int]]:
    out, d, x = [], 2, n
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            out.append((d, e))
        d += 1
    if x > 1:
        out.append((x, 1))
    return out


def divisors(n: int) -> list[int]:
    ds = [1]
    for p, e in factorize(n):
        ds = [d * (p ** k) for d in ds for k in range(e + 1)]
    return ds


def clip_poly(poly, ca: F, cb: F, rhs: F):
    if not poly:
        return []
    out, n = [], len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = ca * p1[0] + cb * p1[1] - rhs
        v2 = ca * p2[0] + cb * p2[1] - rhs
        if v1 <= 0:
            out.append(p1)
        if (v1 < 0 and v2 > 0) or (v1 > 0 and v2 < 0):
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    return out


def build_poly(base, cons):
    p = list(base)
    for ca, cb, rhs in cons:
        p = clip_poly(p, ca, cb, rhs)
        if not p:
            return []
    return p


def poly_area(poly) -> F:
    if len(poly) < 3:
        return F(0)
    n = len(poly)
    return abs(sum(poly[i][0] * poly[(i + 1) % n][1] - poly[(i + 1) % n][0] * poly[i][1] for i in range(n))) / 2


def union_area_sweep(base, list_of_cons) -> F:
    polys = [build_poly(base, c) for c in list_of_cons]
    polys = [p for p in polys if len(p) >= 3]
    xs, segs = set(), []
    for p in polys:
        n = len(p)
        for i in range(n):
            p1, p2 = p[i], p[(i + 1) % n]
            xs.add(p1[0])
            if p1[0] != p2[0]:
                segs.append((p1, p2))
    for i in range(len(segs)):
        (x1, y1), (x2, y2) = segs[i]
        for j in range(i + 1, len(segs)):
            (x3, y3), (x4, y4) = segs[j]
            den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
            if den != 0:
                t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
                u = -((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) / den
                if 0 <= t <= 1 and 0 <= u <= 1:
                    xs.add(x1 + t * (x2 - x1))
    xs = sorted(xs)
    total = F(0)
    for i in range(len(xs) - 1):
        xL, xR = xs[i], xs[i + 1]
        if xL == xR:
            continue
        xm = (xL + xR) / 2
        ivs = []
        for p in polys:
            ys = []
            n = len(p)
            for j in range(n):
                (x1, y1), (x2, y2) = p[j], p[(j + 1) % n]
                if (x1 <= xm <= x2) or (x2 <= xm <= x1):
                    if x1 != x2:
                        ys.append(y1 + (xm - x1) * (y2 - y1) / (x2 - x1))
            if len(ys) >= 2:
                ivs.append((min(ys), max(ys)))
        if not ivs:
            continue
        ivs.sort()
        cL, cR = ivs[0]
        cov = F(0)
        for a, b in ivs[1:]:
            if a <= cR:
                if b > cR:
                    cR = b
            else:
                cov += cR - cL
                cL, cR = a, b
        cov += cR - cL
        total += (xR - xL) * cov
    return total


def cgamma(z: complex) -> complex:
    z = complex(z)
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    z -= 1.0
    p = [
        676.5203681218851, -1259.1392167224028, 771.32342877765313,
        -176.61502916214059, 12.507343278686905, -0.13857109526572012,
        9.9843695780195716e-6, 1.5056327351493116e-7,
    ]
    x = 0.99999999999980993 + sum(pv / (z + i + 1.0) for i, pv in enumerate(p))
    t = z + len(p) - 0.5
    return math.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


def bessel_Y0(x: float) -> float:
    hx = 0.5 * x
    x2 = -hx * hx
    j0, ys, term, hk = 1.0, 0.0, 1.0, 0.0
    for k in range(1, 100):
        term *= x2 / (k * k)
        j0 += term
        hk += 1.0 / k
        ys += term * hk
        if abs(term) < 1e-16 * max(1.0, abs(j0)) and k > 20:
            break
    return (2.0 / math.pi) * ((math.log(hx) + EULER_GAMMA) * j0 - ys)


def bessel_K0(x: float) -> float:
    if x <= 4.0:
        hx = 0.5 * x
        x2 = hx * hx
        i0, ksum, term, hk = 1.0, 0.0, 1.0, 0.0
        for k in range(1, 60):
            term *= x2 / (k * k)
            i0 += term
            hk += 1.0 / k
            ksum += term * hk
            if term < 1e-16 * i0 and k > 10:
                break
        return -(math.log(hx) + EULER_GAMMA) * i0 + ksum
    nt, tmax = 300, 6.0
    dt = tmax / nt
    return sum(math.exp(-x * math.cosh((k + 0.5) * dt)) for k in range(nt)) * dt


def th_eff_q(R: F, k: int, regime: str = "gen") -> F:
    if regime == "rp":
        return F(0)
    if regime == "gen":
        return THETA / k + F(k - 1, k) * min(THETA, max(F(0), F(1, 2) - R))
    if regime == "smooth":
        return THETA * max(F(0), 1 - 2 * R * F(k - 1, k))
    if regime == "aa":
        return THETA / k
    raise ValueError(regime)


# =============================================================================
# SUITE 1: B22-A and Prop 5.2-L6 exponent models, Euler factors and LPT tests
# =============================================================================
def suite1_l6_b22a_prop52(primes_all: list[int]) -> None:
    print("[Suite 1/8] B22-A and Prop 5.2-L6 models with beta(6)=0 as input ...")

    # 1A. Exact B22-A L^6 (k=3) evaluator (pre-CS m=0 separated, CATCH-T2B/T3C repaired):
    def b22a_l6(m1: F, u2: F, v2: F, k: int, regime: str = "gen", use_l6: bool = True) -> F:
        m = m1 + u2 + v2
        h = m - 1
        diag = (h + v2) / 2
        m0_dir, m0_rec = u2 / 2 + v2, m1 / 2
        b2 = 2 * h + 2 * v2 + max(F(0), h - v2)
        triv4 = 4 * (h + m)
        pref = 2 * (m1 + u2) + b2
        R, N_di = 2 * v2, max(F(0), h + v2)
        best = F(-100)
        for M_val, m0_this in ((u2 + R - m1, m0_dir), (m1 - u2, m0_rec)):
            if M_val < 0:
                cand = min(diag, m0_this)
            else:
                i2 = th_eff_q(R, k, regime)
                eis = max(F(0), M_val - R)
                extra = max(i2, eis) if (use_l6 and k in (2, 3)) else max(i2 + F(1, k) * max(F(0), k * M_val - R), eis)
                t = m1 + u2 + R + max(R, N_di) + extra
                cand = min(diag, m0_this, (triv4 - pref - t) / 4)
            if cand > best:
                best = cand
        return best

    assert b22a_l6(F(2, 3), F(5, 12), F(1, 4), 3, "gen") == F(97, 384) > F(1, 4)
    assert b22a_l6(F(2, 3), F(2, 3) - F(43, 232), F(43, 232), 3, "smooth") == F(361, 1392)
    assert b22a_l6(F(2, 3), F(2, 3) - F(19, 96), F(19, 96), 3, "aa") == F(17, 64)
    assert b22a_l6(F(2, 3), F(1, 3), F(1, 3), 3, "gen") == F(89, 384)
    assert b22a_l6(F(2, 3), F(1, 3), F(1, 3), 3, "smooth") == F(281, 1152)

    # Symmetric [X14] = 313/256 Gen, 403/328 Sm, 473/384 AA:
    for reg, xm, x14_exp in [("gen", F(57, 256), F(313, 256)), ("smooth", F(75, 328), F(403, 328)), ("aa", F(89, 384), F(473, 384))]:
        assert 1 + xm == x14_exp
        eps = F(1, 100000)
        assert b22a_l6((1 + xm - eps) / 2, (1 + xm - eps) / 2 - (xm - eps / 2), xm - eps / 2, 3, reg) > xm - eps
        assert b22a_l6((1 + xm + eps) / 2, (1 + xm + eps) / 2 - (xm + 2 * eps), xm + 2 * eps, 3, reg) <= xm + eps

    # 1B. Exact White-Box Prop 5.2-L6 (u=A=0, B=2*alpha-1, C=1-alpha => 2*alpha + 3B + th_eff(2B, 3) = 2):
    for reg, a_max in [("gen", F(313, 512)), ("smooth", F(403, 656)), ("aa", F(473, 768))]:
        B_at = 2 * a_max - 1
        assert 2 * a_max + 3 * B_at + th_eff_q(2 * B_at, 3, reg) == F(2)
        eps = F(1, 100000)
        assert 2 * (a_max - eps) + 3 * (2 * (a_max - eps) - 1) + th_eff_q(2 * (2 * (a_max - eps) - 1), 3, reg) < F(2)

    # 1C. Contour arithmetic at the selected radii. No spectral moment is inferred.
    logR = F(20)
    delta_s, rho_w = F(1) / logR, F(1) / (10 * logR)
    re_s = F(-1) + delta_s
    re_w = F(1) - rho_w
    assert min(2 + re_s, 1 + re_s + re_w, 2 * re_w + re_s) == F(1) + F(4, 5) / logR > F(1)

    # Local Euler factors for chi_0(p)=1 (good) and 0 (ramified).
    # lambda[-1]=0 and lambda[0]=1. Check coefficients through degree 32.
    # A symbolic proof for X, lambda and c is in the companion certificate.
    def product(v, w):
        return [sum(v[i]*w[k-i] for i in range(k+1)) for k in range(len(v))]

    for lam_p in (F(-7, 4), F(13, 20), F(401, 200), F(0)):
        for c in (0, 1):
            lp = [F(1), lam_p]
            for _ in range(2, 33):
                lp.append(lam_p*lp[-1]-c*lp[-2])
            cube = product(product(lp, lp), lp)
            factor = [F(0)] * len(lp)
            for j in range(4):
                factor[2*j] = (-c)**j * math.comb(3, j)
            rhs = [math.comb(m+2, 2)*lp[m] for m in range(len(lp))]
            for m in range(3, len(lp)):
                rhs[m] -= c*math.comb(m-1, 2)*lp[m-2]
            assert product(cube, factor) == rhs
            assert cube[2] == 6*lam_p**2-3*c
            if c == 0:
                # Retaining the good-prime prefactor would add 3 at degree 2.
                assert rhs[2]+3*rhs[0]-cube[2] == 3

    # 1D. Examples for the LPT load bound with cutoff N^(1/M^2).
    def lpt_overshoot(atom_logs: list[float], R_q: F, M_b: int, cut_exp: float) -> float:
        R_v = float(R_q)
        logN = sum(atom_logs)
        thr = cut_exp * logN
        big_l = sum(w for w in atom_logs if w >= thr)
        sm = sorted([w for w in atom_logs if w < thr], reverse=True)
        bks = [0.0] * M_b
        for w in sm:
            bks[min(range(M_b), key=lambda i: bks[i])] += w
        bks.sort(reverse=True)
        m2 = ((2 * R_q - 1) * M_b).numerator // ((2 * R_q - 1) * M_b).denominator
        return (2.0 * R_v * big_l + sum(bks) + sum(bks[:m2])) / logN - 2.0 * R_v

    p47 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    a19 = [math.log(p) * round(9.0 * math.log(10.0) / math.log(p)) for p in p47[:8]]
    a47 = [math.log(p) * round(15.0 * math.log(10.0) / math.log(p)) for p in p47]
    assert lpt_overshoot(a19, F(2, 3), 6, 1.0 / 6.0) > 0.15   # Old N^{1/M} fails!
    assert lpt_overshoot(a47, F(3, 4), 10, 1.0 / 10.0) > 0.15
    assert lpt_overshoot(a19, F(5, 8), 8, 1.0 / 64.0) <= 1e-12
    assert lpt_overshoot(a47, F(3, 4), 10, 1.0 / 100.0) <= 1e-12
    assert lpt_overshoot([1000.0 * math.log(2.0)], F(5, 8), 12, 1.0 / 144.0) <= 1e-12
    w5000 = [math.log(p) for p in primes_all if p <= 5000]
    assert lpt_overshoot(w5000, F(3, 4), 16, 1.0 / 256.0) < 0.002 < 1.0 / 64.0
    rng = random.Random(8601)
    max_Mov = 0.0
    for tr in range(300):
        M_t = (8, 12, 16)[tr % 3]
        R_t = (F(5, 8), F(2, 3), F(3, 4))[tr % 3]
        ws = [rng.choice([rng.uniform(0.001, 0.02), rng.uniform(0.02, 0.25), rng.uniform(0.5, 2.0)]) for _ in range(rng.randint(8, 90))]
        ov = lpt_overshoot(ws, R_t, M_t, 1.0 / (M_t * M_t))
        assert ov <= 1.0 / (4.0 * M_t) + 1e-12
        max_Mov = max(max_Mov, M_t * ov)
    print(f"  PASS TR 97/384, 361/1392, 17/64; formal roots 313/512, 403/656, 473/768. "
          f"Euler coefficients through degree 32, c=0,1. Sample max M*ov={max_Mov:.4f}.")


# =============================================================================
# SUITE 2: Polygon areas and a numerical continuous-envelope cross-check
# =============================================================================
def suite2_exponent_areas() -> None:
    print("[Suite 2/8] Formal areas, p in [3,32/7], beta=1 and beta(8) probes ...")

    def build_m12(ineqs):
        common = [(F(2), F(3), F(3)), (F(6), F(1), F(4)), (F(4), F(2), F(233, 64)), (F(5), F(3), F(313, 64))]
        c1, c2 = list(common), list(common)
        for ca, cb, cg, rhs in ineqs:
            c1.append((ca + cg, cb + 2 * cg, rhs + F(3, 2) * cg))
            c2.append((ca + 3 * cg, cb + cg, rhs + 2 * cg))
        return [c1, c2]

    def k_holder_p_cons(p: F, mode: str = "general", di82_only: bool = False):
        if di82_only:
            k = p
            if mode == "general":
                i2 = [(F(0), F(0), F(0), THETA / k), (F(0), F(0), -2 * (k - 1) / k, THETA / k + (k - 1) / (2 * k))]
            elif mode == "smooth":
                i2 = [(F(0), F(0), F(0), F(0)), (F(0), F(0), -4 * THETA * (k - 1) / k, THETA)]
            else:
                i2 = [(F(0), F(0), F(0), THETA / k)]
            i3 = [(F(0), F(0), F(0), F(0)), (F(1), F(-1), (k - 2) / k, F(0))]
            ineqs = [(F(1), F(3), F(1), F(3))]
            for ca2, cb2, cg2, c02 in i2:
                for ca3, cb3, cg3, c03 in i3:
                    ineqs.append((1 + ca2 + ca3, 1 + cb2 + cb3, 3 + cg2 + cg3, 2 - c02 - c03))
            return build_m12(ineqs)
        if mode == "general":
            assert F(3) <= p <= F(32, 7)
            i2_r = [(F(0), F(0), F(0), THETA / p), (F(0), F(0), -2 * (p - 1) / p, THETA / p + (p - 1) / (2 * p))]
        elif mode == "smooth":
            assert F(3) <= p <= F(5)
            i2_r = [(F(0), F(0), F(0), F(0)), (F(0), F(0), -4 * THETA * (p - 1) / p, THETA)]
        else:
            assert F(3) <= p <= F(5)
            i2_r = [(F(0), F(0), F(0), THETA / p)]
        ineqs = [(F(1), F(3), F(1), F(3))]
        if p <= 4:
            t = p - 3
            i3_r = [(F(0), F(0), F(0), F(0))] + ([(6 * t / p, -6 * t / p, t / p, F(0))] if t > 0 else [])
            for ca2, cb2, cg2, c02 in i2_r:
                for ca3, cb3, cg3, c03 in i3_r:
                    ineqs.append((1 + ca2 + ca3, 1 + cb2 + cb3, 3 + cg2 + cg3, 2 - c02 - c03))
            if mode == "general" and t > F(2, 5):
                ineqs.append((1 + (2 + t) / p, 1 - (2 + t) / p, 1 + (2 + t) / p, 2 - THETA / p - (p - 1) / (2 * p)))
        else:
            s = p - 4
            i3_8 = [(F(0), F(0), F(0), F(0))] + ([(6 * (1 - s) / p, -6 * (1 - s) / p, (1 - s) / p, F(0))] if s < 1 else [])
            i3_10 = [(F(0), F(0), F(0), F(0)), (10 * s / p, -10 * s / p, 4 * s / p, F(0))]
            for ca2, cb2, cg2, c02 in i2_r:
                for ca8, cb8, cg8, c08 in i3_8:
                    for ca10, cb10, cg10, c010 in i3_10:
                        ineqs.append((1 + ca2 + ca8 + ca10, 1 + cb2 + cb8 + cb10, 3 + cg2 + cg8 + cg10, 2 - c02 - c08 - c010))
            if mode == "general":
                ineqs.append((1 + (p - 1) / p, 1 - (p - 1) / p, 1 + (p - 1) / p, 2 - THETA / p - (p - 1) / (2 * p)))
                c52 = F(5, 2) * (1 + s) / p
                ineqs.append((1 + c52, 1 - c52, 1 + c52, 2 - THETA / p - (p - 1) / (2 * p)))
        return build_m12(ineqs)

    def k_global_beta_cons(k: F, bk: F):
        i2 = [(F(0), F(0), F(0), THETA / k), (F(0), F(0), -2 * (k - 1) / k, THETA / k + (k - 1) / (2 * k))]
        ineqs = [(F(1), F(3), F(1), F(3))]
        for ca, cb, cg, c0 in i2:
            ineqs.append((1 + ca, 1 + cb, 3 + cg + 2 * bk / k, 2 - c0))
        return build_m12(ineqs)

    # 2A. Exact Bases (#51, #60, #61, #75):
    p_f51 = k_holder_p_cons(F(3), "general") + k_holder_p_cons(F(4), "general", di82_only=True)
    p_f60 = k_holder_p_cons(F(3), "general") + k_holder_p_cons(F(4), "general")
    p_gen_2f = p_f60 + k_holder_p_cons(F(18, 5), "general") + k_holder_p_cons(F(15, 4), "general")
    p_gen_3f = p_gen_2f + k_holder_p_cons(F(31, 7), "general")
    p_sm_k4 = k_holder_p_cons(F(3), "smooth") + k_holder_p_cons(F(4), "smooth")
    p_sm_k5 = p_sm_k4 + k_holder_p_cons(F(5), "smooth")
    p_aa_k4 = k_holder_p_cons(F(3), "almost_all") + k_holder_p_cons(F(4), "almost_all")
    p_aa_k5 = p_aa_k4 + k_holder_p_cons(F(5), "almost_all")

    A_f51 = F(3, 4) + 2 * union_area_sweep(T_UR, p_f51)
    A_f60 = F(3, 4) + 2 * union_area_sweep(T_UR, p_f60)
    A_gen_2f = F(3, 4) + 2 * union_area_sweep(T_UR, p_gen_2f)
    A_gen_3f = F(3, 4) + 2 * union_area_sweep(T_UR, p_gen_3f)
    A_sm_k4 = F(3, 4) + 2 * union_area_sweep(T_UR, p_sm_k4)
    A_sm_k5 = F(3, 4) + 2 * union_area_sweep(T_UR, p_sm_k5)
    A_aa_k4 = F(3, 4) + 2 * union_area_sweep(T_UR, p_aa_k4)
    A_aa_k5 = F(3, 4) + 2 * union_area_sweep(T_UR, p_aa_k5)

    assert A_f51 == F(94585697, 123863040)
    assert A_f60 == F(2636238587, 3451650048)
    assert A_gen_3f == F(4021926070479963091, 5265666367782912000)
    assert A_sm_k4 == F(30463426219346563, 39878482726779648)
    assert A_sm_k5 == F(46284646919111346125, 60589233120445553664)
    assert A_sm_k5 - A_sm_k4 == F(877969, 362016562176)
    assert A_aa_k4 == F(1127424953, 1476034560)
    assert A_aa_k5 == F(1896132533, 2482421760)
    assert A_aa_k5 - A_aa_k4 == F(47, 13336576)

    # 2B. Exact Z_5^{Jam} Corners (#61 Triangles/AA Pentagon & #81 Gen Quad / Sm Pentagon):
    # Gen Quad: {a + e2 <= 683/1280} U {1215 a + 1149 e2 <= 20687/32} on a >= 1/2, e2 >= 0
    A_jam_gen_tri = F(43, 1280) ** 2
    assert A_jam_gen_tri == F(1849, 1638400)
    gen_quad_box = [(F(1, 2), F(0)), (F(1, 1), F(0)), (F(1, 1), F(1, 2)), (F(1, 2), F(1, 2))]
    A_jam_gen_quad = 2 * union_area_sweep(gen_quad_box, [
        [(F(1), F(1), F(683, 1280))],
        [(F(1215), F(1149), F(20687, 32))],
    ])
    assert A_jam_gen_quad == F(2553469, 2259025920)
    assert A_jam_gen_quad / F(1, 26624) > F(3009, 100)

    A_jam_sm_tri = F(61, 1640) ** 2
    assert A_jam_sm_tri == F(3721, 2689600)
    A_jam_sm_pent = 2 * union_area_sweep(gen_quad_box, [
        [(F(1), F(1), F(881, 1640))],
        [(F(1), F(1), F(36857, 68330)), (F(12015), F(9759), F(12787, 2))],
    ])
    assert A_jam_sm_pent == F(2827848138179, 2009234007270400)
    assert A_jam_sm_pent / F(1, 26624) > F(3747, 100)

    A_jam_aa_pent = 2 * union_area_sweep(gen_quad_box, [
        [(F(1), F(1), F(69, 128))],
        [(F(1), F(1), F(1387, 2560)), (F(85), F(67), F(1451, 32))],
    ])
    assert A_jam_aa_pent == F(184837, 117964800)

    # Formal base plus corner in separate charts. Embedding and disjointness are external.
    assert A_f60 + A_jam_gen_tri == F(66003347807, 86291251200)          # #61 Gen 76.489038%
    assert A_aa_k4 + A_jam_aa_pent == F(30126339359, 39360921600)        # #61 AA  76.538704%
    assert A_gen_2f + A_jam_gen_quad == F(2002761968794450321, 2618228774633472000)  # #81 Tier A 2f
    assert A_sm_k4 + A_jam_sm_pent == F(239534852464907005416486096157, 312989076769495703462542003200)  # #81 Tier A Sm
    assert A_gen_3f + A_jam_gen_quad == F(1542677299901743524803, 2016750218860855296000)  # #81 Tier B 3f+Quad
    assert A_sm_k5 + A_jam_sm_pent == F(45492199098854984737408721727997, 59442357255875616235068715507200)  # #81 Tier B Sm 76.531620%
    assert A_aa_k5 + A_jam_aa_pent == F(101334517153, 132395827200)      # #81 Tier B AA 76.539057%

    # 2C. CATCH-2A Branch-4 counterexample at p=5 & Continuous safe p in [3, 32/7] -> 76.380757% / 76.493791%:
    assert THETA - F(1, 5) == F(3, 160) > 0 and THETA - F(7, 32) == F(0)

    def max_b_for_p(a: float, p: float) -> float:
        hi = min((3.0 - 2.0 * a) / 3.0, 4.0 - 6.0 * a, (233.0 / 64.0 - 4.0 * a) / 2.0, (313.0 / 64.0 - 5.0 * a) / 3.0)
        i2 = [(0.0, 0.0, 0.0, (7.0 / 32.0) / p), (0.0, 0.0, -2.0 * (p - 1.0) / p, (7.0 / 32.0) / p + (p - 1.0) / (2.0 * p))]
        ineqs = [(1.0, 3.0, 1.0, 3.0)]
        if p <= 4.0:
            t = p - 3.0
            i3 = [(0.0, 0.0, 0.0, 0.0)] + ([(6.0 * t / p, -6.0 * t / p, t / p, 0.0)] if t > 0.0 else [])
            for ca2, cb2, cg2, c02 in i2:
                for ca3, cb3, cg3, c03 in i3:
                    ineqs.append((1.0 + ca2 + ca3, 1.0 + cb2 + cb3, 3.0 + cg2 + cg3, 2.0 - c02 - c03))
            if t > 0.4:
                ineqs.append((1.0 + (2.0 + t) / p, 1.0 - (2.0 + t) / p, 1.0 + (2.0 + t) / p, 2.0 - (7.0 / 32.0) / p - (p - 1.0) / (2.0 * p)))
        else:
            s = p - 4.0
            i3_8 = [(0.0, 0.0, 0.0, 0.0)] + ([(6.0 * (1.0 - s) / p, -6.0 * (1.0 - s) / p, (1.0 - s) / p, 0.0)] if s < 1.0 else [])
            i3_10 = [(0.0, 0.0, 0.0, 0.0), (10.0 * s / p, -10.0 * s / p, 4.0 * s / p, 0.0)]
            for ca2, cb2, cg2, c02 in i2:
                for ca8, cb8, cg8, c08 in i3_8:
                    for ca10, cb10, cg10, c010 in i3_10:
                        ineqs.append((1.0 + ca2 + ca8 + ca10, 1.0 + cb2 + cb8 + cb10, 3.0 + cg2 + cg8 + cg10, 2.0 - c02 - c08 - c010))
            ineqs.append((1.0 + (p - 1.0) / p, 1.0 - (p - 1.0) / p, 1.0 + (p - 1.0) / p, 2.0 - (7.0 / 32.0) / p - (p - 1.0) / (2.0 * p)))
            c52 = 2.5 * (1.0 + s) / p
            ineqs.append((1.0 + c52, 1.0 - c52, 1.0 + c52, 2.0 - (7.0 / 32.0) / p - (p - 1.0) / (2.0 * p)))
        b1 = b2 = hi
        for ca, cb, cg, rhs in ineqs:
            b1 = min(b1, (rhs + 1.5 * cg - (ca + cg) * a) / (cb + 2.0 * cg))
            b2 = min(b2, (rhs + 2.0 * cg - (ca + 3.0 * cg) * a) / (cb + cg))
        return max(b1, b2)

    def b_cont_golden(a: float) -> float:
        best = max(max_b_for_p(a, p) for p in (3.0, 3.4, 3.6, 3.75, 4.0, 31.0 / 7.0, 32.0 / 7.0))
        phi = (5.0 ** 0.5 - 1.0) / 2.0
        for lo0, hi0 in ((3.0, 3.4), (3.4, 4.0), (4.0, 32.0 / 7.0)):
            lo, hi = lo0, hi0
            c, d = hi - phi * (hi - lo), lo + phi * (hi - lo)
            fc, fd = max_b_for_p(a, c), max_b_for_p(a, d)
            for _ in range(36):
                if fc < fd:
                    lo, c, fc = c, d, fd
                    d = lo + phi * (hi - lo)
                    fd = max_b_for_p(a, d)
                else:
                    hi, d, fd = d, c, fc
                    c = hi - phi * (hi - lo)
                    fc = max_b_for_p(a, c)
            best = max(best, max_b_for_p(a, 0.5 * (lo + hi)))
        return best

    N_g = 1200
    a0, a1 = 0.5, 4.0 / 7.0
    h_g = (a1 - a0) / N_g
    base_b = [b_cont_golden(a0 + i * h_g) for i in range(N_g + 1)]
    A_cont_base = 0.75 + 2.0 * sum((1 if i in (0, N_g) else (4 if i % 2 else 2)) * (base_b[i] - (a0 + i * h_g)) for i in range(N_g + 1)) * h_g / 3.0
    A_cont_sum = A_cont_base + float(A_jam_gen_quad)
    assert abs(A_cont_base - 0.7638075681) < 1e-7
    assert abs(A_cont_sum - 0.7649379088) < 1e-7
    # A finite comparison outside the safe range, not an exact zero-gain theorem.
    for i in range(0, N_g + 1, 12):
        af = a0 + i * h_g
        for p_hi in (4.65, 4.8, 5.0):
            assert max_b_for_p(af, p_hi) <= base_b[i] + 1e-11

    # 2D. Only the smooth and almost-all beta=1 model areas exceed 85%.
    assert 1 - (1 - F(313, 512)) ** 2 == F(222543, 262144) < F(85, 100)
    assert 1 - (1 - F(403, 656)) ** 2 == F(366327, 430336) > F(85, 100)
    assert 1 - (1 - F(473, 768)) ** 2 == F(502799, 589824) > F(85, 100)
    assert (F(11, 384) - F(27, 128)) / F(27, 128) == F(-70, 81)
    assert (F(83, 3936) - F(27, 128)) / F(27, 128) == F(-2989, 3321)

    # Exact auxiliary areas. These fractions are in the (d,x) coordinates.
    def x_p(p: F, d: F) -> F:
        if p == 3:
            return F(57, 256)
        t = p - 3
        slope = (p - 1) if t > F(2, 5) else 6 * t
        return min((16 * p + 9) / (64 * (p + 1)), ((16 * p + 9) / 32 + slope * d) / (3 * p - 1))

    def exact_x14_area(p_list: list[F]) -> F:
        pieces = [(F(1), F(0))]
        for p in p_list:
            if p == 3:
                pieces.append((F(0), F(57, 256)))
            else:
                t = p - 3
                slope = (p - 1) if t > F(2, 5) else 6 * t
                pieces.append((F(0), (16 * p + 9) / (64 * (p + 1))))
                pieces.append((slope / (3 * p - 1), (16 * p + 9) / (32 * (3 * p - 1))))
        pts = {F(0), F(1, 4)}
        for i in range(len(pieces)):
            for j in range(i + 1, len(pieces)):
                m1, c1 = pieces[i]
                m2, c2 = pieces[j]
                if m1 != m2:
                    di = (c2 - c1) / (m1 - m2)
                    if F(0) <= di <= F(1, 4):
                        pts.add(di)
        pts = sorted(pts)
        area = F(0)
        for i in range(len(pts) - 1):
            d1, d2 = pts[i], pts[i + 1]
            f1, f2 = max(x_p(p, d1) for p in p_list), max(x_p(p, d2) for p in p_list)
            if max(x_p(p, (d1 + d2) / 2) for p in p_list) > (d1 + d2) / 2:
                area += (d2 - d1) * ((f1 - d1) + (f2 - d2)) / 2
        return area

    assert exact_x14_area([F(3), F(4)]) == F(84081, 3276800)
    assert exact_x14_area([F(3), F(17, 5), F(4)]) == F(20402377, 792985600)
    # Exact #60 Asymmetric BL-TR (3/4, 2/3, k=4 sub-critical): (17/6 - (17/12 + 1/2 + 7/128))/4 = 427/1536!
    assert (F(4) * (F(5, 12) + F(17, 12)) - (F(2) * (F(3, 4) + F(5, 12)) + (F(5, 6) + F(1, 2) + F(1, 6))) - (F(7, 6) + F(1, 2) + F(2, 3) + THETA / 4)) / 4 == F(427, 1536)

    # 2E. Model areas and beta(8) brackets. A strict threshold needs interval bounds.
    w2_b = [(F(4), F(2), F(233, 64)), (F(5), F(3), F(313, 64))]
    r1_b = [(F(0), F(-1), F(1), F(0)), (F(96), F(96), F(160), F(153)), (F(96), F(96), F(288), F(185)), (F(1), F(3), F(1), F(3))]
    c_wallB_M2 = list(w2_b) + [(F(4), F(1), F(3))] + [(ca + 2 * cg, cb + cg, rhs + F(3, 2) * cg) for ca, cb, cg, rhs in r1_b]
    assert F(3, 4) + 2 * union_area_sweep(T_UR, p_f51 + [c_wallB_M2]) == F(207853, 270336)
    c_wallB_full6 = list(w2_b) + [(F(4), F(1), F(3))]
    assert F(3, 4) + 2 * union_area_sweep(T_UR, p_f51 + [c_wallB_full6]) == F(128157, 163840)
    # R-P and Selberg comparison chart only.
    p_rp = build_m12([(F(0), F(-1), F(1), F(0)), (F(1), F(1), F(3), F(2)), (F(1), F(3), F(1), F(3))])
    assert F(3, 4) + 2 * union_area_sweep(T_UR, p_rp) == F(26839, 35112) < A_f60 + A_jam_gen_tri

    def jam_L8_area(b8: F) -> F:
        return ((59 - 32 * b8) / (320 * (5 + b8))) ** 2

    assert jam_L8_area(F(7, 57)) == A_jam_gen_tri and jam_L8_area(F(0)) == F(3481, 2560000)
    for base_p, b_lo, b_hi in (
        (p_f51, F(609495, 10000000), F(609496, 10000000)),
        (p_f60, F(803441, 10000000), F(803442, 10000000)),
        (p_gen_3f, F(890002, 10000000), F(890004, 10000000)),
    ):
        v_lo = F(3, 4) + 2 * union_area_sweep(T_UR, base_p + k_global_beta_cons(F(4), b_lo)) + jam_L8_area(b_lo)
        v_hi = F(3, 4) + 2 * union_area_sweep(T_UR, base_p + k_global_beta_cons(F(4), b_hi)) + jam_L8_area(b_hi)
        assert v_lo > F(765, 1000) > v_hi

    def max_b_glob4(a: float, b8: float) -> float:
        hi = min((3.0 - 2.0 * a) / 3.0, 4.0 - 6.0 * a, (233.0 / 64.0 - 4.0 * a) / 2.0, (313.0 / 64.0 - 5.0 * a) / 3.0)
        b1 = b2 = hi
        for ca, cb, cg, rhs in ((1.0, 3.0, 1.0, 3.0), (1.0, 1.0, 3.0 + 0.5 * b8, 2.0 - 7.0 / 128.0), (1.0, 1.0, 1.5 + 0.5 * b8, 2.0 - 55.0 / 128.0)):
            b1 = min(b1, (rhs + 1.5 * cg - (ca + cg) * a) / (cb + 2.0 * cg))
            b2 = min(b2, (rhs + 2.0 * cg - (ca + 3.0 * cg) * a) / (cb + cg))
        return max(b1, b2)

    def cont_plus_jam_b8(b8: float) -> float:
        acc = sum((1 if i in (0, N_g) else (4 if i % 2 else 2)) * (max(base_b[i], max_b_glob4(a0 + i * h_g, b8)) - (a0 + i * h_g)) for i in range(N_g + 1))
        return 0.75 + 2.0 * acc * h_g / 3.0 + ((59.0 - 32.0 * b8) / (320.0 * (5.0 + b8))) ** 2

    assert cont_plus_jam_b8(0.09165) > cont_plus_jam_b8(0.091659) > 0.765 > cont_plus_jam_b8(0.09170)
    print(f"  PASS formal sums: numerical Gen={A_cont_sum*100:.6f}% (base {A_cont_base*100:.6f}%), "
          f"Sm={float(A_sm_k5+A_jam_sm_pent)*100:.6f}%, AA={float(A_aa_k5+A_jam_aa_pent)*100:.6f}%. "
          "Numerical beta(8) bracket (0.091659,0.09170); see rational certificate for tighter bounds.")


# =============================================================================
# SUITE 3: Zero-GL_2 Smooth Lambda_2 (#53: 14/13, Wall 3/5, 72.0790%, 75.4124%)
# =============================================================================
def suite3_zero_gl2_lambda2(mu: list[int]) -> None:
    print("[Suite 3/8] Zero-GL2 polygons, four interior probes, one exterior probe ...")

    # 3A. Exact Polygons on sorted triangle T = {0 <= a <= b <= 1} (Area(T) = 1/2):
    W0, W1, W2, W3 = (F(1, 2), F(3, 5)), (F(24, 47), F(28, 47)), (F(12, 23), F(13, 23)), (F(7, 13), F(7, 13))
    assert 2 * W0[0] + 5 * W0[1] == 4 and 2 * W1[0] + 5 * W1[1] == 4
    assert 11 * W1[0] + 4 * W1[1] == 8 and 11 * W2[0] + 4 * W2[1] == 8
    assert 8 * W2[0] + 5 * W2[1] == 7 and 8 * W3[0] + 5 * W3[1] == 7

    exc_ur = 2 * poly_area([(F(1, 2), F(1, 2)), W0, W1, W2, W3])  # as fraction of T (2 * area)
    assert exc_ur == F(1159, 281060)
    assert exc_ur / F(73, 25620) > F(144, 100)  # Ratio of formal excess areas.

    # Z_0 U Z_{2A}^H = 7/10; Tier A-Pure = 3/4 - 1/30 + exc_ur = 151939/210795; Tier A-Full = 3/4 + exc_ur = 105977/140530
    T_tri = [(F(0), F(0)), (F(0), F(1)), (F(1), F(1))]
    A_z0_z2a = 2 * union_area_sweep(T_tri, [
        [(F(1), F(1), F(1))],
        [(F(2), F(-1), F(0))],
        [(F(3), F(1), F(2))],
    ])
    assert A_z0_z2a == F(7, 10)
    gap_tri = 2 * poly_area([(F(2, 5), F(4, 5)), (F(1, 2), F(2, 3)), (F(1, 2), F(1, 1))])
    assert gap_tri == F(1, 30)
    A_pure = F(3, 4) - gap_tri + exc_ur
    A_full = F(3, 4) + exc_ur
    assert A_pure == F(151939, 210795)
    assert A_full == F(105977, 140530) > F(4822, 6405)
    assert 2*W3[0] == F(14, 13) and max(a+b for a, b in (W0,W1,W2,W3)) == F(52,47)

    # 3B. Five K=2 HB probes. These tests do not assert full polygon coverage.
    def merge_ivs(ivs):
        clean = sorted((l, r) for (l, r) in ivs if l < r)
        if not clean:
            return []
        out = [clean[0]]
        for l, r in clean[1:]:
            if l < out[-1][1]:
                out[-1] = (out[-1][0], max(out[-1][1], r))
            else:
                out.append((l, r))
        return out

    def type2_ivs(s: F, q: F):
        h = s + q - 1
        if h <= 0:
            return [(F(0), s)]
        ivs = [(h, 4 - 5 * s - 2 * q), (h, q - s)] if q < 1 else []
        for k, l in ((1, 1), (2, 1), (1, 2)):
            if q > 2 * k * l * h:
                rhs = q + (2 * k * l - l) * h
                if k == l and k * s > rhs:
                    lo, hi = 2 * l * h, s - (2 * k - 1) * h
                elif k > l:
                    lo, hi = max(2 * l * h, (rhs - l * s) / (k - l)), s - (2 * k - 1) * h
                elif l > k:
                    lo, hi = 2 * l * h, min(s - (2 * k - 1) * h, (l * s - rhs) / (l - k))
                else:
                    continue
                if lo < hi:
                    ivs.append((lo, hi))
        mir = []
        for l, r in ivs:
            l2, r2 = max(F(0), l), min(s, r)
            if l2 < r2:
                mir.extend([(l2, r2), (s - r2, s - l2)])
        return merge_ivs(mir)

    def hb2_killed(s: F, q: F) -> bool:
        h = s + q - 1
        if h <= 0:
            return True
        d_max = max(F(0), 1 - F(3, 2) * q)
        ivs = type2_ivs(s, q)
        bad, cur = [], F(0)
        for l, r in ivs:
            if cur <= l:
                bad.append((cur, l))
            cur = max(cur, r)
        if cur <= s:
            bad.append((cur, s))
        for l1, r1 in bad:
            lo1, hi1 = l1, min(r1, s / 2)
            if lo1 > hi1:
                continue
            for l2, r2 in bad:
                lo2, hi2 = l2, min(r2, s / 2)
                if lo2 > hi2:
                    continue
                slo, shi = max(lo1 + lo2, d_max), hi1 + hi2
                if slo <= shi and any(max(slo, l12) <= min(shi, r12) for l12, r12 in bad):
                    return False
        return True

    eps = F(1, 100000)
    for a, b in [(F(1, 2), F(3, 5) - eps), (W1[0] - eps, W1[1] - eps), (W2[0] - eps, W2[1] - eps), (F(7, 13) - eps, F(7, 13) - eps)]:
        assert hb2_killed(a, b) or hb2_killed(b, a)
    assert not hb2_killed(F(7, 13) + eps, F(7, 13) + eps)

    # 3C. Exact non-squarefree distinct-(h1, h2) phase identity & real Factored-Log chi_0 Euler-Maclaurin check:
    for u1 in (4, 6, 9, 12):
        for u2 in (4, 6, 9, 12):
            g = math.gcd(u1, u2)
            u1p, u2p = u1 // g, u2 // g
            v = 6
            Mq = g * v * u1p * u2p
            for q in (7, 11, 13):
                if math.gcd(q, Mq) == 1:
                    lhs = F(2 * pow(q, -1, u1 * v), u1 * v) - F(5 * pow(q, -1, u2 * v), u2 * v)
                    rhs = F((2 * u2p - 5 * u1p) * pow(q, -1, Mq), Mq)
                    assert (lhs - rhs).denominator == 1

    # Lemma Z3.3 chi_0 Euler-Maclaurin check on real Factored-Log weights (N = 2310, r = 1):
    def W_fl(u: float) -> float:
        if u <= 0.2 or u >= 0.8:
            return 0.0
        t = (u - 0.5) / 0.3
        return math.exp(-1.0 / (1.0 - t * t))

    N_fl = 2310
    a_fl, b_fl = 13, 17
    f_val = lambda x: math.log((N_fl - b_fl * x) / a_fl) * math.log(x) * W_fl(1.0 - b_fl * x / N_fl) if 0 < b_fl * x < N_fl else 0.0
    t_chi0 = sum(f_val(x) for x in range(1, N_fl // b_fl) if math.gcd(x, a_fl) == 1) / euler_phi(a_fl)
    n_quad = 2000
    dx = (N_fl / b_fl) / n_quad
    m0_int = sum(f_val((k + 0.5) * dx) for k in range(n_quad)) * dx / a_fl
    assert abs(t_chi0 - m0_int) < 0.05 * (math.log(N_fl) ** 2)
    print(f"  PASS polygon diagonal 14/13. Base 7/10, pure 151939/210795 "
          f"({float(A_pure)*100:.6f}%), full 105977/140530 ({float(A_full)*100:.6f}%).")


# =============================================================================
# SUITE 4: Mechanism X 2-Stage Reversed-CS Dispersion (#63: 5/4 -> 3/2)
# =============================================================================
def suite4_mechanism_x() -> None:
    print("[Suite 4/8] Mechanism X local exponent probes off the symmetric diagonal ...")

    def mech_x_weil(m1: F, m2: F, A: F) -> F:
        u, B = F(1) - m2, m1 - A
        if u <= 0 or A < 0 or B < 0 or u <= A:
            return F(-10)
        return min(u - A, F(1) - (A + 2 * B - u), F(2) - (2 * u + 2 * A + 3 * B), F(2) - (3 * u + 2 * A + F(7, 2) * B))

    def mech_x_kuz(m1: F, m2: F, A: F, mode: str = "k2") -> F:
        u, B = F(1) - m2, m1 - A
        if u <= 0 or A < 0 or B < 0 or u <= A:
            return F(-10)
        qlev = 4 * u
        th = VTHETA if mode == "ks" else (F(7, 128) + F(1, 4) * min(THETA, max(F(0), F(1, 2) - qlev)))
        off = (3 * u + A + B - 1) + max(F(0), B - F(1, 2)) + F(1, 2) * max(F(0), 2 * A + 2 * B - 2 * u - 1) + th
        return min(u - A, F(1) - (A + 2 * B - u), F(2) - (2 * u + 2 * A + 3 * B), -off)

    eps = F(1, 10000)
    # Weil strict approaches to the two open suprema.
    assert mech_x_weil(F(10, 19) - eps, F(18, 19), F(0)) > 0
    assert mech_x_weil(F(10, 19), F(18, 19), F(0)) == 0
    assert mech_x_weil(F(11, 20) - eps, F(19, 20), F(1, 20) - eps) > 0
    assert mech_x_weil(F(11, 20), F(19, 20), F(1, 20)) <= 0
    assert mech_x_weil(F(1, 2) + eps, F(1) - 3 * eps, F(0)) > 0  # m1 + m2 = 3/2 - 2*eps -> 3/2!

    # k=2 exponent probes. No admissibility claim about a particular analytic split.
    assert mech_x_kuz(F(281, 512) - 2 * eps, F(231, 256) + eps, F(0), "ks") > 0
    assert mech_x_kuz(F(281, 512), F(231, 256), F(0), "ks") == 0
    assert mech_x_kuz(F(153, 256) - 2 * eps, F(231, 256) + eps, F(25, 256) - 2 * eps, "ks") > 0
    assert mech_x_kuz(F(425, 768) - 2 * eps, F(343, 384) + eps, F(0), "k2") > 0
    assert mech_x_kuz(F(425, 768), F(343, 384), F(0), "k2") == 0
    assert mech_x_kuz(F(233, 384) - 2 * eps, F(343, 384) + eps, F(41, 384) - 2 * eps, "k2") > 0
    assert F(233, 384) > F(3, 5) > F(153, 256)

    # Local prime-power averages at the specified exponents and residue classes.
    pp_ok = 0
    for p in (2, 3, 5):
        for e in range(0, 4):
            pe = p ** e
            for nu in range(0, 4):
                N_loc = (p ** nu) * (1 if p != 2 else 3)
                r1 = math.gcd(pe, N_loc)
                qs = pe // r1
                phi_qs = euler_phi(qs)
                for m in range(pe):
                    hits = sum(1 for b in range(pe) if (m * b - N_loc) % pe == 0)
                    main = sum(F(1, phi_qs) for b in range(pe) if (m * b) % r1 == 0 and math.gcd((m * b) // r1, qs) == 1)
                    assert main == F(hits)
                    pp_ok += 1
    assert pp_ok == 844

    # Neither of the two local models is positive on the symmetric diagonal.
    # Its off-diagonal cost starts with 3*(1-m)+m-1=2*(1-m)>0.
    for m in (F(1, 2), F(5, 8), F(2, 3), F(999, 1000)):
        assert 3*(1-m)+m-1 == 2*(1-m) > 0
        for a in (F(0), (1-m)/2):
            assert mech_x_kuz(m, m, a) < 0 and mech_x_weil(m, m, a) < 0
    assert mech_x_kuz(F(5, 8), F(5, 8), F(1, 8)) < 0
    assert mech_x_weil(F(17, 32), F(15, 16), F(0)) == F(-3, 64)
    assert mech_x_weil(F(17, 32), F(15, 16), F(7, 128)) == F(1, 128)
    print(f"  PASS four open-boundary probes and {pp_ok} local averages. No ten-family LP tested.")


# =============================================================================
# SUITE 5: Elementary HM-PV B22 p-Arcs (#69: 9/44 Univ, 17/80 > 5/24 Prime)
# =============================================================================
def suite5_hmpv_p_arcs() -> None:
    print("[Suite 5/8] HM-CS exponent samples, piecewise integrals, Gauss-Poisson test ...")

    THM1_SEGS = [
        ("S1", F(4, 11),  F(4, 11)),
        ("S2", F(20, 13), F(7, 104)),
        ("S3", F(8, 13),  F(4, 13)),
        ("S4", F(28, 17), F(1, 34)),
        ("S5", F(4, 25),  F(11, 25)),
        ("S6", F(0),      F(16, 33)),
        ("S7", F(2),      F(-1, 8)),
        ("S8", F(0),      F(1, 2)),
    ]
    ks = [F(1, 4)]
    for i in range(len(THM1_SEGS) - 1):
        _, m1, c1 = THM1_SEGS[i]
        _, m2, c2 = THM1_SEGS[i + 1]
        ks.append((c2 - c1) / (m1 - m2))
    ks.append(F(1, 3))
    assert ks == [F(1, 4), F(113, 448), F(25, 96), F(41, 152), F(349, 1264), F(37, 132), F(161, 528), F(5, 16), F(1, 3)]

    def exact_hm_cs_sup_r(beta: F, mu: F, theta_L: F, r0_list=(1, 2, 3, 4), kappa: F = F(0)) -> F:
        Q, u = F(1) - beta - kappa, F(1, 16)
        knots = {F(0), mu, 2 * mu}
        for k in [Q - mu / 2, Q + u - mu / 2] + [r0 * u + Q - mu for r0 in r0_list]:
            if 0 < k < 2 * mu:
                knots.add(k)
        sk = sorted(knots)

        def get_eng(r: F):
            mm = min(2 * mu, r + mu)
            tL = max(mm, mu / 2 + Q)
            res = [max(mm, mu / 2 + u + Q) - 1 - kappa]
            for r0 in r0_list:
                tM = max(mm, r0 * u + Q)
                res.append((2 * mu - r) / (4 * r0) + (1 - F(1, r0)) * tL + F(1, r0) * tM - 1 - kappa)
                res.append((2 * theta_L / r0) * mu + (1 - F(1, r0)) * tL + F(1, r0) * tM - 1 - kappa)
            return res

        best_v = F(-100)
        for i in range(len(sk) - 1):
            L, R = sk[i], sk[i + 1]
            vL, vR, d = get_eng(L), get_eng(R), R - L
            affs = [((vR[j] - vL[j]) / d, vL[j] - ((vR[j] - vL[j]) / d) * L) for j in range(len(vL))]
            test_rs = [L, R]
            for p in range(len(affs)):
                ap, bp = affs[p]
                for q in range(p + 1, len(affs)):
                    aq, bq = affs[q]
                    if ap != aq:
                        rx = (bq - bp) / (ap - aq)
                        if L < rx < R:
                            test_rs.append(rx)
            for rx in test_rs:
                best_v = max(best_v, min(a * rx + b for a, b in affs))
        return best_v

    # Eleven beta values per segment. The companion certificate handles the full pieces.
    for i, (_, m, c) in enumerate(THM1_SEGS):
        bL, bR = ks[i], ks[i + 1]
        for t in range(11):
            beta = bL + (bR - bL) * F(t, 10)
            mu_v = m * beta + c
            assert exact_hm_cs_sup_r(beta, mu_v, F(3, 16)) == 0
            assert exact_hm_cs_sup_r(beta, mu_v, F(33, 160)) == 0
        bm = (bL + bR) / 2
        assert exact_hm_cs_sup_r(bm, m * bm + c + F(1, 10**8), F(3, 16)) > 0
        assert exact_hm_cs_sup_r(bm, m * bm + c - F(1, 10**8), F(3, 16)) < 0
    assert exact_hm_cs_sup_r(F(1, 4), F(5, 11), F(33, 160) + F(1, 10000)) > 0

    def integrate_mean(segs, kts) -> F:
        tot = F(0)
        for i, (_, m, c) in enumerate(segs):
            bL, bR = kts[i], kts[i + 1]
            A2, A1, A0 = m - F(1, 2), c - m / 4, F(1, 32) - c / 4
            tot += A2 * (bR ** 3 - bL ** 3) / 3 + A1 * (bR ** 2 - bL ** 2) / 2 + A0 * (bR - bL)
        return 288 * tot

    mean_1 = integrate_mean(THM1_SEGS, ks)
    assert mean_1 == F(7518425293761293, 35208808959227904)
    assert THM1_SEGS[0][1] * F(1, 4) + THM1_SEGS[0][2] - F(1, 4) == F(9, 44) > F(1, 5)
    assert THM1_SEGS[5][2] - F(161, 528) == F(95, 528)
    assert F(1, 2) - F(1, 3) == F(1, 6)

    # Prime-Specific HB-5 + HM-PV: BL = 17/80 > 5/24, join 411/1600, strict HB-1 small-Q_j -13/3200 < 0!
    b_join = F(411, 1600)
    assert THM1_SEGS[1][1] * b_join + THM1_SEGS[1][2] == F(37, 80)
    assert F(37, 80) - F(1, 4) == F(17, 80) > F(5, 24)
    assert exact_hm_cs_sup_r(F(1, 4), F(37, 80), F(3, 16), (2,), kappa=F(1, 100)) == F(-13, 3200) < 0
    thm2_segs = [("HB5", F(0), F(37, 80))] + THM1_SEGS[1:]
    thm2_ks = [F(1, 4), b_join] + ks[2:]
    mean_2 = integrate_mean(thm2_segs, thm2_ks)
    assert mean_2 == F(959087767418198147, 4490919510105600000)

    # Comparison curve mu=min(2*beta/5+3/8,1/2). Only its integral is used.
    ceil_segs = [("C1", F(2, 5), F(3, 8)), ("C2", F(0), F(1, 2))]
    ceil_ks = [F(1, 4), F(5, 16), F(1, 3)]
    assert integrate_mean(ceil_segs, ceil_ks) == F(1253, 5760)
    assert F(2, 5) * F(1, 4) + F(3, 8) - F(1, 4) == F(9, 40)

    # Finite truncations of the primitive Gauss-sum Poisson identity.
    # Smooth Gaussian W(x) = exp(-((x - 2.0) / 0.35)^2) with exact analytic FT 0.35*sqrt(pi)*exp(-4*pi*i*t - (pi*0.35*t)^2):
    sig_g, mu_g = 0.35, 2.0
    for m_q, vals in [(8, {1: 1, 3: -1, 5: -1, 7: 1}), (12, {1: 1, 5: -1, 7: -1, 11: 1})]:
        chi = [vals.get(k % m_q, 0) for k in range(m_q)]
        tau_c = sum(chi[a] * cmath.exp(2j * math.pi * a / m_q) for a in range(1, m_q))
        assert abs(abs(tau_c) - math.sqrt(m_q)) < 1e-12
        Y = 18.0
        lhs = sum(math.exp(-((k / Y - mu_g) / sig_g) ** 2) * chi[k % m_q] for k in range(-20, int(4.5 * Y) + 2))
        rhs = 0j
        for h in range(-60, 61):
            if h == 0 or chi[(-h) % m_q] == 0:
                continue
            t = h * Y / m_q
            wh = sig_g * math.sqrt(math.pi) * cmath.exp(-2j * math.pi * mu_g * t) * math.exp(-((math.pi * sig_g * t) ** 2))
            rhs += chi[(-h) % m_q] * wh
        rhs *= Y / tau_c
        assert abs(lhs - rhs) < 1e-13
    print(f"  PASS model means relative to 2/9: {float(mean_1/F(2,9))*100:.4f}% and "
          f"{float(mean_2/F(2,9))*100:.4f}%. Comparison integral 1253/5760. Gauss-Poisson error <1e-13.")


# =============================================================================
# SUITE 6: Finite GL3-type transforms, Mellin quadrature and CRT checks
# =============================================================================
def suite6_gl3_tau3_bessel(tau3: list[int]) -> None:
    print("[Suite 6/8] Finite RMS, sign weights, two Voronoi probes, Gaussian ratios, CRT ...")

    def kl2_prime(q: int) -> list[float]:
        inv = [0] + [pow(u, -1, q) for u in range(1, q)]
        ct = [math.cos(2.0 * math.pi * k / q) for k in range(q)]
        return [-1.0] + [sum(ct[(u + z * inv[u]) % q] for u in range(1, q)) for z in range(1, q)]

    def comp_F(alpha: list[float], kl: list[float], q: int) -> list[float]:
        Fv = [0.0] * q
        for a in range(1, q):
            ia = pow(a, -1, q)
            s, r = -alpha[0], ia
            for x in range(1, q):
                s += alpha[x] * kl[r]
                r += ia
                if r >= q:
                    r -= q
            Fv[a] = s
        return Fv

    def Bq(Fa: list[float], N: int, q: int) -> complex:
        nm = N % q
        if nm == 0:
            return sum(Fa[a] * Fa[a] for a in range(1, q)) * (q ** (-1.5))
        c0 = -2.0 * math.pi / q
        return sum(cmath.exp(1j * c0 * ((a * nm) % q)) * (Fa[a] * Fa[a]) for a in range(1, q)) * (q ** (-1.5))

    # 6A. Finite Parseval identity and selected sign weights.
    for q, exp_ones in ((5, 0.25), (17, 0.0625)):
        kl = kl2_prime(q)
        phi = q - 1
        for tag, vec in (("ones", [0.0] + [1.0] * phi), ("tau3", [0.0] + [float(tau3[x]) for x in range(1, q)])):
            Fv = comp_F(vec, kl, q)
            Eq = Bq(Fv, 0, q).real
            rms = math.sqrt(sum(abs(Bq(Fv, N, q)) ** 2 for N in range(1, q)) / phi)
            mu2 = sum(v * v for v in Fv[1:]) / phi
            mu4 = sum(v ** 4 for v in Fv[1:]) / phi
            rho_ex = math.sqrt((q / (phi * phi)) * (mu4 / (mu2 * mu2) - phi / q))
            assert abs(rms / Eq - rho_ex) < 1e-14
            if tag == "ones":
                assert abs(rho_ex - exp_ones) < 1e-14

    threshold = 2.0 * ((8.0 / (3.0 * math.pi)) ** 2) - 1.0
    # q=3 gives (Kl(1),Kl(2))=(-1,2), (F(1),F(2))=(3,-3).
    F3 = comp_F([0.0, -1.0, 1.0], kl2_prime(3), 3)
    assert abs(min(abs(Bq(F3, n, 3)) for n in range(3))/3**1.5 - 1/3) < 1e-14
    assert F(1, 3) < 2*F(56, 66)**2-1 < threshold
    for q in (29, 53, 89):
        kl = kl2_prime(q)
        a_st = [0.0] + [1.0 if kl[x] >= 0.0 else -1.0 for x in range(1, q)]
        F_st = comp_F(a_st, kl, q)
        assert sum(v * v for v in F_st[1:]) <= q ** 3 + 1e-9
        assert min(abs(Bq(F_st, N, q)) / (q ** 1.5) for N in range(q)) > threshold

    # 6B. Two numerical comparisons, without a general Eisenstein Voronoi proof.
    nt_h, tmax_h, sigma_h = 600, 28.0, -0.5
    dt_h = 2.0 * tmax_h / nt_h
    s_grid = []
    for k in range(nt_h):
        s = complex(sigma_h, -tmax_h + (k + 0.5) * dt_h)
        ws = cgamma(s + 4.0)
        g0 = cgamma(0.5 * (1.0 - s)) / cgamma(0.5 * s)
        g1 = cgamma(0.5 * (2.0 - s)) / cgamma(0.5 * (1.0 + s))
        pf = (math.pi ** (3.0 * s - 1.5)) * ws * (dt_h / (2.0 * math.pi))
        s_grid.append((s, pf * (g0 ** 3), pf * (g1 ** 3)))

    for q in (5, 7):
        M = float(q * q)
        kl = kl2_prime(q)
        alpha = [0.0] * q
        for n in range(1, int(45.0 * M) + 1):
            u = n / M
            alpha[n % q] += tau3[n] * (u ** 4) * math.exp(-u)
        F_ex = comp_F(alpha, kl, q)
        mt0 = sum(alpha[1:]) / (q - 1) - alpha[0]
        m_max = 50 * q
        H0, H1 = [0.0] * (m_max + 1), [0.0] * (m_max + 1)
        for m in range(1, m_max + 1):
            ly = math.log(m / q)
            h0 = h1 = 0j
            for s, c0, c1 in s_grid:
                yp = cmath.exp((s - 1.0) * ly)
                h0 += c0 * yp
                h1 += c1 * yp
            H0[m], H1[m] = h0.real, h1.real
        for a in range(1, q):
            sv = sum(
                tau3[m] * ((math.cos(2.0 * math.pi * ((a * m) % q) / q) + 1.0 / (q - 1)) * H0[m]
                           - math.sin(2.0 * math.pi * ((a * m) % q) / q) * H1[m])
                for m in range(1, m_max + 1) if m % q != 0
            )
            assert abs(F_ex[a] - (mt0 + (M / q) * sv)) / max(1.0, abs(F_ex[a])) < 1e-13

    # 6C. Mellin quadrature and two Gaussian windows.
    for z in (0.5, 0.7, 1.0):
        nu_m, u_a, u_b = 400, -18.0, 3.8
        du_m = (u_b - u_a) / nu_m
        int_t = sum((math.exp(u_a + (k + 0.5) * du_m) ** (2.0 * z)) * bessel_K0(math.exp(u_a + (k + 0.5) * du_m)) for k in range(nu_m)) * du_m
        lhs = 4.0 * ((4.0 * math.pi) ** (-2.0 * z)) * int_t
        rhs = ((2.0 * math.pi) ** (-2.0 * z)) * (math.gamma(z) ** 2)
        assert abs(lhs - rhs) / rhs < 1e-6

    q101 = 101
    ratios = []
    for q in (101, 251):
        kl = kl2_prime(q)
        alpha = [0.0] * q
        M = q*q
        for n in range(15*M//100, 26*M//10+1):
            alpha[n % q] += tau3[n]*math.exp(-4.0*(n/M-1.0)**2)
        values = comp_F(alpha, kl, q)
        ratios.append(abs(values[2]/values[q-2]))
    assert 106.40 < ratios[0] < 106.41 and 384.19 < ratios[1] < 384.20
    # The coefficient evaluated at alpha=2/3.
    assert (1 - F(1, 3)) ** 2 - F(168, 169) * (F(2, 3) ** 2) == F(4, 1521) > 0
    # Composite Kloosterman CRT & Repaired 2-modulus CRT conjugation (Catch 3A: conj(Psi_{q1}(-h*q2^-1))*Psi_{q2}(+h*q1^-1)):
    max_err = [0.0, 0.0, 0.0]
    for q1, q2 in ((7, 11), (11, 13)):
        N_c, q12 = 1002, q1 * q2
        i1, i2 = pow(q2, -1, q1), pow(q1, -1, q2)
        def psi_mod(q: int, h: int, N: int) -> complex:
            return sum(cmath.exp(2j * math.pi * ((h * pow(a, -1, q) - a * N) % q) / q) for a in range(1, q) if math.gcd(a, q) == 1)
        for h in (1, 3, 5):
            # Check the residue of each phase in Z/(q1*q2) before exponentiation.
            residues = set()
            for a1 in range(1, q1):
                for a2 in range(1, q2):
                    a = (a1*q2+a2*q1) % q12
                    residues.add(a)
                    j1, j2 = pow(a1, -1, q1), pow(a2, -1, q2)
                    split = q2*(h*i1*i1*j1-a1*N_c)+q1*(h*i2*i2*j2-a2*N_c)
                    assert (h*pow(a, -1, q12)-a*N_c-split) % q12 == 0
                    pair = h*(j2*i2*q1+j1*i1*q2)+(a1*q2-a2*q1)*N_c
                    assert pair == -q2*(-h*i1*j1-a1*N_c)+q1*(h*i2*j2-a2*N_c)
            assert len(residues) == (q1-1)*(q2-1)
            max_err[0] = max(max_err[0], abs(psi_mod(q12, h, N_c)
                        - psi_mod(q1, h*i1*i1, N_c)*psi_mod(q2, h*i2*i2, N_c)))
            lhs_c = sum(cmath.exp(2j*math.pi*((h*i1*pow(a, -1, q1)+a*N_c)%q1)/q1)
                        for a in range(1, q1)).conjugate()
            max_err[1] = max(max_err[1], abs(lhs_c-psi_mod(q1, -h*i1, N_c)))
            tot_2m = sum(
                cmath.exp(2j*math.pi*(h*(pow(a2,-1,q2)*i2/q2+pow(a1,-1,q1)*i1/q1)
                                      +(a1/q1-a2/q2)*N_c))
                for a1 in range(1, q1) for a2 in range(1, q2))
            max_err[2] = max(max_err[2], abs(tot_2m-psi_mod(q1, -h*i1, N_c).conjugate()*psi_mod(q2, h*i2, N_c)))
    tolerances = (1e-12, 1e-12, 1e-11)
    assert all(e < t for e, t in zip(max_err, tolerances))
    print(f"  PASS finite RMS and quadrature tests. q=3 gives 1/3. q=101,251 |F(2)/F(-2)| "
          f"{ratios[0]:.4f}, {ratios[1]:.4f}. CRT max errors {max_err}, tolerances {tolerances}.")


# =============================================================================
# SUITE 7: Local S22 inequalities and CRT tests
# =============================================================================
def suite7_s22_local() -> None:
    print("[Suite 7/8] Two formal roots, Bezout CRT, one C=0 interval ...")

    # Two root equalities. They do not imply uniform coverage of all cells.
    for label, s_floor, reg in (("Gen TP", F(761, 672), "gen"), ("Sm TP", F(127, 112), "smooth")):
        H = s_floor - 1
        R1 = (F(185, 96) - s_floor) / 3 if reg == "gen" else F(12, 29) * (F(57, 32) - s_floor)
        assert R1 == 2 * H  # Exact equality at floor!
        if reg == "smooth":
            assert 2 * R1 == F(15, 28) > F(1, 2) and 2 * R1 < F(3, 4)
        else:
            assert 2 * R1 == F(89, 168) > F(1, 2)
        assert F(7, 4) * s_floor < F(2)  # SP-33_4 & SingleW overlap
        assert 3 * s_floor - F(5, 2) < F(1)  # Eisenstein guard beta + v_2 < 1

    # The two displayed formulas do not give the O_D floor at 8/7.
    s = F(8, 7)
    assert (F(185, 96)-s)/3 < 2*(s-1)
    assert F(12, 29)*(F(57, 32)-s) < 2*(s-1)
    assert F(9, 8) < F(761, 672) < F(127, 112) < F(73, 64) < s < F(37, 32)

    # 7B. Exact 3-Line (g1, g2) Bezout CRT Identity Across ALL 8 Pairs (incl. g1=1 & gcd(y1'', V) > 1):
    bez_ok, gcd_gt1 = 0, 0
    for g1, g2 in ((1, 1), (9, 3), (4, 8), (12, 18), (25, 5), (36, 24), (7, 49), (60, 90)):
        rad_g = math.gcd(g1, g2)
        for y1pp in (5, 7, 11, 13, 17, 19, 23, 29, 35, 55):
            if math.gcd(y1pp, g1 * g2) != 1:
                continue
            y1 = g1 * y1pp
            for y2pp in (11, 13, 17, 19, 23, 29, 31):
                if math.gcd(y2pp, y1) != 1 or math.gcd(y2pp, g1 * g2) != 1:
                    continue
                y2 = g2 * y2pp
                for U, V in ((7, 5), (11, 7), (13, 11), (17, 5)):
                    if math.gcd(U, V) != 1 or math.gcd(U, y1) != 1 or math.gcd(V, y2) != 1:
                        continue
                    q_d = math.gcd(y1 - y2, U)
                    if q_d != 1:
                        continue
                    f_val = y1 - y2
                    if math.gcd(g1 * g2 * y2pp * U, y1pp * V) != 1 or math.gcd(U * V * y1pp, g1) != 1:
                        continue
                    Nr, h = 2310, 3
                    r_U = (Nr * pow(y1, -1, U)) % U
                    r_V = (Nr * pow(y2, -1, V)) % V
                    m0 = (r_U + U * (((r_V - r_U) * pow(U, -1, V)) % V)) % (U * V)
                    assert (m0 * y1 - Nr) % U == 0 and (m0 * y2 - Nr) % V == 0
                    lhs = F(h * m0, U * V)
                    rhs = (F(h * Nr * f_val * pow(g1 * g2 * y2pp * U, -1, y1pp * V), y1pp * V)
                           - (F(h * Nr * pow(U * V * y1pp, -1, g1), g1) if g1 > 1 else F(0))
                           + F(h * Nr, U * V * g1 * y1pp))
                    assert (lhs - rhs).denominator == 1
                    bez_ok += 1
                    if math.gcd(y1pp, V) > 1:
                        gcd_gt1 += 1
    assert bez_ok >= 150 and gcd_gt1 > 0

    # 7C. CATCH-6 IEEE-754 Complement Guard Regression & Direct C=0 Prop 5.2-L6 (C0-Safe) Convexity:
    # At (L, R, S) = (0.30, 0.45, 0.75) with m=2: [0.15]*5 has ALL subset sums in {0, 0.15, 0.30, 0.45, 0.60, 0.75} -> avoids (0.30, 0.45)!
    L_c, R_c, S_c = F(3, 10), F(9, 20), F(3, 4)
    assert F(3, 2) * L_c == R_c  # Exact boundary where strict ((m+1)/m)*L < R guard rejects [0.15]*5!
    xs_ce = [F(3, 20)] * 5
    assert sum(xs_ce) == S_c and all(not (L_c < k * F(3, 20) < R_c) for k in range(6))

    # Direct C=0 Prop 5.2-L6(k=3) endpoint convexity on [a1, b1]:
    def prop52_ok(u: F, A: F, B: F, C: F, reg: str = "gen") -> bool:
        return (A >= 0 and B >= 0 and C >= 0 and u > A and 2 * u + B + 2 * C < 1
                and A + B + C < F(2, 3) and F(3, 2) * u + B + C < 1
                and u + A + 2 * B + 2 * C < 2 and u + A + 5 * B + 2 * C + th_eff_q(2 * B, 3, reg) < 2)

    # A local interval; fp1 and fp2 are not odd/128 midpoint coordinates.
    fp1, fp2, u_t = F(4, 32), F(13, 32), F(11, 32)
    fa = fp1 + fp2
    a1, b1 = F(7, 32), F(8, 32)
    # Endpoint-max affine check certifies ALL x1 in [a1, b1] simultaneously via monotonicity of th_eff(2B, 3):
    assert max(u_t + (fa - a1) + 5 * a1, u_t + (fa - b1) + 5 * b1) + th_eff_q(2 * min(a1, b1), 3, "gen") < 2
    for x1 in (a1, (a1 + b1) / 2, b1):
        assert prop52_ok(u_t, fa - x1, x1, F(0), "gen")
    assert 2 - (u_t+fa+4*b1+th_eff_q(2*a1, 3, "gen")) == F(1, 96)
    # These two natural selectors need different input hypotheses. The cell
    # test alone does not specify either S22 union or any fourfold count.
    p, r = (F(27, 128), F(45, 128)), (F(35, 128), F(49, 128))
    for reg in ("gen", "smooth"):
        passed = []
        for own, other in ((p, r), (r, p)):
            for u in (1-sum(other), *other):
                for A, B in (own, tuple(reversed(own))):
                    if prop52_ok(u, A, B, F(0), reg):
                        passed.append((u, A, B))
        assert passed == [(r[1], p[1], p[0])]
    print(f"  PASS two R1=2H roots, {bez_ok} CRT tests, C=0 slack 1/96. No S22 grid count asserted.")


# =============================================================================
# SUITE 8: Prime-supported flip and ordered marked-prime decompositions
# =============================================================================
def suite8_parity_adversary_battery(is_prime: list[bool], lam: list[int], mang: list[float]) -> None:
    print("[Suite 8/8] Finite reflection weights and marked-prime support ...")
    rng = random.Random(2026122586)
    test_Ns = [6, 10, 14, 105, 128, 210, 420, 1001, 1002, 1004, 1730, 2310, 30030]
    omega = [0]*(max(test_Ns)+1)
    for prime in range(2, len(omega)):
        if not is_prime[prime]:
            continue
        power = prime
        while power < len(omega):
            for m in range(power, len(omega), power):
                omega[m] += 1
            power *= prime
    assert all(lam[m] == (-1)**omega[m] for m in range(1, len(omega)))

    for N in test_Ns:
        # Count primes on [1,N), including N-1. A prime fixed point must
        # have weight zero. If it occurs, move its unit to 2 (N-2 composite).
        f = [int(is_prime[p]) for p in range(N)]
        initial = sum(f)
        for p in range(1, (N+1)//2):
            q = N-p
            if is_prime[p] and is_prime[q]:
                f[p], f[q] = (2, 0) if rng.random() < .5 else (0, 2)
        if N%2 == 0 and is_prime[N//2]:
            assert N >= 6 and f[2] == 1 and not is_prime[N-2]
            f[N//2] = 0
            f[2] += 1
        assert sum(f) == initial
        assert all(0 <= f[p] <= 2 and (is_prime[p] or not f[p]) for p in range(1, N))
        assert all(f[p]*f[N-p] == 0 for p in range(1, N))
        if N in (128, 420, 2310, 30030):
            assert f[N-1] == 1

        # Decompositions m=x*p1*p2. The two marked primes are ordered,
        # may coincide, and are both at most sqrt(N). The face fixes x=1.
        marks = [p for p in range(2, math.isqrt(N)+1) if is_prime[p]]
        count, face = [0]*N, [0]*N
        logs, face_logs = [0.0]*N, [0.0]*N
        for p in marks:
            for q in marks:
                d = p*q
                if d >= N:
                    continue
                w = math.log(p)*math.log(q)
                face[d] += 1
                face_logs[d] += w
                for m in range(d, N, d):
                    count[m] += 1
                    logs[m] += w

        prime_pairs = odd_prime_pairs = broad = semis = odd_face = 0
        core_count = face_count = odd_face_count = 0
        core_weight = evil_weight = true_face_weight = plus_face_weight = 0.0
        fl_minus = fl_evil = 0.0
        for m in range(1, N):
            n = N-m
            wm = 1-lam[m]*lam[n]
            wp = 1+lam[m]*lam[n]
            evil = (1+int(is_prime[m])*lam[n])*(1+lam[m]*int(is_prime[n]))
            assert evil in (0, 1, 2)
            if is_prime[m] and is_prime[n]:
                prime_pairs += 1
                odd_prime_pairs += int(m%2 and n%2)
                assert wm == evil == 0 and wp == 2
            if m%2 and n%2:
                if mang[m] and mang[n]:
                    fl_minus += mang[m]*mang[n]*wm
                    fl_evil += mang[m]*mang[n]*evil
                if omega[m] >= 2 and omega[n] >= 2:
                    broad += int(lam[m] == lam[n] == 1)
                    semis += int(omega[m] == omega[n] == 2)
                    odd_face += int(bool(face[m]*face[n]))
                    odd_face_count += face[m]*face[n]
            if count[m]*count[n] == 0:
                continue
            assert not is_prime[m] and not is_prime[n] and evil == 1
            core_count += count[m]*count[n]
            # This explicit central bump is only a finite test function.
            t = (4*m-2*N)/N
            W = math.exp(-1/(1-t*t)) if abs(t) < 1 else 0.0
            core_weight += W*logs[m]*logs[n]
            evil_weight += W*logs[m]*logs[n]*evil
            if face[m]*face[n]:
                assert omega[m] == omega[n] == 2
                assert wm == 0 and wp == 2
                face_count += face[m]*face[n]
                true_face_weight += W*face_logs[m]*face_logs[n]
                plus_face_weight += W*face_logs[m]*face_logs[n]*wp
        assert core_weight == evil_weight and plus_face_weight == 2*true_face_weight
        assert odd_face <= semis <= broad and odd_face_count <= face_count <= core_count
        if N%2:
            assert odd_prime_pairs == broad == 0
        else:
            assert prime_pairs > 0  # Only the finite list above.
        if N == 1001:
            assert N == 551+450 and count[551] and count[450] and core_weight > 0
            assert 551 == 19*29 and 450 == 30*3*5 and math.gcd(551, 450) == 1
        if N == 1002:
            assert (broad, semis, odd_face, odd_face_count) == (103, 75, 4, 8)
            assert 81+921 == N and omega[81] == 4 and omega[921] == 2
        if N == 1730:
            assert face[361] == face[1369] == 1 and fl_evil > fl_minus+1
        print(f"  N={N} flip mass={sum(f)} odd masks={broad}/{semis}/{odd_face} "
              f"ordered core/face={core_count}/{face_count}")
    print("  PASS four named weights on finite samples. No hybrid optimization tested.")


def main() -> int:
    if not __debug__:
        raise RuntimeError("Enable assertions")
    t0 = time.perf_counter()
    print("=" * 84)
    print("SV-86 finite algebraic and numerical checks")
    print("=" * 84)
    primes_all, is_prime, mu, lam, _, tau3, mang = sieve_arith(26*251**2//10)
    suite1_l6_b22a_prop52(primes_all)
    suite2_exponent_areas()
    suite3_zero_gl2_lambda2(mu)
    suite4_mechanism_x()
    suite5_hmpv_p_arcs()
    suite6_gl3_tau3_bessel(tau3)
    suite7_s22_local()
    suite8_parity_adversary_battery(is_prime, lam, mang)
    dt = time.perf_counter() - t0
    print("=" * 84)
    print(f"PASS all eight finite SV-86 suites in {dt:.2f}s. Analytic estimates and 1+1 remain open.")
    print("=" * 84)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
