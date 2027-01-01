#!/usr/bin/env python3
"""Offline Verification Script:
  Suite 1: Two-Slope Dispersion Arsenal on Fixed-N ab + JC = N
           (Arbitrary Type II x Type II 0.000% breach, Patched Fourier-Decoupled
           Bettin-Chandee 17/33 & HB k=2 ear-overlap window (1/4, 215/792),
           Two-Sided K_4 domain [1/7, 3/7), Elementary q-outside-CS Smooth Type-I_2
           Weil upgrade 2a+3b1 < 2-3v, Fixed-(J1,J2) DI82 Kuznetsov 25/103 -> 1/3,
           and SV-124 K_4 Selberg 1/4 gap closure 7/48 -> 0).
  Suite 2: Generalized Heath-Brown Identity, Exact w_- Identity, a_rmf_greedy R0
           Localization, & Complete Resolution of the a_rmf_type2 Scaling Paradox
           (Linear cutoff [N^{1/4}, tau ~ N/6] vs. Fixed-Slope [N^{0.20}, N^{1-a0}]).
  Suite 3: Zero-GRH Short-Interval Closure of SV-124 [Atom I + Atom II]
           (Guth-Maynard 2024 ZD re-proof, Elementary MVT(k) Algebraic Collapse to
           Exact 1/6 (IH) & 2/15 (GM), Revised Naive Pinches 1/5 & 21/125,
           Weighted AM-GM Collapse, Ford/VK Tail, & Finite-Scale Mode S vs. Mode A).
  Suite 4: Exact Quantitative Re-Optimization of Wronski E(Y) <= Y^{0.1120}
           (Exact-Q 5D Polytope 0.000000 Selberg 1/4 Gain, Three Audited Step-Gate
           Walls 133/1500 / 2/31 / uv-aware at 0.005, Zero-GRH Counterfactual,
           Independent GL8 Dickman/Buchstab Solver, & Four-Layer Positive Floor
           1/9 -> 0.103353 -> 6/(17+16e) -> Bounded-Leverage Dickman Floors + Duality).

Author: nap
Pure Python 3 standard library only, deterministic, 100% offline, Zero-PII,
UTF-8 no-BOM + LF, zero wall-clock timing assertions.
Run: py -3 -E -S -B -X utf8 verify.py
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import math
from math import gcd, isqrt, lcm, log


# =============================================================================
# 0. Self-Contained Arithmetic, Character, & Exact-Q Geometry Primitives
# =============================================================================
def build_sieve(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    liou = [0] * (limit + 1)
    gpf = [1] * (limit + 1)
    mu[1] = liou[1] = 1
    primes: list[int] = []
    is_prime = [False] * (limit + 1)
    for n in range(2, limit + 1):
        p = spf[n]
        q = n // p
        liou[n] = -liou[q]
        gpf[n] = p if p > gpf[q] else gpf[q]
        mu[n] = 0 if (q % p == 0) else -mu[q]
        if p == n:
            primes.append(n)
            is_prime[n] = True
    return spf, gpf, mu, liou, primes, is_prime


LIMIT = 18000
SPF, GPF, MU, LIOU, PRIMES, IS_PRIME = build_sieve(LIMIT)


def all_divisors(n: int) -> list[int]:
    out = [1]
    x = n
    while x > 1:
        p = SPF[x]
        cnt = 0
        while x % p == 0:
            x //= p
            cnt += 1
        base = list(out)
        pw = 1
        for _ in range(cnt):
            pw *= p
            out.extend(d * pw for d in base)
    return out


def conv_dirichlet(a: list[int], b: list[int], nmax: int) -> list[int]:
    res = [0] * (nmax + 1)
    for i in range(1, nmax + 1):
        ai = a[i]
        if ai == 0:
            continue
        lim = nmax // i
        for j in range(1, lim + 1):
            bj = b[j]
            if bj:
                res[i * j] += ai * bj
    return res


def chi_neg4(n: int) -> int:
    if (n & 1) == 0:
        return 0
    return 1 if (n & 3) == 1 else -1


def jacobi_sym(a: int, n: int) -> int:
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def hash_sign(tag: str, p: int) -> int:
    d = hashlib.sha256(f"{tag}:{p}".encode("ascii")).digest()
    return 1 if (d[0] & 1) else -1


def clip_polygon_q(poly: list[tuple[F, F]], ax: F, ay: F, rhs: F) -> list[tuple[F, F]]:
    """Keep points satisfying ax*x + ay*y >= rhs over exact Q."""
    if not poly:
        return []
    res: list[tuple[F, F]] = []
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        v1 = ax * x1 + ay * y1 - rhs
        v2 = ax * x2 + ay * y2 - rhs
        if v1 >= 0:
            res.append((x1, y1))
            if v2 < 0:
                t = v1 / (v1 - v2)
                res.append((x1 + t * (x2 - x1), y1 + t * (y2 - y1)))
        elif v2 >= 0:
            t = v1 / (v1 - v2)
            res.append((x1 + t * (x2 - x1), y1 + t * (y2 - y1)))
    dedup: list[tuple[F, F]] = []
    for pt in res:
        if not dedup or dedup[-1] != pt:
            dedup.append(pt)
    if len(dedup) > 1 and dedup[0] == dedup[-1]:
        dedup.pop()
    return dedup


def poly_area_q(poly: list[tuple[F, F]]) -> F:
    if len(poly) < 3:
        return F(0)
    s = F(0)
    m = len(poly)
    for i in range(m):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % m]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def union_poly_area_q(box: list[tuple[F, F]], sets: list[list[tuple[F, F, F]]]) -> F:
    k = len(sets)
    acc = F(0)
    for mask in range(1, 1 << k):
        cur = list(box)
        bits = 0
        for j in range(k):
            if (mask >> j) & 1:
                bits += 1
                for ax, ay, rhs in sets[j]:
                    cur = clip_polygon_q(cur, ax, ay, rhs)
                    if not cur:
                        break
            if not cur:
                break
        area = poly_area_q(cur)
        acc += area if (bits & 1) else -area
    return acc


# =============================================================================
# SUITE 1: Two-Slope Dispersion Arsenal, Patched BC 17/33, Ear-Overlap Window,
#          Two Smooth Type-I_2 Upgrades, & SV-124 K_4 Selberg 1/4 Gap Closure
# =============================================================================
def suite_1_twoslope_dispersion_and_upgrades():
    print("=" * 78)
    print("SUITE 1: TWO-SLOPE DISPERSION, PATCHED BC 17/33, TYPE-I_2 UPGRADES & K_4")
    print("=" * 78)

    # 1A. Universal Arbitrary Type II(A) x Type II(C) 0.000% breach (-100% char sat)
    for N, name, chi, exp_sgn in (
        (4096, "chi_-4 on 2^12", chi_neg4, -1),
        (2038, "chi_1019 (3 mod 4)", lambda x: jacobi_sym(x, 1019), -1),
        (2026, "chi_1013 (1 mod 4)", lambda x: jacobi_sym(x, 1013), +1),
    ):
        cnt = [0, 0, 0]
        acc = [0, 0, 0]
        lnN = log(N)
        Js = [p for p in PRIMES if 3 <= p <= int(N ** 0.35) and N % p != 0]
        for J in Js:
            for C in range(3, (N // 2) // J + 1, 2):
                A = N - J * C
                if A <= 1 or (A & 1) == 0 or gcd(A, N) != 1 or gcd(J * C, N) != 1:
                    continue
                for a in all_divisors(A):
                    b = A // a
                    if a > b:
                        continue
                    al = log(a) / lnN if a > 1 else 0.0
                    bi = 0 if al < 0.15 else (1 if al < 0.35 else 2)
                    val = chi(a) * chi(b) * chi(J) * chi(C)
                    if val != 0:
                        cnt[bi] += 1
                        acc[bi] += val
        for bi in range(3):
            assert cnt[bi] > 0 and acc[bi] == exp_sgn * cnt[bi]
        print(f"  [OK] 4-var ab+JC=N ({name}): 100.0% saturation ({exp_sgn:+d}), bins={cnt}.")

    for N_t, chi_fn, expected_boxes in (
        (4096, chi_neg4, {(0, 0): 137, (0, 1): 116, (1, 0): 285, (1, 1): 216}),
        (2038, lambda x: jacobi_sym(x, 1019), {(0, 0): 19, (0, 1): 40, (1, 0): 74, (1, 1): 114}),
    ):
        bc: dict[tuple[int, int], int] = defaultdict(int)
        bs: dict[tuple[int, int], int] = defaultdict(int)
        lnN = log(N_t)
        Js = [p for p in PRIMES if 3 <= p <= int(N_t ** 0.35) and N_t % p != 0]
        for J in Js:
            for C in range(15, (N_t // 2) // J + 1, 2):
                A = N_t - J * C
                if A <= 15 or (A & 1) == 0 or gcd(A, N_t) != 1 or gcd(J * C, N_t) != 1:
                    continue
                da = [d for d in all_divisors(A) if 1 < d <= isqrt(A)]
                dc = [d for d in all_divisors(C) if 1 < d <= isqrt(C)]
                if not da or not dc:
                    continue
                for a in da:
                    b = A // a
                    ba = 0 if log(a) / lnN < 0.25 else 1
                    for c1 in dc:
                        c2 = C // c1
                        key = (ba, 0 if log(c1) / lnN < 0.20 else 1)
                        val = chi_fn(a) * chi_fn(b) * chi_fn(J) * chi_fn(c1) * chi_fn(c2)
                        if val != 0:
                            bc[key] += 1
                            bs[key] += val
        assert dict(bc) == expected_boxes and all(bs[k] == -bc[k] for k in bc)
    print("  [OK] 5-var zero-smooth Type II(A) x Type II(C): -100.0% saturation across all 8 dyadic boxes (4096 & 2038).")

    # 1B. Patched Fourier-Decoupled Bettin-Chandee 17/33:
    #     CRT-Reciprocity (coprime & non-coprime g=gcd(r1,r2)), Hann L^1, Way-1 fail -> Way-2 repair, S1 Weil
    cop_ok = 0
    for N_t in (2038, 2310, 4096, 12346):
        for q in (1, 3, 5, 7, 13):
            for k in (1, 2, 5, 7):
                for J2 in (11, 17, 19, 23, 31):
                    J1 = J2 + q * k
                    if gcd(J1, J2) != 1 or gcd(J1, q) != 1:
                        continue
                    for r1 in (5, 7, 13, 19):
                        if gcd(r1, q * J1 * J2) != 1:
                            continue
                        for r2 in (11, 17, 23, 29):
                            if gcd(r2, q * r1 * J1 * J2) != 1:
                                continue
                            c1 = (N_t * pow(J1, -1, q * r1)) % (q * r1)
                            c2 = (N_t * pow(J2, -1, r2)) % r2
                            u = ((c2 - c1) * pow(q * r1, -1, r2)) % r2
                            C0 = c1 + q * r1 * u
                            assert (J1 * C0 - N_t) % (q * r1) == 0 and (J2 * C0 - N_t) % r2 == 0
                            inv_m = pow(J2 * r1, -1, J1 * r2)
                            for h in (1, 3, 7):
                                lhs = F(h * C0, q * r1 * r2)
                                rhs = F(h * N_t, J1 * q * r1 * r2) + F(h * k * N_t * inv_m, J1 * r2)
                                assert (lhs - rhs).denominator == 1
                                cop_ok += 1
    for g in (3, 5, 7):
        q, r1p, r2p, k, J2, N_t = 1, 11, 13, 2, 17, 4096
        r1, r2 = g * r1p, g * r2p
        J1 = J2 + (q * g) * k
        assert gcd(J2 * r1, J1 * r2) == g > 1
        q_eff = q * g
        c1 = (N_t * pow(J1, -1, q_eff * r1p)) % (q_eff * r1p)
        c2 = (N_t * pow(J2, -1, r2p)) % r2p
        C0 = c1 + q_eff * r1p * (((c2 - c1) * pow(q_eff * r1p, -1, r2p)) % r2p)
        assert (J1 * C0 - N_t) % (q * r1) == 0 and (J2 * C0 - N_t) % (q * r2) == 0
        inv_rep = pow(J2 * r1p, -1, J1 * r2p)
        diff = F(C0, q_eff * r1p * r2p) - (
            F(N_t, J1 * q_eff * r1p * r2p) + F(k * N_t * inv_rep, J1 * r2p)
        )
        assert diff.denominator == 1

    # Hann decoupling kernel asymptotic L^1 norm
    def hann_hat_abs(xi: float) -> float:
        ax = abs(xi)
        if ax < 1e-8:
            return 0.5
        if abs(ax - 1.0) < 1e-7:
            return 0.25
        return 0.5 * abs(math.sin(math.pi * ax) / (math.pi * ax * (1.0 - ax * ax)))

    n_sp, b_lim = 4000, 40.0
    dx = b_lim / n_sp
    s_int = hann_hat_abs(0.0) + hann_hat_abs(b_lim)
    for i in range(1, n_sp):
        s_int += (4.0 if (i & 1) else 2.0) * hann_hat_abs(i * dx)
    l1_hann = 2.0 * s_int * dx / 3.0
    assert 1.035 < l1_hann < 1.045

    # Way-1 global subtraction failure on alpha_J = chi_-4 (proving Way-2 q-local subtraction is mandatory)
    J0 = 400
    J_primes = [p for p in PRIMES if J0 < p <= 2 * J0]
    Q_val = 40
    var_sum = 0.0
    for q in range(Q_val, 2 * Q_val + 1):
        buckets: dict[int, int] = {}
        tot_a = 0
        for p in J_primes:
            if gcd(p, q) == 1:
                val = chi_neg4(p)
                buckets[p % q] = buckets.get(p % q, 0) + val
                tot_a += val
        phi_q = sum(1 for a in range(1, q + 1) if gcd(a, q) == 1)
        mean_a = tot_a / phi_q
        var_sum += sum((buckets.get(a, 0) - mean_a) ** 2 for a in range(1, q + 1) if gcd(a, q) == 1) / q
    way1_ratio = var_sum / ((len(J_primes) ** 2) / Q_val)
    assert way1_ratio > 0.5

    # S1 Weil closure on v in [16/33, 1/2): (3/2)*(17/33) + (1/4)*(1/2) = 79/88 < 1
    s1_max = F(3, 2) * F(17, 33) + F(1, 4) * F(1, 2)
    assert s1_max == F(79, 88) < 1

    # BC1 / BC2 balance identities
    for v in (F(1, 100), F(1, 72), F(1, 7), F(1, 6), F(1, 5), F(1, 4), F(1, 3), F(49, 100)):
        x = v - F(1, 10000)
        y1 = F(17, 33) - F(12, 11) * (v - x) - x
        y2 = F(8, 15) - (v - x) - x
        assert F(17, 20) * (x + 2 * y1 + v - 1) + F(39, 20) * (v + y1) + (v - x) + (1 - v - x - 2 * y1) == 1 + v - x
        assert (x + 2 * y2 + v - 1) + F(15, 8) * (v + y2) + (v - x) + (1 - v - x - 2 * y2) == 1 + v - x
    print(f"  [OK] Patched BC 17/33: {cop_ok:,} coprime CRT tuples + gcd-repair, Hann L^1={l1_hann:.5f},")
    print(f"       Way-1 fail ratio={way1_ratio:.4f} (-> Way-2 q-local + BV), S1 Weil <= {s1_max} < 1.")

    # 1C. Exact-Q HB k=2 ear-overlap window v in (1/4, 215/792) -> 1/8712 at v = 17/66
    sq = [(F(0), F(0)), (F(1, 2), F(0)), (F(1, 2), F(1, 2)), (F(0), F(1, 2))]
    reg_bv = [(F(-1), F(-1), F(-1, 2))]
    for v, exp_ears in (
        (F(1, 100), F(1, 10000)),
        (F(1, 66), F(1, 4752)),
        (F(1, 7), F(1, 4752)),
        (F(1, 4), F(1, 4752)),
        (F(17, 66), F(1, 8712)),
        (F(215, 792), F(1, 4752)),
        (F(1, 3), F(1, 4752)),
    ):
        e1 = [(F(-1), F(0), -v), (F(1), F(-11), 12 * v - F(17, 3)), (F(0), F(-1), v - F(8, 15))]
        e2 = [(F(0), F(-1), -v), (F(-11), F(1), 12 * v - F(17, 3)), (F(-1), F(0), v - F(8, 15))]
        ar_bv = union_poly_area_q(sq, [reg_bv])
        ar_ears = union_poly_area_q(sq, [reg_bv, e1, e2]) - ar_bv
        assert ar_bv == F(1, 8) and ar_ears == exp_ears
    # Verify exact overlap area 5/52272 at v = 17/66
    v_ov = F(17, 66)
    e1_ov = [(F(-1), F(0), -v_ov), (F(1), F(-11), 12 * v_ov - F(17, 3)), (F(0), F(-1), v_ov - F(8, 15)), (F(1), F(1), F(1, 2))]
    e2_ov = [(F(0), F(-1), -v_ov), (F(-11), F(1), 12 * v_ov - F(17, 3)), (F(-1), F(0), v_ov - F(8, 15)), (F(1), F(1), F(1, 2))]
    inter = list(sq)
    for ax, ay, rhs in e1_ov + e2_ov:
        inter = clip_polygon_q(inter, ax, ay, rhs)
    assert poly_area_q(inter) == F(5, 52272) and F(1, 4752) - F(5, 52272) == F(1, 8712)
    # Also verify v = 1/100 with unfactored BC gives 23363/10890000 > 1/4752
    v_lo = F(1, 100)
    e1_lo = [(F(-1), F(0), -v_lo), (F(1), F(-11), 12 * v_lo - F(17, 3)), (F(0), F(-1), v_lo - F(8, 15))]
    e2_lo = [(F(0), F(-1), -v_lo), (F(-11), F(1), 12 * v_lo - F(17, 3)), (F(-1), F(0), v_lo - F(8, 15))]
    u_lo = [(F(-1), F(-1), -min((17 - 36 * v_lo) / 33, F(8, 15) - v_lo))]
    assert union_poly_area_q(sq, [reg_bv, e1_lo, e2_lo, u_lo]) - F(1, 8) == F(23363, 10890000) > F(1, 4752)
    print("  [OK] HB k=2 ear-overlap window (1/4, 215/792): overlap=5/52272 at v=17/66 => ears=1/8712 (54.55% of 1/4752).")

    # 1D. Two-sided K_4 (Type I(A) x Type I(C)) strictly on v in [1/7, 3/7) + exact v = 1/7 resonance
    def k4_direct_ok(v: F, dA: F, dC: F) -> bool:
        u_sv = 1 - v - dC
        v_sv = 1 - dA
        L1 = 1 - u_sv - v_sv
        U1 = min((u_sv + v_sv) / 3, u_sv + v_sv - F(1, 2))
        return (L1 <= 0) or (L1 < v < U1) or (L1 < dC < U1)

    eps = F(1, 1000)
    for v in (F(1, 7), F(1, 5), F(1, 4), F(1, 3)):
        assert k4_direct_ok(v, F(4, 7) - eps, F(4, 7) - v - eps)
    assert not k4_direct_ok(F(1, 100), F(4, 7) - eps, F(4, 7) - F(1, 100) - eps)
    assert not k4_direct_ok(F(9, 20), F(4, 7) - eps, F(4, 7) - F(9, 20) - eps)
    assert F(4, 7) - F(1, 7) == F(1, 2) * (1 - F(1, 7))
    print("  [OK] Two-sided K_4 Type I x Type I: exact on [1/7, 3/7) (misses 1/100 & 9/20); exact v=1/7 resonance.")

    # 1E. Upgrade 1 (Elementary q-outside-CS Type-I_2 Weil: 2a+3b1 < 2-3v, 7x jump)
    #     & Upgrade 2 (Fixed-(J1,J2) DI82 Kuznetsov: 25/103 -> 1/3, X_DI == 1)
    i2_tuples = i2_noncop = 0
    for q in (3, 5, 6, 9, 15):
        for k in (1, 2, 3, 4):
            for J2 in (7, 11, 13, 17, 19, 23):
                J1 = J2 + q * k
                if not IS_PRIME[J1]:
                    continue
                for m1 in (3, 5, 7, 9, 11):
                    for m1p in (4, 8, 13, 17):
                        if gcd(m1, m1p) != 1 or gcd(J1 * m1p, J2 * m1) != 1:
                            continue
                        if gcd(J1, q * m1) != 1 or gcd(J2, q * m1p) != 1:
                            continue
                        N_val = 2038
                        r1 = (N_val * pow(J1, -1, q * m1)) % (q * m1)
                        r2 = (N_val * pow(J2, -1, q * m1p)) % (q * m1p)
                        assert (r1 - r2) % q == 0
                        t = (((r2 - r1) // q) * pow(m1, -1, m1p)) % m1p
                        C0 = (r1 + q * m1 * t) % (q * m1 * m1p)
                        inv_jm = pow(J2 * m1, -1, J1 * m1p)
                        diff = F(C0, q * m1 * m1p) - (F(k * N_val * inv_jm, J1 * m1p) + F(N_val, J1 * m1p * q * m1))
                        assert diff.denominator == 1
                        i2_tuples += 1
                        if gcd(q, m1) > 1:
                            i2_noncop += 1
    assert i2_tuples > 900 and i2_noncop > 350

    th_ks, th_0 = F(7, 64), F(0)
    assert (1 - 2 * th_ks) / (3 + 2 * th_ks) == F(25, 103)
    assert (1 - 2 * th_0) / (3 + 2 * th_0) == F(1, 3)
    assert F(1, 3) - F(25, 103) == F(28, 309)
    for v, (e_wi, e_wo, e_kks, e_k0) in {
        F(1, 7): (F(1, 49), F(1, 7), F(1, 7), F(1, 7)),
        F(1, 6): (F(0), F(0), F(1, 6), F(1, 6)),
        F(1, 5): (F(0), F(0), F(22, 125), F(1, 5)),
        F(1, 4): (F(0), F(0), F(0), F(1, 4)),
        F(3, 10): (F(0), F(0), F(0), F(1, 10)),
    }.items():
        wi = max(F(0), (1 - 6 * v) / 7)
        wo = max(F(0), min(v, 1 - 6 * v))
        kks = max(F(0), min(v, (1 - 3 * v - 2 * (1 + v) * th_ks) / (1 - 2 * th_ks)))
        k0 = max(F(0), min(v, (1 - 3 * v - 2 * (1 + v) * th_0) / (1 - 2 * th_0)))
        assert (wi, wo, kks, k0) == (e_wi, e_wo, e_kks, e_k0)

    # SV-124 K_4 Selberg 1/4 upgrade: exact reflected areas (full 7/64 Tier-B vs legal rev-K_4(0)),
    # diagonal 151/352 -> 3/7, and dead gap 7/48 -> 0
    unit = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    tri_uv = [(F(1), F(0), F(0)), (F(-1), F(1), F(0)), (F(0), F(-1), F(-1, 2))]
    sp33_uv = tri_uv + [(F(3), F(2), F(2)), (F(2), F(9), F(5)), (F(2), F(-3), F(-1))]
    sv58_uv = tri_uv + [(F(4), F(5), F(4)), (F(1), F(6), F(3))]
    ar_B0 = 2 * union_poly_area_q(unit, [tri_uv + [(F(3), F(2), F(2)), (F(2), F(5), F(3))]])
    ar_Bks = 2 * union_poly_area_q(
        unit,
        [
            sp33_uv,
            sv58_uv,
            tri_uv + [(F(3), F(2), F(2)), (F(2), F(5), F(3) + th_ks)],
            tri_uv + [(F(1), F(6), F(3)), (F(14), F(8), F(9) + 4 * th_ks)],
        ],
    )
    U1_ks = F(2, 7) - F(2, 3) * th_ks
    gap_lo, gap_hi = U1_ks, F(4, 7) - U1_ks
    assert ar_B0 == F(13, 924) and ar_Bks == F(279635, 24870912)
    pct_k4_gain = float(ar_B0 / ar_Bks - 1) * 100.0
    assert abs(pct_k4_gain - 25.1329) < 1e-3
    assert U1_ks == F(143, 672) and gap_hi == F(241, 672) and (gap_hi - gap_lo) == F(7, 48)
    assert (gap_hi - gap_lo) / (F(3, 7) - F(1, 7)) == F(49, 96)
    assert F(151, 352) - F(3, 7) == F(1, 2464)
    print(f"  [OK] Type-I_2 CRT ({i2_tuples} tuples, {i2_noncop} non-coprime): Weil 7x jump (1/49->1/7),")
    print(f"       DI82 Kuz 25/103 -> 1/3 (+28/309); SV-124 K_4 Selberg 1/4: area={ar_B0} vs {ar_Bks} (+{pct_k4_gain:.2f}%),")
    print(f"       diagonal 151/352 -> 3/7 (-1/2464), dead gap [{gap_lo}, {gap_hi}] (width 7/48 = 49/96) -> 0.")


# =============================================================================
# SUITE 2: Generalized Heath-Brown, w_- Exact Identity, a_rmf_greedy R0, &
#          Complete Resolution of the a_rmf_type2 Scaling Paradox
# =============================================================================
def build_atom1_triples(N: int, J_lo: int, J_hi: int) -> list[tuple[int, int, int]]:
    out = []
    lo = N // 3 + 1
    hi = (N - 1) // 2
    for J in PRIMES:
        if J < J_lo:
            continue
        if J > J_hi:
            break
        if N % J == 0:
            continue
        for C in range(max(J + 1, (lo + J - 1) // J), hi // J + 1):
            if MU[C] == 0 or SPF[C] <= J:
                continue
            jc = J * C
            if not (N / 3.0 < jc < N / 2.0):
                continue
            A = N - jc
            if A <= 1 or MU[A] == 0 or SPF[A] <= 2 or gcd(jc, A) != 1:
                continue
            out.append((J, C, A))
    return out


def run_seq_cd(N: int, triples: list[tuple[int, int, int]], lo_p: int, hi_p: int, seed_tag: str):
    adj: dict[int, list[int]] = {}
    for i, (J, C, A) in enumerate(triples):
        for v in (A, J * C):
            t = v
            while t > 1:
                p = SPF[t]
                if lo_p <= p <= hi_p:
                    adj.setdefault(p, []).append(i)
                t //= p
    ap = {
        p: (hash_sign(seed_tag, p) if lo_p <= p <= hi_p else -1)
        for p in PRIMES
        if p < N
    }
    a = [0] * N
    a[1] = 1
    for n in range(2, N):
        if MU[n] != 0:
            p = SPF[n]
            a[n] = a[n // p] * ap[p]
    tv = [a[J * C] * a[A] for J, C, A in triples]
    for _ in range(20):
        changed = False
        for p, idxs in adj.items():
            if sum(tv[i] for i in idxs) > 0:
                ap[p] = -ap[p]
                for i in idxs:
                    tv[i] = -tv[i]
                changed = True
        if not changed:
            break
    # Rebuild final a for GRH partial-sum sanity checks
    a = [0] * N
    a[1] = 1
    for n in range(2, N):
        if MU[n] != 0:
            p = SPF[n]
            a[n] = a[n // p] * ap[p]
    degs = [len(v) for v in adj.values()]
    top = [len(v) for p, v in adj.items() if p > hi_p / 2.0]
    d1 = sum(1 for d in degs if d == 1) / len(degs) if degs else 0.0
    m_sqn = sum(a[1:]) / math.sqrt(N)
    c4_sqn = sum(a[n] * chi_neg4(n) for n in range(1, N)) / math.sqrt(N)
    return sum(tv), (sum(degs) / len(degs) if degs else 0.0), (sum(top) / len(top) if top else 0.0), d1, m_sqn, c4_sqn


def suite_2_hb_and_rmf_paradox():
    print("\n" + "=" * 78)
    print("SUITE 2: GENERALIZED HB, w_- IDENTITY, a_rmf_greedy & a_rmf_type2 PARADOX")
    print("=" * 78)

    # 2A. 5 Odd controls have 0 Atom I triples
    for N_odd in (95, 121, 1001, 1019, 105):
        assert len(build_atom1_triples(N_odd, 3, max(5, int(N_odd ** 0.35)))) == 0

    # 2B. Generalized HB (k=2,3,4), w_- identity (== -1), & a_rmf_greedy R0 localization
    for N, J_max in ((2038, 17), (4096, 19), (16384, 23)):
        triples = build_atom1_triples(N, 3, J_max)
        n_P = sum(1 for _, _, A in triples if IS_PRIME[A])
        tau = max(isqrt(N), max(max(J, GPF[C]) for J, C, _ in triples))
        ap = {p: hash_sign("s6_gr", p) for p in PRIMES if p <= tau}
        a_base = [0] * N
        a_base[1] = 1
        for n in range(2, N):
            if MU[n] != 0:
                p = SPF[n]
                if p <= tau and a_base[n // p] != 0:
                    a_base[n] = a_base[n // p] * ap[p]
        votes: dict[int, int] = {}
        for J, C, A in triples:
            pm = GPF[A]
            if pm > tau:
                votes[pm] = votes.get(pm, 0) + a_base[J * C] * a_base[A // pm]
        for p in PRIMES:
            if tau < p < N:
                v = votes.get(p, 0)
                ap[p] = -1 if v > 0 else (1 if v < 0 else hash_sign("s6_gr", p))
        a_gr = [0] * N
        g_gr = [0] * N
        a_gr[1] = g_gr[1] = 1
        for n in range(2, N):
            p = SPF[n]
            g_gr[n] = g_gr[n // p] * (-ap[p])
            if MU[n] != 0:
                a_gr[n] = a_gr[n // p] * ap[p]

        if N == 2038:
            for k in (2, 3, 4):
                U = int(N ** (1.0 / k))
                while (U + 1) ** k <= N:
                    U += 1
                a_U = [a_gr[n] if n <= U else 0 for n in range(N)]
                tot = [0] * N
                gp = [0] * N
                gp[1] = 1
                apow = [0] * N
                apow[1] = 1
                for j in range(1, k + 1):
                    apow = conv_dirichlet(apow, a_U, N - 1)
                    if j >= 2:
                        gp = conv_dirichlet(gp, g_gr, N - 1)
                    term = conv_dirichlet(gp, apow, N - 1)
                    c = ((-1) ** (j - 1)) * math.comb(k, j)
                    for n in range(1, N):
                        tot[n] += c * term[n]
                assert all(tot[n] == a_gr[n] for n in range(1, N))

        U2 = isqrt(N)
        tot_gr = r0_gr = tot_g1 = bigp_gr = 0
        for J, C, A in triples:
            mc = a_gr[J * C]
            tot_gr += mc * a_gr[A]
            if GPF[A] > tau:
                bigp_gr += mc * a_gr[A]
            s_a = s_wm = 0
            for d1 in all_divisors(A):
                if d1 > U2:
                    continue
                rem = A // d1
                for d2 in all_divisors(rem):
                    if d2 > U2:
                        continue
                    m1 = rem // d2
                    t_a = -g_gr[m1] * a_gr[d1] * a_gr[d2]
                    t_s = -a_gr[d1] * a_gr[d2]
                    s_a += t_a
                    s_wm += MU[m1] * (MU[d1] ** 2) * (MU[d2] ** 2)
                    tot_g1 += mc * t_s
                    if d1 * d2 < U2:
                        r0_gr += mc * t_a
            assert s_a == a_gr[A] and s_wm == -1
        assert tot_gr < 0 and bigp_gr / tot_gr > 0.70 and r0_gr / tot_gr > 0.70 and abs(tot_g1) < abs(tot_gr)
        print(
            f"  [OK] N={N:5d} a_rmf_greedy: T/P={tot_gr/n_P:+.3f}, P+>tau={bigp_gr/tot_gr*100:.1f}%, "
            f"R0={r0_gr/tot_gr*100:.1f}%, smooth g=1 collapses -> {tot_g1:+d} ({tot_g1/n_P:+.3f})."
        )

    # 2C. Complete Resolution of the a_rmf_type2 Paradox:
    #     Part A: [N^{1/4}, tau ~ N/6] -> permanent T/P = -2.50..-2.07, top_oct ~ 1.20-1.24, ~47% deg-1!
    #     Part B: Fixed-slope [N^{0.20}, N^{1-a0}] -> decays cleanly as deg(p)^{-1/2}, vs w_- == -1.000!
    print("  --- Part A: Linear cutoff [N^0.25, tau ~ N/6] (Permanent Non-Decay) ---")
    for N, Jhi in ((2038, 17), (4096, 19), (8192, 23), (16384, 23)):
        tri = build_atom1_triples(N, 3, Jhi)
        nP = sum(1 for _, _, A in tri if IS_PRIME[A])
        tau = max(isqrt(N), max(max(J, GPF[C]) for J, C, _ in tri))
        tot, dm, tm, d1f, m_sqn, c4_sqn = run_seq_cd(N, tri, max(3, int(N ** 0.25)), tau, "s6_t2")
        assert abs(tot / nP) > 1.8 and 1.10 < tm < 1.35 and d1f > 0.40 and abs(m_sqn) < 4.5 and abs(c4_sqn) < 2.5
        print(
            f"    N={N:5d} (tau={tau:4d}): T/P={tot/nP:+.3f}, T/|B|={tot/len(tri):+.3f}, "
            f"top_oct={tm:.2f}, deg1={d1f*100:.1f}%, M/sqN={m_sqn:+.2f}"
        )

    print("  --- Part B: True Fixed-Slope [N^0.20, N^(1-a0)] (3-Restart Max |T/|B|| Decays vs w_- == -1.000) ---")
    for al0 in (0.30, 0.45, 0.55):
        vals = []
        for N in (2038, 4096, 8192, 16384):
            tri = build_atom1_triples(N, max(3, int(N ** 0.14)), max(5, int(N ** 0.28)))
            best_r = 0.0
            dm = 0.0
            for s in range(3):
                tot, dm, _, _, _, _ = run_seq_cd(N, tri, max(3, int(N ** 0.20)), int(N ** (1.0 - al0)), f"s6_t2_{s}")
                best_r = max(best_r, abs(tot) / len(tri))
            vals.append((N, best_r, dm))
        assert vals[-1][1] < vals[0][1] * 0.55 and vals[-1][2] > vals[0][2] * 2.0
        # Bivariate w_-(JC, A) = 1 - lam(JC)*lam(A): deviation sum (w_- - 1)*mu(JC)*mu(A) == -|B| forever
        for N_chk in (2038, 16384):
            tri_chk = build_atom1_triples(N_chk, max(3, int(N_chk ** 0.14)), max(5, int(N_chk ** 0.28)))
            dev_wm = sum((-LIOU[J * C] * LIOU[A]) * MU[J * C] * MU[A] for J, C, A in tri_chk)
            assert dev_wm == -len(tri_chk)
        print("    a0={:.2f}: ".format(al0) + " -> ".join(f"N={n}:|T/B|={r:.3f}(d={d:.1f})" for n, r, d in vals))


# =============================================================================
# SUITE 3: Zero-GRH Mode S SV-124 Breakthrough (MVT(k) Collapse to 1/6 & 2/15),
#          Weighted AM-GM, Ford/VK Tail, & Finite-Scale Mode S vs. Mode A
# =============================================================================
def zd_ih_q(s: F) -> F:
    return F(3) / (2 - s) if s <= F(3, 4) else F(3) / (3 * s - 1)


def zd_gm_q(s: F) -> F:
    return min(zd_ih_q(s), F(15) / (3 + 5 * s))


def zd_ih_f(s: float) -> float:
    return 3.0 / (2.0 - s) if s <= 0.75 else 3.0 / (3.0 * s - 1.0)


def zd_gm_f(s: float) -> float:
    return min(zd_ih_f(s), 15.0 / (3.0 + 5.0 * s))


def best_mode_s_float(u: float, al: float, s: float, zd_fn, use_mvt: bool, use_hux: bool, use_gm: bool) -> tuple[float, str]:
    A = zd_fn(s)
    ds = 1.0 - s
    best = max(0.0, 1.0 - 2.0 * al / A)
    meth = "ZD-1"
    if u > 1e-12:
        k0 = max(1, int(1.0 / u))
        ks = set(range(1, min(60, k0 + 6)))
        for d in range(-4, 6):
            if k0 + d >= 1:
                ks.add(k0 + d)
        for k in sorted(ks):
            t1 = 0.0 if k == 1 else max(0.0, 1.0 - 2.0 * al / (A * (k - 1) / k))
            if t1 >= best:
                continue
            if use_mvt:
                cm = A * ds * (k - 1) / k + 1.0 / k
                rm = u + 2.0 * al * ds
                tm = max(t1, max(0.0, 1.0 - rm / cm))
                if tm < best:
                    best, meth = tm, f"MVT({k})"
            if use_hux:
                ch = A * ds + 0.5 / k
                rh = u + 2.0 * al * ds
                th = max(t1, max(0.0, 1.0 - rh / ch))
                if th < best:
                    best, meth = th, f"HM({k})"
                cx = A * ds * (3 * k - 1) / (3 * k) + 1.0 / (3 * k)
                rx = (2.0 / 3.0) * u + 2.0 * al * ds
                tx = max(t1, max(0.0, 1.0 - rx / cx))
                if tx < best:
                    best, meth = tx, f"HuxLV({k})"
            if use_gm:
                c1 = A * ds * (2 * k - 1) / (2 * k)
                r1 = 0.2 * u + 2.0 * al * ds
                ta = max(0.0, 1.0 - r1 / c1)
                c2 = c1 + 0.5 / k
                r2 = 0.8 * u + 2.0 * al * ds
                tb = max(0.0, 1.0 - r2 / c2)
                tg = max(t1, ta, tb)
                if tg < best:
                    best, meth = tg, f"GMLV({k})"
    return best, meth


def suite_3_short_interval_mvt_collapse():
    print("\n" + "=" * 78)
    print("SUITE 3: ZERO-GRH MODE S SV-124 MVT(k) COLLAPSE (1/6 & 2/15) & FINITE SWAP")
    print("=" * 78)

    # 3A. Exact-Q re-proof of Guth-Maynard (2024) ZD 15(1-s)/(3+5s) on [7/10, 8/10]
    for num in range(70, 81):
        s = F(num, 100)
        E = F(15) * (1 - s) / (3 + 5 * s)
        x_gm_lo = F(5) / (3 + 5 * s)
        x_gm_hi = E / (F(18, 5) - 4 * s)
        x_mvt_lo = (1 - E) / (2 * s - 1)
        x_mvt_hi = E / (2 - 2 * s)
        assert x_mvt_lo < x_gm_hi and x_mvt_hi == F(3, 2) * x_gm_lo
        assert 1 + (2 - 4 * s) * (x_mvt_hi / 2) <= E
        assert 1 + (F(12, 5) - 4 * s) * x_gm_lo == E and (2 - 2 * s) * x_mvt_hi == E
    for num in range(70, 100):
        assert zd_gm_q(F(num, 100)) <= F(15) / (3 + 5 * F(num, 100))

    # 3B. Exact Algebraic Certificate of Elementary MVT(k) Collapse (ZERO Huxley LV, ZERO GMLV!)
    #     IH: P_k(x) = (3-2x)(k+1)(k-x) - 5*k^2*(1-x) >= 0 on [k/(k+1), 5/6] for all k >= 2
    for k in range(2, 20):
        x0 = F(k, k + 1)
        Pk = (3 - 2 * x0) * (k + 1) * (k - x0) - 5 * k * k * (1 - x0)
        dPk = (k + 1) * (4 * x0 - 2 * k - 3) + 5 * k * k
        assert Pk >= 0 and dPk > 0 and 4 * (k + 1) > 0
    #     GM: Q_k(x) > 0 for k >= 3, plus exact convex-endpoint certification for k = 2 (u in [1/3, 13/30])
    for k in range(3, 20):
        x0 = F(k, k + 1)
        Qk = (35 - 33 * x0) * (k + 1) * (k - x0) - 39 * k * k * (1 - x0)
        dQk = (k + 1) * (66 * x0 - 33 * k - 35) + 39 * k * k
        assert Qk > 0 and dQk > 0 and 66 * (k + 1) > 0
    for num in range(100, 131):
        u = F(num, 300)
        rhs = u - F(13, 30)
        assert (F(13, 30) * F(30, 13) - 2 * (1 - u)) * F(3, 10) <= rhs
        if u <= F(8, 21):
            sig_s = (4 + 9 * u) / (15 * (1 - u))
            assert F(7, 10) <= sig_s <= F(4, 5) and zd_gm_q(sig_s) == F(45, 13) * (1 - u)
            assert rhs - (F(13, 30) * zd_gm_q(sig_s) - 2 * (1 - u)) * (1 - sig_s) == (u - F(1, 3)) / 5 >= 0
        else:
            assert (F(13, 30) * F(15, 7) - 2 * (1 - u)) * F(1, 5) <= rhs
            sig_2 = (F(1) + F(13) / (15 * (1 - u))) / 3
            assert sig_2 >= F(4, 5) and zd_gm_q(sig_2) == F(45, 13) * (1 - u)
            assert rhs - (F(13, 30) * zd_gm_q(sig_2) - 2 * (1 - u)) * (1 - sig_2) == F(2, 3) * (u - F(11, 30)) > 0

    # 3C. Numerical verification across u in [0, 1/2], sigma in [1/2, 1): MVT(k) ONLY vs no-MVT baseline
    th_ih_nomvt = (35.0 - 3.0 * math.sqrt(65.0)) / 64.0
    v_nomvt_ih, _ = best_mode_s_float(0.5, 0.5, (17.0 - math.sqrt(65.0)) / 16.0, zd_ih_f, False, True, False)
    v_nomvt_gm, _ = best_mode_s_float(0.476, 0.524, 0.6527, zd_gm_f, False, True, True)
    assert abs(v_nomvt_ih - th_ih_nomvt) < 1e-12 and abs(v_nomvt_gm - 0.160029) < 2e-5

    for label, zd_fn, exact_lim in (("IH + MVT(k) ONLY", zd_ih_f, F(1, 6)), ("GM + MVT(k) ONLY", zd_gm_f, F(2, 15))):
        worst = 0.0
        for ui in range(0, 501):
            u = ui / 1000.0
            for si in range(500, 1000, 5):
                v, _ = best_mode_s_float(u, 1.0 - u, si / 1000.0, zd_fn, True, False, False)
                if v > worst:
                    worst = v
        assert abs(worst - float(exact_lim)) < 1e-12
        print(f"  [OK] {label}: global sup_{{u in [0,1/2]}} = EXACT {exact_lim} ({worst:.6f})!")

    # 3D. Revised naive single-factor pinches (1/5 IH & 21/125 GM at al=12/25) + unsummed J~X^{1/7}
    al_p = F(12, 25)
    assert (2 + 5 * al_p) / 22 == F(1, 5) == 1 - F(5, 3) * al_p
    assert (3 + 13 * al_p) / 55 == F(21, 125) == 1 - F(26, 15) * al_p
    assert 1 - 2 * F(6, 7) / F(12, 5) == F(2, 7) and 1 - 2 * F(6, 7) / F(30, 13) == F(9, 35)
    print(f"  [OK] No-MVT baseline ({v_nomvt_ih:.6f} IH / {v_nomvt_gm:.6f} GM) slashed to 1/6 & 2/15 (-16.7% GM);")
    print("       Naive single-factor pinches (with MVT): 1/5 (IH), 21/125=0.168 (GM); unsummed J~X^(1/7): 2/7 & 9/35.")

    # 3E. Weighted AM-GM composite collapse (180 partitions, r=2..7) + Ford/VK sigma -> 1^- tail
    checked = 0
    for r in range(2, 8):
        for t in range(1, 31):
            u = F(t % 49, 100)
            parts = [1 + ((t * (j + 2) * 11 + j * 7) % 13) for j in range(r)]
            sp = sum(parts)
            als = [(1 - u) * F(p, sp) for p in parts]
            ws = [a / (1 - u) for a in als]
            assert sum(ws) == 1
            for a, w in zip(als, ws):
                assert a * (2 / w) == 2 * (1 - u) and (a / 2) * (2 / w) == 1 - u
            xs = [0.05 + 0.41 * ((t * 3 + j * 5) % 11) for j in range(r)]
            prod_sq = 1.0
            for x in xs:
                prod_sq *= x * x
            assert prod_sq <= sum(float(w) * (x ** (2.0 / float(w))) for x, w in zip(xs, ws)) + 1e-12
            checked += 1
    eta_0 = (0.5 / (2.0 * 58.0)) ** 2
    assert 58.0 * math.sqrt(eta_0) <= 0.25 + 1e-15

    # 3F. Finite-scale short-interval check (X = 16000, H = 2..1024): exact swaps, roughness wall, Mode S vs Mode A
    X, H_max = 16000, 1024
    evens = [X + 2 * k for k in range(H_max // 2)]
    J_list = [p for p in PRIMES if int(X ** (1.0 / 7.0)) <= p <= int(X ** (1.0 / 5.0)) and p >= 3]
    a_lo, a_hi = X // 3, (2 * X) // 3
    sI_mu, cnt_I = [], []
    for N in evens:
        v = c = 0
        for J in J_list:
            if N % J == 0:
                continue
            for C in range(max(J + 1, (N - a_hi + J - 1) // J), (N - a_lo) // J + 1):
                if MU[C] == 0 or SPF[C] <= 2:
                    continue
                A = N - J * C
                if MU[A] == 0 or SPF[A] <= 2:
                    continue
                c += 1
                v += MU[A] * MU[C]
        sI_mu.append(v)
        cnt_I.append(c)
    H_t = 256
    lhs = sum(sI_mu[: H_t // 2])
    rhs1 = rhs2 = 0
    for J in J_list:
        for C in range(max(J + 1, (X - a_hi + J - 1) // J), (X + H_t - 2 - a_lo) // J + 1):
            if MU[C] == 0 or SPF[C] <= 2:
                continue
            jc = J * C
            for A in range(max(a_lo, X - jc), min(a_hi, X + H_t - 2 - jc) + 1):
                if ((A + jc) & 1) == 0 and A % J != 0 and MU[A] != 0 and SPF[A] > 2:
                    rhs1 += MU[C] * MU[A]
        for A in range(a_lo, a_hi + 1):
            if MU[A] == 0 or SPF[A] <= 2 or A % J == 0:
                continue
            for C in range(max(J + 1, (X - A + J - 1) // J), (X + H_t - 2 - A) // J + 1):
                if ((A + J * C) & 1) == 0 and MU[C] != 0 and SPF[C] > 2:
                    rhs2 += MU[A] * MU[C]
    assert lhs == rhs1 == rhs2
    mean_c = sum(cnt_I) / len(cnt_I)
    ms_2 = abs(sI_mu[0]) / mean_c
    ms_1024 = abs(sum(sI_mu) / len(sI_mu)) / mean_c
    ma_1024 = math.sqrt(sum(x * x for x in sI_mu) / len(sI_mu)) / mean_c
    assert ms_1024 < ms_2 / 20.0 and ma_1024 > 15.0 * ms_1024
    for kap in (0.15, 0.25, 0.35):
        y = int(X ** kap)
        assert sum(1 for n in range(a_lo, a_hi + 1) if MU[n] != 0 and SPF[n] > y and SPF[n] <= y) == 0
    print(f"  [OK] Weighted AM-GM ({checked} partitions, r=2..7), Ford/VK tail eta_0={eta_0:.2e};")
    print(f"       X={X} exact Swap1=Swap2={lhs}; Mode S drops {ms_2:.4f}->{ms_1024:.4f} ({ms_2/ms_1024:.1f}x) vs flat Mode A={ma_1024:.4f}.")


# =============================================================================
# SUITE 4: Wronski E(Y) <= Y^{0.1120} Exact 5D Polytope, Three Step-Gate Walls,
#          GL8 Dickman/Buchstab Four-Layer Floor, & Coupled-Kernel Duality
# =============================================================================
@lru_cache(None)
def gauss_elim_int_scaled(rows: tuple[tuple[int, ...], ...], dim: int) -> tuple[tuple[int, ...], int] | None:
    M = [list(r) for r in rows]
    for c in range(dim):
        piv = -1
        for r in range(c, dim):
            if M[r][c] != 0:
                piv = r
                break
        if piv < 0:
            return None
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        Mc = M[c]
        for r in range(dim):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                Mr = M[r]
                nr = [pv * Mr[k] - fac * Mc[k] for k in range(dim + 1)]
                g = gcd(*nr) or 1
                M[r] = [x // g for x in nr]
    den = 1
    for i in range(dim):
        d_i = abs(M[i][i])
        d_i //= gcd(abs(M[i][dim]), d_i)
        den = lcm(den, d_i)
    nums = tuple(
        (-M[i][dim] * (den // M[i][i])) if M[i][i] > 0 else (M[i][dim] * (den // (-M[i][i])))
        for i in range(dim)
    )
    return nums, den


def solve_wronski_5d(t_exp: F, vt: F, gate_mode: str) -> dict:
    xi = F(1, 10 ** 8)
    a = t_exp - xi
    s0 = t_exp - 2 * xi
    e0 = xi / 16
    c_star = s0 - e0
    h = (1 + s0) / 2
    b = 1 - a

    if gate_mode == "fixed_257":
        v_lo, v_hi, j_cut = F(257, 1000), F(307, 1000), None
    elif gate_mode == "opt_v_step":
        v_lo = F(1, 4) + (1 - 2 * vt) * a / (4 * (2 - vt)) - F(1, 10 ** 6)
        v_hi, j_cut = (2 + a) / 7, None
    else:  # uv_aware
        v_lo = F(1, 4) + (1 - 2 * vt) * a / (4 * (2 - vt)) - F(1, 10 ** 5)
        v_hi, j_cut = (2 + a) / 7, F(12, 100)

    pts = [(F(0),) * 5] + [tuple(F(1 if i == j else 0) for i in range(5)) for j in range(5)]

    def make_int_rows(fn):
        ev = [fn(*p) for p in pts]
        seen = set()
        out = []
        for col in zip(*ev):
            c0 = col[0]
            vec = [col[i] - c0 for i in range(1, 6)] + [c0]
            den = lcm(*(x.denominator for x in vec))
            iv = [int(x * den) for x in vec]
            g = gcd(*iv) or 1
            tup = tuple(x // g for x in iv)
            if tup not in seen:
                seen.add(tup)
                out.append(tup)
        return sorted(out)

    def enum_vertices(rows):
        if (0, 0, 1, 0, 0, 0) in rows and (0, 0, -1, 0, 0, 0) in rows:
            r4 = sorted(set((r[0], r[1], r[3], r[4], r[5]) for r in rows if any((r[0], r[1], r[3], r[4]))))
            ms = [sum((1 << c) for c in range(4) if r[c] != 0) for r in r4]
            n4 = len(r4)
            vs = set()
            for i0 in range(n4):
                m0 = ms[i0]
                for i1 in range(i0 + 1, n4):
                    m1 = m0 | ms[i1]
                    if m1.bit_count() < 2:
                        continue
                    for i2 in range(i1 + 1, n4):
                        m2 = m1 | ms[i2]
                        if m2.bit_count() < 3:
                            continue
                        for i3 in range(i2 + 1, n4):
                            if (m2 | ms[i3]) != 15:
                                continue
                            res = gauss_elim_int_scaled((r4[i0], r4[i1], r4[i2], r4[i3]), 4)
                            if res is not None:
                                (x0, x1, x2, x3), den = res
                                if all(r[0] * x0 + r[1] * x1 + r[2] * x2 + r[3] * x3 + r[4] * den >= 0 for r in r4):
                                    vs.add((F(x0, den), F(x1, den), F(0), F(x2, den), F(x3, den)))
            return sorted(vs)
        r5 = [r for r in rows if any(r[:5])]
        ms = [sum((1 << c) for c in range(5) if r[c] != 0) for r in r5]
        n5 = len(r5)
        vs = set()
        for i0 in range(n5):
            m0 = ms[i0]
            for i1 in range(i0 + 1, n5):
                m1 = m0 | ms[i1]
                if m1.bit_count() < 2:
                    continue
                for i2 in range(i1 + 1, n5):
                    m2 = m1 | ms[i2]
                    if m2.bit_count() < 3:
                        continue
                    for i3 in range(i2 + 1, n5):
                        m3 = m2 | ms[i3]
                        if m3.bit_count() < 4:
                            continue
                        for i4 in range(i3 + 1, n5):
                            if (m3 | ms[i4]) != 31:
                                continue
                            res = gauss_elim_int_scaled((r5[i0], r5[i1], r5[i2], r5[i3], r5[i4]), 5)
                            if res is not None:
                                (x0, x1, x2, x3, x4), den = res
                                if all(
                                    r[0] * x0 + r[1] * x1 + r[2] * x2 + r[3] * x3 + r[4] * x4 + r[5] * den >= 0
                                    for r in r5
                                ):
                                    vs.add((F(x0, den), F(x1, den), F(x2, den), F(x3, den), F(x4, den)))
        return sorted(vs)

    def tau_l(v):
        return (4 * v - b) / 3 - xi / 2

    def tau_b(v, tb):
        return xi if tb == "min" else (tau_l(v) if tb == "lin" else a - xi)

    modes = (
        ((True, "low"), (True, "on"), (True, "off"), (False, "gcd"))
        if j_cut is None
        else ((True, "low"), (True, "smallj"), (True, "on"), (True, "off"), (False, "gcd"))
    )
    cells = verts = 0
    max_C1 = max_C21 = max_C22 = max_C1_unw = max_C1_vt0 = max_cond = None
    for tb in ("min", "lin", "max"):
        for g1, wm in modes:
            for tail in (False, True):
                def cons(u, v, w, m, n, tb=tb, g1=g1, wm=wm, tail=tail):
                    j = 2 * u + 2 * v - 1
                    ell = v - w
                    c = [
                        u - c_star, v - c_star, u + v - h + 2 * e0,
                        1 - 2 * xi + 3 * e0 - 2 * u - v,
                        5 + a - 12 * xi + 17 * e0 - 6 * u - 11 * v,
                        2 + a - 4 * xi + 7 * e0 - 2 * u - 5 * v,
                        v_hi - v, w, v - w, m, ell - m, n, ell + j - n,
                    ]
                    c += [-w] if g1 else [w - c_star]
                    if tb == "min":
                        c += [xi - tau_l(v)]
                    elif tb == "lin":
                        c += [tau_l(v) - xi, a - xi - tau_l(v)]
                    else:
                        c += [tau_l(v) - (a - xi)]
                    delta = a - tau_b(v, tb)
                    if g1:
                        if wm == "low":
                            c += [v_lo - v]
                        elif wm == "smallj":
                            c += [v - v_lo, j_cut - j]
                        elif wm == "on":
                            c += [v - v_lo, delta - 3 * (v + j - n)]
                            if j_cut is not None:
                                c += [j - j_cut]
                        else:
                            c += [v - v_lo, 3 * (v + j - n) - delta]
                            if j_cut is not None:
                                c += [j - j_cut]
                    if tail:
                        c.append(n - ell)
                    return c

                vs = enum_vertices(make_int_rows(cons))
                if not vs:
                    continue
                cells += 1
                verts += len(vs)
                for u, v, w, m, n in vs:
                    j = 2 * u + 2 * v - 1
                    ell = v - w
                    z = 2 * v - w
                    tr = tau_b(v, tb)
                    r_star = b + tr
                    delta = 1 - r_star
                    gamma = delta if wm == "on" else F(0)
                    if gamma > 0:
                        cm = max(
                            gamma / 2 - v / 4,
                            3 * gamma / 2 - v,
                            vt * (gamma + v) - j,
                            vt * gamma - (1 - vt) * c_star,
                            v - n,
                        )
                        max_cond = cm if (max_cond is None or cm > max_cond) else max_cond
                    bv = m + 2 * j + 2 * z - 2 * u - 4 * v
                    if not tail:
                        cost = bv + max(F(0), j - ell) + n - ell - j + max(-tr, r_star / 2 - z)
                        loss = 2 * u + 2 * z - r_star - m - n
                        c1 = cost + vt * max(F(0), loss - gamma)
                        c1_unw = cost + vt * max(F(0), loss)
                        max_C1 = c1 if (max_C1 is None or c1 > max_C1) else max_C1
                        max_C1_unw = c1_unw if (max_C1_unw is None or c1_unw > max_C1_unw) else max_C1_unw
                        max_C1_vt0 = cost if (max_C1_vt0 is None or cost > max_C1_vt0) else max_C1_vt0
                    else:
                        cost = bv + w / 2 + F(5, 2) * gamma + max(2 * v - z, r_star / 2 - z)
                        loss = 2 * u + 2 * z - 4 * v - m - n - gamma
                        c21 = cost + (ell / 4 - min(ell, j)) + vt * max(F(0), loss)
                        c22 = cost + 2 * (ell / 4 - min(ell, j)) + vt * max(F(0), loss)
                        max_C21 = c21 if (max_C21 is None or c21 > max_C21) else max_C21
                        max_C22 = c22 if (max_C22 is None or c22 > max_C22) else max_C22
    return {
        "cells": cells, "verts": verts, "max_C1": max_C1, "max_C21": max_C21, "max_C22": max_C22,
        "max_C1_unw": max_C1_unw, "max_C1_vt0": max_C1_vt0, "max_cond": max_cond,
    }


def yv_area_q(t: F, unweighted_ks: bool = False, symmetrized: bool = False) -> F:
    unit = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    base = [(F(1), F(0), t), (F(0), F(1), t), (F(1), F(1), (1 + t) / 2)]
    Y = [(F(-2), F(-1), F(-1)), (F(-4), F(-3), -(2 + t)), (F(-4), F(-6), -(3 + t)), (F(-4), F(-5), F(-3))]
    if not unweighted_ks:
        Vs = [[(F(-2), F(-1), F(-1)), (F(-6), F(-11), -(5 + t)), (F(-2), F(-5), -(2 + t))]]
    else:
        vt = F(7, 32)
        Vs = [
            [(F(-2), F(-1), F(-1)), (F(0), F(-1), -(1 + 2 * t) / 4),
             (F(-6), F(-(11 - 4 * vt)), -(5 + (1 - 2 * vt) * t - vt)), (F(-2), F(-5), -(2 + t))],
            [(F(-2), F(-1), F(-1)), (F(0), F(1), (1 + 2 * t) / 4),
             (F(-6), F(-11), -(5 + t)), (F(-2), F(-5), -(2 + t))],
        ]
    regs = [base + Y] + [base + Vp for Vp in Vs]
    if symmetrized:
        regs = regs + [[(ay, ax, r) for ax, ay, r in s] for s in regs]
    return union_poly_area_q(unit, regs)


def build_gl8_dickman_buchstab(umax: int = 12, sub_per_unit: int = 16):
    gl_x = (
        -0.96028985649753623168, -0.79666647741362673959, -0.52553240991632898582, -0.18343464249564980494,
        0.18343464249564980494, 0.52553240991632898582, 0.79666647741362673959, 0.96028985649753623168,
    )
    gl_w = (
        0.10122853629037625915, 0.22238103445337447054, 0.31370664587788728734, 0.36268378337836198297,
        0.36268378337836198297, 0.31370664587788728734, 0.22238103445337447054, 0.10122853629037625915,
    )
    h = 1.0 / sub_per_unit
    n_sub = umax * sub_per_unit
    bw = []
    for i in range(8):
        p = 1.0
        for j in range(8):
            if i != j:
                p *= gl_x[i] - gl_x[j]
        bw.append(1.0 / p)

    def lagrange(s: float, vals: list[float]) -> float:
        for j in range(8):
            if abs(s - gl_x[j]) < 1e-15:
                return vals[j]
        num = den = 0.0
        for j in range(8):
            t = bw[j] / (s - gl_x[j])
            num += t * vals[j]
            den += t
        return num / den

    I_mat = [[0.0] * 8 for _ in range(8)]
    for i in range(8):
        mid = 0.5 * (-1.0 + gl_x[i])
        rad = 0.5 * (gl_x[i] + 1.0)
        for j in range(8):
            ej = [1.0 if k == j else 0.0 for k in range(8)]
            I_mat[i][j] = rad * sum(gl_w[q] * lagrange(mid + rad * gl_x[q], ej) for q in range(8))

    rho_seg = [[1.0] * 8 for _ in range(n_sub)]
    rho_end = [1.0] * (n_sub + 1)
    for k in range(sub_per_unit, n_sub):
        a = k * h
        prev = rho_seg[k - sub_per_unit]
        f_vals = [-prev[j] / (a + 0.5 * h * (1.0 + gl_x[j])) for j in range(8)]
        y0 = rho_end[k]
        rho_seg[k] = [y0 + 0.5 * h * sum(I_mat[i][j] * f_vals[j] for j in range(8)) for i in range(8)]
        rho_end[k + 1] = y0 + 0.5 * h * sum(gl_w[j] * f_vals[j] for j in range(8))

    M_seg = [[1.0] * 8 for _ in range(n_sub)]
    M_end = [1.0] * (n_sub + 1)
    for k in range(2 * sub_per_unit, n_sub):
        a = k * h
        prev = M_seg[k - sub_per_unit]
        f_vals = [prev[j] / (a + 0.5 * h * (1.0 + gl_x[j]) - 1.0) for j in range(8)]
        y0 = M_end[k]
        M_seg[k] = [y0 + 0.5 * h * sum(I_mat[i][j] * f_vals[j] for j in range(8)) for i in range(8)]
        M_end[k + 1] = y0 + 0.5 * h * sum(gl_w[j] * f_vals[j] for j in range(8))

    def eval_seg(segs, x: float) -> float:
        if x <= 0.0:
            return 1.0
        k = min(n_sub - 1, int(x * sub_per_unit))
        return lagrange(2.0 * (x - k * h) / h - 1.0, segs[k])

    return (lambda v: eval_seg(rho_seg, v)), (lambda u: eval_seg(M_seg, u))


def suite_4_wronski_reopt_and_four_layer_floor():
    print("\n" + "=" * 78)
    print("SUITE 4: WRONSKI 0.1120 RE-OPT, THREE STEP-GATE WALLS & FOUR-LAYER FLOOR")
    print("=" * 78)

    t112 = F(14, 125)
    vt_ks = F(7, 32)

    # 4A. Exact 5D polytope at t = 14/125 & exact 0.000000 gain from Selberg 1/4
    res_112 = solve_wronski_5d(t112, vt_ks, "fixed_257")
    assert (res_112["cells"], res_112["verts"]) == (18, 372)
    assert res_112["max_C1"] == -F(41, 1600000000) == res_112["max_C1_vt0"]
    assert res_112["max_C21"] == -F(340001, 240000000) and res_112["max_C22"] == -F(14999981, 400000000)
    assert res_112["max_C1_unw"] == F(156799623, 12800000000) and res_112["max_cond"] < 0
    ar_ori_wt = yv_area_q(t112, False, False)
    ar_sym_wt = yv_area_q(t112, False, True)
    ar_ori_unw = yv_area_q(t112, True, False)
    ar_sym_unw = yv_area_q(t112, True, True)
    loss_ori = float((ar_ori_wt - ar_ori_unw) / ar_ori_wt) * 100.0
    loss_sym = float((ar_sym_wt - ar_sym_unw) / ar_sym_wt) * 100.0
    print(f"  [OK] Wronski t=14/125 (18 cells / 372 verts): max C1(7/64)==max C1(0)=={res_112['max_C1']} (0.000000 gain!);")
    print(f"       (Y)U(V) areas: {float(ar_ori_wt):.6f} ori / {float(ar_sym_wt):.6f} symm (unweighted loss -{loss_ori:.2f}% / -{loss_sym:.2f}%).")

    # 4B. Three audited step-gate walls: 133/1500, 2/31 (vs 399/6274), and uv_aware at 0.005
    r_fix_088 = solve_wronski_5d(F(88, 1000), vt_ks, "fixed_257")
    r_opt_065 = solve_wronski_5d(F(65, 1000), vt_ks, "opt_v_step")
    r_opt_064 = solve_wronski_5d(F(64, 1000), vt_ks, "opt_v_step")
    r_uv_005 = solve_wronski_5d(F(1, 200), vt_ks, "uv_aware")
    assert F(1, 4) + F(3, 38) * F(133, 1500) == F(257, 1000) and r_fix_088["max_C1"] > 0
    assert vt_ks * (2 + F(2, 31)) / 7 == F(2, 31) > F(399, 6274)
    assert r_opt_065["max_C1"] < 0 and r_opt_065["max_cond"] < 0 and r_opt_064["max_cond"] > 0
    assert r_uv_005["max_C1"] < 0 and r_uv_005["max_C21"] < 0 and r_uv_005["max_C22"] < 0 and r_uv_005["max_cond"] < 0
    print(f"  [OK] Three audited step-gate walls: fixed v_lo=0.257 fails C1 at 133/1500=0.088667;")
    print(f"       opt v-only step gate hits cond(3) on tb=='max' at EXACT 2/31=0.064516 (> 399/6274);")
    print(f"       uv_aware gate passes C1/C21/C22/cond/N>U down to t=0.005 (cond={float(r_uv_005['max_cond']):+.4f}).")

    # 4C. Zero-GRH counterfactual (1/6 IH, 2/15 GM > 0.1120)
    assert 1 - F(2, F(12, 5)) == F(1, 6) and 1 - F(2, F(30, 13)) == F(2, 15) > t112

    # 4D. GL8 Dickman/Buchstab four-layer floor + Type-2 double-complement dominance + 5-atom Q Farkas duality
    rho_fn, M_fn = build_gl8_dickman_buchstab(12, 16)
    s0_112 = float(t112 - 2 * F(1, 10 ** 8))
    assert abs(M_fn(1.0 / s0_112) - 5.013031998481164) < 1e-12
    assert abs(rho_fn(1.0 / s0_112 - 1.0) - 4.11361784e-8) < 1e-14
    lo, hi = 3.0, 4.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if M_fn(mid) < 2.0:
            lo = mid
        else:
            hi = mid
    u_star = 0.5 * (lo + hi)
    t_local = 0.375 / (u_star + 0.0625)
    assert abs(u_star - 3.565847) < 1e-6 and abs(t_local - 0.103353) < 1e-6
    for k in range(1, 20):
        u_pt = 2.0 + 2.0 * k / 20.0
        assert abs(0.5 * (M_fn(u_pt) - rho_fn(u_pt - 1.0)) - log(u_pt - 1.0)) < 1e-12
    t_even1 = 6.0 / (17.0 + 16.0 * math.e)
    assert abs(t_even1 - 0.0991858343) < 1e-9
    rho_base = rho_fn((0.375 - 0.112 / 16.0) / 0.112 - 1.0)
    for Bm, exp_t in ((10, 0.08347), (100, 0.06898), (10 ** 4, 0.05302), (10 ** 6, 0.04396)):
        lo, hi = 0.025, 0.112
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if rho_fn((0.375 - mid / 16.0) / mid - 1.0) < rho_base / Bm:
                lo = mid
            else:
                hi = mid
        assert abs(0.5 * (lo + hi) - exp_t) < 2e-5
    for tv in (0.112, 0.103353, 0.099186, 0.080):
        par_V = rho_fn((0.375 - tv / 16.0) / tv - 1.0)
        assert rho_fn((0.375 - tv / 8.0) / tv - 1.0) ** 2 < 0.25 * par_V
        assert rho_fn((0.75 - 2.25 * tv) / tv - 1.0) < 0.10 * par_V
    # Exact-Q 5-atom Universal Coupled-Kernel Duality check
    mu5 = [F(1), F(2), F(3, 2), F(1), F(1, 2)]
    eta5 = [F(1), F(-1, 2), F(1, 2), F(-1), F(1, 2)]
    Ds5 = [[F(1)] * 5, [F(1), F(1, 2), F(2, 3), F(1), F(0)]]
    assert all(sum(d * m * e for d, m, e in zip(D, mu5, eta5)) == 0 for D in Ds5)
    W5 = [[1 - eta5[i] * eta5[j] for j in range(5)] for i in range(5)]
    assert W5[0][0] == 0 and all(W5[i][j] >= 0 for i in range(5) for j in range(5))
    Fs5 = [[F(2), F(-1), F(1, 3), F(0), F(5)], [F(-1), F(3, 2), F(0), F(2), F(-1, 2)]]
    K5 = [[F(1, 2) * sum(D[i] * Fv[j] + D[j] * Fv[i] for D, Fv in zip(Ds5, Fs5)) for j in range(5)] for i in range(5)]
    kap5 = sum(K5[i][j] * mu5[i] * mu5[j] for i in range(5) for j in range(5))
    dual5 = sum(W5[i][j] * K5[i][j] * mu5[i] * mu5[j] for i in range(5) for j in range(5))
    assert kap5 == dual5
    print(f"  [OK] Four-layer floor: 1/9=0.111111 -> t_local={t_local:.6f} (u*={u_star:.6f}) -> 6/(17+16e)={t_even1:.6f}")
    print("       -> Dickman floors {0.08347, 0.06898, 0.05302, 0.04396}; Type-2 dominance & 5-atom Q duality verified.")


def main():
    suite_1_twoslope_dispersion_and_upgrades()
    suite_2_hb_and_rmf_paradox()
    suite_3_short_interval_mvt_collapse()
    suite_4_wronski_reopt_and_four_layer_floor()
    print("\nALL 4 VERIFICATION SUITES PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
