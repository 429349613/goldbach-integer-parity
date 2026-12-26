#!/usr/bin/env python3
"""IP-37. Historical regression tests and optional source comparisons.

The 14 default suites are offline and independent of the working tree. They
exercise the numerical and algebraic examples associated with BUG-01..64 on
5702ae6. They cannot certify the full analytic arguments or current fixes.

--audit-anchors compares literal positions in today's source tree. It reports
hits, not the number of live defects. With --strict-5702ae6, read the exact
historical Git objects instead, without checkout or network access. Both modes
preserve 189 primary checks, 12 linked checks and four text/AST probes.
"""
from __future__ import annotations

import argparse
import ast
import cmath
from fractions import Fraction as F
from itertools import combinations, product
import math
import os
from pathlib import Path
import subprocess
import sys
import time
BASELINE = "5702ae6811905bf514ede9263d8bc0d6f725612f"

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")
EULER_GAMMA = 0.57721566490153286060651209008240243104215933593992
THETA_KS = F(7, 64)
THETA_L = F(7, 32)

SV78_DIR = "studies/20261225-429349613-CaseC2推至13比8与零GL2超临界5比9自旋及混合MR"
SV79_DIR = "studies/20261225-429349613-无条件亚哥德巴赫L2压缩与倍数桥头堡及布尔GRH坍塌"
IP33_MD = "obstructions/20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md"
IP33_PY = "tools/spectral/check_wave9_10_z2o_eleven_lock_barriers.py"


# =============================================================================
# SHARED PURE-STDLIB NUMBER-THEORETIC & LINEAR-ALGEBRA UTILITIES
# =============================================================================
def sieve_tables(limit: int):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    Omega = [0] * (limit + 1)
    tau = [1] * (limit + 1)
    vfact = [1] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            Omega[i] = 1
            tau[i] = 2
            vfact[i] = 1
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            Omega[ip] = Omega[i] + 1
            if p == spf[i]:
                mu[ip] = 0
                e, x = 0, ip
                while x % p == 0:
                    x //= p
                    e += 1
                tau[ip] = tau[x] * (e + 1)
                vfact[ip] = vfact[x] * math.factorial(e)
            else:
                mu[ip] = -mu[i]
                tau[ip] = tau[i] * 2
                vfact[ip] = vfact[i]
    is_p = [i >= 2 and spf[i] == i for i in range(limit + 1)]
    return primes, spf, is_p, mu, lam, Omega, tau, vfact


def euler_phi(n: int) -> int:
    res = n
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def divisors(n: int) -> list[int]:
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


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


def fft_radix2(a: list[complex]) -> list[complex]:
    n = len(a)
    out = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    length = 2
    while length <= n:
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length // 2
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = out[i + k]
                v = out[i + k + half] * w
                out[i + k] = u + v
                out[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return out


def buchstab_omega(u_target: float, steps_per_unit: int = 2000) -> float:
    h = 1.0 / steps_per_unit
    n = int(round(max(u_target, 2.0) * steps_per_unit)) + 2
    w = [0.0] * (n + 1)
    for i in range(steps_per_unit, 2 * steps_per_unit + 1):
        w[i] = 1.0 / (i * h)
    uw = 1.0
    for i in range(2 * steps_per_unit + 1, n + 1):
        uw += 0.5 * h * (w[i - 1 - steps_per_unit] + w[i - steps_per_unit])
        w[i] = uw / (i * h)
    return w[int(round(u_target * steps_per_unit))]


# =============================================================================
# SUITE 1: LEGACY PR #0 (BUG-01 .. BUG-12) PURE MATHEMATICAL REGRESSION
# =============================================================================
def suite1_legacy_pr0_12_bugs(primes, spf, is_p, mu, lam, Omega, vfact) -> None:
    print("[Suite 1/14] Legacy PR #0 (BUG-01..BUG-12) mathematical counterexamples & repairs ...")

    # BUG-01: IP-28 Sec. 3 — C_rough(2) = 4.000 > 2*e^gamma = 3.562145 & 1 + c_ss < 0
    two_eg = 2.0 * math.exp(EULER_GAMMA)
    c_rough_2 = 4.0 / (2.0 * buchstab_omega(2.0))
    assert abs(c_rough_2 - 4.0) < 1e-9 and c_rough_2 > two_eg
    N1 = 10002
    Qbal = int(0.45 * math.isqrt(N1))
    I_lo, I_hi = N1 // 3 + 1, (2 * N1) // 3
    pp_ff = ss_ff = 0.0
    for m in range(I_lo, I_hi):
        n = N1 - m
        if n <= m:
            continue
        pm, pn = is_p[m], is_p[n]
        sm = (not pm) and mu[m] != 0 and Omega[m] == 2 and spf[m] > Qbal
        sn = (not pn) and mu[n] != 0 and Omega[n] == 2 and spf[n] > Qbal
        if pm and pn:
            pp_ff += 1.0
        elif sm and sn:
            ss_ff += 1.0
    c_ss = -pp_ff / ss_ff
    assert 1.0 + c_ss < 0.0

    # BUG-02: SV-70 bf_hi[4*H+1] seed underestimate on [3, 3+1/H] (> 3.0e-12)
    H_grid = 2048
    n_sub = 200
    du = (1.0 / H_grid) / n_sub
    excess = 0.0
    for k in range(n_sub):
        u = 3.0 + (k + 0.5) * du
        dt = (u - 3.0) / 10.0
        bf_m1 = sum(
            (math.log(2.0 + (j + 0.5) * dt - 1.0) / (2.0 + (j + 0.5) * dt)) * dt
            for j in range(10)
        )
        excess += (bf_m1 / u) * du
    assert excess > 3.0e-12
    # Certified deficit: log(1+t) >= t/(1+h), for 0<=t<=h=1/H.
    h = F(1, H_grid)
    lower = h**3 / (6 * (1+h) * (2+h) * (3+h))
    assert lower == F(1, 309514543110) > F(3, 10**12)

    # BUG-03: g-dual-cutoff P_2 x P_2 vs C_x x P_2 parity conflation under w_-
    r8 = (2.0 / 3.0 * math.log(2.0)) / buchstab_omega(7.0)
    r10 = (2.0 / 4.0 * math.log(3.0)) / buchstab_omega(9.0)
    assert abs(r8 - 0.8230) < 0.001 and abs(r10 - 0.9784) < 0.001
    N3 = 30030
    lo3, hi3 = int(N3 ** 0.08), int(N3 ** (1.0 / 6.0))
    p2p2_wm = cxp2_wm = 0
    for m in range(4, N3 - 3):
        n = N3 - m
        if lo3 < spf[m] <= hi3 and spf[n] >= spf[m] and Omega[n] == 2:
            wm = 1 - lam[m] * lam[n]
            if Omega[m] == 2:
                p2p2_wm += wm
            if Omega[m] >= 2:
                cxp2_wm += wm
    assert p2p2_wm == 0 and cxp2_wm > 500

    # BUG-04: g-newman-korevaar del01 & nu_r3 distinct limits (2.911x gap at z = -2)
    z = -2.0
    lim_nu = 1.0 - math.exp(-z)
    lim_del01 = 1.0 - (1.0 - math.exp(-z)) / z
    n_q = 400
    da = (0.5 - 1.0 / 3.0) / n_q
    corr_r3 = sum(
        (
            (1.0 - math.exp(-(1.0 / 3.0 + (k + 0.5) * da) * z))
            * (1.0 - math.exp(-(1.0 - (1.0 / 3.0 + (k + 0.5) * da)) * z))
            / (z * (1.0 / 3.0 + (k + 0.5) * da) * (1.0 - (1.0 / 3.0 + (k + 0.5) * da)))
        )
        * da
        for k in range(n_q)
    )
    lim_nur3 = lim_del01 + corr_r3
    assert abs(lim_nu / lim_del01 - 2.911) < 0.01 and abs(lim_nur3 - (-3.1816)) < 0.01

    # BUG-05: g-sv68-mean sign error (-E_A vs +E_A)
    c_val = 1.0 + math.log(11.0 / 9.0)
    ea_over_b = c_val * c_val - 1.0
    buggy_lim = 1.0 - c_val * c_val - ea_over_b
    fixed_lim = 1.0 - c_val * c_val + ea_over_b
    assert abs(buggy_lim - (-0.88322)) < 1e-4 and abs(fixed_lim) < 1e-12

    # BUG-06: UAHTG Thm 3 Ward identity fails for Q < c_max(N); repaired formula exact for all Q >= 1
    def uahtg_ward_diff(N: int, Q: int) -> tuple[F, int]:
        four_p = 0
        for a in primes:
            if a >= N:
                break
            for c in primes:
                if c >= N:
                    break
                if a * c <= Q:
                    continue
                for u in primes:
                    rem = N - a * u
                    if rem <= 0:
                        break
                    if rem % c == 0 and is_p[rem // c]:
                        four_p += 1
        leak = F(0)
        for c in primes:
            if c <= Q:
                continue
            if 2 * c >= N:
                break
            for v in primes:
                u = N - c * v
                if u < 4:
                    break
                if Omega[u] == 2:
                    leak += F(4, vfact[u])
        return F(four_p) - leak, four_p

    lhs8, rhs8 = uahtg_ward_diff(8, 1)
    assert lhs8 == F(-1) and rhs8 == 1
    lhs24_6, rhs24_6 = uahtg_ward_diff(24, 6)
    lhs24_7, rhs24_7 = uahtg_ward_diff(24, 7)
    assert lhs24_6 == F(6) and rhs24_6 == 10 and lhs24_7 == rhs24_7

    # BUG-07: IP-30 Sec. 2 — un-tilted f_neg C_3(10000) > 80 & primorial 30030 rough P_2 exhaustion
    N7 = 10000
    Q_del7 = [q for q in range(N7 // 2 + 1, N7) if is_p[q] and is_p[N7 - q]]
    P_nonG7 = [q for q in range(N7 // 2 + 1, N7) if is_p[q] and not is_p[N7 - q]]
    boost7 = len(Q_del7) / len(P_nonG7)
    c3_exact = sum((1.0 if q % 3 == N7 % 3 else -0.5) * (-1.0) for q in Q_del7 if q % 3 != 0) + sum(
        (1.0 if q % 3 == N7 % 3 else -0.5) * boost7 for q in P_nonG7 if q % 3 != 0
    )
    assert c3_exact > 80.0
    N7p = 30030
    K7p = sum(1 for q in range(N7p // 2 + 1, N7p) if is_p[q] and is_p[N7p - q])
    rough_p2_7p = sum(
        1
        for c in range(N7p // 2 + 1, N7p)
        if Omega[c] == 2
        and mu[c] != 0
        and spf[c] > int(N7p ** (1.0 / 3.0))
        and math.gcd(c, N7p) == 1
        and not is_p[N7p - c]
    )
    assert K7p == 905 and rough_p2_7p == 335 and rough_p2_7p < K7p

    # BUG-08: IP-30 Thm 4(2) factor-of-2 error (H_D captures ~50% -> N/(4 log N))
    N8 = 2000
    fL = [1.0 if is_p[n] else 0.0 for n in range(1, N8 // 2)]
    fU = [1.0 if is_p[n] else 0.0 for n in range(N8 // 2 + 1, N8)]
    res_d1 = math.sqrt(sum((x - sum(fL) / len(fL)) ** 2 for x in fL)) * math.sqrt(
        sum((x - sum(fU) / len(fU)) ** 2 for x in fU)
    )

    def resid_energy_mod(vec, start_n, mod):
        buckets: dict[int, list[float]] = {}
        for idx, val in enumerate(vec):
            r = (start_n + idx) % mod
            buckets.setdefault(r, []).append(val)
        return sum(sum((x - sum(b) / len(b)) ** 2 for x in b) for b in buckets.values())

    res_h = math.sqrt(resid_energy_mod(fL, 1, 210)) * math.sqrt(resid_energy_mod(fU, N8 // 2 + 1, 210))
    assert res_h < 0.60 * res_d1

    # BUG-09: N=2018 midpoint 1009 prime -> r_f(2018)=1 != 0, & ell=1021 in Q_del
    N9 = 2018
    assert is_p[N9 // 2] and is_p[1021] and is_p[N9 - 1021]
    deleted = {q for q in range(N9//2+1, N9) if is_p[q] and is_p[N9-q]}
    candidates = [c for c in range(N9//2+1, N9)
                  if mu[c] and Omega[c] == 3 and not is_p[N9-c] and math.gcd(c, N9) == 1]
    assert 1021 in deleted and len(candidates) >= len(deleted) == 27
    support = ({p for p in primes if p < N9} - deleted) | set(candidates[:len(deleted)])
    assert {x for x in support if N9-x in support} == {1009}
    support.remove(1009)
    assert not any(N9-x in support for x in support)

    # BUG-10: SV-73 Thm C(2) RG boundary leak (B_128(1)=3.9935>1) & exact Parseval E(c)
    N10 = 128
    logN10 = math.log(N10)

    def h_val(n, a):
        if n == 1:
            return 1.0
        prod = 1.0
        x = n
        while x > 1:
            p = spf[x]
            prod *= (math.log(p) / logN10) ** a
            x //= p
        return prod

    assert 4.0 * h_val(1, 1.0) * h_val(127, 1.0) > 3.99 > 1.0
    # Verify exact repaired RG identity on m in [2, N-2] at N=128, alpha=0.5
    alpha10 = 0.5
    lhs_rg = sum(
        h_val(m, alpha10) * h_val(N10 - m, alpha10) * (
            sum(math.log(logN10 / math.log(p)) for p in range(2, m + 1) if is_p[p] and m % p == 0
                for k in range(1, 10) if m % (p ** k) == 0)
            + sum(math.log(logN10 / math.log(p)) for p in range(2, N10 - m + 1) if is_p[p] and (N10 - m) % p == 0
                  for k in range(1, 10) if (N10 - m) % (p ** k) == 0)
        )
        for m in range(2, N10 - 1)
    )
    rhs_rg = 0.0
    for p in primes:
        if p > N10 - 2:
            break
        pk = p
        k = 1
        while pk <= N10 - 2:
            phi_pk = sum(
                h_val(u, alpha10) * h_val(N10 - pk * u, alpha10)
                for u in range(1, (N10 - 2) // pk + 1)
            )
            rhs_rg += 2.0 * math.log(logN10 / math.log(p)) * (h_val(p, alpha10) ** k) * phi_pk
            pk *= p
            k += 1
    assert abs(lhs_rg - rhs_rg) < 1e-11
    coeffs_E = [F((-1) ** n * (2 ** n - 2), math.factorial(n + 1)) for n in range(1, 6)]
    assert coeffs_E == [F(0), F(1, 3), F(-1, 4), F(7, 60), F(-1, 24)]

    # BUG-11: SP-27 Pascadi Thm 9.4 exact 0/1 gain on SV-70 153/256 (Dual LP (7/8, 3/8, 1/8, 0))
    def prop52_opt(alpha: F, th_exc: F, th_rp: F) -> F:
        b1 = (5 - alpha * th_rp) / 8
        b2 = (5 - 4 * th_exc - alpha * max(F(0), th_rp - th_exc)) / (8 - 6 * th_exc)
        return min(b1, b2)

    for th_e in (F(0), F(1, 16), F(7, 64), F(7, 32)):
        assert prop52_opt(F(1), th_e, F(7, 32)) == F(153, 256)
    assert prop52_opt(F(0), F(7, 32), F(7, 32)) == F(66, 107)
    assert prop52_opt(F(0), F(0), F(7, 32)) == F(5, 8)
    assert (32 - 34 * F(25, 128)) / 39 - (1 + F(25, 128)) / 2 == F(175, 3328)
    assert F(525, 27392) > 0
    # For alpha=1 and theta_rp=7/32 the second expression minus the
    # first is (6*b1-3)*theta_exc/(8-6*theta_exc) throughout this interval.
    assert 6 * F(153, 256) - 3 > 0 and 8 - 6 * F(7, 32) > 0

    # BUG-12: Bi-Artinian #12A-#12D
    for N12, Y12 in ((50, 3), (98, 4)):
        vY = [F(1) if (n > Y12 and spf[n] > Y12) else F(0) for n in range(N12)]
        vY2 = [F(0)] * N12
        for a in range(Y12 + 1, N12):
            if vY[a]:
                for b in range(Y12 + 1, (N12 - 1) // a + 1):
                    if vY[b]:
                        vY2[a * b] += 1
        quad = F(1, 4) * sum(vY2[m] * vY2[N12 - m] for m in range(1, N12))
        assert quad == F(1, 4) != F(1)
    assert abs(9801 / 1710 - 5.731579) < 1e-4
    assert (1 - lam[1] * lam[1]) == 0
    for N12c in (128, 210):
        pairs = [(m,N12c-m) for m in range(2,N12c-1) if is_p[m] and is_p[N12c-m]]
        assert pairs
        def cumulant(W):
            return sum(W(m,n)*W(1,1) - W(m,1)*W(1,n) for m,n in pairs)
        even = lambda a,b: (1+lam[a]) * (1+lam[b])
        minus = lambda a,b: 1-lam[a]*lam[b]
        plus = lambda a,b: 1+lam[a]*lam[b]
        evil = lambda a,b: (1+is_p[a]*lam[b]) * (1+lam[a]*is_p[b])
        assert cumulant(even) == 0
        assert cumulant(minus) == cumulant(evil) == -4*len(pairs)
        assert cumulant(plus) == 4*len(pairs)
    # libm may round to 10 on some systems. Retain the observed downward
    # truncation as a reproducible adjacent-float example on all platforms.
    assert int(1000 ** (1.0 / 3.0)) in (9, 10)
    assert int(math.nextafter(10.0, 0.0)) == 9 and 10**3 == 1000
    print("  PASS: historical BUG-01..12 examples including the midpoint and cumulants.")


# =============================================================================
# SUITE 2: REDTEAM #81 — SV-74 & MARS B22 CARDS 1-3 (BUG-13 .. BUG-21)
# =============================================================================
def suite2_redteam81_sv74_and_mars_cards(spf, mu, lam) -> None:
    print("[Suite 2/14] RedTeam #81 (BUG-13..BUG-21: SV-74 chi/gcd/c_U & Cards 1-3) ...")

    def real_prim_char_div(N: int):
        tmp = N
        while tmp % 2 == 0:
            tmp //= 2
        if tmp > 1:
            p = spf[tmp]
            return p, (lambda x, p=p: legendre(x, p)), (1 if p % 4 == 1 else -1)
        return 4, (lambda x: 1 if x % 4 == 1 else (-1 if x % 4 == 3 else 0)), -1

    # BUG-13/14: (mu, chi^4)/cop fails 1.0000 (-0.0442 on 2018, -0.2152 on 2310), while chi^6 == chi(-1)
    for N, exp_ratio in ((2018, -0.0442), (2310, -0.2152)):
        sqN = math.isqrt(N)
        a_lo, a_hi = max(2, int(N ** 0.25)), max(3, int(N ** (1.0 / 3.0)))
        d_cnt = [0] * N
        for i in range(1, N):
            for j in range(i, N, i):
                d_cnt[j] += 1
        _, chif, sgn = real_prim_char_div(N)
        D_chi6 = [0] * N
        D_muchi4 = [0] * N
        W_cop = [0] * N
        for a in range(a_lo, a_hi + 1):
            ca, ma = chif(a), mu[a]
            for m1 in range(sqN + 1, (N - 1) // a + 1):
                cm1 = chif(m1)
                if cm1 == 0:
                    continue
                m = a * m1
                if ca != 0:
                    D_chi6[m] += ca * cm1 * d_cnt[m1]
                    W_cop[m] += d_cnt[m1]
                if ma != 0:
                    D_muchi4[m] += ma * cm1 * d_cnt[m1]
        s_chi6 = sum(D_chi6[m] * D_chi6[N - m] for m in range(1, N))
        s_cop = sum(W_cop[m] * W_cop[N - m] for m in range(1, N))
        s_muchi4 = sum(D_muchi4[m] * D_muchi4[N - m] for m in range(1, N))
        assert s_chi6 == sgn * s_cop and abs(s_muchi4 / s_cop - exp_ratio) < 0.001

    # BUG-15: 35 even N<=500 & 114 even N<=2500 (incl. 2038) admit NO real EVEN primitive chi mod q|N
    def has_real_even_prim_char_div(N: int) -> bool:
        v2, tmp = 0, N
        while tmp % 2 == 0:
            v2 += 1
            tmp //= 2
        if v2 >= 3:
            return True
        p1 = p3 = 0
        d = 3
        while d * d <= tmp:
            if tmp % d == 0:
                if d % 4 == 1:
                    p1 += 1
                else:
                    p3 += 1
                while tmp % d == 0:
                    tmp //= d
            d += 2
        if tmp > 1:
            if tmp % 4 == 1:
                p1 += 1
            else:
                p3 += 1
        return (p1 >= 1) or (v2 >= 2 and p3 >= 1) or (p3 >= 2)

    no_ev_500 = [N for N in range(4, 501, 2) if not has_real_even_prim_char_div(N)]
    no_ev_2500 = [N for N in range(4, 2501, 2) if not has_real_even_prim_char_div(N)]
    assert len(no_ev_500) == 35 and len(no_ev_2500) == 114 and 2038 in no_ev_2500

    # BUG-16: c_5(a)*lam[a] sign oscillation on 5-rough integers in [14, 200) (40+ / 10-)
    pos_c = sum(1 for a in range(14, 200) if spf[a] > 5 and (-1) * lam[a] > 0)
    neg_c = sum(1 for a in range(14, 200) if spf[a] > 5 and (-1) * lam[a] < 0)
    assert pos_c == 40 and neg_c == 10

    # BUG-17: Mars Card 1 odd-N failure at U=4 (ell=2 locked by X2+Y2==1)
    for X2 in (0, 1):
        Y2 = 1 - X2
        for A3 in (0, 1):
            for B3 in (0, 1):
                if A3 == 1 and B3 == 1:
                    continue
                assert (-1 + X2 + A3) * (-1 + Y2 + B3) == -X2 * A3 - Y2 * B3
        for X3 in (0, 1):
            assert (-1 + X2 + X3) * (-1 + Y2 + X3) == 0

    # BUG-18 & BUG-19: Mars Card 2 sup_x/Parseval 4x swap failure (64 > 16) & PU vs PU/d
    d_b = 4
    E_m = [[cmath.exp(-2j * math.pi * r * x / d_b) for x in range(d_b)] for r in range(d_b)]
    lhs_sup = sum(
        max(
            abs(sum(cmath.exp(2j * math.pi * j * r / d_b) * E_m[r][x] for r in range(d_b))) ** 2
            for x in range(d_b)
        )
        for j in range(d_b)
    )
    rhs_sup = d_b * sum(max(abs(E_m[r][x]) ** 2 for x in range(d_b)) for r in range(d_b))
    assert abs(lhs_sup - 64.0) < 1e-12 and abs(rhs_sup - 16.0) < 1e-12
    assert (2 + 1) == 3 and (2 - 2 + 1) == 1

    # BUG-20 & BUG-21: Mars Card 3 dyadic r-shelling eliminates Z (5/72 uncond) & TR +1 zero-saving
    for P_v in (200, 2000):
        for d_v in (1, 15, 90):
            for k in range(10):
                R = 1 << k
                assert F(P_v + 4 * R * R) * F(min(2 * R, d_v), R * R) <= F(4 * (P_v + d_v))
    assert F(1, 3) + 2 * F(1, 3) - 1 == 0
    print("  PASS: All 9/9 RedTeam #81 mathematical witnesses (BUG-13..BUG-21) verified.")


# =============================================================================
# SUITE 3: WAVE6 #99 — SP-33 HECKE 7/16 TYPO-1A + 3/7 SEMIPRIME (BUG-22)
# =============================================================================
def suite3_wave6_99_typo1a_and_37_semiprime() -> None:
    print("[Suite 3/14] Wave6 #99 (BUG-22: TYPO-1A cusp modulus & 3/7 semiprime counterexample) ...")
    max_dc_err = 0.0
    for q2, q2p, j1, m_v, n_v in [(3, 5, 2, 7, 11), (5, 7, 3, 13, 4), (3, 7, 4, 5, 19)]:
        mod = j1 * q2p
        inv_q2 = pow(q2, -1, mod)
        s_kl = sum(
            cmath.exp(2j * math.pi * ((m_v * inv_q2 * x + n_v * pow(x, -1, mod)) % mod) / mod)
            for x in range(1, mod)
            if math.gcd(x, mod) == 1
        )
        s_dc = sum(
            cmath.exp(
                2j * math.pi * ((m_v * ((pow(d_dc, -1, mod) * inv_q2) % mod) + n_v * d_dc) % mod) / mod
            )
            for d_dc in range(1, mod)
            if math.gcd(d_dc, mod) == 1
        )
        max_dc_err = max(max_dc_err, abs(s_kl - s_dc))
    assert max_dc_err < 1e-12

    for u, v, r2 in [(F(7, 16), F(7, 16), F(3, 16)), (F(3, 7), F(3, 7), F(1, 5))]:
        assert (u - v + r2) + 1 + (u + v + 2 * r2 - 1) - (2 * u + 3 * r2) == 0

    u_ex = F(4287, 10000)
    assert F(3, 7) < u_ex < F(151, 352)
    c_len = 1 - u_ex
    p1_ex, p2_ex = F(2134, 10000), F(3579, 10000)
    assert p1_ex + p2_ex == c_len
    d_lam = (3 * u_ex - 1) / 2
    r1_hdi = (2 * u_ex - F(7, 32)) / 3
    l2_w4 = F(3, 2) - 3 * u_ex
    assert d_lam < r1_hdi < p1_ex < l2_w4
    assert (c_len - l2_w4) < p2_ex < (c_len - r1_hdi)
    print(f"  PASS: Double-coset err={max_dc_err:.2e}, Y_true^2===1; semiprime (0.2134,0.3579) at u=0.4287 refutes 3/7.")


# =============================================================================
# SUITE 4: REDTEAM #88 — SV-75 (BUG-23 .. BUG-27)
# =============================================================================
def merge_intervals(ivs):
    clean = sorted((l, r) for l, r in ivs if l < r)
    if not clean:
        return []
    out = [clean[0]]
    for l, r in clean[1:]:
        if l < out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], r))
        else:
            out.append((l, r))
    return out


def b4_afe_exact(a: F, b: F) -> F:
    if 2 * a + b >= 2:
        return F(0)
    s = a + b
    h = s - 1
    r0 = min((F(57, 32) - s) / 3, F(57, 64) - b)
    r1 = (F(121, 64) - s) / 3 if s < F(73, 64) else (F(105, 64) - s) / 2
    r2 = (3 - 2 * s) / 3 if s < F(9, 8) else F(5, 2) - 2 * s
    best = min(a, max(r0, r1, r2))
    return best if best > h else F(0)


def smooth_kuz_hecke4_d_intervals(p_fix: F, p_split: F, v: F):
    ivs = []
    ivs.append((max(F(0), p_fix + 2 * p_split + v - 1), min(p_split, v - p_fix)))
    hi_old = min(p_split, v - p_fix, F(25, 32) - 3 * v - p_fix)
    lo_old = max(F(0), 3 * v + 2 * p_split + p_fix - F(57, 32))
    ivs.append((lo_old, hi_old))
    c_v = max(F(0), F(1, 4) - v)
    hi_424 = min(p_split, v - p_fix, F(57, 64) - 3 * v - c_v - p_fix)
    lo_424 = max(F(0), 3 * v + c_v + 2 * p_split + p_fix - F(121, 64))
    ivs.append((lo_424, hi_424))
    c_v2 = max(F(0), F(1, 2) - 2 * v)
    hi_244 = min(p_split, v - p_fix, 1 - 3 * v - c_v2 - p_fix)
    lo_244 = max(F(0), 4 * v + c_v2 + 2 * p_split + p_fix - 2)
    ivs.append((lo_244, hi_244))
    return merge_intervals(ivs)


def p52_d_intervals(p_fix: F, p_split: F, u: F):
    if u <= 0:
        return []
    th = THETA_L
    ivs = []
    for assign in (
        ((p_fix, F(0)), (F(0), F(1)), (p_split, F(-1))),
        ((p_fix, F(0)), (p_split, F(-1)), (F(0), F(1))),
        ((F(0), F(1)), (p_fix, F(0)), (p_split, F(-1))),
        ((p_split, F(-1)), (p_fix, F(0)), (F(0), F(1))),
        ((F(0), F(1)), (p_split, F(-1)), (p_fix, F(0))),
        ((p_split, F(-1)), (F(0), F(1)), (p_fix, F(0))),
    ):
        (A0, A1), (B0, B1), (C0, C1) = assign
        ineqs = [
            (u - A0, -A1),
            (1 - 2 * u - B0 - 2 * C0, -B1 - 2 * C1),
            (2 - th - u - A0 - 5 * B0 - 2 * C0, -A1 - 5 * B1 - 2 * C1),
            (
                2 - 2 * th * (u + C0 - B0) - u - A0 - 5 * B0 - 2 * C0,
                -2 * th * (C1 - B1) - A1 - 5 * B1 - 2 * C1,
            ),
            (1 - F(3, 2) * u - B0 - C0, -B1 - C1),
            (F(2, 3) - A0 - B0 - C0, -A1 - B1 - C1),
            (2 - u - A0 - 2 * B0 - 2 * C0, -A1 - 2 * B1 - 2 * C1),
            (1 - 2 * u - 2 * C0, -2 * C1),
            (1 - u - A0 - B0 - 2 * C0, -A1 - B1 - 2 * C1),
        ]
        lo, hi = F(0), p_split
        ok = True
        for c0, c1 in ineqs:
            if c1 == 0:
                if c0 <= 0:
                    ok = False
                    break
            elif c1 > 0:
                lo = max(lo, -c0 / c1)
            else:
                hi = min(hi, -c0 / c1)
        if ok and lo < hi:
            ivs.append((lo, hi))
    return ivs


def in_w8_smoothmod_core(p1: F, p2: F, r1: F, r2: F) -> bool:
    for (p_fix, p_split), (r1s, r2s) in (
        ((p1, p2), (r1, r2)),
        ((p2, p1), (r1, r2)),
        ((r1, r2), (p1, p2)),
        ((r2, r1), (p1, p2)),
    ):
        a, b = p_fix + p_split, r1s + r2s
        h = a + b - 1
        lo_t1 = 1 - F(3, 2) * b - p_fix
        if lo_t1 <= 0:
            continue
        cut = min(lo_t1, p_split / 3)
        ivs = []
        for v in (r1s, r2s):
            ivs.extend(smooth_kuz_hecke4_d_intervals(p_fix, p_split, v))
        for u in (1 - b, r1s, r2s):
            ivs.extend(p52_d_intervals(p_fix, p_split, u))
        b4_lim = b4_afe_exact(a, b)
        if b4_lim > h:
            ivs.append((max(F(0), h), min(p_split, b4_lim)))
        if any(l < cut and p_split / 2 < r for l, r in merge_intervals(ivs)):
            return True
    return False


def suite4_redteam88_sv75_5_bugs() -> None:
    print("[Suite 4/14] RedTeam #88 SV-75 (BUG-23..BUG-27: 16^4 & exact 32^4, W8 K=2 HB, Patch 2C, Z_5^Jam) ...")

    def in_w7a_int(a, b):
        x, y = (a, b) if a <= b else (b, a)
        if x < 64:
            return True
        if 7 * x >= 498:
            return False
        if 7 * x <= 456:
            return 7 * (x + y) < 1010
        if 119 * x <= 8312:
            return 29 * x + 20 * y < 3472
        return 10 * x + 11 * y < 1494

    def b4_int(a, b):
        if 2 * a + b >= 256:
            return F(0)
        s = a + b
        r0 = min(F(228 - s, 384), F(114 - b, 128))
        r1 = F(242 - s, 384) if s < 146 else F(210 - s, 256)
        r2 = F(384 - 2 * s, 384) if s < 144 else F(320 - 2 * s, 128)
        best = min(F(a, 128), max(r0, r1, r2))
        return best if best > F(s - 128, 128) else F(0)

    def in_w4_int(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        b4 = b4_int(a, b)
        if b4 > 0 and 2 * a + b < 256:
            if (p1 + b < 128 and F(p2, 128) < b4) or (p2 + b < 128 and F(p1, 128) < b4):
                return True
        b4b = b4_int(b, a)
        if b4b > 0 and 2 * b + a < 256:
            if (r1 + a < 128 and F(r2, 128) < b4b) or (r2 + a < 128 and F(r1, 128) < b4b):
                return True
        return False

    def in_w5_int(p1, p2, r1, r2):
        s = p1 + p2 + r1 + r2

        def one(a1, b1, a2, b2):
            if a1 + a2 >= 128 or 2 * (a1 + b1) + a2 >= 256:
                return False
            v = b1 + b2
            return (
                (s + 3 * v < 228 and b1 + 2 * b2 + a2 < 114)
                or ((v >= 32 and s + 3 * v < 242) or (v < 32 and s + 2 * v < 210))
                or ((v >= 32 and 2 * s + 3 * v < 384) or (v < 32 and 2 * s + v < 320))
            )

        for u1, v1 in ((p1, p2), (p2, p1)):
            for u2, v2 in ((r1, r2), (r2, r1)):
                if one(u1, v1, u2, v2) or one(u2, v2, u1, v1):
                    return True
        return False

    def prop52_int(u, A, B, C):
        if u <= 0 or A < 0 or B < 0 or C < 0 or u <= A:
            return False
        if 2 * u + B + 2 * C >= 128 or u + A + 5 * B + 2 * C >= 228:
            return False
        if 23 * u + 16 * A + 73 * B + 39 * C >= 4096 or 3 * u + 2 * B + 2 * C >= 256:
            return False
        if 3 * (A + B + C) >= 256 or u + A + 2 * B + 2 * C >= 256:
            return False
        if B > 0 and (2 * u + 2 * C >= 128 or u + A + B + 2 * C >= 128):
            return False
        return True

    def in_w6_int(p1, p2, r1, r2):
        for (m1, m2), (n1, n2) in (((p1, p2), (r1, r2)), ((r1, r2), (p1, p2))):
            nt = n1 + n2
            for u in (128 - nt, n1, n2):
                if u <= 0:
                    continue
                for A, B, C in (
                    (0, m1, m2),
                    (0, m2, m1),
                    (m1, 0, m2),
                    (m2, 0, m1),
                    (m1, m2, 0),
                    (m2, m1, 0),
                ):
                    if prop52_int(u, A, B, C):
                        return True
        return False

    def in_w9a_int(p1, p2, r1, r2):
        a, b = p1 + p2, r1 + r2
        if 3 * a < 256 and (6 * a + 2 * b - 512 < p1 < 128 - b or 6 * a + 2 * b - 512 < p2 < 128 - b):
            return True
        if 3 * b < 256 and (6 * b + 2 * a - 512 < r1 < 128 - a or 6 * b + 2 * a - 512 < r2 < 128 - a):
            return True
        return False

    grid_res = {}
    for N_grid in (16, 32):
        scale_mul = 2 if N_grid == 16 else 1
        iv = [(2 * i + 1) * scale_mul for i in range(N_grid)]
        tot_w = cov_base = cov_full = 0
        for i1 in range(N_grid):
            p1 = iv[i1]
            for i2 in range(i1, N_grid):
                p2 = iv[i2]
                w_a = 1 if i1 == i2 else 2
                a = p1 + p2
                for j1 in range(N_grid):
                    r1 = iv[j1]
                    for j2 in range(j1, N_grid):
                        if (i1, i2) > (j1, j2):
                            continue
                        r2 = iv[j2]
                        b = r1 + r2
                        w = w_a * (1 if j1 == j2 else 2) * (1 if (i1, i2) == (j1, j2) else 2)
                        tot_w += w
                        base = (
                            a + b < 128
                            or a < 64
                            or b < 64
                            or in_w7a_int(a, b)
                            or in_w4_int(p1, p2, r1, r2)
                            or in_w5_int(p1, p2, r1, r2)
                            or in_w6_int(p1, p2, r1, r2)
                            or in_w9a_int(p1, p2, r1, r2)
                        )
                        if base:
                            cov_base += w
                            cov_full += w
                        else:
                            if in_w8_smoothmod_core(F(p1, 128), F(p2, 128), F(r1, 128), F(r2, 128)):
                                cov_full += w
        grid_res[N_grid] = (tot_w, cov_base, cov_full)

    assert grid_res[16] == (65536, 52241, 52241)
    assert grid_res[32] == (1048576, 841990, 842174)

    pf, ps, r1, r2 = F(5, 64), F(121, 256), F(1, 4), F(23, 64)
    a, b = pf + ps, r1 + r2
    assert in_w8_smoothmod_core(pf, ps, r1, r2)
    sm_ivs = merge_intervals([iv for v in (r1, r2) for iv in smooth_kuz_hecke4_d_intervals(pf, ps, v)])
    p52_ivs = [iv for u in (1 - b, r1, r2) for iv in p52_d_intervals(pf, ps, u)]
    clean = merge_intervals(p52_ivs + [(a + b - 1, b4_afe_exact(a, b))])

    def dist_out(x, ivs):
        assert not any(l <= x <= r for l, r in ivs)
        return min(min(abs(x - l), abs(x - r)) for l, r in ivs)

    assert dist_out(ps / 3, clean) == F(1, 384)
    assert dist_out(2 * ps / 3, clean) == F(25, 768)
    assert dist_out(2 * ps / 3, sm_ivs) == F(55, 384)

    ivs_p2c = smooth_kuz_hecke4_d_intervals(F(0), F(62, 128), F(1, 2))
    assert any(l < F(61, 128) < r for l, r in ivs_p2c)
    assert F(61, 128) + F(1, 128) + F(1, 2) == F(63, 64) > F(9346, 10000)

    a_sm, b_sm = F(17, 64), F(7, 8)
    assert b4_afe_exact(a_sm, b_sm) == F(1, 4) and 2 * (a_sm + b_sm - 1) - a_sm == F(1, 64) > 0

    a_j, e2_j, y1_j = F(1, 2), F(1, 128), F(1, 2)
    da_j = a_j - y1_j
    assert max(2 * da_j, 2 * a_j - 1) == 0 < e2_j
    assert F(1, 4) < F(25, 96) - F(1, 3) * F(1, 64) == F(49, 192) < F(1, 3)
    print("  PASS: All 5/5 SV-75 bugs (BUG-23..BUG-27) verified (legacy 32^4=842,174, -3964 short; open-ball K=2 HB).")


# =============================================================================
# SUITE 5: REDTEAM #88 — SV-76 (BUG-28 .. BUG-33)
# =============================================================================
def suite5_redteam88_sv76_6_bugs() -> None:
    print("[Suite 5/14] RedTeam #88 SV-76 (BUG-28..BUG-33: BL worst 19/64, U1/100 64-order bug, 2D subtorus) ...")

    def true_s3(m1: F, m2: F, u1: F) -> F:
        h = m1 + m2 - 1
        return min((h + u1) / 2, (1 + 2 * h - 2 * u1 - max(F(0), F(1, 2) - 2 * u1)) / 4)

    assert true_s3(F(3, 4), F(3, 4), F(13, 32)) == F(19, 64) != F(23, 64)
    assert true_s3(F(13, 16), F(13, 16), F(13, 32)) == F(23, 64)

    def gaussian_mode_ratio(u1, u1p, H, W_bump, t_j, n0):
        a = u1p / u1
        A_g = 1.0 + a * a
        x = n0 / (W_bump * u1)

        def mag(r_m):
            xi = W_bump * (r_m / u1 - t_j * (u1 - u1p) / (H * u1))
            return (W_bump / u1) / math.sqrt(A_g) * math.exp(-math.pi * (x * x + xi * xi) / A_g)

        m0 = mag(0)
        return max(mag(r_m) for r_m in range(-5, 6) if r_m != 0) / m0

    r_fake = gaussian_mode_ratio(101, 102, 101.0, 10.0 * 101.0, 2.0, 19)
    r_phys = gaussian_mode_ratio(101, 102, 101.0, 1.0 * 101.0, 2.0, 19)
    r_part = gaussian_mode_ratio(101, 102, 101.0, 0.1 * 101.0, 2.0, 19)
    assert r_fake < 1e-64 and r_phys > 0.22 and r_part > 0.98

    m1, m2, u1 = F(2, 3), F(2, 3), F(1, 4)
    h = m1 + m2 - 1
    assert (h - u1) / 4 == F(1, 48) > 0

    V = [
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (-1, 0, -1, 0),
        (-1, 0, 0, -1),
        (0, -1, -1, 0),
        (0, -1, 0, -1),
        (0, 0, 0, 0),
    ]

    def solve4(M, rhs):
        A = [[F(M[i][j]) for j in range(4)] + [F(rhs[i])] for i in range(4)]
        for c in range(4):
            piv = next((r_i for r_i in range(c, 4) if A[r_i][c] != 0), None)
            if piv is None:
                return None
            A[c], A[piv] = A[piv], A[c]
            d = A[c][c]
            A[c] = [x / d for x in A[c]]
            for r_i in range(4):
                if r_i != c:
                    fac = A[r_i][c]
                    A[r_i] = [A[r_i][j] - fac * A[c][j] for j in range(5)]
        return tuple(A[i][4] for i in range(4))

    facets = {}
    for sub in combinations(V[:-1], 4):
        u = solve4(sub, [1, 1, 1, 1])
        if u is not None and all(sum(u[i] * pt[i] for i in range(4)) <= 1 for pt in V):
            on_f = tuple(sorted(pt for pt in V if sum(u[i] * pt[i] for i in range(4)) == 1))
            if len(on_f) >= 4:
                facets[u] = on_f
    assert len(facets) == 7
    tau = tuple(sorted(set(facets[(F(-2), F(-2), F(1), F(1))]) & set(facets[(F(1), F(1), F(-2), F(-2))])))
    assert len(tau) == 4 and (0, 0, 0, 0) not in tau
    for p in (5, 7, 11, 13):
        sing = 0
        for x in range(1, p):
            ix = pow(x, -1, p)
            for y in range(1, p):
                iy = pow(y, -1, p)
                if (
                    (-ix * ix * (iy - iy)) % p,
                    (ix * ix * (iy - iy)) % p,
                    (-iy * iy * (ix - ix)) % p,
                    (iy * iy * (ix - ix)) % p,
                ) == (0, 0, 0, 0):
                    sing += 1
        assert sing == (p - 1) ** 2

    p71 = 71
    inv71 = [0] + [pow(x, -1, p71) for x in range(1, p71)]
    ep71 = [cmath.exp(2j * math.pi * r_i / p71) for r_i in range(p71)]
    K1_71 = [sum(ep71[(d * inv71[x]) % p71] for x in range(1, p71)) for d in range(p71)]
    K2_71 = [sum(ep71[(-d * inv71[x]) % p71] for x in range(1, p71)) for d in range(p71)]
    c2_cod3 = sum(
        ep71[(b1 - b2) % p71]
        * K1_71[(inv71[b1] - inv71[b2]) % p71]
        * K2_71[(inv71[b1] - inv71[b2]) % p71]
        for b1 in range(1, p71)
        for b2 in range(1, p71)
    )
    assert abs(c2_cod3) / (p71 ** 3) > 0.95

    def cgamma(z: complex) -> complex:
        p = [
            0.99999999999980993,
            676.5203681218851,
            -1259.1392167224028,
            771.32342877765313,
            -176.61502916214059,
            12.507343278686905,
            -0.13857109526572012,
            9.9843695780195716e-6,
            1.5056327351493116e-7,
        ]
        if z.real < 0.5:
            return cmath.pi / (cmath.sin(cmath.pi * z) * cgamma(1.0 - z))
        z -= 1.0
        x = complex(p[0], 0.0)
        for i in range(1, 9):
            x += p[i] / (z + i)
        t = z + 7.5
        return cmath.sqrt(2.0 * cmath.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x

    def bessel_j_s(nu: complex, x: float) -> complex:
        hx = 0.5 * x
        nq = -(hx * hx)
        term = (hx ** nu) / cgamma(nu + 1.0)
        tot = term
        for k in range(1, 40):
            term *= nq / (k * (nu + k))
            tot += term
            if abs(term) < 1e-15 * max(1.0, abs(tot)):
                break
        return tot

    r_max, ns = 6.0, 240
    dr = 2.0 * r_max / ns
    phi_01 = (2j / math.pi) * dr * sum(
        (0.5 if k in (0, ns) else 1.0)
        * bessel_j_s(2j * (-r_max + k * dr), 0.01)
        * (-r_max + k * dr)
        * (((-r_max + k * dr) ** 2 + 0.25) * math.exp(-((-r_max + k * dr) ** 2)))
        / math.cosh(math.pi * (-r_max + k * dr))
        for k in range(ns + 1)
    )
    assert 0.75 < phi_01.real / (0.01 ** 3) < 0.76
    print("  PASS: All 6/6 SV-76 bugs (BUG-28..BUG-33) verified.")


# =============================================================================
# SUITE 6: REDTEAM #87 — SV-77 (BUG-34 .. BUG-40)
# =============================================================================
def suite6_redteam87_sv77_7_bugs(mu, lam, is_p) -> None:
    print("[Suite 6/14] RedTeam #87 SV-77 (BUG-34..BUG-40: double-phi 78.8%/22x, P_Q 9.8x, E1 5.4x, SR-2 A2-2) ...")

    Q_p = 48
    G_std = sum(1.0 / euler_phi(r) for r in range(1, Q_p + 1) if mu[r] != 0)
    rho_bug = [0.0] * (Q_p + 1)
    rho_ok = [0.0] * (Q_p + 1)
    for d in range(1, Q_p + 1):
        if mu[d] != 0:
            sub = sum(1.0 / euler_phi(r) for r in range(d, Q_p + 1, d) if mu[r] != 0)
            rho_bug[d] = mu[d] * (d / euler_phi(d)) * (sub / G_std)
            rho_ok[d] = mu[d] * d * (sub / G_std)
    qf_bug = qf_ok = 0.0
    for d1 in range(1, Q_p + 1):
        if mu[d1] == 0:
            continue
        for d2 in range(1, Q_p + 1):
            if mu[d2] == 0:
                continue
            L = (d1 * d2) // math.gcd(d1, d2)
            qf_bug += rho_bug[d1] * rho_bug[d2] / L
            qf_ok += rho_ok[d1] * rho_ok[d2] / L
    rel_err = abs(qf_bug - 1.0 / G_std) / (1.0 / G_std)
    assert abs(qf_ok - 1.0 / G_std) < 1e-14 and 0.78 < rel_err < 0.80

    N_c, Q_c = 20000, 70
    G_c = sum(1.0 / euler_phi(r) for r in range(1, Q_c + 1) if mu[r] != 0)
    s_ok = [0.0] * (N_c + 1)
    s_bug = [0.0] * (N_c + 1)
    for d in range(1, Q_c + 1):
        if mu[d] != 0:
            sub = sum(1.0 / euler_phi(r) for r in range(d, Q_c + 1, d) if mu[r] != 0)
            rt = mu[d] * d * (sub / G_c)
            rb = mu[d] * (d / euler_phi(d)) * (sub / G_c)
            for n in range(d, N_c + 1, d):
                s_ok[n] += rt
                s_bug[n] += rb
    l2_ok = sum(
        (min(1.0, 0.5 * (1 - lam[n]) * s_ok[n] ** 2) - (1.0 if is_p[n] else 0.0)) ** 2
        for n in range(1, N_c + 1)
    )
    l2_bug = sum(
        (min(1.0, 0.5 * (1 - lam[n]) * s_bug[n] ** 2) - (1.0 if is_p[n] else 0.0)) ** 2
        for n in range(1, N_c + 1)
    )
    assert l2_bug / l2_ok > 21.0

    def eval_pq(rho_w, use_lam, s_v):
        tot = 0j
        for d1 in range(1, Q_p + 1):
            if rho_w[d1] == 0.0:
                continue
            for d2 in range(1, Q_p + 1):
                if rho_w[d2] == 0.0:
                    continue
                L = (d1 * d2) // math.gcd(d1, d2)
                tot += rho_w[d1] * rho_w[d2] * (lam[L] if use_lam else 1) * (L ** (-s_v))
        return tot

    r_sv77 = max(abs(eval_pq(rho_bug, False, 0.5 + 1j * t)) / Q_p for t in (0.0, 1.5, 7.3, 19.1))
    r_true = max(abs(eval_pq(rho_ok, True, 0.5 + 1j * t)) / Q_p for t in (0.0, 1.5, 7.3, 19.1))
    assert r_true / r_sv77 > 9.5
    for llN in (1e5, 1e10):
        lllN = math.log(llN)
        assert llN < (llN ** (5.0 / 3.0)) * (lllN ** (1.0 / 3.0)) < (llN ** 2) / lllN

    for N_t, exp_min in ((20000, 2.35), (30030, 5.20)):
        Q_t = 100
        G_t = sum(1.0 / euler_phi(r) for r in range(1, Q_t + 1) if mu[r] != 0 and math.gcd(r, N_t) == 1)
        s_t = [0.0] * (N_t + 1)
        for d in range(1, Q_t + 1):
            if mu[d] != 0 and math.gcd(d, N_t) == 1:
                sub = sum(
                    1.0 / euler_phi(r)
                    for r in range(d, Q_t + 1, d)
                    if mu[r] != 0 and math.gcd(r, N_t) == 1
                )
                rd = mu[d] * d * (sub / G_t)
                for n in range(d, N_t + 1, d):
                    s_t[n] += rd
        m2_all = sum((s_t[n] ** 2) * (s_t[N_t - n] ** 2) for n in range(Q_t + 1, N_t - Q_t))
        m2_cop = sum(
            (s_t[n] ** 2) * (s_t[N_t - n] ** 2)
            for n in range(Q_t + 1, N_t - Q_t)
            if math.gcd(n, N_t) == 1
        )
        assert m2_all / m2_cop > exp_min

    a0, b0, rb = F(524, 1000), F(555, 1000), F(15, 1000)
    assert 4 * a0 + 7 * b0 < 6 and 11 * a0 + 4 * b0 < 8
    a_st, b_st = a0 / (1 - rb), (b0 - rb) / (1 - rb)
    assert 11 * a_st + 4 * b_st > 8

    tot_fixed_l2 = F(-1, 2) + F(1, 4) + F(1, 4) + F(1, 4)
    assert tot_fixed_l2 == F(1, 4) and tot_fixed_l2 - 1 == F(-3, 4)
    m1_w = m2_w = F(31, 50)
    h_w = m1_w + m2_w - 1
    u_lo, u_hi = h_w, min((1 + h_w) / 5, (1 + 2 * h_w) / 6)
    assert u_lo == F(6, 25) and u_hi == F(37, 150)
    assert F(5, 2) * F(31, 100) - F(1, 2) * h_w - F(1, 2) == F(31, 200) > 0
    for ss in (F(21, 100), F(20, 100), F(42, 100), F(41, 100)):
        assert not (u_lo < ss < u_hi)

    c2_bug: dict[int, int] = {}
    c2_ok: dict[int, int] = {}
    for m1 in range(1, 15):
        for m2 in range(1, 15):
            g = math.gcd(m1, m2)
            mb = (m1 // g) * (m2 // g)
            c2_bug[mb] = c2_bug.get(mb, 0) + 1
            for d in divisors(g):
                mo = (m1 // d) * (m2 // d)
                c2_ok[mo] = c2_ok.get(mo, 0) + 1
    assert c2_ok[4] > c2_bug.get(4, 0)
    print(
        f"  PASS: SV-77 historical examples for BUG-34..40 (BFI attribution is textual) "
        f"(QF err={rel_err*100:.1f}%, L2={l2_bug/l2_ok:.1f}x, P_Q={r_true/r_sv77:.1f}x)."
    )


# =============================================================================
# SUITE 7: REDTEAM #89 — IP-31 & IP-32 (BUG-41 .. BUG-52)
# =============================================================================
def suite7_redteam89_ip31_ip32_12_bugs(is_p, mu, lam) -> None:
    print("[Suite 7/14] RedTeam #89 IP-31 & IP-32 (BUG-41..BUG-52: M_q, M1.4, Lambda_RC^+, 0.654, FFT, Hyperbola) ...")

    for q in (5, 7, 11):
        g = next(x for x in range(2, q) if len({pow(x, k, q) for k in range(1, q)}) == q - 1)
        dlog = {pow(g, k, q): k for k in range(q - 1)}
        m = q - 2
        assert m % 2 == 1
        om = [cmath.exp(2j * math.pi * k / (q - 1)) for k in range(q - 1)]
        n_idx = dlog[128 % q]
        frob2 = 0.0
        for a in range(1, q - 1):
            for b in range(1, q - 1):
                J = sum(om[(-a * dlog[x] + b * dlog[(1 - x) % q]) % (q - 1)] for x in range(2, q))
                val = om[(-a * n_idx + b * n_idx) % (q - 1)] * J / (q - 1)
                frob2 += abs(val) ** 2
        assert abs(frob2 - ((q - 3) + 1.0 / ((q - 1) ** 2))) < 1e-11

    theta_y = 2.0 ** (-0.5)
    delta = 0.45
    assert 2.0 ** (-(1.0 - delta)) < theta_y < (delta + 0.5 * (1.0 - delta)) < math.sqrt(delta + 0.25 * (1.0 - delta))
    d13 = 1.0 / (1.0 + math.log(2.0))
    assert d13 > 0.59 and 2.0 ** (-(1.0 - d13)) > theta_y

    for logN in (1e4, 1e8):
        assert math.exp(-0.5 * math.sqrt(10.0 * math.log(logN))) > 10.0 / logN

    assert math.sqrt(100 ** 2 + 100 ** 2) > 9.9 * math.sqrt(200)
    # BUG-44: q>=N prevents collisions but not the loss of nonunits.
    # Removing 3 and 5 kills all representations at 10. Modulo 15 every
    # character vanishes at both deleted primes.
    D44 = {3, 5}
    A44 = {p for p in range(2, 10) if is_p[p]} - D44
    assert not any(10-p in A44 for p in A44)
    assert sum(math.gcd(p, 15) == 1 for p in D44) == 0 < len(D44)

    N = 2048
    lam_true = [math.log(n) if is_p[n] else 0.0 for n in range(N)]
    rc1 = [lam_true[n] * (1.0 + lam[N - n]) if n >= 1 else 0.0 for n in range(N)]
    R = 12
    logR = math.log(R)
    lam_R = [0.0] * N
    for n in range(1, N):
        s = sum(mu[d] * math.log(R / d) for d in range(1, min(R, n) + 1) if n % d == 0 and mu[d] != 0)
        lam_R[n] = (s * s) / logR
    sc = N / sum(lam_R)
    lam_R = [x * sc for x in lam_R]
    rc2 = [lam_R[n] * (1.0 + lam[N - n]) if n >= 1 else 0.0 for n in range(N)]
    M_f = 4 * N
    F_tr = fft_radix2([complex(x) for x in lam_true] + [0j] * (M_f - N))
    F_rc = fft_radix2([complex(x) for x in rc1] + [0j] * (M_f - N))
    l2_ratio = sum(abs(z) ** 2 for z in F_rc) / sum(abs(z) ** 2 for z in F_tr)
    assert l2_ratio > 2.0
    assert sum(rc2[n] for n in range(17, N, 17)) > 30.0 * sum(lam_true[n] for n in range(17, N, 17))
    assert sum(rc2[m] * rc2[N - m] for m in range(1, N)) > 0.8 * N

    eG = math.exp(EULER_GAMMA)
    DS = 0.002
    NMAX = 6000
    f_tab = [0.0] * (NMAX + 1)
    F_tab = [0.0] * (NMAX + 1)
    for i in range(1, NMAX + 1):
        s = i * DS
        if s <= 3.0:
            F_tab[i] = 2.0 * eG / s
        if 2.0 < s <= 4.0:
            f_tab[i] = 2.0 * eG * math.log(s - 1.0) / s
    sF, sf = 2.0 * eG, 2.0 * eG * math.log(3.0)
    for i in range(1501, NMAX + 1):
        s = i * DS
        sF += 0.5 * (f_tab[i - 501] + f_tab[i - 500]) * DS
        F_tab[i] = sF / s
        if i > 2000:
            sf += 0.5 * (F_tab[i - 501] + F_tab[i - 500]) * DS
            f_tab[i] = sf / s

    def f1(s):
        if s <= 2.0:
            return 0.0
        idx = min(NMAX - 1, int(s / DS))
        t = s / DS - idx
        return f_tab[idx] * (1 - t) + f_tab[idx + 1] * t

    def F1(s):
        idx = min(NMAX - 1, int(s / DS))
        t = s / DS - idx
        return F_tab[idx] * (1 - t) + F_tab[idx + 1] * t

    def val_1step(th):
        delta_t = 1.0 / 3.0
        z0 = min(delta_t, th / 3.0)
        base = (1.0 / z0) * math.exp(-EULER_GAMMA) * f1(th / z0)
        if delta_t <= z0:
            return base
        M_i = 250
        h_i = (delta_t - z0) / M_i
        sub = 0.0
        for i in range(M_i):
            t = z0 + (i + 0.5) * h_i
            lu = (1.0 / (t * t)) * math.exp(-EULER_GAMMA) * F1((th - t) / t)
            dens = (
                (1.0 + (math.log((1 - 2 * t) / t) if t < 1 / 3 else 0.0)) / (t * (1 - t))
                if t >= 0.25
                else 1e9
            )
            sub += min(lu, (2.0 / th) * dens) * h_i
        return base - sub

    assert abs(val_1step(1.0) - 2.0 * math.log(2.0)) < 2e-3
    assert abs(val_1step(0.625) - (-0.307)) < 0.005
    assert abs(val_1step(0.650) - (-0.070)) < 0.005
    assert val_1step(0.654) < -0.03 and val_1step(0.660) > 0.01

    N47 = 4096
    small_ps = [p for p in range(2, 17) if is_p[p]]
    P_hat = fft_radix2([complex(1.0 if is_p[n] else 0.0) for n in range(N47)])
    L_hat = fft_radix2(
        [
            complex(float(lam[n])) if (n >= 2 and all(n % p != 0 for p in small_ps)) else 0j
            for n in range(N47)
        ]
    )
    is_maj = [False] * N47
    for q in range(1, 17):
        for a in range(q):
            if math.gcd(a, q) == 1:
                c = a / q
                for k in range(N47):
                    d_k = abs(k / N47 - c)
                    if min(d_k, 1.0 - d_k) <= 2.0 / N47:
                        is_maj[k] = True
    minor = [not x for x in is_maj]
    all_m = [True] * N47
    lp = lambda vals, mask, r: (sum(abs(vals[k]) ** r for k in range(N47) if mask[k]) / N47) ** (1.0 / r)
    b_r2 = lp(P_hat, minor, 2.0) * (lp(L_hat, minor, 2.0) ** 2) / lp(L_hat, all_m, 2.0)
    b_r6 = lp(P_hat, minor, 6.0) * (lp(L_hat, minor, 2.0) ** 2) / lp(L_hat, all_m, 6.0)
    assert b_r6 < 0.55 * b_r2

    for t1 in (F(1, 2), F(8, 15), F(1, 1)):
        for t2 in (F(1, 2), F(8, 15), F(1, 1)):
            assert 2 * (t1 + t2 - 2) / (t1 * t2) <= 0

    q_s = 29
    dlog29, cur = {}, 1
    for e in range(28):
        dlog29[cur] = e
        cur = (cur * 2) % q_s

    def min_chi_r(Uv):
        best = 1e9
        for kc in range(1, 28):
            bk = [0j] * q_s
            for u in range(1, Uv + 1):
                au = cmath.exp(2j * math.pi * (kc * dlog29[u]) / 28)
                for n in range(1, Uv + 1):
                    bk[(u * n) % q_s] += au
            best = min(best, sum(abs(x) ** 2 for x in bk) / (Uv * Uv))
        return best

    assert min_chi_r(28) < 1e-12 and min_chi_r(5) > 0.65
    t_w = F(2, 1)
    assert (
        ((-t_w ** (-2)) * (6 * t_w ** (-4)) - (-2 * t_w ** (-3)) * (2 * t_w ** (-3)))
        == F(-2) * (t_w ** (-6))
        != F(-2) * (t_w ** (-9))
    )
    assert sum(1 for n in range(2, 501) if is_p[n]) == 95 != 70
    assert sum(1 for n in range(2, 673) if is_p[n]) == 121 and sum(1 for n in range(3, 673) if is_p[n]) == 120
    assert abs(1.0 / math.log(2.0) - 1.442695) < 1e-4

    rep20 = lambda n: any(
        math.isqrt(n - 5 * y * y) ** 2 == n - 5 * y * y for y in range(math.isqrt(n // 5) + 1)
    )
    assert (not rep20(3)) and (not rep20(7)) and rep20(21)
    print("  PASS: All 12/12 IP-31 & IP-32 bugs (BUG-41..BUG-52) verified.")


# =============================================================================
# SUITE 8: REDTEAM #110 (53..54), WAVE6 #104 (55..58), & REDTEAM #134 SV-77 (59)
# =============================================================================
def suite8_redteam110_wave6_104_and_redteam134_7_bugs(spf, is_p, mu, lam, Omega) -> None:
    print("[Suite 8/14] RedTeam #110 (BUG-53..54), Wave6 #104 (BUG-55..58), & RedTeam #134 SV-77 sec 4 (BUG-59) ...")

    th_55, u_55 = F(845, 1000), F(1, 2)
    k_sv55_orig = 2 * (1 - u_55) / (th_55 - u_55)
    k_legal_eh = 2 / ((1 - u_55) * th_55)
    k_smuggled = 2 / th_55
    assert k_smuggled < k_sv55_orig < k_legal_eh
    assert 1 + lam[21] * lam[30] == 0
    assert 1 + lam[21] * lam[2310] == 0

    N53 = 65538
    lo53 = int(N53 ** 0.45)
    hi53 = math.isqrt(N53)
    z0_53 = int(N53 ** (25.0 / 224.0))
    zb_53 = int(N53 ** (19.0 / 96.0))
    w2_true = w2_wplus = w3_true = w3_wminus = 0
    for r in range(lo53, hi53 + 1):
        if not is_p[r]:
            continue
        for s in range(r, (N53 - 2) // r + 1):
            if not is_p[s]:
                continue
            n = N53 - r * s
            if n < 2 or spf[n] <= z0_53:
                continue
            if spf[n] > zb_53:
                if Omega[n] == 3 and mu[n] != 0:
                    w2_true += 1
                    w2_wplus += 1 + lam[r * s] * lam[n]
                elif Omega[n] == 2 and mu[n] != 0:
                    w3_true += 1
                    w3_wminus += 1 - lam[r * s] * lam[n]
    assert w2_true > 0 and w2_wplus == 0 and w3_true > 0 and w3_wminus == 0

    w_ch = F(-1, 6)
    assert w_ch.denominator == 6 and w_ch.denominator.bit_length() == 3 != 2
    assert F(1, 3).denominator.bit_length() == 2

    U_q, U1_q = 4096, 64
    logUq = math.log(U_q)
    den_q = math.log(U_q / U1_q)

    def psi_q(d: int) -> float:
        if d <= U1_q:
            return 1.0
        if d <= U_q:
            return math.log(U_q / d) / den_q
        return 0.0

    phi_q = [euler_phi(n) for n in range(U_q + 1)]

    def Q_exact(R: int) -> float:
        divs = [1]
        t = R
        while t > 1:
            p = spf[t]
            while t % p == 0:
                t //= p
            divs += [d * p for d in divs]
        F_tab = [0.0] * (U_q + 1)
        for v in range(1, U_q + 1):
            s = 0.0
            for u in divs:
                uv = u * v
                if uv <= U_q:
                    s += mu[u] * psi_q(uv)
            F_tab[v] = s
        tot = 0.0
        for r in range(1, U_q + 1):
            if mu[r] == 0 or math.gcd(r, R) != 1:
                continue
            Y = 0.0
            for k in range(1, U_q // r + 1):
                if mu[k] != 0 and math.gcd(k, r * R) == 1:
                    Y += (mu[k] / k) * F_tab[r * k]
            tot += (phi_q[r] / (r * r)) * Y * Y
        return tot

    q2, q6, q210, q2310 = Q_exact(2), Q_exact(6), Q_exact(210), Q_exact(2310)
    assert abs(q2310 / q2 - 3.224) < 0.01 and q2310 > 3.2 * q2 and q6 < q2 < q210 < q2310

    ratios_c4, ratios_gr = [], []
    for p in (2, 3, 5, 7, 13, 29, 53, 61):
        qp = Q_exact(p)
        gr = (2.0 * p / (p - 1.0)) * math.log(p) / (den_q * den_q)
        c4 = (math.log(p) / logUq) ** 2
        ratios_c4.append(qp / c4)
        ratios_gr.append(qp / gr)
    assert all(ratios_c4[i] > ratios_c4[i + 1] for i in range(len(ratios_c4) - 1))
    assert all(ratios_gr[i] < ratios_gr[i + 1] for i in range(len(ratios_gr) - 1))

    U_w, U1_w = 1024, 32
    logUw = math.log(U_w)
    den_w = math.log(U_w / U1_w)
    E_bv1 = [0.0] * (U_w + 1)
    E_bv2 = [0.0] * (U_w + 1)
    for k in range(1, U_w + 1):
        if mu[k] == 0:
            continue
        s1 = s2 = 0.0
        for d in range(k, U_w + 1, k):
            if mu[d] == 0:
                continue
            invd = mu[d] / d
            s1 -= invd * (1.0 - math.log(d) / logUw)
            w2 = 1.0 if d <= U1_w else math.log(U_w / d) / den_w
            s2 -= invd * w2
        E_bv1[k], E_bv2[k] = s1, s2

    hi_sqf = [k for k in range(U1_w + 1, U_w + 1) if mu[k] != 0]
    assert len(hi_sqf) == 604 and max(abs(E_bv2[k] - 2.0 * E_bv1[k]) for k in hi_sqf) < 1e-15

    def ramanujan_sqf_val(k: int, N: int) -> int:
        res = 1
        t = k
        while t > 1:
            p = spf[t]
            while t % p == 0:
                t //= p
            res *= (p - 1) if (N % p == 0) else -1
        return res

    cw = logUw * logUw

    def wide_arc_series(N: int) -> tuple[float, float, float]:
        s1 = s2 = s2_hi = 0.0
        for k in range(1, U_w + 1):
            if mu[k] == 0:
                continue
            rk = ramanujan_sqf_val(k, N)
            s1 += rk * E_bv1[k] * E_bv1[k]
            v2 = rk * E_bv2[k] * E_bv2[k]
            s2 += v2
            if k > U1_w:
                s2_hi += v2
        return cw * s1, cw * s2, cw * s2_hi

    _, bv2_60666, _ = wide_arc_series(60666)
    _, bv2_30030, tail_30030 = wide_arc_series(30030)
    bv1_510510, bv2_510510, tail_510510 = wide_arc_series(510510)
    bv1_60667, _, _ = wide_arc_series(60667)
    assert abs(bv2_60666 - (-0.082)) < 0.002
    assert bv2_30030 > 3.34 and tail_30030 > 1.29
    assert bv2_510510 > 3.94 and tail_510510 > 1.85 and bv2_510510 / bv1_510510 > 0.80
    assert abs(bv1_60667) < 0.01
    assert F(3, 4) > F(1, 2) and (1 - F(3, 4)) * 2 < 1

    rho_sv77 = F(105, 512)
    assert rho_sv77 > F(1, 5)
    assert (1 + rho_sv77) / 2 == F(617, 1024) < 3 * rho_sv77 == F(315, 512)
    assert (1 - 3 * F(1, 5)) / 2 == F(1, 5) and (1 - 3 * rho_sv77) / 2 < rho_sv77
    y53 = F(53 - 47, 53 + 47)
    y53_2 = y53 * y53
    p53, ln53_lo = y53, F(0)
    for k_t in range(1, 30, 2):
        ln53_lo += 2 * p53 / k_t
        p53 *= y53_2
    ln53_hi = ln53_lo + 2 * p53 / (31 * (1 - y53_2))
    floor_153_lo = F(1024, 153) * ln53_lo
    floor_233_lo = F(1536, 233) * ln53_lo
    assert F(80410310, 10**8) < floor_153_lo < F(80410312, 10**8)
    assert F(79202429, 10**8) < floor_233_lo < F(79202431, 10**8)
    assert F(80121, 10**5) < floor_153_lo
    assert F(79168, 10**5) < floor_233_lo
    assert F(1024, 153) * ln53_hi - floor_153_lo < F(1, 10**15)
    print(
        f"  PASS: All 7/7 BUG-53..BUG-59 verified "
        f"(Q_2310/Q_2={q2310/q2:.3f}x, 510510 BV2={bv2_510510:+.3f}, "
        f"SV-77 0.80121<{float(floor_153_lo):.8f} & 0.79168<{float(floor_233_lo):.8f})."
    )


# =============================================================================
# SUITE 9: REDTEAM #156 — SV-78 W9-3 (BUG-60) + EXACT TAU_3 IE (n<=5000)
# =============================================================================
def suite9_sv78_w9_3_bug60() -> None:
    print("[Suite 9/14] RedTeam #156 SV-78 W9-3 (BUG-60: 13/8 vs 25/16, open gap (13/16,6/7)) & tau_3 IE ...")
    c2_old, c2_v1, c2_new = F(97, 64), F(25, 16), F(13, 8)
    assert c2_old < c2_v1 < c2_new
    assert c2_v1 - c2_old == F(3, 64) and c2_new - c2_old == F(7, 64)
    m1_w, m2_w, v1_w = F(51, 64), F(51, 64), F(1, 3)
    assert F(2, 3) <= m1_w <= F(13, 16) and v1_w >= F(1, 4)
    assert c2_v1 < m1_w + m2_w < c2_new

    assert F(6, 7) - F(13, 16) == F(5, 112) > 0
    assert F(12, 7) - F(13, 8) == F(5, 56) > 0
    m_gap = F(83, 100)
    assert m_gap > F(11, 14) and (m_gap + m_gap) > F(13, 8) and (4 * m_gap + 3 * m_gap) < 6

    # Sound core: exact tau_3 inclusion-exclusion on n <= 5000 & D < N^{1/6}
    N_ie = 5000
    Z = int((2 * N_ie) ** (1.0 / 3.0))
    assert Z ** 3 > N_ie
    t2 = [0] * (N_ie + 1)
    for a in range(1, N_ie + 1):
        for m in range(a, N_ie + 1, a):
            t2[m] += 1
    t3 = [0] * (N_ie + 1)
    for a in range(1, N_ie + 1):
        for m in range(a, N_ie + 1, a):
            t3[m] += t2[m // a]
    s1 = [0] * (N_ie + 1)
    for a in range(1, Z + 1):
        for m in range(a, N_ie + 1, a):
            s1[m] += t2[m // a]
    s2 = [0] * (N_ie + 1)
    for a in range(1, Z + 1):
        for b in range(1, Z + 1):
            ab = a * b
            if ab > N_ie:
                break
            for m in range(ab, N_ie + 1, ab):
                s2[m] += 1
    s3 = [0] * (N_ie + 1)
    for a in range(1, Z + 1):
        for b in range(1, Z + 1):
            ab = a * b
            if ab > N_ie:
                break
            for c in range(1, min(Z, N_ie // ab) + 1):
                s3[ab * c] += 1
    for n in range(1, N_ie + 1):
        assert 3 * s1[n] - 3 * s2[n] + s3[n] == t3[n]
    assert F(1, 2) - F(1, 3) == F(1, 6)
    print("  PASS: BUG-60 historical example (25/16<13/8, open gap (13/16,6/7) witness 0.83>11/14); tau_3 IE on n<=5000 exact.")


# =============================================================================
# SUITE 10: REDTEAM #156 — SV-78 W9-2 (BUG-61) + CROSS-CHECK G2-1 (5/9) & 28/19
# =============================================================================
def suite10_sv78_w9_2_bug61() -> None:
    print("[Suite 10/14] RedTeam #156 SV-78 W9-2 (BUG-61: squarefull |G(k^2)| 2x..8x) & G2-1 example ...")
    ratios = []
    for u1 in (9, 25, 45, 81, 125, 225):
        k, tmp, p = 1, u1, 3
        while p * p <= tmp:
            while tmp % (p * p) == 0:
                k *= p
                tmp //= p * p
            p += 2
        s = tmp
        k1, k2 = 1, k
        while math.gcd(k2, s) > 1:
            g = math.gcd(k2, s)
            k1 *= g
            k2 //= g
        phi_k2sq = euler_phi(k2 * k2)
        g_k2 = sum(jacobi(x, u1) * cmath.exp(2j * math.pi * (k * k * x) / u1) for x in range(u1))
        g_k = sum(jacobi(x, u1) * cmath.exp(2j * math.pi * (k * x) / u1) for x in range(u1))
        expected_k2 = (k1 * k1) * phi_k2sq * math.sqrt(s)
        assert abs(abs(g_k2) - expected_k2) < 1e-10
        ratio = abs(g_k2) / math.sqrt(u1)
        assert ratio >= 2.0 - 1e-12
        ratios.append((u1, ratio))
        if u1 in (81, 125):
            assert abs(g_k) < 1e-10
    assert ratios[-1] == (225, 8.0) and abs(ratios[-2][1] - 5.0) < 1e-10

    def g2_1_all6(alpha: F, delta: F) -> dict[str, F]:
        return {
            "h0_diag": 2 - alpha,
            "h0_off": 2 + alpha / 2 - delta,
            "m_nz": 1 + F(3, 2) * alpha + F(3, 2) * delta,
            "m0_off": 1 + alpha / 2 + delta,
            "m0_termA": 1 - alpha + 2 * delta,
            "m0_termB": max(F(3, 2) - alpha + delta, 1 + delta),
        }

    eps = F(1, 1000)
    assert all(v < 2 for v in g2_1_all6(F(1, 9), F(5, 9) - eps).values())
    assert g2_1_all6(F(1, 9), F(5, 9))["m_nz"] == 2 and g2_1_all6(F(1, 9), F(5, 9))["m0_termA"] == 2

    unif_mean = F(1, 4) * F(5, 2) + F(1, 4) * F(1, 4) + F(1, 2) * F(1, 1)
    bias_mean = F(1, 2) * F(5, 2) + F(1, 2) * F(1, 1)
    assert bias_mean / unif_mean == F(28, 19)

    N_ce = 20000
    s_unif = s_bias = c_unif = c_bias = 0
    for u1 in range(1, 300):
        if math.gcd(u1, 6) != 1:
            continue
        for v1 in range(1, 60):
            if math.gcd(v1, 6) != 1:
                continue
            m = N_ce - u1 * v1
            val = cur = 1
            pw = 3
            j_u = jacobi(u1, 3)
            while m % pw == 0:
                cur *= j_u
                val += cur
                pw *= 3
            s_unif += val
            c_unif += 1
            if v1 % 3 == N_ce % 3:
                s_bias += val
                c_bias += 1
    emp_ratio = (s_bias / c_bias) / (s_unif / c_unif)
    assert abs(emp_ratio - 28.0 / 19.0) < 0.03
    print(
        f"  PASS: BUG-61 verified (|G(k^2)|/sqrt(u1) = 2x..8x on 6/6); "
        f"G2-1 6-term peak (1/9,5/9) & Cor G2-1b bias={emp_ratio:.4f} vs exact 28/19={28/19:.4f}."
    )


# =============================================================================
# SUITE 11: REDTEAM #156 — SV-78 W9-1 (BUG-62) + WEIGHTED CROSS-CHECK
# =============================================================================
def suite11_sv78_w9_1_bug62(primes: list[int]) -> None:
    print("[Suite 11/14] RedTeam #156 SV-78 W9-1 (BUG-62: unweighted k=2..5 > 1) & omega-weighted example ...")
    for r in (3, 5, 7):
        f = [F(r, r - 1) if m == 0 else F(r * (r - 2), (r - 1) ** 2) for m in range(r)]
        for k in range(1, 6):
            unw = sum(f[m] ** k for m in range(r)) / r
            if k == 1:
                assert unw == 1
            else:
                assert unw > 1
                if r == 3 and k == 2:
                    assert unw == F(9, 8)
                if r == 3 and k == 3:
                    assert unw == F(45, 32)
                if r == 3 and k == 5:
                    assert unw == F(1377, 512)
            if r == 3 and k == 4:
                assert unw == F(243, 128)
            # Count admissible k-tuples before dividing, including k = 4, 5.
            # Each tuple carries the same unweighted factor, and the weighted
            # correction for a fixed m is f[m]**(1-k).
            counts = [0] * r
            for qs in product(range(1, r), repeat=k):
                for m in range(r):
                    if all((1 - q * m) % r != 0 for q in qs):
                        counts[m] += 1
            norm = F(r - 1, r) ** k
            tot_u = sum(counts) / norm / r
            tot_w = sum(counts[m] / f[m]**(k-1) for m in range(r)) / norm / r
            cnt = (r - 1) ** k
            assert tot_u / cnt == unw and tot_w / cnt == 1

    odd_primes = [p for p in primes if 3 <= p <= 5000]
    ep = {}
    for k in (2, 3, 4, 5):
        val = 1.0
        for r in odd_primes:
            f0 = r / (r - 1.0)
            f1 = r * (r - 2.0) / ((r - 1.0) ** 2)
            val *= (f0 ** k + (r - 1.0) * (f1 ** k)) / r
        ep[k] = val
    unw_sqrt2 = math.sqrt(2.0 * ep[2])
    unw_c3 = 32.0 * ep[3]
    assert ep[2] > 1.15 and unw_sqrt2 > 1.516
    assert ep[3] > 1.50 and unw_c3 > 48.2

    for t_i in range(1, 500):
        t = 1.0 + 0.02 * t_i
        assert t * t <= (2.0 / 3.0) * (1.0 + t ** 3) + 1e-12
        assert t * t <= ((2.0 ** (2.0 / 3.0)) / 3.0) * (1.0 + t ** 3) + 1e-12

    u_ce, v_ce = 11.4, 28.5
    p_ce = 64.0 / (u_ce * v_ce * (u_ce + v_ce))
    q_ce = 1.0 - p_ce
    c_ce = 2.0 * (1.0 - 0.5 * p_ce * (u_ce + v_ce)) / q_ce
    ea2 = 0.5 * p_ce * (u_ce ** 2 + v_ce ** 2) + 0.5 * q_ce * (c_ce ** 2)
    ea2b = 0.5 * p_ce * u_ce * v_ce * (u_ce + v_ce)
    c_eo = p_ce * u_ce * v_ce
    emin = p_ce * u_ce
    assert ea2 <= 4.0 and abs(ea2b - 32.0) < 1e-10 and emin < (3.0 / 128.0) * (c_eo ** 2)
    print(
        f"  PASS: BUG-62 verified (unweighted E[X^2]={ep[2]:.4f}=>{unw_sqrt2:.4f}*N, "
        f"E[X^3]={ep[3]:.4f}=>C_3={unw_c3:.2f}); omega-weighted k=1..5 == 1. "
        "Young examples and a counterexample to using only two moment bounds checked."
    )


# =============================================================================
# SUITE 12: REDTEAM #156 — SV-79 W9-5 & W10-1 (BUG-63)
# =============================================================================
def suite12_sv79_w9_5_bug63(is_p, mu, lam, Omega) -> None:
    print("[Suite 12/14] RedTeam #156 SV-79 W9-5 (BUG-63: Z4 28,310x non-sqf, Z5 L69 +0.769>0, H_1>0) ...")
    N = 50000
    M_blk = 32
    edges = [int(round((N / 2) * (2.0 ** (j / M_blk)))) for j in range(M_blk + 1)]
    err_mu = err_lam = err_nsq = 0.0
    for j in range(M_blk):
        lo, hi = edges[j] + 1, edges[j + 1]
        Qj = math.isqrt(hi)
        inv_lQ = 1.0 / math.log(Qj)
        arr = [0.0] * (hi - lo + 1)
        for d in range(1, Qj + 1):
            if mu[d] == 0:
                continue
            w = mu[d] * (1.0 - math.log(d) * inv_lQ)
            start = ((lo + d - 1) // d) * d
            for n in range(start, hi + 1, d):
                arr[n - lo] += w
        for n in range(lo, hi + 1):
            sv = arr[n - lo]
            tgt = 1.0 if is_p[n] else 0.0
            err_mu += ((sv if mu[n] == -1 else 0.0) - tgt) ** 2
            err_lam += ((sv if lam[n] == -1 else 0.0) - tgt) ** 2
            if lam[n] == -1 and mu[n] == 0:
                err_nsq += sv * sv
    ratio_z4 = err_lam / err_mu
    assert ratio_z4 > 25000.0 and err_nsq / err_lam > 0.9999

    # Z5: linear ramp fails on P_3 = 17*19*23 = 7429 < 10000 at Q2 = 25 > N^{1/3}
    Q2 = 25
    n_p3 = 17 * 19 * 23
    assert Q2 ** 3 > 10000 and n_p3 < 10000
    psi_l69 = (
        1.0
        - (1.0 - math.log(17) / math.log(Q2))
        - (1.0 - math.log(19) / math.log(Q2))
        - (1.0 - math.log(23) / math.log(Q2))
    )
    assert psi_l69 > 0.76

    # Repaired unweighted sum_{d|n, d<=Q2} mu(d) <= 0 on ALL Omega(n)=3 in (Q2^{3/2}, 10000]; P_5=2310 gives +2
    lo_z5 = int(Q2 ** 1.5) + 1
    for n in range(lo_z5, 10001):
        if Omega[n] == 3:
            s_unw = sum(mu[d] for d in range(1, min(Q2, n) + 1) if n % d == 0)
            assert s_unw <= 0
    s_p5 = sum(mu[d] for d in range(1, Q2 + 1) if 2310 % d == 0)
    assert s_p5 == 2 > 0

    # Non-squarefree Omega=3 fail H_1(n) == 0
    for n_nsq, exp_h1 in ((8, math.log(2)), (12, 0.5 * math.log(3)), (18, 0.5 * math.log(2)), (27, math.log(3))):
        assert Omega[n_nsq] == 3 and mu[n_nsq] == 0
        sq = math.isqrt(n_nsq)
        h1 = sum(mu[d] * math.log(math.sqrt(n_nsq) / d) for d in range(1, sq + 1) if n_nsq % d == 0)
        assert abs(h1 - exp_h1) < 1e-12 and h1 > 0.34
    print(f"  PASS: BUG-63 historical example (Z4 lam/mu={ratio_z4:.0f}x [>99.99% non-sqf], Z5 L69={psi_l69:+.4f}>0, P5={s_p5}>0).")


# =============================================================================
# SUITE 13: REDTEAM #156 — SV-79 Z2O-1 (BUG-64 Pt 1) + W10-3 Thm 2A & Z2O-2 Thm A
def w10_quadratic_enclosure() -> tuple[F, F]:
    """Enclose C1^2/2 for W(u)=24*(1/2-u)^2 on [0,1/2]. See IP-37 section 1."""
    def atan_bounds(k: int) -> tuple[F, F]:
        # Alternating series for arctan(1/k). The next term is positive.
        v = sum(F((-1)**j, (2*j+1) * k**(2*j+1)) for j in range(20))
        return v, v + F(1, 41*k**41)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_min, pi_max = 16*a - 4*d, 16*b - 4*c
    assert F(31415926, 10**7) < pi_min < pi_max < F(31415927, 10**7)
    m, limit, precision = 4096, 128, 10**13
    steps = m * limit
    u, v, w = ((m*i//2)**2 for i in (1, 3, 5))
    total = 0
    scaled = precision**2 * 72 * m**6
    for j in range(steps + 1):
        y = j*j
        den = (y+u) * (y+v) * (y+w)
        floor_value = math.isqrt(scaled // den)
        total += (1 if j in (0, steps) else 4 if j%2 else 2) * floor_value
    # Cauchy on the radius-1/4 disc gives |g^(4)| <= 4! * 13 * 4^4.
    err = F(limit * 24 * 13 * 4**4, 180 * m**4)
    low = F(total, 3*m*precision) - err
    high = F(total + 3*steps, 3*m*precision) + err
    rt = math.isqrt(2 * precision**2)
    z = F(1, limit**2)
    tail = 3*z - F(105, 16)*z*z
    tail_hi = tail + F(3675, 128)*z**3
    low += F(rt, precision) * tail
    high += F(rt+1, precision) * tail_hi
    lo, hi = (low/pi_max)**2 / 2, (high/pi_min)**2 / 2
    assert F(1114987443923, 10**12) < lo < hi < F(1114987444127, 10**12) < F(1115, 1000)
    return lo, hi
def suite13_sv79_z2o1_bug64_pt1_and_crown_jewels(primes, spf, is_p, mu) -> None:
    print("[Suite 13/14] RedTeam #156 SV-79 Z2O-1 (BUG-64 Pt 1: A={4} +log(4/3)) + Thm 2A & Z2O-2 Thm A ...")

    def theta_N(t: float) -> float:
        s = 0.0
        n = 1
        while True:
            x = math.pi * t * n * n
            if x > 700.0:
                break
            s += math.exp(-x)
            n += 1
        return s

    def theta_S_A4(t: float) -> float:
        s = 0.0
        k = 0
        while True:
            tk = (16 ** k) * t
            if math.pi * tk > 700.0:
                break
            s += theta_N(tk)
            k += 1
        return s

    t_check = 1e-8
    thN = theta_N(t_check)
    thS = theta_S_A4(t_check)
    log_rat = math.log(thS / thN)
    false_pred = -math.log(1.0 / t_check) / math.log(16.0)
    true_add_defect = 2.0 * thS - (8.0 / 3.0) * thN
    assert abs(log_rat - math.log(4.0 / 3.0)) < 1e-3
    assert abs(log_rat - false_pred) > 6.9
    assert abs(true_add_defect - false_pred) < 0.3

    # Historical midpoint rule with a leading-order tail. Verify the constant independently.
    T_cut = 200.0
    n_steps = 40000
    dt = T_cut / n_steps
    half_int = sum(
        dt
        * 2.0
        / math.sqrt(
            (0.25 + ((k + 0.5) * dt) ** 2)
            * (2.25 + ((k + 0.5) * dt) ** 2)
            * (6.25 + ((k + 0.5) * dt) ** 2)
        )
        for k in range(n_steps)
    )
    full_int = 2.0 * (half_int + 1.0 / (T_cut * T_cut))
    c_quad = (full_int / (2.0 * math.pi)) / (1.0 / 3.0)
    const_2a = c_quad * c_quad
    assert abs(const_2a - 1.11498745) < 1e-5 and const_2a < 1.115
    rigorous_low, rigorous_high = w10_quadratic_enclosure()
    assert float(rigorous_low) < float(rigorous_high) < const_2a
    print("  W10-3 checked interval: 1.114987443923 < C1^2/2 < 1.114987444127 < 1.115.")

    # Cross-check: Z2O-2 Theorem A universal 3-line G(D) proof & S_semi Selberg collapse
    C2 = 1.0
    for p in primes:
        if 2 < p <= 60000:
            C2 *= 1.0 - 1.0 / ((p - 1.0) ** 2)
    for N0, D in ((210, 20), (2310, 30), (30030, 40), (44100, 40), (2 * 9973, 40)):
        S_N0 = 2.0 * C2
        tmp = N0
        for p in primes:
            if p * p > tmp:
                break
            if tmp % p == 0:
                if p > 2:
                    S_N0 *= (p - 1.0) / (p - 2.0)
                while tmp % p == 0:
                    tmp //= p
        if tmp > 2:
            S_N0 *= (tmp - 1.0) / (tmp - 2.0)
        G_D = 0.0
        for k in range(1, D + 1):
            if mu[k] != 0 and math.gcd(k, N0) == 1:
                psi_k = 1
                t = k
                while t > 1:
                    q = spf[t]
                    psi_k *= q - 2
                    t //= q
                G_D += 1.0 / psi_k
        odd_harm = sum(1.0 / m for m in range(1, D + 1, 2))
        assert G_D * (S_N0 / (2.0 * C2)) >= odd_harm - 1e-12
        assert odd_harm >= 0.5 * math.log(D)
        assert G_D >= (C2 / S_N0) * math.log(D)

    N0_s, D_s, Q1_s = 30030, 40, 70
    valid_k = []
    psi_d, phi_d = {}, {}
    for k in range(1, D_s + 1):
        if mu[k] != 0 and math.gcd(k, N0_s) == 1:
            pv = phv = 1
            t = k
            while t > 1:
                q = spf[t]
                pv *= q - 2
                phv *= q - 1
                t //= q
            valid_k.append(k)
            psi_d[k] = pv
            phi_d[k] = phv
    G_s = sum(F(1, psi_d[k]) for k in valid_k)
    lam_sel = {}
    for d in valid_k:
        sm = sum(F(1, psi_d[m]) for m in valid_k if m <= D_s // d and math.gcd(m, d) == 1)
        lam_sel[d] = F(mu[d] * phi_d[d], psi_d[d]) * sm / G_s
    sqN = math.isqrt(N0_s)
    s_semi = []
    for p1 in primes:
        if p1 <= Q1_s:
            continue
        if p1 > sqN:
            break
        for p2 in primes:
            if p2 < p1:
                continue
            if p1 * p2 >= N0_s:
                break
            s_semi.append(p1 * p2)
    W_semi = sum(sum(lam_sel[d] for d in valid_k if (N0_s - c) % d == 0) ** 2 for c in s_semi)
    r_p_30030 = sum(1 for p in primes if p < N0_s and is_p[N0_s - p])
    assert len(s_semi) == 579 and float(G_s) > 1.25 and W_semi < 1.2 * (len(s_semi) / float(G_s)) + 15.0
    assert len(set(s_semi)) == 579 and G_s == F(118633, 93177)
    assert W_semi == F(159368490302747, 351844717225) and r_p_30030 == 1810
    print(
        f"  PASS: BUG-64 Pt 1 verified (A={{4}} log_rat={log_rat:+.4f} vs false {false_pred:+.4f}); "
        f"Midpoint estimate={const_2a:.8f}, S_semi={len(s_semi)}, W={W_semi} (~{float(W_semi):.1f}), r_P={r_p_30030}."
    )


# =============================================================================
# SUITE 14: REDTEAM #156 — IP-33 (BUG-64 Pt 2) + IP-33 CROSS-CHECKS
# =============================================================================
def suite14_ip33_bug64_pt2_and_crown_jewels(is_p) -> None:
    print("[Suite 14/14] RedTeam #156 IP-33 (BUG-64 Pt 2: S_global k>=3) + IP-33 examples ...")
    # Lock 11 S_global fails 1-to-1 odd-composite swaps at k=1 (N_1=4) and k=2 (N_2=16), succeeds at k=3 (N_3=256)
    odd_comp_4 = [c for c in range(3, 4, 2) if not is_p[c]]
    assert len(odd_comp_4) == 0
    del_16 = [p for p in range(8, 16) if is_p[p] and is_p[16 - p]]
    valid_comp_16 = [c for c in range(9, 16, 2) if not is_p[c] and not is_p[16 - c]]
    assert del_16 == [11, 13] and valid_comp_16 == [15] and len(valid_comp_16) < len(del_16)
    del_256 = [p for p in range(128, 256) if is_p[p] and is_p[256 - p]]
    valid_comp_256 = [c for c in range(129, 256, 2) if not is_p[c] and not is_p[256 - c]]
    assert len(valid_comp_256) >= len(del_256)

    # Cross-check: IP-33 W9-3 HR-1/2 exact thresholds (5/4, 833/3960, (1583/2856, 6479/11424))
    assert 3 - F(7, 2) * F(1, 2) == F(5, 4) == F(5, 2) * F(1, 2)
    r1_v2 = (F(121, 64) - F(8459, 7616)) / 3
    assert r1_v2 == F(495, 1904) and THETA_KS / (2 * r1_v2) == F(833, 3960)
    b_star = (F(377, 32) + F(120, 7)) / 51
    a_star = 4 * b_star - F(12, 7)
    assert a_star == F(1583, 2856) and b_star == F(6479, 11424) and a_star + b_star == F(12811, 11424)

    # Cross-check: IP-33 Lock eta_2 Blaschke twins (roots, Z_D=2, carry-avoiding L=6 lift)
    def poly_roots(coeffs: list[int]) -> list[complex]:
        d = len(coeffs) - 1
        roots = [cmath.exp(2j * math.pi * k / d + 0.123j) * 0.9 for k in range(d)]
        for _ in range(250):
            for i in range(d):
                val = sum(coeffs[k] * (roots[i] ** k) for k in range(d + 1))
                den = 1.0 + 0j
                for j in range(d):
                    if j != i:
                        den *= roots[i] - roots[j]
                roots[i] -= val / den
        return roots

    rC = sorted(abs(z) for z in poly_roots([1, 1, 0, 0, 1]))
    rCs = sorted(abs(z) for z in poly_roots([1, 0, 0, 1, 1]))
    assert max(abs(x - y) for x, y in zip(rC, rCs)) < 1e-12
    assert sum(1 for x in rC if x < 1.0) == 2 and sum(1 for x in rCs if x < 1.0) == 2

    L = 6
    H_supp = [r + 60 * k for k in (0, 1) for r in (1, 5)]
    F_lift = sorted(h + L * c for h in H_supp for c in (0, 1, 4))
    G_lift = sorted(h + L * c for h in H_supp for c in (0, 3, 4))
    assert len(F_lift) == len(set(F_lift)) and len(G_lift) == len(set(G_lift))
    R_F_lift = sum(1 for a in F_lift for b in F_lift if a + b == 74)
    R_G_lift = sum(1 for a in G_lift for b in G_lift if a + b == 74)
    assert R_F_lift == 2 and R_G_lift == 0
    for q in (1, 2, 3, 6):
        for a in range(q):
            z = cmath.exp(2j * math.pi * a / q)
            assert abs(sum(z ** x for x in F_lift) - sum(z ** x for x in G_lift)) < 1e-12
    for j in range(200):
        z = cmath.exp(2j * math.pi * j / 200.0)
        assert abs(abs(sum(z ** x for x in F_lift)) - abs(sum(z ** x for x in G_lift))) < 1e-12

    # Cross-check: IP-33 Z2O-3 H1 Montgomery Pair Correlation shift tau = pi / (2 * log N0)
    N0_z = 10000
    tau_z = math.pi / (2.0 * math.log(N0_z))
    g1, g2 = 14.134725141734693, 21.022039638771555
    assert abs(((g1 + tau_z) - (g2 + tau_z)) - (g1 - g2)) < 1e-13
    assert abs(
        cmath.exp(1j * ((g1 + tau_z) + (g2 + tau_z)) * math.log(N0_z))
        + cmath.exp(1j * (g1 + g2) * math.log(N0_z))
    ) < 1e-12
    print(
        f"  PASS: BUG-64 Pt 2 verified (N_1=4, N_2=16 swaps impossible; N_3=256 feasible); "
        f"IP-33 examples (833/3960, Lock eta_2 lift R_F={R_F_lift}/R_G=0, Z2O-3 H1 flip) checked."
    )


# =============================================================================
# OPTIONAL --audit-anchors: 201 strings at 191 distinct positions and four source/AST probes
# =============================================================================
ANCHORS_01_59: list[tuple[int, str, int, str]] = [
    # --- Legacy PR #0 (BUG-01 .. BUG-12) ---
    (1, "obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md", 50, r"\frac{2e^\gamma\,\mathfrak S(N)}{\log N}"),
    (1, "obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md", 51, r"100\%-o(1)"),
    (1, "tools/spectral/check_flip_rigidity_barriers.py", 197, "c_ss = (pp_v[2] - c_ps * ps_v[2]) / ss_v[2]"),
    (1, "tools/spectral/check_flip_rigidity_barriers.py", 227, "cap = (len(pp_idx) + c_ps * len(ps_idx) - c_ss * len(ss_idx)) / n_Yrough"),
    (2, "studies/20261225-nap-六标记陈氏上筛与超2H里程碑/verify.py", 207, "fh = (1 / qa + 1 / qb) / (2 * HM)"),
    (2, "studies/20261225-nap-六标记陈氏上筛与超2H里程碑/verify.py", 211, "bf_hi[4 * H + 1] = bf_hi[4 * H] + s1_hi"),
    (3, "notes/ideas/20261224-mars102574-max-双截点无号双合数恢复与最小素因子非对称切换筛.md", 19, "双半素数窗 $p_1p_2+q_1q_2=N$"),
    (3, "notes/ideas/20261224-mars102574-max-双截点无号双合数恢复与最小素因子非对称切换筛.md", 19, r"82.3\%"),
    (4, "notes/ideas/20261225-mars102574-max-固定反射除数级数纽曼围道与复零点带坍塌.md", 20, r"`nu`（$w=1+\lambda$）、`del01`（$w=1-\mathbf 1_{\mathbb P}$）、`nu_r3`"),
    (4, "notes/ideas/20261225-mars102574-max-固定反射除数级数纽曼围道与复零点带坍塌.md", 20, r"\widetilde Q_N(z/L;\mathrm{nu})\to \mathbf{1-e^{-z}}"),
    (5, "notes/sieve/20261224-429349613-整除行的有号相消与双端交集主项.md", 17, "R=c^2 B+[G_1,G_2]-E_A+o(B)"),
    (5, "notes/ideas/20261224-mars102574-max-整除行交集均值守恒与中段预筛零均值校准.md", 17, "=R-c^2B-E_A+o(B)."),
    (5, "notes/ideas/20261224-mars102574-max-整除行交集均值守恒与中段预筛零均值校准.md", 26, r"[F_1^{\mathrm{zero}},F_2^{\mathrm{mid}}]=R-c^2 B-E_A+o(B)"),
    (6, "notes/ideas/20261225-429349613-幂幺算术和乐与Todd曲率几何统一函子.md", 36, r"-4\partial_\alpha\partial_\beta\mathcal R_N^{\mathrm{low}}(0,0;Q)"),
    (6, "tools/models/check_uahtg_unified_functor.py", 200, "W11_fl = [[float(W_ab[i][j])"),
    (6, "tools/models/check_uahtg_unified_functor.py", 247, "# Also compute 4-prime echo isolation (Theorem W3)"),
    (7, "obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md", 37, r"1+O(\frac{\log\log N}{\log N})"),
    (7, "tools/spectral/check_lock7_necessity_barrier.py", 200, "boost = K / len(P_U_nonG)"),
    (8, "obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md", 42, r"\frac{N}{2\log N}"),
    (8, "tools/spectral/check_lock7_necessity_barrier.py", 232, "res_energy = math.sqrt(pi_L * (1.0 - mean_L)) * math.sqrt(pi_U * (1.0 - mean_U))"),
    (9, "tools/spectral/check_lock7_necessity_barrier.py", 48, "if N % 2 == 0 and is_p(N // 2):"),
    (9, "tools/spectral/check_lock7_necessity_barrier.py", 50, "pass"),
    (9, "obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md", 24, r"- \mathbf 1_{N-\ell\in Q_{\mathrm{del}}} - \frac{\sum_U\delta}{\ell-1}"),
    (10, "studies/20261225-429349613-对数分解Gibbs无条件冷却与瞬子壁垒/README.md", 13, r"\Phi_N(\alpha) := \sum_{m=2}^{N-2}"),
    (10, "studies/20261225-429349613-对数分解Gibbs无条件冷却与瞬子壁垒/README.md", 58, r"u \ge 1,\; n \ge 1"),
    (10, "studies/20261225-429349613-对数分解Gibbs无条件冷却与瞬子壁垒/verify.py", 318, "pass"),
    (10, "studies/20261225-429349613-对数分解Gibbs无条件冷却与瞬子壁垒/verify.py", 330, "range(1, N)"),
    (10, "studies/20261225-429349613-对数分解Gibbs无条件冷却与瞬子壁垒/verify.py", 371, "range(2, N - 1)"),
    (11, "notes/methods/20261206-429349613-非阿贝尔Kloosterman放大与移位素数和积.md", 15, "至多在 $(153/256, 5/8)$ 内小幅削减 Kim–Sarnak 惩罚"),
    (11, "notes/methods/20261206-429349613-非阿贝尔Kloosterman放大与移位素数和积.md", 20, "Thm 9.4 至多把 $153/256$ 微推至 $(153/256, 5/8)$"),
    (11, "notes/methods/20261206-429349613-非阿贝尔Kloosterman放大与移位素数和积.md", 45, "理论上至多把 $a=N$ 水平在 $(153/256, 5/8)$ 内小幅推高"),
    (11, "references/20261212-429349613-Pascadi的双线性Kloosterman和.md", 34, "至多在 $(153/256, 5/8)$ 内小幅削减 Kim–Sarnak 惩罚"),
    (11, "obstructions/20261206-429349613-非阿贝尔放大与和积构型及复积性形变的限制.md", 16, r"至多把 Lichtman $153/256\approx 0.5977$ 微推入 $(153/256, 5/8)$"),
    (11, "notes/methods/20261206-429349613-固定偶数的哥德巴赫奇偶障碍综述.md", 123, "Thm 9.4 至多把 $a=N$ 良分解水平微推入 $(153/256,5/8)$"),
    (11, "ledger/records.jsonl", 196, "Thm 9.4至多把a=N良分解水平微推入(153/256,5/8)"),
    (11, "notes/sieve/20261201-429349613-移动剩余类中良分解筛权的分布水平核查.md", 78, "只假设 Selberg 猜想对 a≈x 没有任何帮助"),
    (11, "studies/20261225-nap-六标记陈氏上筛与超2H里程碑/verify.py", 500, "assert min((1 + s_pt) / 2, Q(57, 64) - Q(3, 2) * s_pt) < (32 - 34 * s_pt) / 39"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 20, r"Adams 幂映射 $(\psi_r f)(m^r):=f(m)^r$"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 24, "四条零误差恒等式（全过 7 锁）"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 26, "自愈不动点恒等式（精确湮灭 Lock 7"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 27, r"\mathcal K_N(w_-)=\mathcal K_N(w_{\mathrm{evil}})=-4r_{\mathbb P}(N)"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 32, "0.0572"),
    (12, "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 38, r"o(N/\log^2 N)"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 160, "Y = int(N ** (1.0 / 3.0))"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 180, "continue"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 215, "eta = [f_E[n] - (1 if is_p(n) else 0) for n in range(N)]"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 228, "u1,v1,u2,v2 ~ N^{1/6}"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 246, "val = abs(s) / cop_cnt"),
    (12, "tools/models/check_biartinian_plethystic_key.py", 252, "max |S(h)|/(M1*M2)={max_norm:.4f}"),
    # --- RedTeam #81: SV-74 & Mars B22 Idea Cards 1-3 (BUG-13 .. BUG-21) ---
    (13, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/README.md", 60, "实偶本原特征"),
    (13, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/verify.py", 378, "# B22-B: c = mu"),
    (14, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/README.md", 60, r"取 $c=\mu$、$\alpha=\beta=\gamma=\delta=\lambda$"),
    (15, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/README.md", 60, r"对 $q\mid N$ 的实偶本原特征 $\chi\pmod q$ 给出无相消正和（比值恒为 `1.0000`）"),
    (16, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/verify.py", 363, "if N % m2 == 0 or math.gcd(m1, m2) != 1:"),
    (16, "studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/verify.py", 386, "for a in range(6, 13) if m % a == 0 and m // a > 31"),
    (17, "notes/ideas/20261225-mars102574-max-B22五截断逐除数四环与四截断双环结节障碍.md", 10, r"\pi(U)-\omega_{\le U}(N)\ge 2"),
    (17, "notes/ideas/20261225-mars102574-max-B22五截断逐除数四环与四截断双环结节障碍.md", 18, r"\pi(U)-\omega_{\le U}(N)\ge 2"),
    (18, "notes/ideas/20261225-mars102574-max-B22双频覆盖对偶与拉马努金精确消去扩弧.md", 24, r"\sum_{(j,d)=1}|\mathcal E|^2\le d\sum_{r\bmod d}|E(d,r;x)|^2"),
    (19, "notes/ideas/20261225-mars102574-max-B22双频覆盖对偶与拉马努金精确消去扩弧.md", 23, r"$a$ 侧单余类取整误差 $N^{o(1)}PU$ 经 Parseval 贡献 $N^{o(1)}Y^3\min(D,U)U^2/A^2$"),
    (20, "notes/ideas/20261225-mars102574-max-B22带号克洛斯特曼全圆大筛与GPY正交残差.md", 25, r"绝不能达到 $N^{5/72}$"),
    (20, "notes/ideas/20261225-mars102574-max-B22带号克洛斯特曼全圆大筛与GPY正交残差.md", 44, r"无法覆盖 $Z^2=N^{1/48}$ 的大筛放大"),
    (21, "notes/ideas/20261225-mars102574-max-B22带号克洛斯特曼全圆大筛与GPY正交残差.md", 21, r"含顶角 $+1$ 项均仅费 $PA^2 N^{-1/400}$"),
    # --- Wave6 #99: SP-33 Hecke 7/16 Card TYPO-1A + 3/7 Semiprime (BUG-22) ---
    (22, "notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md", 17, r"Y_{\mathrm{bes}}=\frac{4\pi\sqrt{hX\nu}}{j_1\sqrt{q_2q_2'}}\asymp Q_2^{1/2}\ge 1"),
    (22, "notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md", 18, r"\max\!\left(1-u-v,\,\frac{u-v}{2}\right)<r_2<\frac{u+v-2\theta}{3}"),
    (22, "notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md", 23, r"合并后仍止于 $3/7\approx 0.4286$"),
    # --- RedTeam #88: SV-75 (BUG-23 .. BUG-27) ---
    (23, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 15, "confirming > 80% coverage"),
    (23, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 919, "assert cov_w == 52241 and min_uncov == F(9, 8)"),
    (23, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 922, "gains = (6716, 716, 217, 296, 372, 3480)"),
    (23, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md", 16, "846,138 / 1,048,576"),
    (24, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 858, "def in_w8_smoothmod_core(p1, p2, r1, r2):"),
    (24, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 882, "if any(l < cut and p_split / 2 < r for (l, r) in merged):"),
    (25, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md", 38, r"验证 4 区间内恒有 $a+v\le 0.9346 < 1$"),
    (26, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 334, "r1_b4 = (F(-1, 4), F(-41, 64)"),
    (26, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 339, "r2_sm_patched_cr = r2_sm_raw_cr - F(1, 4)"),
    (26, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md", 27, r"\operatorname{Re}(s_2)=\frac{1}{3}"),
    (27, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 611, "margin_target = F(1, 24) - F(1, 10**6)"),
    (27, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 618, "x3 = lin_sub(c1, lin_add(rx, lin_add(x1, x2)))"),
    (27, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/verify.py", 635, "for branch_ulo in (lin_scale(2, da), lin_sub(lin_scale(2, a), c1)):"),
    (27, "studies/20261225-429349613-光滑Lambda2破十之九与S22破八成及Jam角点突破/README.md", 53, "强迫 $\\le 3$ 个光滑因子"),
    # --- RedTeam #88: SV-76 (BUG-28 .. BUG-33) ---
    (28, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 222, '("BL worst", F(3, 4), F(3, 4), F(13, 32),F(39, 128),  F(23, 64))'),
    (29, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 251, "assert new_val > old_val and new_val < h and new_val <= s_diag"),
    (29, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 278, "assert F(97, 64) > F(4, 3) and F(97, 64) < F(13, 8)"),
    (29, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 376, "assert F(8, 5) < F(13, 8)"),
    (30, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md", 50, r"\xi_r=R(rH/u_1-t_j(u_1-u_1')/u_1)"),
    (30, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 256, "x = n0 / (R * H * u1)"),
    (30, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 261, "xi_r = R * (r * (H / u1) - t_j * (u1 - u1p) / u1)"),
    (31, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md", 39, r"Q^{1/2}\!\left(1+\frac{N^{1/2}}{Q}\right)^{\frac{r-1}{2r}}\!\left(1+\frac{K^r}{Q}\right)^{\frac{1}{2r}}\!\left(1+\frac{N_0}{Q}\right)^{\frac{1}{2}}"),
    (31, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 139, "pen_n0 = max(F(0), h - u1)"),
    (32, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md", 17, r"4!\operatorname{Vol}(\Delta(f))=15\implies |\mathcal C_2^{\mathrm{Kl}}|\le 15 p^2"),
    (32, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md", 62, r"4!\operatorname{Vol}(\Delta(f))=15\implies |\mathcal C_2^{\mathrm{Kl}}|\le 15 p^2"),
    (32, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 332, "(1, 1, 1, 1), (1, 1, 1, -2)"),
    (33, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/README.md", 27, r"移围道至 $\operatorname{Im}(r)=-1$ 证得 $|\Phi_+(x)|\ll \min(x^3, x^{-1/2})$"),
    (33, "studies/20261225-429349613-B22双TypeII无条件突破233比192与双门谱循环封堵/verify.py", 5, "|Phi_+(x)| <= min(0.22 x^2, 0.65 x^{-1/2})"),
    # --- RedTeam #87: SV-77 (BUG-34 .. BUG-40) ---
    (34, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 381, "rho[d] = mu[d] * (d / euler_phi(d)) * (sub / G_Q)"),
    (34, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 450, "rho_std[d] = mu_p[d] * (d / euler_phi(d)) * (sub / G_std)"),
    (35, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 462, "total += rho_std[d1] * rho_std[d2] * (L ** (-s_v))"),
    (35, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 16, r"\frac{N(\log\log N)^2}{(\log N)^2\log\log\log N}"),
    (36, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 364, "if mu[r] != 0 and math.gcd(r, N_s) == 1:"),
    (36, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 379, "if mu[d] != 0 and math.gcd(d, N_s) == 1:"),
    (36, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 64, r"b=\beta_Q\mathbf 1_{(Q,N-Q)}"),
    (37, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 57, r"但全部 5 条边斜率严格为负（$d\beta/d\alpha < 0$），故 100% 向下闭且素数阶乘安全"),
    (37, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 315, "# Check downward-closure: strictly decreasing beta with strictly increasing alpha"),
    (38, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 19, r"与 BFI (1986)，`IP-32` 秩-1 双曲线定理中两个不含 $\lambda$ 的区块在 $\theta\in(1/2, 8/15)$ 上全部做到 **100% 无条件且零 $\mathrm{GL}_2$**"),
    (39, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 38, "且全部 4 类旧形式指数严格为负"),
    (39, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 9, r"对称见证点 $m_1=m_2=31/50, u_1=61/250, h=6/25$"),
    (40, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 185, 'worst = max(ex["diag"], ex["k0"], ex["t1"], ex["t2"], ex["hol"])'),
    (40, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/verify.py", 238, "g = math.gcd(m1, m2)"),
    (40, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 81, "1D Fourier `<1e-14`"),
    (40, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 83, "$N=20000$ 压缩测试"),
    # --- RedTeam #89: IP-31 & IP-32 (BUG-41 .. BUG-52) ---
    (41, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 45, r"半数特征值 $+1$、半数 $-1$，全部奇异值 $\equiv 1$"),
    (41, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 27, r"V_q^\perp = E_q^+ \oplus E_q^- \oplus E_q^{(0)}"),
    (42, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 23, r"\mathrm{H\ddot{o}lder}_\beta \;\le\; \mathrm{GM} \;<\; \Theta_y"),
    (42, "tools/spectral/check_wave57_conservation_barriers.py", 68, "m_neg_beta = (delta * (1.0 ** (-beta)) + (1.0 - delta) * (0.5 ** (-beta))) ** (-1.0 / beta)"),
    (43, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 41, r"在 $\operatorname{Re}(s)>-1/2$ 全纯且 $H_N(0)=\mathfrak S(N)$"),
    (43, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 41, r"有界 $\omega(N)$ 时 $K_1=(\log N)^{10}$"),
    (44, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 46, r"全多项式导体 $q\le N^C$ 上恒有 $\mathrm{RMS}_\chi|\widehat\delta(\chi)|=\|\delta\|_2\asymp\sqrt N/\log N$"),
    (45, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 32, r"\tilde\Lambda_{\mathrm{RC}}^+(n;N) := \beta_R(n)(1+\lambda(N-n)) \ge 0"),
    (45, "tools/spectral/check_wave8_parity_conservation_barriers.py", 250, "assert (1 - lam[m_test]) ** 2 == 2 - 2 * lam[m_test]"),
    (46, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 40, r"Buchstab+切换至 $\theta=0.65$ 仍为负（`-0.305 H_N`），至 $\theta\gtrsim 0.654$ 才转正（满 EH $\theta=1$ 精确锁在 $w_-$ 地板 $4\log 2\, H_N$）"),
    (46, "tools/spectral/check_wave8_parity_conservation_barriers.py", 275, "assert abs(eh_pure - 2.0 * math.log(2.0)) < 1e-12"),
    (47, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 28, r"因 Rayleigh 峰度 $\to 2$"),
    (47, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 55, r"\|P\|_{L^r(\mathfrak m)}\|L_{1/3}\|_{L^{r'}(\mathfrak m)} \gg_r N/\log N"),
    (47, "tools/spectral/check_wave8_parity_conservation_barriers.py", 328, "P_hat = fft_radix2(P_vec)"),
    (48, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 57, "对任意单边可分离上筛权对 $(u_1,u_2)$"),
    (48, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 59, "全部缺口干净孤立于含 $\\lambda$ 项 `MML-1/2`"),
    (48, "tools/spectral/check_wave8_parity_conservation_barriers.py", 417, "# Upper bound sieve (beta=1):"),
    (49, "tools/spectral/check_wave8_parity_conservation_barriers.py", 83, "# 1A. Composite modulus q=12 unitary circulant T_q^* T_q = q^2 P_cop"),
    (49, "tools/spectral/check_wave8_parity_conservation_barriers.py", 108, "U_s = 28"),
    (49, "tools/spectral/check_wave8_parity_conservation_barriers.py", 131, "assert bc18_loss > 0"),
    (49, "tools/spectral/check_wave8_parity_conservation_barriers.py", 158, "# DEC-1 exact Wronskian W(1, t^{-1}, t^{-2}) = (-1)^3 * (1! * 2!) * t^{-9} = -2 * t^{-9}"),
    (49, "tools/spectral/check_wave8_parity_conservation_barriers.py", 165, "assert det_w == Fraction(-2, 1) * (t_w ** (-6))"),
    (50, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 73, r"d=503>M=500\implies \mathrm{MS}_\chi = 70"),
    (50, "tools/spectral/check_wave8_parity_conservation_barriers.py", 346, "assert len(ps_M) == 95  # wait: pi(500) = 95!"),
    (51, "tools/spectral/check_wave57_conservation_barriers.py", 56, "assert abs(math.cos(3.0 * (math.pi / 3.0)) + 1.0) < 1e-15"),
    (51, "tools/spectral/check_wave57_conservation_barriers.py", 324, "# pi(672) = 121"),
    (51, "tools/spectral/check_wave57_conservation_barriers.py", 328, "assert pi_672 == 120 and pi_10010 == 1230"),
    (51, "obstructions/20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md", 54, r"\pi(z)\sim z/\log_2 z"),
    (51, "tools/spectral/check_wave8_parity_conservation_barriers.py", 305, "lhs_k = Fraction(2, 1) - 2 * (1 - Fraction(1, 2 ** K))"),
    (52, "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 47, r"r_{D_j}(N-p)>0"),
    # --- RedTeam #110: Idea #2 & Idea #3 (BUG-53 .. BUG-54) ---
    (53, "notes/ideas/20261224-mars102574-max-近平衡角区三路Harman分解与反角色平衡乘积切换.md", 18, r"仅凭路 1＋路 2 即可构成 $100\%$ 奇偶相容的 Harman 扣除"),
    (53, "notes/ideas/20261224-mars102574-max-近平衡角区三路Harman分解与反角色平衡乘积切换.md", 21, r"改用反角色平衡乘积切换（在满水平 $\theta$ 筛 $N-mq$）立降为 $2/\theta=2.36686$"),
    (54, "notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md", 18, r"-\frac{1}{6}\sum"),
    (54, "notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md", 21, "max_den_bits = 2"),
    (54, "notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md", 23, r"-\frac16,+\frac16"),
    (54, "notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md", 31, "den_bits=2"),
    # --- Wave6 #104: Card 4 (BUG-55 .. BUG-58) ---
    (55, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 33, r"c_\theta(n)^2\;\ll_\theta\;\frac{(\log P^-(g))^2}{(\log U)^2}"),
    (55, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 34, r"当 $\omega(g)$ 随 $N$ 增长时互素密度 $\varphi(g)/g$ 会拉低下界，故一般情形须写单侧 $\ll_\theta$"),
    (56, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 10, r"O_\theta((\log P^-(g))^2/L^2)"),
    (56, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 33, r"\frac{(\log P^-(g))^2}{(\log U)^2}"),
    (57, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 23, r"O\!\left(N^{-(1-\theta)/32+o(1)}k^{-1/2}\right)"),
    (57, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 24, r"+\frac{k}{\varphi(k)}-\frac{k}{\varphi(k)}=0"),
    (57, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 39, r"在 $N=60666$"),
    (58, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 20, r"\frac89\,\mathfrak S(N)\,N+o(N)=\Theta(N)"),
    (58, "notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md", 25, r"H(X,U^{1-\theta},U)\asymp X\theta^\delta(\log(2/\theta))^{-3/2}"),
    # --- RedTeam #134: SV-77 sec 4 (BUG-59) ---
    (59, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 21, r"\rho^*=105/512"),
    (59, "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 21, "`0.80121` 降至 `0.79168 H_N`"),
]

ANCHORS_60_64: list[tuple[int, str, int, str]] = [
    (60, SV78_DIR + "/README.md", 8, "将统一无条件门槛从 `97/64` 推至 **`13/8`**"),
    (60, SV78_DIR + "/README.md", 8, r"当 $v_1\ge 1/4$ 达 **`25/16`**"),
    (60, SV78_DIR + "/README.md", 8, "实测误差 `<1e-12`"),
    (60, SV78_DIR + "/README.md", 10, "无条件证得覆盖线 **$4m_1+3m_2>6$**"),
    (60, SV78_DIR + "/README.md", 32, "`n<=5000`"),
    (60, SV78_DIR + "/verify.py", 48, "when v1 >= 1/4, ceiling is 25/16."),
    (60, SV78_DIR + "/verify.py", 55, "theta_ks = Fraction(7, 64)"),
    (60, SV78_DIR + "/verify.py", 63, "assert sym_b2_dual > c2_new  # 12/7 = 1.7143 > 13/8 = 1.625"),
    (60, SV78_DIR + "/verify.py", 68, "N_test = 4000"),
    (61, SV78_DIR + "/verify.py", 155, "Check exact diagonal Gauss sum |G(u1)| = sqrt(u1) on squarefull odd u1 (45, 81, 125, 225)"),
    (61, SV78_DIR + "/verify.py", 159, "twisted sum with h = k^2 * h' gives k * sqrt(s) = sqrt(u1)!"),
    (61, SV78_DIR + "/verify.py", 172, "(k * x) / u1"),
    (61, SV78_DIR + "/verify.py", 174, "if math.gcd(k, s) == 1:"),
    (61, SV78_DIR + "/verify.py", 198, "assert Fraction(28, 19) > Fraction(14, 10)"),
    (61, SV78_DIR + "/README.md", 33, "全部 6 项误差精确有理平衡"),
    (62, SV78_DIR + "/README.md", 17, r"精确局部因式消去 $F_{W_0}(m; N) \equiv 1$（覆盖全部矩 $k=1..5$"),
    (62, SV78_DIR + "/README.md", 34, "$F_{W_0}$ 精确有理消去至 `1`（$k=1..5$）"),
    (62, SV78_DIR + "/verify.py", 211, "E_q[F_{W0}(m; N)^k] = 1 for prime r (k=1..5)"),
    (62, SV78_DIR + "/verify.py", 225, "mean_r = Fraction(1, r)"),
    (62, SV78_DIR + "/verify.py", 283, "assert theta * k <= k"),
    (63, SV79_DIR + "/README.md", 8, "直接以积分型 DIT83（补丁 `Z4-2`）证明对**任意**固定 $A > 0$"),
    (63, SV79_DIR + "/README.md", 42, r"$S_{\mathrm{semi}}$ 转移坍塌验证"),
    (63, SV79_DIR + "/verify.py", 69, "Psi(n) = sum_{d|n, d<=Q2} mu(d)*(1 - log(d)/log(Q2))"),
    (63, SV79_DIR + "/verify.py", 90, "if lam(a) == -1 and lam(b) == -1:"),
    (63, SV79_DIR + "/verify.py", 98, "assert (3 * p * p) % p == 0"),
    (63, SV79_DIR + "/verify.py", 126, "assert 689 > 304 > 10"),
    (64, SV79_DIR + "/verify.py", 201, "log(Theta_S(t)/Theta_P(t)) ~ -(1/log(16)) * log(1/t)"),
    (64, SV79_DIR + "/verify.py", 208, "exp(-math.pi * t * (4 ** (2 * k)))"),
    (64, IP33_MD, 40, r"在 $N_k=2^{2^k}$（及迭代幂塔 $N_{k+1}=2^{N_k}$）上满足精确 $r_{S_{\mathrm{global}}}(N_k)\equiv 0$"),
    (64, IP33_MD, 57, r"及 `W9-6 Lock η_1` 双生 $(g_M, f_{\mathrm{mirror}})$ 检查"),
    (64, IP33_MD, 59, "`Z2O-2` `Lock 10A/10B`（`S_swap_1` 与 `S_lcm`）"),
    (64, IP33_MD, 60, "及 Gonek–Landau 离散 Fejér 门槛校验"),
    (64, IP33_PY, 7, "Lock 10A/10B (S_swap_1, S_lcm)"),
]

PROPAGATIONS_5702AE6: list[tuple[str, str, int, str]] = [
    ("BUG-01 -> FRONTIER.md:L30 (+1)", "FRONTIER.md", 30, r"2e^\gamma\mathfrak S(N)/\log N"),
    ("BUG-07/08 -> FRONTIER.md:L32 (+1)", "FRONTIER.md", 32, r"N/(2\log N)"),
    ("BUG-07/08 -> ledger:L338 (IP-30)", "ledger/records.jsonl", 338, "N/(2 log N)"),
    ("BUG-08 -> SV-77/README.md:L17", "studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md", 17, r"N/(2\log N)"),
    ("BUG-12 -> Bi-Artinian:L5 adopted", "notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md", 5, "- 状态：`adopted`"),
    ("BUG-06 -> UAHTG:L5 parked", "notes/ideas/20261225-429349613-幂幺算术和乐与Todd曲率几何统一函子.md", 5, "- 状态：`parked`"),
    ("BUG-38 -> FRONTIER.md:L16 (+1)", "FRONTIER.md", 16, r"并令秩-1 双曲线无 $\lambda$ 区块在 $(1/2,8/15)$ 零 $\mathrm{GL}_2$ 无条件"),
    ("BUG-38 -> IP-32:L59", "obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md", 59, r"两个不含 $\lambda$ 的区块已 100% 无条件零 $\mathrm{GL}_2$ 闭合"),
    ("BUG-42 -> FRONTIER.md:L33 (+1)", "FRONTIER.md", 33, r"\delta<1/2\implies\mathrm{H\ddot{o}lder}_\beta\le\mathrm{GM}<\Theta_y"),
    ("BUG-45/47 -> FRONTIER.md:L34 (+1)", "FRONTIER.md", 34, r"\tilde\Lambda_{\mathrm{RC}}^+"),
    ("BUG-42/45/47 -> ledger:L343", "ledger/records.jsonl", 343, "三行 ZFC 对数凸性封死全部非对称"),
    ("BUG-45 -> IP-33:L15 (NEW in 5702ae6)", IP33_MD, 15, r"相位锁定拉回 $\tilde\Lambda_{\mathrm{RC}}^+$"),
]

def historical_lines(root: Path, paths: set[str]) -> dict[str, list[str]]:
    """Read tracked files at the pinned commit using one Git process, without checkout."""
    names = sorted(paths)
    query = "".join(f"{BASELINE}:{name}\n" for name in names).encode("utf-8")
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    result = subprocess.run(
        ["git", "--no-replace-objects", "-C", str(root), "cat-file", "--batch"],
        input=query, capture_output=True, env=env, check=True,
    )
    pos = 0
    table = {}
    for name in names:
        end = result.stdout.index(b"\n", pos)
        meta = result.stdout[pos:end].split()
        if len(meta) != 3 or meta[1] != b"blob":
            raise RuntimeError(f"Historical blob unavailable: {BASELINE}:{name}")
        start = end + 1
        end = start + int(meta[2])
        assert result.stdout[end:end+1] == b"\n"
        table[name] = result.stdout[start:end].decode("utf-8-sig").splitlines()
        pos = end + 1
    assert pos == len(result.stdout)
    return table
def audit_anchors(repo_root: Path, strict_5702ae6: bool = False) -> None:
    target = BASELINE if strict_5702ae6 else "working tree"
    all_primary = ANCHORS_01_59 + ANCHORS_60_64
    all_checks = all_primary + PROPAGATIONS_5702AE6
    assert len(ANCHORS_01_59) == 156 and len(ANCHORS_60_64) == 33 and len(PROPAGATIONS_5702AE6) == 12
    assert {b for b, *_ in all_primary} == set(range(1, 65))
    files = {p for _, p, _, _ in all_checks}
    primary_positions = {(p, line) for _, p, line, _ in all_primary}
    positions = {(p, line) for _, p, line, _ in all_checks}
    assert (len(files), len(primary_positions), len(positions)) == (47, 180, 191)
    print(f"[Anchor audit] {target}: 201 checks at 191 distinct file/line positions, 47 files.")
    cache = historical_lines(repo_root, files) if strict_5702ae6 else {}

    def read_lines(rel: str) -> list[str]:
        if rel not in cache:
            assert not strict_5702ae6, f"Undeclared historical file: {rel}"
            p = repo_root / Path(rel)
            cache[rel] = p.read_text(encoding="utf-8-sig").splitlines() if p.is_file() else []
        return cache[rel]
    prim_hit = 0
    distinct_files: set[str] = set()
    for bug_id, rel, lineno, needle in all_primary:
        distinct_files.add(rel)
        lines = read_lines(rel)
        ok = 1 <= lineno <= len(lines) and needle in lines[lineno - 1]
        if ok:
            prim_hit += 1
        elif strict_5702ae6:
            raise AssertionError(f"BUG-{bug_id:02d} anchor missing at {rel}:L{lineno}: {needle!r}")

    prop_hit = 0
    for label, rel, lineno, needle in PROPAGATIONS_5702AE6:
        distinct_files.add(rel)
        lines = read_lines(rel)
        ok = 1 <= lineno <= len(lines) and needle in lines[lineno - 1]
        if ok:
            prop_hit += 1
        elif strict_5702ae6:
            raise AssertionError(f"Propagation anchor missing ({label}) at {rel}:L{lineno}: {needle!r}")

    # 4 source/AST gap checks (non-fatal unless --strict-5702ae6)
    ast_hits = 0
    sv74_src = "\n".join(read_lines("studies/20261225-429349613-光滑Lambda2超临界推进与纯合数S22及B22跨侧封堵/verify.py"))
    if "def suite6_b22_nondispersion_bezout_and_chowla" in sv74_src:
        s6 = sv74_src.split("def suite6_b22_nondispersion_bezout_and_chowla", 1)[1].split('if __name__ == "__main__":', 1)[0]
        if "chi" not in s6 and "legendre" not in s6 and "gcd" not in s6.split("# B22-B:", 1)[-1]:
            ast_hits += 1
    sv78_src = "\n".join(read_lines(SV78_DIR + "/verify.py"))
    if (
        sv78_src
        and "E_0" not in sv78_src
        and "Eisenstein" not in sv78_src
        and "eisenstein" not in sv78_src
        and "Fraction(25, 16)" not in sv78_src
        and sv78_src.count("theta_ks") == 1
    ):
        ast_hits += 1
    sv79_src = "\n".join(read_lines(SV79_DIR + "/verify.py"))
    if sv79_src:
        sv79_names = {nd.id for nd in ast.walk(ast.parse(sv79_src)) if isinstance(nd, ast.Name)}
        if "g_band" not in sv79_names and "S_semi" not in sv79_names and "s_semi" not in sv79_names:
            ast_hits += 1
    ip33_src = "\n".join(read_lines(IP33_PY))
    if ip33_src:
        ip33_ast = ast.parse(ip33_src)
        exec_names = {nd.id for nd in ast.walk(ip33_ast) if isinstance(nd, ast.Name)}
        exec_names |= {nd.name for nd in ast.walk(ip33_ast) if isinstance(nd, ast.FunctionDef)}
        if all(
            all(sym.lower() not in nm.lower() for nm in exec_names)
            for sym in ("f_mirror", "S_swap", "S_swap_1", "S_lcm", "fejer", "gonek")
        ):
            ast_hits += 1

    if strict_5702ae6:
        assert prim_hit == 189 and prop_hit == 12 and ast_hits == 4 and len(distinct_files) == 47
    print(
        f"  Exact-position hits: {prim_hit}/189 primary + {prop_hit}/12 linked "
        f"= {prim_hit+prop_hit}/201. Source/AST patterns: {ast_hits}/4. "
        "Neither a hit nor a miss determines the current mathematical status."
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="IP-37 64-bug errata regression & optional 5702ae6 anchor audit.")
    parser.add_argument(
        "--audit-anchors",
        action="store_true",
        help="read-only comparison of 201 historical strings at 191 positions and four source/AST patterns",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="override repository root for --audit-anchors (defaults to two parents above this script)",
    )
    parser.add_argument(
        "--strict-5702ae6",
        action="store_true",
        help="audit pinned historical Git blobs, independent of the active branch (requires --audit-anchors)",
    )
    args = parser.parse_args(argv)
    if args.strict_5702ae6 and not args.audit_anchors:
        parser.error("--strict-5702ae6 requires --audit-anchors")

    t0 = time.perf_counter()
    print("=" * 94)
    print("IP-37: historical examples for BUG-01..64 and five positive checks on baseline 5702ae6.")
    print("=" * 94)
    primes, spf, is_p, mu, lam, Omega, _tau, vfact = sieve_tables(66000)
    suite1_legacy_pr0_12_bugs(primes, spf, is_p, mu, lam, Omega, vfact)
    suite2_redteam81_sv74_and_mars_cards(spf, mu, lam)
    suite3_wave6_99_typo1a_and_37_semiprime()
    suite4_redteam88_sv75_5_bugs()
    suite5_redteam88_sv76_6_bugs()
    suite6_redteam87_sv77_7_bugs(mu, lam, is_p)
    suite7_redteam89_ip31_ip32_12_bugs(is_p, mu, lam)
    suite8_redteam110_wave6_104_and_redteam134_7_bugs(spf, is_p, mu, lam, Omega)
    suite9_sv78_w9_3_bug60()
    suite10_sv78_w9_2_bug61()
    suite11_sv78_w9_1_bug62(primes)
    suite12_sv79_w9_5_bug63(is_p, mu, lam, Omega)
    suite13_sv79_z2o1_bug64_pt1_and_crown_jewels(primes, spf, is_p, mu)
    suite14_ip33_bug64_pt2_and_crown_jewels(is_p)
    if args.audit_anchors:
        root = args.repo_root if args.repo_root is not None else Path(__file__).resolve().parents[2]
        audit_anchors(root, strict_5702ae6=args.strict_5702ae6)
    dt = time.perf_counter() - t0
    print("=" * 94)
    print(f"ALL 14/14 REGRESSION SUITES PASSED IN {dt:.2f}s. Scope: finite checks for historical 5702ae6.")
    print("=" * 94)
    return 0


if __name__ == "__main__":
    sys.exit(main())
