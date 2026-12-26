#!/usr/bin/env python3
"""
IP-36. Fixed-support diagnostics for the integer binary Goldbach problem.

This module checks finite identities, tests numerical models and solves covering
problems for explicitly specified matrices. Neither the transfer of sampled
values to true shifted primes nor the pointwise 1+1 statement is proved here.
The exact deletion LP certificates are in certificates/finite/ip36/check.py.

Author: nap
2026-12-26 revision: 429349613
License: Public Research Artifact (pure Python standard library, offline)
Run: py -3.14 -I -B -X utf8 verify.py
"""

import cmath
import math
import random
import time
from collections import defaultdict
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")


def cube_root_floor(n):
    """An integer cutoff, including equality at perfect cubes."""
    lo, hi = 0, n + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


# =============================================================================
# PART A: Shared arithmetic, FFT, Selberg sieve, conditional bounds, A_dark,
#         Non-Linear Probes, and Exhaustive Master 14x14 & Split-14x17 Cover
# =============================================================================
EULER_GAMMA = 0.577215664901532860606512090082402431
ZETA2_ZETA3_OVER_ZETA6 = 1.9435964368207592050570703625747634  # 315 * zeta(3) / (2 * pi^4)
C2_TWIN = 0.660161815846869573927812110014555778


# =============================================================================
# SECTION 0: Core Arithmetic, Linear Sieve, FFT, Character Engine & Base Models
# =============================================================================

def sieve_all(limit):
    """Linear sieve up to limit returning primes, spf, mu, lam, tau (divisor count), is_p."""
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    tau = [0] * (limit + 1)
    cnt_spf = [0] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    tau[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            tau[i] = 2
            cnt_spf[i] = 1
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            if p == spf[i]:
                mu[ip] = 0
                c = cnt_spf[i] + 1
                cnt_spf[ip] = c
                tau[ip] = (tau[i] // c) * (c + 1)
            else:
                mu[ip] = -mu[i]
                cnt_spf[ip] = 1
                tau[ip] = tau[i] * 2
    is_p = [i >= 2 and spf[i] == i for i in range(limit + 1)]
    return primes, spf, mu, lam, tau, is_p


def factorize_int(n, spf):
    res = []
    if n < len(spf):
        while n > 1:
            p = spf[n]
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            res.append((p, e))
        return res
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        res.append((n, 1))
    return res


def euler_phi(n, spf):
    res = n
    for p, _ in factorize_int(n, spf):
        res = (res // p) * (p - 1)
    return res


def singular_series_goldbach(N, spf):
    if N % 2 != 0:
        return 0.0
    s = 2.0 * C2_TWIN
    for p, _ in factorize_int(N, spf):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def titchmarsh_constant(N, spf):
    """Exact Titchmarsh constant C_Tit(N) = (zeta(2)*zeta(3)/zeta(6)) * prod_{p|N} (p-1)^2/(p^2-p+1)."""
    c = ZETA2_ZETA3_OVER_ZETA6
    for p, _ in factorize_int(N, spf):
        c *= ((p - 1.0) ** 2) / (p * p - p + 1.0)
    return c


def singular_series_cubic(N, shift_2h, primes):
    """Cubic Hardy-Littlewood local product truncated at primes <= 2000."""
    prod = 1.0
    for q in primes:
        if q > 2000:
            break
        res = {0, (-shift_2h) % q, N % q}
        nu = len(res)
        if nu >= q:
            return 0.0
        prod *= (1.0 - nu / q) / ((1.0 - 1.0 / q) ** 3)
    return prod


_FFT_PLAN_CACHE = {}


def _get_fft_plan(n, invert):
    key = (n, invert)
    plan = _FFT_PLAN_CACHE.get(key)
    if plan is not None:
        return plan
    swaps = []
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            swaps.append((i, j))
    stages = []
    length = 2
    sign = 2.0 * math.pi if invert else -2.0 * math.pi
    while length <= n:
        half = length >> 1
        ang = sign / length
        tw = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(half)]
        stages.append((length, half, tw))
        length <<= 1
    plan = (swaps, stages)
    _FFT_PLAN_CACHE[key] = plan
    return plan


def fft_radix2(a, invert=False):
    n = len(a)
    swaps, stages = _get_fft_plan(n, invert)
    for i, j in swaps:
        a[i], a[j] = a[j], a[i]
    for length, half, tw in stages:
        for i in range(0, n, length):
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * tw[k]
                a[i + k] = u + v
                a[i + k + half] = u - v
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n
    return a


def autoconv_fft(vec):
    """Floating point linear autoconvolution via zero-padded radix-2 FFT."""
    n = len(vec)
    M = 1
    while M < 2 * n:
        M <<= 1
    buf = [complex(vec[i]) if i < n else 0j for i in range(M)]
    fft_radix2(buf, invert=False)
    for i in range(M):
        buf[i] = buf[i] * buf[i]
    fft_radix2(buf, invert=True)
    return [buf[i].real for i in range(2 * n - 1)]


def build_exact_selberg_weights(N, z, spf, mu):
    """
    Build finite-N Selberg sieve weights in floating point (d <= z, squarefree, (d,N)=1),
    minimizing sum_{d1,d2<=z} lam_{d1} lam_{d2} / phi([d1,d2]) subject to lam_1 = 1.
    Returns (G_z, lam_dict, c_dict) where:
      W_Sel(m) = (sum_{d|m, d<=z} lam_d)^2 = sum_{d|m, d<=z^2} c_d.
    """
    sqf_cop = [d for d in range(1, z + 1) if mu[d] != 0 and math.gcd(d, N) == 1]
    g_tilde = {}
    phi_val = {}
    for d in sqf_cop:
        gt = 1.0
        ph = 1
        for p, _ in factorize_int(d, spf):
            gt /= (p - 2.0)
            ph *= (p - 1)
        g_tilde[d] = gt
        phi_val[d] = ph
    G_z = sum(g_tilde.values())

    # Exact Selberg formula: lam_d = mu(d) * (phi(d) * g_tilde(d)) / G_z * sum_{m <= z/d, (m, dN)=1} g_tilde(m)
    lam_d = {}
    for d in sqf_cop:
        lim = z // d
        sub = 0.0
        for m in sqf_cop:
            if m > lim:
                break
            if math.gcd(m, d) == 1:
                sub += g_tilde[m]
        lam_d[d] = (mu[d] * phi_val[d] * g_tilde[d] * sub) / G_z

    # Exact expansion coefficients c_L = sum_{[d1,d2]=L} lam_{d1} lam_{d2}
    c_dict = defaultdict(float)
    for d1, l1 in lam_d.items():
        for d2, l2 in lam_d.items():
            L = (d1 // math.gcd(d1, d2)) * d2
            c_dict[L] += l1 * l2
    # Verify exact Selberg identity sum c_L / phi(L) == 1 / G_z
    q_val = sum(v / euler_phi(L, spf) for L, v in c_dict.items())
    assert abs(q_val - 1.0 / G_z) < 1e-11, f"Selberg diag mismatch: {q_val} vs {1.0/G_z}"
    assert abs(lam_d[1] - 1.0) < 1e-12
    return G_z, lam_d, dict(c_dict)


def eval_selberg_weight(m, z, lam_d, spf):
    """Evaluate W_Sel(m) = (sum_{d|m, d<=z} lam_d)^2 with floating coefficients."""
    if m <= 0:
        return 0.0
    facs = [p for p, _ in factorize_int(m, spf) if p <= z and p in lam_d]
    divs = [1]
    for p in facs:
        divs += [d * p for d in divs if d * p <= z]
    s = sum(lam_d.get(d, 0.0) for d in divs)
    return s * s


def build_base_models(N, is_p, spf, lam, seed=20261225):
    """Build TRUE, A_del, A_quarter, f_flip for even N (and TRUE only for odd N)."""
    f_true = [1.0 if (2 <= n < N and is_p[n]) else 0.0 for n in range(N)]
    r_true = int(round(sum(f_true[m] * f_true[N - m] for m in range(1, N))))
    if N % 2 == 1:
        return {"TRUE": f_true}, {"K0": 0, "has_mid": 0, "r_true": r_true, "G_minus": []}
    rng = random.Random(seed + 137 * N)
    M = N // 2
    G_minus = [p for p in range(2, M) if is_p[p] and is_p[N - p]]
    G_all = set(G_minus) | {N - p for p in G_minus}
    K0 = len(G_minus)
    has_mid = 1 if is_p[M] else 0
    sigmas = {p: (1 if rng.random() < 0.5 else -1) for p in G_minus}

    f_adel = list(f_true)
    if has_mid:
        f_adel[M] = 0.0
    for p in G_minus:
        f_adel[p if sigmas[p] == 1 else (N - p)] = 0.0

    f_aquarter = [0.0] * N
    for p in G_minus:
        f_aquarter[(N - p) if sigmas[p] == 1 else p] = 1.0
    for p in range(2, N):
        if not is_p[p] or p == M or p in G_all:
            continue
        if lam[N - p] == 1 or rng.random() < 0.5:
            f_aquarter[p] = 1.0

    f_flip = list(f_true)
    if has_mid:
        f_flip[M] = 0.0
    for p in G_minus:
        q = N - p
        if sigmas[p] == 1:
            f_flip[p], f_flip[q] = 0.0, 2.0
        else:
            f_flip[p], f_flip[q] = 2.0, 0.0

    return {
        "TRUE": f_true,
        "A_del": f_adel,
        "A_quarter": f_aquarter,
        "f_flip": f_flip,
    }, {"K0": K0, "has_mid": has_mid, "r_true": r_true, "G_minus": G_minus, "sigmas": sigmas}


# =============================================================================
# SECTION 1: Numerical Selberg diagnostics, sampled 2P-BS model, finite LP search
# =============================================================================

def omega_buchstab(u):
    """Numerical Buchstab function by trapezoid steps and linear interpolation."""
    if u < 1.0:
        return 0.0
    if u <= 2.0:
        return 1.0 / u
    # Cached table on [1, 8] with step 0.002
    if not hasattr(omega_buchstab, "_tbl"):
        h = 0.002
        nmax = int(round(8.0 / h))
        tbl = [0.0] * (nmax + 1)
        for i in range(1, nmax + 1):
            x = i * h
            if x < 1.0 - 1e-12:
                tbl[i] = 0.0
            elif x <= 2.0 + 1e-12:
                tbl[i] = 1.0 / x
            else:
                # (x * w(x))' = w(x - 1) => trapezoid step
                x0 = (i - 1) * h
                w_prev = tbl[i - 1]
                j1 = i - int(round(1.0 / h))
                j0 = j1 - 1
                rhs = 0.5 * (tbl[j0] + tbl[j1]) * h
                tbl[i] = (x0 * w_prev + rhs) / x
        omega_buchstab._tbl = (h, tbl)
    h, tbl = omega_buchstab._tbl
    pos = u / h
    idx = int(pos)
    if idx >= len(tbl) - 1:
        return math.exp(-EULER_GAMMA)
    frac = pos - idx
    return tbl[idx] * (1.0 - frac) + tbl[idx + 1] * frac


def lambda_sel_cont(parts, z):
    """Exact linear Selberg weight Lambda_Sel^{(2z)}(parts) = sum_{sigma(S)<=z} (-1)^|S| (1 - sigma(S)/z)."""
    res = 0.0
    m = len(parts)
    for mask in range(1 << m):
        s = 0.0
        cnt = 0
        for i in range(m):
            if (mask >> i) & 1:
                s += parts[i]
                cnt += 1
        if s < z:
            val = 1.0 - s / z
            res += val if (cnt % 2 == 0) else -val
    return res


def grid_2p_two_sided_delta(theta=0.50, grid_scale=1.0):
    """
    Grid estimate of (1/2 - e B_2 + D_2(e)) / (2/theta - e B_2) for the
    specified two-prime kernel. Midpoint sums carry no rigorous error enclosure.
    This expression models a proposed deletion bound, not an arithmetic conclusion.
    """
    z = 0.5 * theta
    u2_min, u2_max, s2_max = 0.1255, 0.148, 0.290

    def phi2(u1, u2):
        s = u1 + u2
        if u1 < u2_min or u1 > u2_max or u2 < u2_min or u2 > u2_max or s <= z or s >= s2_max:
            return 0.0
        return ((s2_max - s) / (s2_max - z)) * ((s - z) / z)

    def count_valid_pairs(pts_b):
        cnt = 0
        m = len(pts_b)
        for i in range(m):
            if u2_min <= pts_b[i] <= u2_max:
                for j in range(i + 1, m):
                    if u2_min <= pts_b[j] <= u2_max and z < pts_b[i] + pts_b[j] < s2_max:
                        cnt += 1
        return cnt

    Nex2 = 160
    hex2 = (u2_max - u2_min) / Nex2
    B2_ex = 0.0
    for i1 in range(Nex2):
        u1 = u2_min + (i1 + 0.5) * hex2
        for i2 in range(i1, Nex2):
            u2 = u2_min + (i2 + 0.5) * hex2
            p = phi2(u1, u2)
            if p <= 0.0:
                continue
            sym = 0.5 if i1 == i2 else 1.0
            B2_ex += sym * p * (2.0 / (u1 * u2 * (theta - u1 - u2))) * (hex2 * hex2)

    e_list = [1e-4, 5e-4, 2e-3, 5e-3, 1.5e-2, 4e-2]
    D2 = {e: 0.0 for e in e_list}

    def add_R2(pref, R, ws, wi, p2, k_pair, z_in_cur=None, pts_cur=None, s_cur=0):
        if wi <= 1e-15:
            return
        if R >= z - 1e-12:
            if ws <= 1e-15:
                return
            ws_k = ws / k_pair
            d_s = pref / R
            for e in e_list:
                D2[e] += d_s * min(ws_k, e * p2 * wi)
            if R > 2.0 * z + 1e-12:
                dens_m = max(0.0, (1.0 / z) * omega_buchstab(R / z) - 1.0 / R)
                if dens_m > 1e-15:
                    d_m = pref * dens_m
                    for e in e_list:
                        D2[e] += d_m * min(ws_k, e * p2 * wi)
        elif z_in_cur is not None and z_in_cur < R < z - 1e-12 and pts_cur is not None:
            # Exact R=0 boundary stratum: final part b_{s+1} = R lies in (z_in, z]!
            all_pts = pts_cur + [R]
            lam_b = lambda_sel_cont(all_pts, z)
            ws_b = lam_b * lam_b
            if ws_b <= 1e-15:
                return
            kp_b = count_valid_pairs(all_pts)
            # Divide by (s_cur + 1) because any of the (s_cur + 1) b-parts can be the final part R
            d_b = pref / (R * (s_cur + 1))
            ws_k = ws_b / max(1, kp_b)
            for e in e_list:
                D2[e] += d_b * min(ws_k, e * p2 * wi)

    Nu2 = max(6, int(round(8 * grid_scale)))
    hu2 = (u2_max - u2_min) / Nu2
    Nb = max(8, int(round(10 * grid_scale)))
    Nb2 = max(6, int(round(7 * grid_scale)))
    Nb3 = max(4, int(round(4 * grid_scale)))
    Na, Na1, Na2 = Nb, Nb2, Nb3

    for i1 in range(Nu2):
        u1 = u2_min + (i1 + 0.5) * hu2
        for i2 in range(i1, Nu2):
            u2 = u2_min + (i2 + 0.5) * hu2
            p2 = phi2(u1, u2)
            if p2 <= 1e-15:
                continue
            sym = 0.5 if i1 == i2 else 1.0
            wu = sym * (hu2 / u1) * (hu2 / u2)
            z_in = 0.5 * (theta - u1 - u2)
            R00 = 1.0 - u1 - u2
            add_R2(wu, R00, ((u1 + u2 - z) / z) ** 2, 1.0, p2, 1, z_in, [u1, u2], 0)
            hb = (z - z_in) / Nb
            for ib in range(Nb):
                b1 = z_in + (ib + 0.5) * hb
                R = R00 - b1
                if R <= z_in:
                    continue
                lam = lambda_sel_cont([u1, u2, b1], z)
                add_R2(wu * (hb / b1), R, lam * lam, 1.0, p2, count_valid_pairs([u1, u2, b1]), z_in, [u1, u2, b1], 1)
            hb2 = (z - z_in) / Nb2
            for ib1 in range(Nb2):
                b1 = z_in + (ib1 + 0.5) * hb2
                for ib2 in range(ib1, Nb2):
                    b2 = z_in + (ib2 + 0.5) * hb2
                    R = R00 - b1 - b2
                    if R <= z_in:
                        continue
                    sym_b = 0.5 if ib1 == ib2 else 1.0
                    lam = lambda_sel_cont([u1, u2, b1, b2], z)
                    add_R2(sym_b * wu * (hb2 / b1) * (hb2 / b2), R, lam * lam, 1.0, p2,
                           count_valid_pairs([u1, u2, b1, b2]), z_in, [u1, u2, b1, b2], 2)
            hb3 = (z - z_in) / Nb3
            for ib1 in range(Nb3):
                b1 = z_in + (ib1 + 0.5) * hb3
                for ib2 in range(ib1, Nb3):
                    b2 = z_in + (ib2 + 0.5) * hb3
                    for ib3 in range(ib2, Nb3):
                        b3 = z_in + (ib3 + 0.5) * hb3
                        R = R00 - b1 - b2 - b3
                        if R <= z_in:
                            continue
                        sym_b = (1.0 / 6.0) if (ib1 == ib2 == ib3) else (0.5 if (ib1 == ib2 or ib2 == ib3) else 1.0)
                        lam = lambda_sel_cont([u1, u2, b1, b2, b3], z)
                        add_R2(sym_b * wu * (hb3 / b1) * (hb3 / b2) * (hb3 / b3), R, lam * lam, 1.0, p2,
                               count_valid_pairs([u1, u2, b1, b2, b3]), z_in, [u1, u2, b1, b2, b3], 3)
            ha = z_in / Na
            for ia in range(Na):
                a1 = (ia + 0.5) * ha
                R = R00 - a1
                if R <= z_in:
                    continue
                lam = lambda_sel_cont([u1, u2, a1], z)
                add_R2(wu * (ha / a1), R, lam * lam, (a1 / z_in) ** 2, p2, 1, z_in, [u1, u2, a1], 0)
            ha1, hb1 = z_in / Na1, (z - z_in) / Na1
            for ia in range(Na1):
                a1 = (ia + 0.5) * ha1
                wi = (a1 / z_in) ** 2
                for ib in range(Na1):
                    b1 = z_in + (ib + 0.5) * hb1
                    R = R00 - a1 - b1
                    if R <= z_in:
                        continue
                    lam = lambda_sel_cont([u1, u2, a1, b1], z)
                    add_R2(wu * (ha1 / a1) * (hb1 / b1), R, lam * lam, wi, p2,
                           count_valid_pairs([u1, u2, b1]), z_in, [u1, u2, a1, b1], 1)
            ha2, hb12 = z_in / Na2, (z - z_in) / Na2
            for ia in range(Na2):
                a1 = (ia + 0.5) * ha2
                wi = (a1 / z_in) ** 2
                for ib1 in range(Na2):
                    b1 = z_in + (ib1 + 0.5) * hb12
                    for ib2 in range(ib1, Na2):
                        b2 = z_in + (ib2 + 0.5) * hb12
                        R = R00 - a1 - b1 - b2
                        if R <= z_in:
                            continue
                        sym_b = 0.5 if ib1 == ib2 else 1.0
                        lam = lambda_sel_cont([u1, u2, a1, b1, b2], z)
                        add_R2(sym_b * wu * (ha2 / a1) * (hb12 / b1) * (hb12 / b2), R, lam * lam, wi, p2,
                               count_valid_pairs([u1, u2, b1, b2]), z_in, [u1, u2, a1, b1, b2], 2)
            # r = 1, s = 3 stratum
            Na3 = max(3, int(round(3 * grid_scale)))
            ha3, hb3_1 = z_in / Na3, (z - z_in) / Na3
            for ia in range(Na3):
                a1 = (ia + 0.5) * ha3
                wi = (a1 / z_in) ** 2
                for ib1 in range(Na3):
                    b1 = z_in + (ib1 + 0.5) * hb3_1
                    for ib2 in range(ib1, Na3):
                        b2 = z_in + (ib2 + 0.5) * hb3_1
                        for ib3 in range(ib2, Na3):
                            b3 = z_in + (ib3 + 0.5) * hb3_1
                            R = R00 - a1 - b1 - b2 - b3
                            if R <= z_in:
                                continue
                            sym_b = (1.0 / 6.0) if (ib1 == ib2 == ib3) else (0.5 if (ib1 == ib2 or ib2 == ib3) else 1.0)
                            lam = lambda_sel_cont([u1, u2, a1, b1, b2, b3], z)
                            add_R2(sym_b * wu * (ha3 / a1) * (hb3_1 / b1) * (hb3_1 / b2) * (hb3_1 / b3), R,
                                   lam * lam, wi, p2, count_valid_pairs([u1, u2, b1, b2, b3]),
                                   z_in, [u1, u2, a1, b1, b2, b3], 3)
            for ia1 in range(Na2):
                a1 = (ia1 + 0.5) * ha2
                for ia2 in range(ia1, Na2):
                    a2 = (ia2 + 0.5) * ha2
                    if a1 + a2 <= z_in:
                        continue
                    R = R00 - a1 - a2
                    if R <= z_in:
                        continue
                    sym_a = 0.5 if ia1 == ia2 else 1.0
                    wi = ((a1 + a2 - z_in) / z_in) ** 2
                    lam = lambda_sel_cont([u1, u2, a1, a2], z)
                    add_R2(sym_a * wu * (ha2 / a1) * (ha2 / a2), R, lam * lam, wi, p2, 1, z_in, [u1, u2, a1, a2], 0)
            for ia1 in range(Na2):
                a1 = (ia1 + 0.5) * ha2
                for ia2 in range(ia1, Na2):
                    a2 = (ia2 + 0.5) * ha2
                    if a1 + a2 <= z_in:
                        continue
                    sym_a = 0.5 if ia1 == ia2 else 1.0
                    wi = ((a1 + a2 - z_in) / z_in) ** 2
                    for ib in range(Na2):
                        b1 = z_in + (ib + 0.5) * hb12
                        R = R00 - a1 - a2 - b1
                        if R <= z_in:
                            continue
                        lam = lambda_sel_cont([u1, u2, a1, a2, b1], z)
                        add_R2(sym_a * wu * (ha2 / a1) * (ha2 / a2) * (hb12 / b1), R, lam * lam, wi, p2,
                               count_valid_pairs([u1, u2, b1]), z_in, [u1, u2, a1, a2, b1], 1)
            # r = 2, s = 2 stratum
            for ia1 in range(Na3):
                a1 = (ia1 + 0.5) * ha3
                for ia2 in range(ia1, Na3):
                    a2 = (ia2 + 0.5) * ha3
                    if a1 + a2 <= z_in:
                        continue
                    sym_a = 0.5 if ia1 == ia2 else 1.0
                    wi = ((a1 + a2 - z_in) / z_in) ** 2
                    for ib1 in range(Na3):
                        b1 = z_in + (ib1 + 0.5) * hb3_1
                        for ib2 in range(ib1, Na3):
                            b2 = z_in + (ib2 + 0.5) * hb3_1
                            R = R00 - a1 - a2 - b1 - b2
                            if R <= z_in:
                                continue
                            sym_b = 0.5 if ib1 == ib2 else 1.0
                            lam = lambda_sel_cont([u1, u2, a1, a2, b1, b2], z)
                            add_R2(sym_a * sym_b * wu * (ha3 / a1) * (ha3 / a2) * (hb3_1 / b1) * (hb3_1 / b2),
                                   R, lam * lam, wi, p2, count_valid_pairs([u1, u2, b1, b2]),
                                   z_in, [u1, u2, a1, a2, b1, b2], 2)

    A = 2.0 / theta
    best_d2 = 0.5 / A  # 0.125000 at theta=1/2
    best_e = 0.0
    for e in e_list:
        val = (0.5 - e * B2_ex + D2[e]) / (A - e * B2_ex)
        if val > best_d2:
            best_d2 = val
            best_e = e
    return best_d2, best_e, B2_ex, D2


def lambda_sel_int(parts, z_int):
    """Exact discrete Selberg weight Lambda_Sel^{(2z)}(parts) on integer parts <= z_int."""
    if not parts:
        return 1.0
    m = len(parts)
    if m <= 12:
        res = 0.0
        inv_z = 1.0 / (z_int + 1.0)
        for mask in range(1 << m):
            s = 0
            cnt = 0
            for i in range(m):
                if (mask >> i) & 1:
                    s += parts[i]
                    cnt += 1
            if s <= z_int:
                v = 1.0 - s * inv_z
                res += v if (cnt % 2 == 0) else -v
        return res
    # DP fallback for large m
    dp = [0] * (z_int + 1)
    dp[0] = 1
    for p in parts:
        for s in range(z_int, p - 1, -1):
            dp[s] -= dp[s - p]
    inv_z = 1.0 / (z_int + 1.0)
    return sum(dp[s] * (1.0 - s * inv_z) for s in range(z_int + 1))


def ewens_all_r_2p_two_sided_delta(L=400, theta=0.50, n_samples=32000, seed=20261225):
    """
    Importance-sampled all-r Ewens_L(1) evaluation of 2-prime Buchstab-Selberg
    model. Its sample improvement is a diagnostic, not a confidence bound.
    """
    rng = random.Random(seed)
    r = int(round(theta * L))
    z_int = r // 2
    A_ex = float(L) / float(z_int + 1)
    sel_d2 = 0.5 / A_ex

    u_min = int(round(0.14 * L))
    u_max = int(round(0.23 * L))
    s_max = int(round(0.43 * L))
    pair_list, pair_wts = [], []
    for u1 in range(u_min, u_max + 1):
        for u2 in range(u1, u_max + 1):
            if z_int < u1 + u2 <= s_max:
                sym = 2.0 if u1 == u2 else 1.0
                pair_list.append((u1, u2))
                pair_wts.append(1.0 / (sym * u1 * u2))
    Z_p = sum(pair_wts)
    cdf_p = []
    acc = 0.0
    for w in pair_wts:
        acc += w / Z_p
        cdf_p.append(acc)

    def phi2_box(u1, u2):
        return ((s_max + 1.0 - (u1 + u2)) / float(s_max + 1 - z_int)) * ((u1 + u2 - z_int) / float(z_int))

    e_vals = [0.015, 0.030, 0.045, 0.060, 0.080, 0.120]
    b2_mc = 0.0
    b2_zer = 0.0
    neg_mc = {e: 0.0 for e in e_vals}

    for _ in range(n_samples):
        rv = rng.random()
        lo_i, hi_i = 0, len(cdf_p) - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if cdf_p[mid] < rv:
                lo_i = mid + 1
            else:
                hi_i = mid
        u1_s, u2_s = pair_list[lo_i]
        rem = L - u1_s - u2_s
        ys = []
        while rem > 0:
            k = rng.randint(1, rem)
            ys.append(k)
            rem -= k
        pi = ys + [u1_s, u2_s]
        sm_z = [c for c in pi if c <= z_int]
        ns = len(sm_z)
        vp = []
        for i in range(ns):
            ci = sm_z[i]
            if ci < u_min or ci > u_max:
                continue
            for j in range(i + 1, ns):
                cj = sm_z[j]
                if cj < u_min or cj > u_max:
                    continue
                if z_int < ci + cj <= s_max:
                    vp.append((i, j, ci, cj))
        ph = 0.0
        for i, j, ci, cj in vp:
            zi = (r - ci - cj) // 2
            smi = [sm_z[t] for t in range(ns) if t != i and t != j and sm_z[t] <= zi]
            if len(smi) >= 2 and sum(smi) <= zi:
                continue
            li = lambda_sel_int(smi, zi)
            ph += phi2_box(ci, cj) * li * li
        if ph > 0.0:
            # Importance weight: Z_p * L / (#valid pairs in pi)
            wt = (Z_p * L) / (len(vp) * n_samples)
            lam_o = lambda_sel_int(sm_z, z_int)
            w_out = lam_o * lam_o
            b2_mc += wt * ph
            if w_out < 1e-12:
                b2_zer += wt * ph
            for e in e_vals:
                neg = e * ph - w_out
                if neg > 0.0:
                    neg_mc[e] += wt * neg

    best_d2 = sel_d2
    best_e = 0.0
    for e in e_vals:
        val = (0.5 - neg_mc[e]) / (A_ex - e * b2_mc)
        if val > best_d2:
            best_d2 = val
            best_e = e
    return sel_d2, best_d2, best_e, b2_mc, b2_zer, A_ex


def solve_finite_prime_deletion_lp(N, is_p, spf, mu, mode="sqf", tol_scale=0.0):
    r"""
    Search in floating point for dual witnesses and greedy Boolean candidates
    for minimum deletion fraction delta = |P_N \ A| / pi(N) subject to:
      - A <= P_N, r_A(N) = 0
      - |E_Delta(N; d, N)| <= eps_d for d in D
    mode="sqf": all squarefree d <= sqrt(N) with (d, N)=1 (Selberg moduli!)
    mode="prime": all primes ell <= sqrt(N) with ell nmid N (mirror characters C_ell!)
    """
    M = N // 2
    primes_N = [p for p in range(2, N) if is_p[p]]
    pi_N = len(primes_N)
    p_idx = {p: i for i, p in enumerate(primes_N)}
    has_mid = is_p[M]
    mid_i = p_idx[M] if has_mid else -1
    G_pairs = [(p_idx[p], p_idx[N - p]) for p in primes_N if p < M and is_p[N - p]]
    in_G = set()
    for i, j in G_pairs:
        in_G.add(i)
        in_G.add(j)
    if has_mid:
        in_G.add(mid_i)
    non_G = [i for i in range(pi_N) if i not in in_G]

    D_lim = int(math.isqrt(N))
    z = int(math.isqrt(D_lim))
    G_z, lam_d, c_dict = build_exact_selberg_weights(N, z, spf, mu)

    if mode == "sqf":
        moduli = [d for d in range(2, D_lim + 1) if mu[d] != 0 and math.gcd(d, N) == 1]
    else:
        moduli = [d for d in range(2, D_lim + 1) if is_p[d] and N % d != 0]

    # Exact constraint matrix a_{d, i} = 1_{d | (N - p_i)} - (1 / phi(d)) * 1_{(p_i, d)=1}
    # Store sparse hits (where d | (N - p_i)) and coprime mask per modulus
    m_mod = len(moduli)
    phis = [euler_phi(d, spf) for d in moduli]
    eps = [tol_scale * math.sqrt(N) for _ in moduli]
    # Precompute per-prime list of (mod_idx, coeff_shift) where d | (N - p)
    hits_by_mod = [[] for _ in range(m_mod)]
    noncop_by_mod = [[] for _ in range(m_mod)]
    for mi, d in enumerate(moduli):
        for i, p in enumerate(primes_N):
            if (N - p) % d == 0:
                hits_by_mod[mi].append(i)
            if math.gcd(p, d) != 1:
                noncop_by_mod[mi].append(i)

    def eval_dual(u):
        """
        Evaluate g(u) and a supergradient numerically. Exact arithmetic is separate.
        w_i = 1 - sum_mi u[mi] * (1_{d|(N-p_i)} - (1/phi(d)) * 1_{(p_i,d)=1}).
        """
        base = 1.0 + sum(u[mi] / phis[mi] for mi in range(m_mod))
        w = [base] * pi_N
        for mi in range(m_mod):
            um = u[mi]
            if um == 0.0:
                continue
            inv_p = um / phis[mi]
            for i in hits_by_mod[mi]:
                w[i] -= um
            for i in noncop_by_mod[mi]:
                w[i] -= inv_p

        x = [0.0] * pi_N
        val = 0.0
        for i in non_G:
            if w[i] < 0.0:
                x[i] = 1.0
                val += w[i]
        if has_mid:
            x[mid_i] = 1.0
            val += w[mid_i]
        for i, j in G_pairs:
            wi, wj = w[i], w[j]
            if wi <= wj:
                x[i] = 1.0
                val += wi
                if wj < 0.0:
                    x[j] = 1.0
                    val += wj
            else:
                x[j] = 1.0
                val += wj
                if wi < 0.0:
                    x[i] = 1.0
                    val += wi

        # Subtract tolerance penalty sum |u_mi| * eps_mi
        for mi in range(m_mod):
            val -= abs(u[mi]) * eps[mi]

        # Supergradient of g(u), with an approximate zero test at kinks.
        sum_x = sum(x)
        sg = [0.0] * m_mod
        for mi in range(m_mod):
            s_hit = sum(x[i] for i in hits_by_mod[mi])
            s_nc = sum(x[i] for i in noncop_by_mod[mi])
            a_dot_x = s_hit - (sum_x - s_nc) / phis[mi]
            g_i = -a_dot_x
            if eps[mi] > 0.0:
                if u[mi] > 1e-12:
                    g_i -= eps[mi]
                elif u[mi] < -1e-12:
                    g_i += eps[mi]
                else:
                    if abs(g_i) <= eps[mi]:
                        g_i = 0.0
                    else:
                        g_i -= math.copysign(eps[mi], g_i)
            sg[mi] = g_i
        return val, sg, x

    # 1. Selberg dual candidate u_Sel (only uses d <= z^2 in c_dict!)
    mod_to_idx = {d: mi for mi, d in enumerate(moduli)}
    u_sel = [0.0] * m_mod
    for L, cL in c_dict.items():
        if L > 1 and L in mod_to_idx:
            u_sel[mod_to_idx[L]] = -G_z * cL
    sel_val, _, _ = eval_dual(u_sel)
    delta_sel = sel_val / pi_N

    # 2. Supergradient ascent from the better of the Selberg and zero candidates.
    best_val = max(sel_val, len(G_pairs) + (1.0 if has_mid else 0.0))
    best_u = list(u_sel) if sel_val >= best_val - 1e-12 else [0.0] * m_mod
    u = list(best_u)
    x_avg = [0.0] * pi_N
    n_iter = 600
    step0 = 1.5 if tol_scale == 0.0 else 0.6
    for it in range(1, n_iter + 1):
        val, sg, x_cur = eval_dual(u)
        if val > best_val:
            best_val = val
            best_u = list(u)
        if it > n_iter // 3:
            for i in range(pi_N):
                x_avg[i] += x_cur[i]
        norm2 = sum(g * g for g in sg)
        if norm2 < 1e-14:
            break
        lr = step0 / (math.sqrt(norm2) * (1.0 + 0.025 * it))
        for mi in range(m_mod):
            u[mi] += lr * sg[mi]

    # Local coordinate refinement on four step sizes. No optimality claim.
    u = list(best_u)
    for step_sz in (0.25, 0.08, 0.02, 0.005):
        improved = True
        rounds = 0
        while improved and rounds < 4:
            improved = False
            rounds += 1
            for mi in range(m_mod):
                cur = u[mi]
                for delta_u in (step_sz, -step_sz):
                    u[mi] = cur + delta_u
                    v_try, _, _ = eval_dual(u)
                    if v_try > best_val + 1e-9:
                        best_val = v_try
                        best_u = list(u)
                        cur = u[mi]
                        improved = True
                        break
                u[mi] = cur

    # Re-evaluate the best dual candidate at the same tolerance.
    cert_val, _, _ = eval_dual(best_u)
    delta_lp_lb = cert_val / pi_N
    # Note: for any x_bool with |a_d . x_bool| <= max_res_bool, weak duality gives
    # sum(x_bool) >= cert_val_zero - sum(|best_u_d|) * max_res_bool.

    # 3. Explicit Greedy-Balanced Boolean Primal Construction A <= P_N, r_A(N)=0
    # Start from minimal Goldbach deletion (1 per pair, balanced mod small primes), then add
    # non-Goldbach deletions greedily to drive max_d |E_Delta(d)| / phi_weight below tol.
    x_bool = [0] * pi_N
    if has_mid:
        x_bool[mid_i] = 1
    # Maintain current residual r[mi] = sum_{hit} x - (sum_x - sum_nc)/phi
    res = [0.0] * m_mod
    sum_x = 0
    # Build inverse index: prime i -> list of moduli where i is a hit or noncop
    mod_hits_of = [[] for _ in range(pi_N)]
    mod_nc_of = [[] for _ in range(pi_N)]
    for mi in range(m_mod):
        for i in hits_by_mod[mi]:
            mod_hits_of[i].append(mi)
        for i in noncop_by_mod[mi]:
            mod_nc_of[i].append(mi)

    def add_del(i):
        nonlocal sum_x
        x_bool[i] = 1
        sum_x += 1
        for mi in range(m_mod):
            res[mi] -= 1.0 / phis[mi]
        for mi in mod_hits_of[i]:
            res[mi] += 1.0
        for mi in mod_nc_of[i]:
            res[mi] += 1.0 / phis[mi]

    if has_mid:
        add_del(mid_i)
    # Pick best endpoint of each Goldbach pair to minimize sum (res_d / eps_or_1)^2
    for i, j in G_pairs:
        # Compare L2 penalty of adding i vs j
        pen_i = 0.0
        pen_j = 0.0
        hi_set = set(mod_hits_of[i])
        hj_set = set(mod_hits_of[j])
        for mi in range(m_mod):
            di = (1.0 if mi in hi_set else 0.0) - 1.0 / phis[mi]
            dj = (1.0 if mi in hj_set else 0.0) - 1.0 / phis[mi]
            wt = phis[mi]
            pen_i += wt * (res[mi] + di) ** 2
            pen_j += wt * (res[mi] + dj) ** 2
        add_del(i if pen_i <= pen_j else j)

    # A positive tolerance is used as given. For a zero tolerance, target 1 in the search.
    target_tol = [max(eps[mi], 1.0 if tol_scale == 0.0 else eps[mi]) for mi in range(m_mod)]
    avail = set(non_G)
    while True:
        max_viol = max((abs(res[mi]) - target_tol[mi]) for mi in range(m_mod)) if m_mod > 0 else 0.0
        if max_viol <= 1e-9 or not avail:
            break
        # Pick non-Goldbach prime that decreases weighted violation energy most
        cur_e = sum((max(0.0, abs(res[mi]) - target_tol[mi]) ** 2) * phis[mi] for mi in range(m_mod))
        best_i = -1
        best_e = cur_e
        # Candidate pool: primes hitting the most violated modulus (huge speedup!)
        worst_mi = max(range(m_mod), key=lambda mi: abs(res[mi]) - target_tol[mi])
        if res[worst_mi] < 0:
            cands = [i for i in hits_by_mod[worst_mi] if i in avail]
        else:
            cands = list(avail)[:200]
        if not cands:
            cands = list(avail)[:200]
        for i in cands:
            hi_set = set(mod_hits_of[i])
            nc_set = set(mod_nc_of[i])
            e_new = 0.0
            for mi in range(m_mod):
                dlt = (1.0 if mi in hi_set else 0.0) - (0.0 if mi in nc_set else 1.0 / phis[mi])
                v = max(0.0, abs(res[mi] + dlt) - target_tol[mi])
                e_new += v * v * phis[mi]
            if e_new < best_e - 1e-12:
                best_e = e_new
                best_i = i
        if best_i < 0:
            break
        add_del(best_i)
        avail.remove(best_i)

    # Recompute coverage and the residual directly from the final Boolean set.
    for i, j in G_pairs:
        assert x_bool[i] + x_bool[j] >= 1
    if has_mid:
        assert x_bool[mid_i] == 1
    assert sum(x_bool) == sum_x
    exact_res = [
        Fraction(sum(x_bool[i] for i in hits_by_mod[j])) -
        Fraction(sum_x - sum(x_bool[i] for i in noncop_by_mod[j]), phis[j])
        for j in range(m_mod)
    ]
    assert all(abs(float(v) - r) < 1e-8 for v, r in zip(exact_res, res))
    max_res_bool = float(max(map(abs, exact_res), default=0))
    delta_bool = sum_x / pi_N
    return {
        "pi_N": pi_N,
        "K0": len(G_pairs),
        "r_P": 2 * len(G_pairs) + (1 if has_mid else 0),
        "m_mod": m_mod,
        "z": z,
        "G_z": G_z,
        "delta_raw": (len(G_pairs) + (1 if has_mid else 0)) / pi_N,
        "delta_sel": delta_sel,
        "delta_lp_lb": delta_lp_lb,
        "delta_bool": delta_bool,
        "max_res_bool": max_res_bool,
        "u_l1": sum(abs(v) for v in best_u),
    }


def run_adark_strike1(primes, spf, mu, is_p):
    t0 = time.perf_counter()
    print("=" * 92)
    print("STRIKE 1: SELBERG DIAGNOSTICS, MODEL EXTRAPOLATION AND LP WITNESS SEARCH")
    print("=" * 92)

    # [1A] A numerical slope and two distinct kernels. No transfer is implemented.
    print("\n[1A] Finite Selberg slopes and two-prime Buchstab-Selberg models:")
    for N in (1000, 2310, 5000, 10000):
        S_N = singular_series_goldbach(N, spf)
        gz_vals = {}
        for z in (100, 500, 2000, 8000):
            gz = 0.0
            for d in range(1, z + 1):
                if mu[d] != 0 and math.gcd(d, N) == 1:
                    gt = 1.0
                    for p, _ in factorize_int(d, spf):
                        gt /= (p - 2.0)
                    gz += gt
            gz_vals[z] = gz
        slope = (gz_vals[8000] - gz_vals[500]) * S_N / math.log(8000.0 / 500.0)
        assert abs(slope - 1.0) < 0.02, f"G_N slope mismatch: {slope}"
        print(f"  N={N:5d} (S(N)={S_N:.4f}): G_N(z)*S(N)/log(z) = z=100:{gz_vals[100]*S_N/math.log(100):.4f} | "
              f"z=2000:{gz_vals[2000]*S_N/math.log(2000):.4f} | z=8000:{gz_vals[8000]*S_N/math.log(8000):.4f} | "
              f"slope(500..8000)={slope:.5f}")

    # Ratio criterion, deterministic quadrature, and a separate sampled model.
    I012 = 1.0 + 0.5 + (math.pi ** 2 / 12.0 - 0.75)
    exp_g = math.exp(EULER_GAMMA)
    rat_zt = I012 / (exp_g - I012)
    assert rat_zt > 7.537 > 7.0
    grid, e_grid, B2, _ = grid_2p_two_sided_delta(0.50, grid_scale=1.0)
    refined, _, _, _ = grid_2p_two_sided_delta(0.50, grid_scale=1.25)
    assert grid > 0.125 and abs(grid - refined) < 2e-5
    assert 0.125 < refined < 0.12509 and grid < 0.12509
    sel_ew, d2_ew, e_ew, B_ew, B0_ew, _ = ewens_all_r_2p_two_sided_delta(
        L=400, theta=0.50, n_samples=32000, seed=20261225)
    extrapolated = 0.125 + (d2_ew - sel_ew)
    # Regression for this sample only. It cannot certify any limiting constant.
    assert extrapolated > 0.12509
    print(f"  Ratio expression = {rat_zt:.10f} > 7, a conditional strict-beat test.")
    print(f"  Grid estimate {100*grid:.10f}% (refined {100*refined:.10f}%, e={e_grid}, B2={B2:.8f}).")
    print(f"  Ewens_400 (32000 samples, seed=20261225): B+/B0 ~ {(B_ew-B0_ew)/B0_ew:.2f}, e={e_ew}.")
    print(f"  Sample {100*sel_ew:.5f}% -> {100*d2_ew:.5f}%; extrapolation {100*extrapolated:.7f}%."
          " No rigorous continuum or prime-error bound.")

    # [1B] Numerical search is retained for comparison with independent certificates.
    print("\n[1B] Search estimates: zero tolerance uses squarefree rows, positive tolerances use prime rows.")
    print("     For exact optima run certificates/finite/ip36/check.py. Bool is a greedy witness.")
    print(f"  {'N':>5s} {'pi':>4s} {'r_P':>4s} {'rho':>5s} {'S(N)':>5s} {'rho/8':>6s} | "
          f"{'raw_del':>7s} {'Sel_LB':>7s} {'LP_LB(0)':>8s} | "
          f"{'LP(.15sN)':>9s} {'Bool(.15)':>9s} {'LP(.5sN)':>8s} {'LP(1sN)':>7s} {'m_sqf':>5s}")
    print("  " + "-" * 112)
    for N in (1000, 2310, 5000, 10000):
        S_N = singular_series_goldbach(N, spf)
        res0 = solve_finite_prime_deletion_lp(N, is_p, spf, mu, mode="sqf", tol_scale=0.0)
        res015 = solve_finite_prime_deletion_lp(N, is_p, spf, mu, mode="prime", tol_scale=0.15)
        res050 = solve_finite_prime_deletion_lp(N, is_p, spf, mu, mode="prime", tol_scale=0.50)
        res100 = solve_finite_prime_deletion_lp(N, is_p, spf, mu, mode="prime", tol_scale=1.00)
        rho_N = res0["r_P"] / (S_N * N / (math.log(N) ** 2))
        assert res0["delta_lp_lb"] >= res0["delta_sel"] - 1e-9
        assert res0["delta_bool"] >= res0["delta_lp_lb"] - (res0["u_l1"] * res0["max_res_bool"]) / res0["pi_N"] - 1e-9
        assert res015["delta_bool"] >= res015["delta_lp_lb"] - 1e-9
        assert res015["max_res_bool"] <= 0.15 * math.sqrt(N) + 1e-6
        print(f"  {N:5d} {res0['pi_N']:4d} {res0['r_P']:4d} {rho_N:5.2f} {S_N:5.2f} {100*rho_N/8:5.2f}% | "
              f"{100*res0['delta_raw']:6.2f}% {100*res0['delta_sel']:6.2f}% {100*res0['delta_lp_lb']:7.2f}% | "
              f"{100*res015['delta_lp_lb']:8.2f}% {100*res015['delta_bool']:8.2f}% "
              f"{100*res050['delta_lp_lb']:7.2f}% {100*res100['delta_lp_lb']:6.2f}% {res0['m_mod']:5d}")

    print(f"[STRIKE 1 PASSED in {time.perf_counter()-t0:.2f}s]")


# =============================================================================
# SECTION 2: STRIKE 2 — 13th Adversary A_dark^{bal}(N) & Mirror-Balanced Dual
# =============================================================================

def build_adark_family(N, primes, is_p, spf, mu, lam, seed=20261225):
    """
    Construct finite Boolean examples with the same cardinality as P_N and
    no pair at the sampled N. Two variants add balanced semiprimes with
    p1 >= sqrt(N)/log(N)^1.20. A third adds 2*p, with a possible 4*p fallback,
    selecting rough odd parts of N-b. These are not existence or AP theorems.
    """
    rng = random.Random(seed + 997 * N)
    M = N // 2
    f_true = [1.0 if (2 <= n < N and is_p[n]) else 0.0 for n in range(N)]
    G_minus = [p for p in range(2, M) if is_p[p] and is_p[N - p]]
    has_mid = 1 if is_p[M] else 0
    K_need = len(G_minus) + has_mid

    # Start from A_del (exact minimal Goldbach deletion)
    base = list(f_true)
    D_del = []
    if has_mid:
        base[M] = 0.0
        D_del.append(M)
    for p in G_minus:
        d = p if rng.random() < 0.5 else (N - p)
        base[d] = 0.0
        D_del.append(d)

    sN = math.sqrt(N)
    L_band = math.log(N) ** 1.20
    p1_lo = max(3, int(math.ceil(sN / L_band)))
    p1_hi = int(math.isqrt(N))

    # Enumerate ALL ultra-balanced semiprimes S_bal(N; L_band)
    p_list_lo = [p for p in primes if p1_lo <= p <= p1_hi]
    S_bal = []
    S_bal_by_p1 = defaultdict(list)
    for p1 in p_list_lo:
        lim_p2 = (N - 1) // p1
        for p2 in primes:
            if p2 < p1:
                continue
            if p2 > lim_p2:
                break
            b = p1 * p2
            if b < N and b != M:
                S_bal.append((b, p1, p2))
                S_bal_by_p1[p1].append(b)

    # Filter to safe candidates whose reflection N - b is NOT currently in base (so r_A(N) = 0!)
    safe_bal = [(b, p1, p2) for (b, p1, p2) in S_bal if base[N - b] == 0.0]

    # Exact Selberg sieve at level D = sqrt(N), z = N^{1/4}
    z = int(math.isqrt(int(math.isqrt(N))))
    G_z, lam_d, _ = build_exact_selberg_weights(N, z, spf, mu)

    # Variant 1: A_dark^{bal, rand} (unweighted random selection avoiding {b, N-b} collision)
    cand_rand = list(safe_bal)
    rng.shuffle(cand_rand)
    B_rand = []
    used_rand = set()
    for b, p1, p2 in cand_rand:
        if (N - b) in used_rand:
            continue
        used_rand.add(b)
        B_rand.append(b)
        if len(B_rand) == K_need:
            break
    assert len(B_rand) == K_need, f"Not enough safe_bal at N={N}: {len(B_rand)} < {K_need}"
    f_bal_rand = list(base)
    for b in B_rand:
        f_bal_rand[b] = 1.0

    # Variant 2: A_dark^{bal, mir} (mirror-rebalanced: maximize W_Sel(N-b) & avoid small ell | (N-b),
    # while softly capping per-p1 count so max_{p<=sqrt(N)} #{b: p|b} stays small!)
    small_ells = [ell for ell in primes if ell <= max(13, int(math.log(N) * 1.6)) and N % ell != 0]
    scored = []
    for b, p1, p2 in safe_bal:
        m = N - b
        ws = eval_selberg_weight(m, z, lam_d, spf)
        small_hits = sum(1 for ell in small_ells if m % ell == 0)
        # Priority: high W_Sel, zero small_hits, then largest spf(N-b)
        scored.append((ws, -small_hits, spf[m], rng.random(), b, p1))
    scored.sort(reverse=True)
    p1_cap = max(2, int(math.ceil(2.2 * K_need / max(1, len(p_list_lo)))))
    B_mir = []
    used_mir = set()
    cnt_p1 = defaultdict(int)
    # First pass respecting per-p1 cap
    for _, _, _, _, b, p1 in scored:
        if (N - b) in used_mir or cnt_p1[p1] >= p1_cap:
            continue
        used_mir.add(b)
        cnt_p1[p1] += 1
        B_mir.append(b)
        if len(B_mir) == K_need:
            break
    # Fallback pass if cap was tight
    if len(B_mir) < K_need:
        for _, _, _, _, b, p1 in scored:
            if b in used_mir or (N - b) in used_mir:
                continue
            used_mir.add(b)
            B_mir.append(b)
            if len(B_mir) == K_need:
                break
    assert len(B_mir) == K_need
    f_bal_mir = list(base)
    for b in B_mir:
        f_bal_mir[b] = 1.0

    # Variant 3: choose b=2p with a rough odd part of N-b. The assertions below
    # test a low-modulus signed sum; they do not check a uniform A5 or A10 bound.
    mir_cands = []
    for p in primes:
        b = 2 * p
        if b >= N:
            break
        if p <= z or b == M or base[N - b] != 0.0:
            continue
        m_odd = N - b
        while m_odd % 2 == 0:
            m_odd //= 2
        if m_odd <= 1:
            continue
        # Score: prefer m_odd prime > z (tier 2), else m_odd semiprime q1*q2 with q1 > z (tier 1)
        if is_p[m_odd] and m_odd > z:
            mir_cands.append((2, m_odd, rng.random(), b))
        elif spf[m_odd] > z:
            q1 = spf[m_odd]
            q2 = m_odd // q1
            if is_p[q2] and q2 >= q1:
                mir_cands.append((1, q1, rng.random(), b))
    mir_cands.sort(reverse=True)
    B_mirbal = []
    used_mb = set()
    for _, _, _, b in mir_cands:
        m = N - b
        if b in used_mb or m in used_mb:
            continue
        used_mb.add(b)
        B_mirbal.append(b)
        if len(B_mirbal) == K_need:
            break
    # Fallback: any even b = 2*p or 4*p (p > z) with spf[odd(N-b)] > z
    if len(B_mirbal) < K_need:
        for mult in (2, 4):
            for p in primes:
                b = mult * p
                if b >= N:
                    break
                if p <= z or b == M or b in used_mb or (N - b) in used_mb or base[N - b] != 0.0:
                    continue
                m_odd = N - b
                while m_odd % 2 == 0:
                    m_odd //= 2
                if m_odd > 1 and spf[m_odd] > z:
                    used_mb.add(b)
                    B_mirbal.append(b)
                    if len(B_mirbal) == K_need:
                        break
            if len(B_mirbal) == K_need:
                break
    assert len(B_mirbal) == K_need, f"Not enough 2-mir at N={N}: {len(B_mirbal)} < {K_need}"
    f_mir_bal = list(base)
    for b in B_mirbal:
        f_mir_bal[b] = 1.0

    # Strict assertions: exact Boolean {0,1}, exact |A| = pi(N), exact r_A(N) = 0
    pi_N = int(round(sum(f_true)))
    for tag, vec in (("bal_rand", f_bal_rand), ("bal_mir", f_bal_mir), ("mir_bal", f_mir_bal)):
        assert all(v in (0.0, 1.0) for v in vec)
        assert int(round(sum(vec))) == pi_N, f"{tag} mass mismatch"
        r_v = sum(vec[m] * vec[N - m] for m in range(1, N))
        assert r_v == 0.0, f"{tag} has r_A(N)={r_v}"

    # Compute exact Selberg capacity over ALL S_bal(N; L_band)
    term1_del = sum(eval_selberg_weight(N - p, z, lam_d, spf) for p in D_del)
    cap_Sbal = sum(eval_selberg_weight(N - b, z, lam_d, spf) for b, _, _ in S_bal)
    meta = {
        "pi_N": pi_N,
        "K_need": K_need,
        "p1_lo": p1_lo,
        "p1_hi": p1_hi,
        "L_band": L_band,
        "S_bal_cnt": len(S_bal),
        "z": z,
        "G_z": G_z,
        "lam_d": lam_d,
        "D_del": D_del,
        "B_rand": B_rand,
        "B_mir": B_mir,
        "B_mirbal": B_mirbal,
        "term1_del": term1_del,
        "cap_Sbal": cap_Sbal,
    }
    return {
        "TRUE": f_true,
        "A_del": base,
        "A_dark_rand": f_bal_rand,
        "A_dark_mir": f_bal_mir,
        "A_dark_2mir": f_mir_bal,
    }, meta


def max_nonprinc_char_diff(f_adv, f_true, N, primes):
    """Numerical peak over prime ell <= sqrt(N) and nonprincipal characters."""
    D_lim = int(math.isqrt(N))
    # Collect nonzero differences diff[n] = f_adv[n] - f_true[n]
    nz = [(n, f_adv[n] - f_true[n]) for n in range(1, N) if abs(f_adv[n] - f_true[n]) > 1e-12]
    if not nz:
        return 0.0, 0
    sN = math.sqrt(N)
    max_val = 0.0
    worst_q = 0
    # All prime moduli up to the declared cutoff. Values use floating-point roots.
    for q in primes:
        if q > D_lim:
            break
        if q == 2:
            continue
        # Find primitive root mod q
        g = 2
        facs = set()
        t = q - 1
        d = 2
        while d * d <= t:
            while t % d == 0:
                facs.add(d)
                t //= d
            d += 1
        if t > 1:
            facs.add(t)
        while any(pow(g, (q - 1) // f, q) == 1 for f in facs):
            g += 1
        dlog = [0] * q
        cur = 1
        for j in range(q - 1):
            dlog[cur] = j
            cur = (cur * g) % q
        # Bucket diff by discrete log
        bins = [0.0] * (q - 1)
        for n, dv in nz:
            r = n % q
            if r != 0:
                bins[dlog[r]] += dv
        ord_q = q - 1
        for k in range(1, ord_q):
            re = 0.0
            im = 0.0
            ang0 = -2.0 * math.pi * k / ord_q
            for j in range(ord_q):
                bv = bins[j]
                if bv != 0.0:
                    a = ang0 * j
                    re += bv * math.cos(a)
                    im += bv * math.sin(a)
            mag = math.hypot(re, im) / sN
            if mag > max_val:
                max_val = mag
                worst_q = q
    return max_val, worst_q


def sidon_audit(vec, N, is_p, spf, exact_e4=True):
    """
    Compute Multiplicative Sidon W2.1 diagnostics:
      - |A cap (A * A)| (number of n in A writable as a*b with a, b in A)
      - E_x^{off}(A) (exact if exact_e4 else exact lower bound from shared-factor quadruples)
      - E_x^{off}(A > sqrt(N)) (proving deleting ALL primes <= sqrt(N) still cannot evade W2.1!)
    """
    elems = [n for n in range(2, N) if vec[n] > 0.5]
    elem_set = set(elems)
    sN = int(math.isqrt(N))

    # 1. Exact |A cap (A * A)|
    small_elems = [a for a in elems if a <= sN]
    in_AA = set()
    for a in small_elems:
        lim = (N - 1) // a
        for b in elems:
            if b < a:
                continue
            if b > lim:
                break
            ab = a * b
            if ab in elem_set:
                in_AA.add(ab)

    # 2. Exact lower bound on E_x^{off}(A > sqrt(N)) via (p1*p2)*p3 = (p1*p3)*p2 where p1*p2, p1*p3, p2, p3 in A > sqrt(N)
    big_set = {x for x in elems if x > sN}
    by_p1 = defaultdict(int)
    for b in big_set:
        if not is_p[b]:
            facs = factorize_int(b, spf)
            if len(facs) == 2 and facs[0][1] == 1 and facs[1][1] == 1:
                p1, p2 = facs[0][0], facs[1][0]
                if p2 in big_set:
                    by_p1[p1] += 1
    e4_big_lb = sum(4 * c * (c - 1) for c in by_p1.values())  # 8 * C(c, 2) ordered quadruples

    # 3. Full E_x^{off}(A) only when exact_e4 is requested by the caller.
    e4_exact = None
    if exact_e4:
        prod_cnt = defaultdict(int)
        m = len(elems)
        for i in range(m):
            ai = elems[i]
            for j in range(i, m):
                prod_cnt[ai * elems[j]] += 1 if i == j else 2
        # Off-diagonal = sum_v cnt[v]^2 - (sum_{a,b} 1_{a=b} + 2*sum_{a<b} 1) = sum cnt[v]^2 - (2*m^2 - m)
        total_e4 = sum(c * c for c in prod_cnt.values())
        diag = 2 * m * m - m
        e4_exact = total_e4 - diag
    return len(in_AA), e4_exact, e4_big_lb


def run_adark_strike2(primes, spf, mu, lam, is_p):
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("STRIKE 2: FINITE COMPOSITE SWAPS, PRINCIPAL COUNTS AND SELBERG RESIDUALS")
    print("=" * 92)

    print("\n[2A] Sampled diagnostics at N in {1000, 2310, 10000, 30000}:")
    for N in (1000, 2310, 10000, 30000):
        fam, meta = build_adark_family(N, primes, is_p, spf, mu, lam)
        f_t = fam["TRUE"]
        pi_N = meta["pi_N"]
        sN = math.sqrt(N)
        D_lim = int(math.isqrt(N))
        z = meta["z"]
        lam_d = meta["lam_d"]
        p1_lo = meta["p1_lo"]

        # Numerical L4 norm via FFT autoconvolution.
        l4_true = sum(v * v for v in autoconv_fft(f_t)) ** 0.25

        print(f"\n  --- Target N = {N} (pi={pi_N}, K0={meta['K_need']}, p1 in [{p1_lo}, {D_lim}], "
              f"|S_bal|={meta['S_bal_cnt']}, z={z}) ---")
        print(f"      Selberg sample: Term1(D_del)={meta['term1_del']:.2f} vs "
              f"TOTAL S_bal W_Sel={meta['cap_Sbal']:.2f} (ratio={meta['cap_Sbal']/meta['term1_del']:.3f}, "
              f"mean W_Sel on S_bal={meta['cap_Sbal']/meta['S_bal_cnt']:.4f})")
        print(f"      {'Model':<14s} | {'||D||2/||P||2':>13s} {'L4/T':>6s} | "
              f"{'Prin<lo':>7s} {'MaxP/sN':>7s} {'L1_Pr/K0':>8s} | "
              f"{'W_Sel(D)':>8s} {'MaxChi':>6s} {'SumC<=z':>7s} | {'|A*A|':>5s} {'E4_big>sN':>9s}")
        print("      " + "-" * 107)

        for name in ("TRUE", "A_del", "A_dark_rand", "A_dark_mir", "A_dark_2mir"):
            f = fam[name]
            d_l2 = math.sqrt(sum((f_t[n] - f[n]) ** 2 for n in range(1, N))) / math.sqrt(pi_N)
            l4_f = sum(v * v for v in autoconv_fft(f)) ** 0.25

            # Principal AP audit: counts #{n in A : p | n} for primes p <= sqrt(N)
            prin_below_lo = 0
            max_prin = 0
            l1_prin_all = 0
            l1_prin_below = 0
            for p in primes:
                if p > D_lim:
                    break
                cnt = sum(1 for n in range(p, N, p) if f[n] > 0.5)
                # Excess over TRUE (TRUE has cnt = 1 for prime p < N)
                exc = abs(cnt - (1 if f_t[p] > 0.5 else 0))
                l1_prin_all += exc
                if p < p1_lo:
                    l1_prin_below += exc
                    if cnt > prin_below_lo:
                        prin_below_lo = cnt
                if cnt > max_prin:
                    max_prin = cnt

            # Exact Selberg witness sum_{n} (1_P - 1_A)(n) * W_Sel(N - n)
            ws_diff = 0.0
            for n in range(1, N):
                dn = f_t[n] - f[n]
                if dn != 0.0:
                    ws_diff += dn * eval_selberg_weight(N - n, z, lam_d, spf)

            # Sum of mirror-character shifts sum_{ell <= z, ell nmid N} (C_ell(A) - C_ell(P))
            sum_c_low = 0.0
            for ell in primes:
                if ell > z:
                    break
                if N % ell == 0:
                    continue
                # C_ell(A) - C_ell(P) = sum_{n==N mod ell} (A-P) - (1/(ell-1)) sum_{ell nmid n} (A-P)
                c_hit = sum((f[n] - f_t[n]) for n in range(1, N) if n % ell == (N % ell))
                c_cop = sum((f[n] - f_t[n]) for n in range(1, N) if n % ell != 0)
                sum_c_low += (c_hit - c_cop / (ell - 1))

            max_chi, _ = max_nonprinc_char_diff(f, f_t, N, primes)
            in_AA, e4_ex, e4_big = sidon_audit(f, N, is_p, spf, exact_e4=(N <= 2500))

            # Structural checks on these finite examples only.
            if name in ("A_dark_rand", "A_dark_mir"):
                assert prin_below_lo <= 1, f"{name} leaked prime < p1_lo: {prin_below_lo}"
                assert l1_prin_below <= meta["K_need"]  # only deleted Goldbach primes < p1_lo
                assert abs(l1_prin_all - meta["K_need"]) <= 2 * D_lim  # L1 sum = K0 + O(pi(sqrt(N)))
                assert in_AA > 0
            if name == "A_dark_2mir":
                tiny_del = sum(1 for p in meta["D_del"] if (N - p) <= z or p <= z)
                assert abs(ws_diff) <= tiny_del + 1e-9, f"A_dark_2mir failed Selberg O(pi(z)): {ws_diff} vs {tiny_del}"
                assert abs(sum_c_low) <= 2.0 * tiny_del + 2.0, f"A_dark_2mir leaked C_ell<=z: {sum_c_low}"
                # Compute individual differences up to sqrt(N), including the
                # range omitted by the low signed aggregate. Each is rational.
                def delta_c(ell):
                    def centered(xs):
                        hits = sum((N - x) % ell == 0 for x in xs)
                        return hits - Fraction(sum(x % ell != 0 for x in xs), ell - 1)
                    return centered(meta["B_mirbal"]) - centered(meta["D_del"])
                diffs = {ell: delta_c(ell) for ell in primes if ell <= D_lim and N % ell}
                assert abs(float(sum(dc for ell, dc in diffs.items() if ell <= z)) - sum_c_low) < 1e-10
                upper = [ell for ell, dc in diffs.items() if ell > z and dc]
                assert len(upper) == {1000: 8, 2310: 7, 10000: 19, 30000: 32}[N]
                if N == 10000:
                    assert diffs[23] == 10 and sum_c_low == 0
                four_p = sum(b % 4 == 0 for b in meta["B_mirbal"])
                assert four_p == 0
                print(f"      2-mir: {four_p} fallback 4p, {len(upper)} nonzero C differences above z,"
                      f" peak |delta C|={max(map(abs, diffs.values()))}. No uniform A10 test.")

            e4_str = f"{e4_big:9d}" if e4_ex is None else f"{e4_big:4d}({e4_ex})"
            print(f"      {name:<14s} | {d_l2:13.4f} {l4_f/l4_true:6.3f} | "
                  f"{prin_below_lo:7d} {max_prin/sN:7.3f} {l1_prin_all/meta['K_need']:8.3f} | "
                  f"{ws_diff:+8.2f} {max_chi:6.3f} {sum_c_low:+7.1f} | {in_AA:5d} {e4_str:>9s}")

    # [2B] Numerical scale comparison, without a lower bound for K0.
    print("\n[2B] Finite capacity ratios S_bal(N; log N) vs K0, not asymptotic bounds:")
    print(f"  {'N':>7s} | {'K0':>5s} | {'|S_bal|':>7s} {'Theory':>7s} | {'RoughComp/K0':>12s} {'All_W/K0':>9s} {'16*ll/log':>10s}")
    print("  " + "-" * 74)
    for N in (5000, 10000, 30000, 60000, 100000):
        M = N // 2
        K0 = sum(1 for p in range(2, M) if is_p[p] and is_p[N - p]) + (1 if is_p[M] else 0)
        L_b = math.log(N)
        sN = math.sqrt(N)
        p1_lo = max(3, int(math.ceil(sN / L_b)))
        p1_hi = int(math.isqrt(N))
        z = int(math.isqrt(p1_hi))
        G_z, lam_d, _ = build_exact_selberg_weights(N, z, spf, mu)
        s_cnt = 0
        ws_tot = 0.0
        rough_comp = 0
        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            lim_p2 = (N - 1) // p1
            for p2 in primes:
                if p2 < p1:
                    continue
                if p2 > lim_p2:
                    break
                b = p1 * p2
                m = N - b
                s_cnt += 1
                ws_tot += eval_selberg_weight(m, z, lam_d, spf)
                if not is_p[m] and spf[m] > z:
                    rough_comp += 1
        th_cnt = 4.0 * N * (math.log(L_b) - 0.5) / (math.log(N) ** 2)
        asymp = 16.0 * (math.log(L_b) - 0.5) / math.log(N)
        print(f"  {N:7d} | {K0:5d} | {s_cnt:7d} {th_cnt:7.0f} | {rough_comp/max(1,K0):12.3f} {ws_tot/max(1,K0):9.3f} {asymp:10.3f}")

    print(f"[STRIKE 2 PASSED in {time.perf_counter()-t0:.2f}s]")


# =============================================================================
# SECTION 3: STRIKE 3 — Three Non-Linear Prime-Specific Probes Beyond Linear H_D
# =============================================================================

def gowers_u3_and_mirror(vec, N):
    """
    Exact sparse computation of:
      1. Unnormalized Gowers U^3 sum U3(A) = sum_h E_+(Delta_h A) = sum_{x,h1,h2,h3} prod A(x+w.h)
      2. Reflection-coupled U^3-mirror sum U3_mir(A; N) = sum_h sum_s r_{Delta_h A}(s) * r_{Delta_h(R_N A)}(s)
      3. Slice s = N - h and its fraction of this sum (not a general operator concentration).
    """
    nz = [n for n in range(1, N) if vec[n] != 0.0]
    m = len(nz)
    # Build difference lists: for each shift h in [-(N-1), N-1], list of (x, vec[x]*vec[x+h])
    by_h = defaultdict(list)
    for i in range(m):
        x = nz[i]
        vx = vec[x]
        for j in range(m):
            y = nz[j]
            by_h[y - x].append((x, vx * vec[y]))

    u3_total = 0.0
    u3_mir_total = 0.0
    u3_mir_slice = 0.0

    # Delta_h(R_N A)(x) = Delta_{-h}A(N-x), hence r_mirror(s) = r_{-h}(2N-s).
    r_by_h = {}
    for h, pts in by_h.items():
        rc = defaultdict(float)
        k = len(pts)
        for i in range(k):
            xi, wi = pts[i]
            rc[2 * xi] += wi * wi
            for j in range(i + 1, k):
                xj, wj = pts[j]
                rc[xi + xj] += 2.0 * wi * wj
        r_by_h[h] = rc
        u3_total += sum(v * v for v in rc.values())

    for h, rc in r_by_h.items():
        rc_neg = r_by_h.get(-h)
        if not rc_neg:
            continue
        for s, val in rc.items():
            # Equivalently use the +h table at 2*N-s-2*h. Do not shift twice.
            v2 = rc_neg.get(2 * N - s, 0.0)
            assert v2 == rc.get(2 * N - s - 2 * h, 0.0)
            if v2 != 0.0:
                u3_mir_total += val * v2
                if s == N - h:
                    u3_mir_slice += val * v2

    kappa_u3 = u3_mir_slice / max(1e-12, u3_mir_total)
    return u3_total, u3_mir_total, u3_mir_slice, kappa_u3

def check_reflection_boundaries(is_p, spf, lam, tau):
    """Direct pair enumeration on the reflected vector, including the midpoint."""
    for n in range(4, 21):
        f = [int(b) for b in is_p[:n]]
        ref = [0] + f[:0:-1]

        def pairs(vec, h):
            delta = [(x, vec[x] * vec[x+h]) for x in range(1, n) if 1 <= x+h < n]
            sums = defaultdict(int)
            for x, a in delta:
                for y, b in delta:
                    sums[x+y] += a*b
            return sums

        truth = cut = 0
        for h in range(1-n, n):
            r, q = pairs(f, h), pairs(ref, h)
            truth += sum(v * q[s] for s, v in r.items())
            cut += r[n-h] * q[n-h]
        assert gowers_u3_and_mirror(f, n)[1:3] == (truth, cut)
        if n in (8, 9):
            assert truth == {8: 24, 9: 32}[n]

    # For N=10 the middle prime 5 is deleted in both flip outcomes. Even the
    # off-diagonal part of R_8 loses the two ordered pairs (3,5) and (5,3).
    outcomes = {}
    for seed in range(32):
        models, _ = build_base_models(10, is_p, spf, lam, seed)
        a, b = models["TRUE"], models["f_flip"]
        outcomes[b[3]] = sum(a[x]*a[8-x] - b[x]*b[8-x] for x in range(1, 8) if x != 4)
        assert sum((a[x] - b[x]) * tau[10-x] for x in range(1, 10)) == 2
    assert outcomes == {0: 2, 2: 2}
    for k in (32, 64, 128):
        n = 2**k
        assert 2*k**6 < n-1
        center = Fraction(1, k**2)
        norm_sq = center**2 + (1-center)**2 / k**6
        assert center**2 / norm_sq > Fraction(99, 100)
    print("  Direct mirror sums N=4..20, midpoint correction N=10, and mass-one weight bounds checked.")
def run_adark_strike3(primes, spf, mu, lam, tau, is_p):
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("STRIKE 3: THREE NONLINEAR DIAGNOSTICS AND ODD-N CONTROLS")
    print("=" * 92)

    # Build full battery on N in {1000, 1001, 2310, 2311, 10000, 10001}
    targets = (1000, 1001, 2310, 2311, 10000, 10001)
    check_reflection_boundaries(is_p, spf, lam, tau)

    # ---- [3A] Shifted-Divisor / Titchmarsh Prime-Pair Functional ----
    print("\n[3A] Titchmarsh Shifted-Divisor T_div(A; N) = sum A(n)*d(N-n) & Paired T_div^{(2)}:")
    print(f"  {'N':>5s} {'Par':>4s} | {'T_div(P)':>9s} {'C_emp':>6s} {'C_Tit':>6s} {'G_frac':>6s} | "
          f"{'A_del':>6s} {'Aquart':>6s} {'f_flip':>6s} {'Ad_mir':>6s} {'Ad_2m':>6s} | "
          f"{'T2_Rz: w-/wev':>13s}")
    print("  " + "-" * 105)
    tdiv_even_cache = {}
    for N in targets:
        base_m, _ = build_base_models(N, is_p, spf, lam)
        f_t = base_m["TRUE"]
        T_p = sum(f_t[n] * tau[N - n] for n in range(1, N))
        c_emp = T_p / N
        c_th = titchmarsh_constant(N, spf)
        g_contrib = sum(f_t[n] * f_t[N - n] * tau[N - n] for n in range(1, N))
        g_frac = g_contrib / T_p

        # Paired T_div^{(2)} on R_z (z = N^{1/3}) for bivariate w_- and w_evil
        z_rz = cube_root_floor(N)
        t2_rz_T, t2_rz_wm, t2_rz_wev = 0.0, 0.0, 0.0
        for m in range(2, N - 1):
            n = N - m
            if spf[m] > z_rz and spf[n] > z_rz:
                w_div = tau[m + 2] * tau[n + 2]
                t2_rz_T += w_div
                t2_rz_wm += (1.0 - lam[m] * lam[n]) * w_div
                pm = 1.0 if is_p[m] else 0.0
                pn = 1.0 if is_p[n] else 0.0
                t2_rz_wev += (1.0 + pm * lam[n]) * (1.0 + lam[m] * pn) * w_div

        if N % 2 == 0:
            expected_t = {1000: (10,13,213,260), 2310: (4568,5305,4792,5305),
                          10000: (2012,2373,103,113)}
            a, b, c, d = expected_t[N]
            assert b * t2_rz_wm == a * t2_rz_T and d * t2_rz_wev == c * t2_rz_T
            tdiv_even_cache[N] = T_p
            fam, _ = build_adark_family(N, primes, is_p, spf, mu, lam)
            ratios = {}
            for k, vec in (
                ("A_del", base_m["A_del"]),
                ("A_quarter", base_m["A_quarter"]),
                ("f_flip", base_m["f_flip"]),
                ("Ad_mir", fam["A_dark_mir"]),
                ("Ad_2m", fam["A_dark_2mir"]),
            ):
                ratios[k] = sum(vec[n] * tau[N - n] for n in range(1, N)) / T_p
            # EXACT identity check: f_flip preserves T_div identically (except optional N/2 if prime)!
            mid = N // 2
            mid_shift = 2.0 if is_p[mid] else 0.0
            assert abs(sum(base_m["f_flip"][n] * tau[N - n] for n in range(1, N)) - (T_p - mid_shift)) < 1e-9
            # Paired T_div^{(2)} is EXACT 0 on all univariate zero-Goldbach adversaries
            for vec in (base_m["A_del"], base_m["A_quarter"], base_m["f_flip"], fam["A_dark_mir"], fam["A_dark_2mir"]):
                assert sum(vec[m] * vec[N - m] * tau[m + 2] * tau[N - m + 2] for m in range(1, N)) == 0.0
            print(f"  {N:5d} EVEN | {T_p:9.0f} {c_emp:6.3f} {c_th:6.3f} {100*g_frac:5.2f}% | "
                  f"{ratios['A_del']:6.4f} {ratios['A_quarter']:6.4f} {ratios['f_flip']:6.4f} "
                  f"{ratios['Ad_mir']:6.4f} {ratios['Ad_2m']:6.4f} | "
                  f"{t2_rz_wm/t2_rz_T:5.3f} / {t2_rz_wev/t2_rz_T:5.3f}")
        else:
            rev = T_p / tdiv_even_cache[N - 1]
            assert rev > 2.0, f"Odd-N reversal failed at {N}: {rev}"
            print(f"  {N:5d} ODD! | {T_p:9.0f} {c_emp:6.3f} {c_th:6.3f} {100*g_frac:5.2f}% | "
                  f"   *** ODD/EVEN REVERSAL = {rev:4.2f}x (THEORY {c_th/titchmarsh_constant(N-1,spf):4.2f}x) ***   | "
                  f"  Rz = 0 (odd)")

    # ---- [3B] Cubic Twin/Cousin/Sexy-Goldbach G_{2h} & Uncoupled Gallagher pi_2 ----
    print("\n[3B] Cubic Twin/Cousin/Sexy-Goldbach G_{2h}(A; N) & Uncoupled Gallagher pi_2(A; 2h):")
    print(f"  {'N':>5s} {'Par':>4s} | {'G_2(P/HL)':>10s} {'G_4(P/HL)':>10s} {'G_6(P/HL)':>10s} | "
          f"{'AllUniv':>7s} | {'G6_Rz: w-/wev/w3':>16s} | {'pi2_6(P)':>8s} {'Adel/flp/Ad/Aq':>21s}")
    print("  " + "-" * 108)
    pi2_even_cache = {}
    for N in targets:
        base_m, _ = build_base_models(N, is_p, spf, lam)
        f_t = base_m["TRUE"]
        g_p = {}
        g_hl = {}
        for h2 in (2, 4, 6):
            g_p[h2] = sum(f_t[n] * f_t[n + h2] * f_t[N - n] for n in range(1, N - h2))
            s3 = singular_series_cubic(N, h2, primes)
            g_hl[h2] = s3 * N / (math.log(N) ** 3)
        pi2_6 = sum(f_t[n] * f_t[n + 6] for n in range(1, N - 6))

        if N % 2 == 1:
            assert g_p[2] == 0.0 and g_p[4] == 0.0 and g_p[6] == 0.0
            assert abs(pi2_6 - pi2_even_cache[N - 1]) < 1e-12
            print(f"  {N:5d} ODD! | {g_p[2]:4.0f}/{g_hl[2]:5.1f} {g_p[4]:4.0f}/{g_hl[4]:5.1f} {g_p[6]:4.0f}/{g_hl[6]:5.1f} | "
                  f"EXACT 0 |  G_{'{2h}'} PASSES ODD | {pi2_6:8.0f}  IDENTICAL TO EVEN!")
        else:
            pi2_even_cache[N] = pi2_6
            fam, _ = build_adark_family(N, primes, is_p, spf, mu, lam)
            # Check exact 0 on all 5 univariate zero-Goldbach adversaries
            max_u = 0.0
            for vec in (base_m["A_del"], base_m["A_quarter"], base_m["f_flip"], fam["A_dark_mir"], fam["A_dark_2mir"]):
                for h2 in (2, 4, 6):
                    max_u = max(max_u, abs(sum(vec[n] * vec[n + h2] * vec[N - n] for n in range(1, N - h2))))
            assert max_u == 0.0
            # Bivariate w_-, w_evil AND trivariate w_3 = 1 + lam(a)*lam(b)*lam(c) on R_z (z = N^{1/3})
            z_rz = cube_root_floor(N)
            g6_T, g6_wm, g6_wev, g6_w3 = 0.0, 0.0, 0.0, 0.0
            for n in range(2, N - 6):
                m = N - n
                a2 = n + 6
                if spf[n] > z_rz and spf[m] > z_rz and spf[a2] > z_rz:
                    g6_T += 1.0
                    g6_wm += (1.0 - lam[n] * lam[m])
                    pn = 1.0 if is_p[n] else 0.0
                    pm = 1.0 if is_p[m] else 0.0
                    g6_wev += (1.0 + pn * lam[m]) * (1.0 + lam[n] * pm)
                    g6_w3 += (1.0 + lam[n] * lam[a2] * lam[m])  # EXACT 0 on all prime triples!
            expected_g6 = {1000: ((23,29), (49,58), (32,29)),
                           2310: ((41,52), (43,52), (51,52)),
                           10000: ((110,117), (79,78), (110,117))}
            for value, (num, den) in zip((g6_wm, g6_wev, g6_w3), expected_g6[N]):
                assert value * den == num * g6_T
            # Uncoupled Gallagher pi_2(A; 6) ratios
            r_adel = sum(base_m["A_del"][n] * base_m["A_del"][n + 6] for n in range(1, N - 6)) / pi2_6
            r_flp = sum(base_m["f_flip"][n] * base_m["f_flip"][n + 6] for n in range(1, N - 6)) / pi2_6
            r_ad = sum(fam["A_dark_mir"][n] * fam["A_dark_mir"][n + 6] for n in range(1, N - 6)) / pi2_6
            r_aq = sum(base_m["A_quarter"][n] * base_m["A_quarter"][n + 6] for n in range(1, N - 6)) / pi2_6
            print(f"  {N:5d} EVEN | {g_p[2]:4.0f}/{g_hl[2]:5.1f} {g_p[4]:4.0f}/{g_hl[4]:5.1f} {g_p[6]:4.0f}/{g_hl[6]:5.1f} | "
                  f"    0.0 | {g6_wm/g6_T:4.2f}/{g6_wev/g6_T:4.2f}/{g6_w3/g6_T:4.2f} | "
                  f"{pi2_6:8.0f} {r_adel:4.2f}/{r_flp:4.2f}/{r_ad:4.2f}/{r_aq:4.2f}")

    # ---- [3C] Additive Energy E_+(A), Exact Gowers U^3 & U^3-Mirror, Quadratic-Phase Weyl ----
    print("\n[3C] Additive Energy E_+(A), Exact Gowers U^3 & Reflection-Coupled U^3-Mirror:")
    print(f"  {'N':>5s} {'Par':>4s} | {'E_+(P)':>11s} {'r^2/E_+':>8s} {'kap_H':>7s} | "
          f"{'E+: Adel/flp/Ad/Aq':>21s} | {'U3_mir(P)':>11s} {'slice/U3':>7s} {'U3m: Adel/flp/Ad/Aq':>21s}")
    print("  " + "-" * 116)
    ep_even_cache = {}
    u3m_even_cache = {}
    for N in targets:
        base_m, _ = build_base_models(N, is_p, spf, lam)
        f_t = base_m["TRUE"]
        r_t = autoconv_fft(f_t)
        ep_t = sum(v * v for v in r_t)
        punc = (r_t[N] ** 2) / ep_t
        # Numerical autoconvolution Hankel Hilbert-Schmidt reflection concentration kappa_refl(T_A)
        h_frob2 = sum((N - 1 - abs(x - N)) * (r_t[x] ** 2) for x in range(2, 2 * N - 1))
        kap_h = ((N - 1) * (r_t[N] ** 2)) / h_frob2

        do_u3 = (N <= 2500)
        if do_u3:
            u3_t, u3m_t, mirror_slice, kap_u3 = gowers_u3_and_mirror(f_t, N)
            expected = {1000: (5434588,36704), 1001: (5361712,0),
                        2310: (100689688,1786260), 2311: (54588600,6)}
            assert (u3m_t, mirror_slice) == expected[N]
        else:
            u3_t, u3m_t, kap_u3 = 0.0, 0.0, 0.0

        if N % 2 == 1:
            assert abs(ep_t - ep_even_cache[N - 1]) < 1e-6  # Exact P_{N+1} == P_N!
            if do_u3:
                rat_odd = u3m_t / u3m_even_cache[N - 1]
                # The old >0.70 regression used a second shift in the negative-h table.
                assert round(rat_odd, 6) == {1001: 0.986590, 2311: 0.542147}[N]
                u3_str = f"{u3m_t:11.0f} {kap_u3:7.5f}  ODD/EVEN={rat_odd:.6f}"
            else:
                u3_str = "       (N=10001 E_+ IDENTICAL TO 10000!)   "
            print(f"  {N:5d} ODD! | {ep_t:11.0f} {punc:8.6f} {kap_h:7.5f} | "
                  f"  IDENTICAL TO EVEN!  | {u3_str}")
        else:
            assert abs(ep_t - {1000: 1163832, 2310: 8871919, 10000: 340876453}[N]) < 1e-5
            ep_even_cache[N] = ep_t
            fam, _ = build_adark_family(N, primes, is_p, spf, mu, lam)
            e_r = {}
            for k, vec in (
                ("Adel", base_m["A_del"]),
                ("flp", base_m["f_flip"]),
                ("Ad", fam["A_dark_mir"]),
                ("Aq", base_m["A_quarter"]),
            ):
                rv = autoconv_fft(vec)
                e_r[k] = sum(v * v for v in rv) / ep_t
            # Verify two-sided bracketing A_del < TRUE < f_flip!
            assert e_r["Adel"] < 1.0 < e_r["flp"]
            if do_u3:
                u3m_even_cache[N] = u3m_t
                um_r = {}
                for k, vec in (
                    ("Adel", base_m["A_del"]),
                    ("flp", base_m["f_flip"]),
                    ("Ad", fam["A_dark_mir"]),
                    ("Aq", base_m["A_quarter"]),
                ):
                    _, um_v, cut_v, _ = gowers_u3_and_mirror(vec, N)
                    assert cut_v == 0
                    um_r[k] = um_v / u3m_t
                assert um_r["Adel"] < 1.0 < um_r["flp"]
                u3_str = (f"{u3m_t:11.0f} {kap_u3:7.5f} "
                          f"{um_r['Adel']:4.2f}/{um_r['flp']:4.2f}/{um_r['Ad']:4.2f}/{um_r['Aq']:4.2f}")
            else:
                # Also compute U^2-mirror sum_x r(x)*r(2N-x) at N=10000
                u2m_t = sum(r_t[x] * r_t[2 * N - x] for x in range(2, 2 * N - 1))
                u3_str = f"U2_mir={u2m_t:.3e}, kap_U2m={(r_t[N]**2)/u2m_t:.6f}"
            print(f"  {N:5d} EVEN | {ep_t:11.0f} {punc:8.6f} {kap_h:7.5f} | "
                  f"{e_r['Adel']:4.2f}/{e_r['flp']:4.2f}/{e_r['Ad']:4.2f}/{e_r['Aq']:4.2f} | {u3_str}")

    # Quadratic-Phase Weyl Identity M_2(A; N) == r_A(N) + Major/Minor Arc Leakage on N = 1000
    N_q = 1000
    base_q, _ = build_base_models(N_q, is_p, spf, lam)
    fam_q, _ = build_adark_family(N_q, primes, is_p, spf, mu, lam)
    # Exact quadratic additive energy E_+^{(2)}(A) = sum_{a^2+b^2=c^2+d^2} A(a)A(b)A(c)A(d)
    # Direct sparse sums on a^2+b^2.
    def quad_energy(vec):
        nz = [(n, vec[n]) for n in range(1, N_q) if vec[n] != 0.0]
        cnt = defaultdict(float)
        m = len(nz)
        for i in range(m):
            a, va = nz[i]
            a2 = a * a
            cnt[2 * a2] += va * va
            for j in range(i + 1, m):
                b, vb = nz[j]
                cnt[a2 + b * b] += 2.0 * va * vb
        return sum(v * v for v in cnt.values())

    # The full signed integral is r_A(N), since x^2=(N-y)^2 forces x=N-y.
    # Use reduced arcs q <= 8 with half-width 1/(2*N^2) throughout.
    def eval_W2_pair(vec, alpha):
        re1 = im1 = re2 = im2 = 0.0
        twopi = 2.0 * math.pi * alpha
        for n in range(1, N_q):
            v = vec[n]
            if v != 0.0:
                ang1 = twopi * (n * n)
                ang2 = twopi * ((N_q - n) * (N_q - n))
                re1 += v * math.cos(ang1)
                im1 += v * math.sin(ang1)
                re2 += v * math.cos(ang2)
                im2 += v * math.sin(ang2)
        return re1 * re2 + im1 * im2  # Re(W2(A) * conj(W2(R_N A)))

    qe_t = quad_energy(base_q["TRUE"])
    qe_adel = quad_energy(base_q["A_del"]) / qe_t
    qe_flp = quad_energy(base_q["f_flip"]) / qe_t
    qe_ad = quad_energy(fam_q["A_dark_mir"]) / qe_t
    qe_aq = quad_energy(base_q["A_quarter"]) / qe_t
    assert qe_adel < 1.0 < qe_flp
    # Integrate each frequency analytically and compare to the four-midpoint estimate.
    # c_q(t) = sum_{d|gcd(t,q)} d mu(q/d) is periodic modulo q.
    period = math.lcm(*range(1, 9))
    coefficients = [
        sum(d * mu[q // d] for q in range(1, 9) for d in range(1, q+1) if q % d == 0 and t % d == 0)
        for t in range(period)
    ]
    rad = 1 / (2*N_q*N_q)

    def integrate_arcs(vec):
        support = [(i, v) for i, v in enumerate(vec) if v]
        def kernel(t):
            factor = math.sin(2 * math.pi * rad * t) / (math.pi * t) if t else 2 * rad
            return coefficients[t % period] * factor
        return math.fsum(a*b*kernel(i*i - (N_q-j)**2) for i,a in support for j,b in support)

    full_vals = {}
    maj_vals = {}
    for k, vec in (
        ("TRUE", base_q["TRUE"]),
        ("A_del", base_q["A_del"]),
        ("f_flip", base_q["f_flip"]),
        ("A_dark_mir", fam_q["A_dark_mir"]),
    ):
        acc = 0.0
        full_vals[k] = sum(vec[i]*vec[N_q-i] for i in range(1, N_q))
        for q in range(1, 9):
            for a in range(q):
                if math.gcd(a, q) != 1:
                    continue
                ctr = a / q
                # 4-point midpoint on [ctr - rad, ctr + rad]
                h = (2.0 * rad) / 4.0
                for j in range(4):
                    acc += h * eval_W2_pair(vec, ctr - rad + (j + 0.5) * h)
        maj_vals[k] = integrate_arcs(vec)
        if k == "TRUE":
            assert abs(acc - 0.24341444498) < 1e-8
            assert abs(maj_vals[k] - 0.24071130848) < 1e-8
        assert abs(acc - maj_vals[k]) < 0.01
    assert full_vals["TRUE"] == 56 and all(v == 0 for k, v in full_vals.items() if k != "TRUE")
    print(f"\n  [3C-Quad] Quadratic-Phase Weyl Audit (N={N_q}):")
    print(f"    E_+^(2)(a^2+b^2=c^2+d^2): TRUE={qe_t:.0f} (IDENTICAL at N=1001!) | "
          f"A_del={qe_adel:.3f}, f_flip={qe_flp:.3f}, A_dark_mir={qe_ad:.3f}, A_quarter={qe_aq:.3f}")
    print("    Signed integrals, q<=8, radius 1/(2N^2):")
    for name, value in maj_vals.items():
        print(f"      {name}: arcs={value:.8f}, full={full_vals[name]:.0f}")
    print(f"    TRUE signed ratio {100*maj_vals['TRUE']/full_vals['TRUE']:.6f}% (not an energy share)")

    print(f"[STRIKE 3 PASSED in {time.perf_counter()-t0:.2f}s]")


# =============================================================================
# SECTION 4: STRIKE 4 — master 14x14 and intrinsic 14x17 set covers
# =============================================================================

def solve_exact_minimal_hitting_sets(matrix, col_indices, col_names, label):
    """
    Enumerate active columns first, then independently test the full power set
    including inert columns. The input is a fixed classification table.
    """
    n_adv = len(matrix)
    full_mask = (1 << n_adv) - 1
    kill_masks = []
    for c in col_indices:
        m = 0
        for i, (_, row) in enumerate(matrix):
            if not row[c]:
                m |= (1 << i)
        kill_masks.append(m)

    active_pos = [idx for idx, m in enumerate(kill_masks) if m != 0]
    inert_names = [col_names[col_indices[idx]] for idx, m in enumerate(kill_masks) if m == 0]
    n_act = len(active_pos)
    act_masks = [kill_masks[idx] for idx in active_pos]

    by_size = [[] for _ in range(n_act + 1)]
    for sub in range(1, 1 << n_act):
        cov = 0
        cnt = 0
        s = sub
        while s:
            lsb = s & -s
            bit = lsb.bit_length() - 1
            cov |= act_masks[bit]
            cnt += 1
            s ^= lsb
        if cov == full_mask:
            by_size[cnt].append(sub)

    all_minimal = []
    min_size = None
    min_sets = []
    for sz in range(1, n_act + 1):
        for sub in by_size[sz]:
            if not any((prev & sub) == prev for prev in all_minimal):
                all_minimal.append(sub)
                if min_size is None:
                    min_size = sz
                if sz == min_size:
                    min_sets.append(sub)
    # Independent full-mask enumeration. A minimal cover loses coverage on
    # removing any one of its columns. This rule needs no previous minima.
    covered = [0] * (1 << len(col_indices))
    unpruned = set()
    for mask in range(1, len(covered)):
        bit = mask & -mask
        covered[mask] = covered[mask ^ bit] | kill_masks[bit.bit_length() - 1]
        if covered[mask] == full_mask and all(
            covered[mask ^ (1 << j)] != full_mask
            for j in range(len(col_indices)) if mask & (1 << j)
        ):
            unpruned.add(mask)
    restored = {
        sum(1 << active_pos[j] for j in range(n_act) if (m >> j) & 1)
        for m in all_minimal
    }
    assert restored == unpruned and len(restored) == len(all_minimal)
    physical = {
        tuple(sorted(col_indices[j] for j in range(len(col_indices)) if m & (1 << j)))
        for m in restored
    }
    print(f"\n  [{label}] Exhaustive over 2^{len(col_indices)} = {1<<len(col_indices)} subsets "
          f"({n_act} active, {len(inert_names)} inert):")
    print(f"    Inert (kill 0/{n_adv}): {', '.join(inert_names)}")
    print(f"    Exact Minimum Size = {min_size} | Count of Minimum Sets = {len(min_sets)} | "
          f"Total Inclusion-Minimal Sets = {len(all_minimal)}")
    for sub in all_minimal:
        names = [col_names[col_indices[active_pos[b]]] for b in range(n_act) if (sub >> b) & 1]
        print(f"      size {len(names)}: {{ {', '.join(names)} }}")
    return min_size, len(min_sets), len(all_minimal), physical


def run_adark_strike4():
    t0 = time.perf_counter()
    print("\n" + "=" * 92)
    print("STRIKE 4: FIXED CLASSIFICATION TABLES, INCLUDING 14x14 AND 14x17 SUBSET COVERS")
    print("=" * 92)

    # 21 columns before restriction, supporting both unified and split A5
    # and both non-tautological A16_gal and tautological A16_twinG):
    # Note: The model for A11 (prime N+1) is inert (all True); A13 is comparative minor-arc L^p,
    # and we also test intrinsic A13' separately.
    col_specs = [
        "A1(Univ)",          # 0
        "A2(>=0)",           # 1
        "A3(Bool)",          # 2
        "A4(<=P_N*)",        # 3  (comparative)
        "A5(GRH)",           # 4  (unified per-modulus GRH = A5_prin + A5_red)
        "A6(FullEH)",        # 5
        "A7(N+-2k)",         # 6
        "A8(r_3)",           # 7
        "A9(SidonW2.1)",     # 8
        "A10(MirrC_ell)",    # 9  (uniform ell <= sqrt(N))
        "A11(ModN+1_unif)",  # 10 (uniform in N => inert when N+1 prime!)
        "A12(GL2Hecke)",     # 11
        "A13(Lp_m/PNT)",     # 12 (comparative ||P_P - P_A||_2 = o(||P_P||_2) + full PNT density)
        "A14(Odd-N)",        # 13
        "A15(Tit_d(N-n))",   # 14 (Titchmarsh shifted-divisor sum)
        "A16(TwinG_2h*)",    # 15 (TAUTOLOGICAL: G_6(A; N) > 0 implies r_A(N) > 0!)
        "A17(E_+/U3)",       # 16 (Additive energy E_+(A) / Gowers U^3)
        "A5_prin(0modq)",    # 17 (Split: per-modulus principal GRH q <= sqrt(N))
        "A5_red(redAP)",     # 18 (Split: reduced-AP GRH q <= sqrt(N)/(log N)^B)
        "A5_prinL1(q<=sN)",  # 19 (Split: untruncated L^1 principal sum q <= sqrt(N))
        "A16g(Gallag_pi2)",  # 20 (Non-tautological uncoupled Gallagher pi_2(A; 6))
    ]

    # These Boolean labels are inputs to the finite set-cover calculation.
    # A matrix entry is not derived here from an asymptotic estimate.
    # True = survives in the input table, False = covered by the column.
    # Columns:         0     1     2     3     4     5     6     7     8     9    10    11    12    13    14    15    16    17    18    19    20
    #                 A1    A2    A3    A4    A5    A6    A7    A8    A9   A10   A11   A12   A13   A14   A15  A16*   A17  A5pr  A5rd  A5L1  A16g
    matrix_14 = [
        ("1. w_-",        [False, True, False, False, True,  True,  True, True, False, True,  True, True, False, True, True,  True,  False, True,  True,  True,  True ]),
        ("2. w_+",        [False, True, False, False, True,  True,  True, True, False, True,  True, True, False, True, True,  True,  False, True,  True,  True,  True ]),
        ("3. w_evil",     [False, True, False, False, True,  True,  True, True, False, True,  True, True, False, True, True,  True,  False, True,  True,  True,  True ]),
        ("4. f_flip",     [True,  True, False, True,  True,  True,  True, True, True,  True,  True, True, True,  True, True,  False, True,  True,  True,  True,  True ]),
        ("5. f_bool",     [True,  True, True,  False, False, False, True, True, False, False, True, True, True,  True, True,  False, True,  False, False, False, True ]),
        ("6. S_alpha",    [True,  True, True,  False, False, False, True, True, False, True,  True, True, False, True, True,  False, True,  False, True,  False, True ]),
        ("7. A_del",      [True,  True, True,  True,  False, False, True, True, True,  False, True, True, True,  True, True,  False, True,  True,  False, True,  True ]),
        ("8. A_quarter",  [True,  True, True,  True,  True,  True,  True, True, True,  True,  True, True, False, True, False, False, False, True,  True,  True,  False]),
        ("9. A_U_Sel",    [True,  True, True,  True,  True,  True,  True, True, True,  True,  True, True, False, True, False, False, False, True,  True,  True,  False]),
        ("10. A_rough_2", [True,  True, True,  True,  False, False, True, True, True,  False, True, True, False, True, False, False, False, True,  False, True,  False]),
        ("11. E**(loc)",  [True,  True, False, True,  False, False, True, True, True,  False, True, True, True,  True, True,  False, True,  True,  False, True,  True ]),
        ("12. f_V(3/2)",  [True,  True, False, True,  False, False, True, True, True,  False, True, True, False, True, False, False, False, True,  False, True,  False]),
        ("13. A_dark_bal",[True,  True, True,  False, False, False, True, True, False, False, True, True, True,  True, True,  False, True,  True,  False, False, True ]),
        ("14. A_dark_2mir",[True,  True, True,  False, False, False, True, True, False, True,  True, True, True,  True, True,  False, True,  False, True,  False, True ]),
    ]
    assert all(len(r) == len(col_specs) for _, r in matrix_14)

    # Print the full 14 x 21 input matrix before the choice of columns.
    print("\n[4A] Master 14-Adversary Input Matrix (. = Survives, K = Killed):")
    short = ["A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8", "A9", "A10", "A11", "A12", "A13", "A14",
             "A15", "A16*", "A17", "5pr", "5rd", "5L1", "16g"]
    hdr = f"  {'Adversary':<15s}| " + " ".join(f"{s:>4s}" for s in short)
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for name, row in matrix_14:
        cells = " ".join("   ." if v else "   K" for v in row)
        print(f"  {name:<15s}| {cells}")

    mat_13 = matrix_14[:13]
    # Purely intrinsic variant (S_alpha survives intrinsic A13', i.e. row[12] = True for row 6!)
    mat_13_intr = [(n, (row[:12] + [True] + row[13:]) if n.startswith("6.") else list(row)) for n, row in mat_13]
    mat_14_intr = [(n, (row[:12] + [True] + row[13:]) if n.startswith("6.") else list(row)) for n, row in matrix_14]

    # Scenario 1: 13 Adversaries (incl. A_dark^{bal}) x A1..A14 (Uniform-in-N, Comparative A13)
    ms1, mc1, _, _ = solve_exact_minimal_hitting_sets(
        mat_13, list(range(14)), col_specs, "13 Adv x A1..A14 (Uniform-in-N, Comp A13)")
    assert ms1 == 3 and mc1 == 3

    # Scenario 2: 13 Adversaries x A1..A17 NON-TAUTOLOGICAL (A1..A14 + A15 + A16g + A17, Comp A13)
    # Note: Raw unnormalized A15, A16g, A17 act strictly as 1st/2nd/4th-power density proxies for A13'!
    ms2, mc2, _, _ = solve_exact_minimal_hitting_sets(
        mat_13, list(range(14)) + [14, 16, 20], col_specs, "13 Adv x A1..A17 NON-TAUTOLOGICAL (A15, A16g, A17)")
    assert ms2 == 3 and mc2 == 9

    # Scenario 3: 13 Adversaries x A1..A17 INCLUDING TAUTOLOGICAL A16* (Twin-Goldbach G_6 > 0)
    ms3, mc3, _, _ = solve_exact_minimal_hitting_sets(
        mat_13, list(range(17)), col_specs, "13 Adv x A1..A17 WITH TAUTOLOGICAL A16* (G_6 > 0)")
    assert ms3 == 2

    # Scenario 4a: 14 Adversaries (+A_dark^{2-mir}) x A1..A14 (Uniform-in-N, Comp A13)
    # A_dark^{2-mir} BREAKS {A3, A10, A13}! Only {A3, A5, A13} and {A3, A6, A13} survive!
    ms4a, mc4a, _, covers4 = solve_exact_minimal_hitting_sets(
        matrix_14, list(range(14)), col_specs, "14 Adv (+A_dark^{2-mir}) x A1..A14 (Uniform-in-N, Comp A13)")
    assert ms4a == 3 and mc4a == 2
    assert covers4 == {(2, 4, 12), (2, 5, 12), (2, 3, 9, 12), (2, 8, 9, 12)}

    # Scenario 4b: 14 Adversaries (+A_dark^{2-mir}) x A1..A17 NON-TAUTOLOGICAL (Unified A5)
    ms4b, mc4b, _, _ = solve_exact_minimal_hitting_sets(
        matrix_14, list(range(14)) + [14, 16, 20], col_specs, "14 Adv (+A_dark^{2-mir}) x A1..A17 NON-TAUT (Unified A5)")
    assert ms4b == 3 and mc4b == 8  # {A3, A5/A6, Z} for Z in {A13, A15, A16g, A17}

    # Scenario 5: 14 Adversaries x Purely Intrinsic (no A4, no A6, SPLIT A5_prin / A5_red / A5_prinL1, Non-Taut)
    # Columns: A1, A2, A3, A7, A8, A9, A10, A11, A12, A13', A14, A15, A17, A5_prin, A5_red, A5_prinL1, A16g
    split_cols = [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20]
    labels = list(col_specs)
    labels[12] = "A13'(intrinsic)"
    ms5, mc5, _, covers5 = solve_exact_minimal_hitting_sets(
        mat_14_intr, split_cols, labels, "14 Adv x INTRINSIC SPLIT-A5 (no A4, no A6, Non-Taut)")
    assert ms5 == 4 and mc5 == 24
    assert covers5 == {tuple(sorted((2, p, r, z)))
                      for p in (8, 17, 19) for r in (9, 18) for z in (12, 14, 16, 20)}
    assert (2, 8, 9, 12) in covers5  # A3, A9, A10, A13' omit both split A5 columns.

    # Scenario 6: 13 Adversaries x Purely Intrinsic (no A4, Unified A5, A1..A14 only)
    intr_13_cols = [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    ms6, mc6, _, _ = solve_exact_minimal_hitting_sets(
        mat_13_intr, intr_13_cols, labels, "13 Adv x Purely Intrinsic A13' (no A4, Unified A5, A1..A14)")
    assert ms6 == 3 and mc6 == 2

    print(f"\n[STRIKE 4 PASSED in {time.perf_counter()-t0:.2f}s]")

# =============================================================================
# PART B: Anti-Template Strikes (Mod-(N+/-1) Dihedral, P_A(z) Mahler/Hankel,
#         Real Quadratic L(1, chi_{4mn}), and 12-Adversary Empirical Diagnostics)
# =============================================================================
_BLUESTEIN_CACHE = {}


def dft_arbitrary(x, invert=False):
    """Floating-point O(n log n) DFT for arbitrary length n via Bluestein chirp-z."""
    n = len(x)
    if n <= 1:
        return [complex(v) for v in x]
    if (n & (n - 1)) == 0:
        buf = [complex(v) for v in x]
        return fft_radix2(buf, invert=invert)
    if n <= 16:
        sign = 2.0 * math.pi if invert else -2.0 * math.pi
        out = [0j] * n
        for k in range(n):
            s = 0j
            for j in range(n):
                ang = sign * (j * k % n) / n
                s += x[j] * complex(math.cos(ang), math.sin(ang))
            out[k] = s / n if invert else s
        return out
    key = (n, invert)
    if key not in _BLUESTEIN_CACHE:
        M = 1
        while M < 2 * n - 1:
            M <<= 1
        sign = math.pi if invert else -math.pi
        chirp = [complex(math.cos(sign * ((k * k) % (2 * n)) / n),
                         math.sin(sign * ((k * k) % (2 * n)) / n)) for k in range(n)]
        b = [0j] * M
        b[0] = chirp[0].conjugate()
        for k in range(1, n):
            c = chirp[k].conjugate()
            b[k] = c
            b[M - k] = c
        fft_radix2(b, invert=False)
        _BLUESTEIN_CACHE[key] = (M, chirp, b)
    M, chirp, bf = _BLUESTEIN_CACHE[key]
    a = [0j] * M
    for k in range(n):
        a[k] = x[k] * chirp[k]
    fft_radix2(a, invert=False)
    for k in range(M):
        a[k] *= bf[k]
    fft_radix2(a, invert=True)
    if invert:
        inv_n = 1.0 / n
        return [a[k] * chirp[k] * inv_n for k in range(n)]
    return [a[k] * chirp[k] for k in range(n)]


def primitive_root_prime_power(p, e):
    mod = p ** e
    phi = (p - 1) * (p ** (e - 1))
    facs = set()
    tmp = p - 1
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            facs.add(d)
            tmp //= d
        d += 1
    if tmp > 1:
        facs.add(tmp)
    if e > 1:
        facs.add(p)
    for g in range(2, mod):
        if math.gcd(g, p) != 1:
            continue
        ok = True
        for q in facs:
            if pow(g, phi // q, mod) == 1:
                ok = False
                break
        if ok:
            return g
    raise RuntimeError(f"No primitive root for {p}^{e}")


class ModMCharEngine:
    """
    Numerical fast Dirichlet character transform on (Z/MZ)^* for any M >= 3.
    Precomputes CRT discrete-log map, parities chi(-1), and exact conductors q_chi | M.
    """

    def __init__(self, M, spf):
        self.M = M
        facs = factorize_int(M, spf)
        dims = []
        comp_info = []
        for p, e in facs:
            mod_pe = p ** e
            if p == 2:
                if e == 1:
                    continue
                elif e == 2:
                    dims.append(2)
                    comp_info.append((mod_pe, {1: (0,), 3: (1,)}, 2, 2, (2,)))
                else:
                    ord5 = 1 << (e - 2)
                    dims.append(2)
                    dims.append(ord5)
                    dmap = {}
                    cur = 1
                    for j in range(ord5):
                        dmap[cur] = (0, j)
                        dmap[(mod_pe - cur) % mod_pe] = (1, j)
                        cur = (cur * 5) % mod_pe
                    comp_info.append((mod_pe, dmap, 2, e, (2, ord5)))
            else:
                g = primitive_root_prime_power(p, e)
                ord_pe = (p - 1) * (p ** (e - 1))
                dims.append(ord_pe)
                dmap = {}
                cur = 1
                for j in range(ord_pe):
                    dmap[cur] = (j,)
                    cur = (cur * g) % mod_pe
                comp_info.append((mod_pe, dmap, p, e, (ord_pe,)))

        self.dims = dims
        self.phi = 1
        for d in dims:
            self.phi *= d
        strides = [1] * len(dims)
        for i in range(len(dims) - 2, -1, -1):
            strides[i] = strides[i + 1] * dims[i + 1]
        self.strides = strides

        # Map residue r in [0, M-1] -> flat index in [0, phi-1] or -1 if gcd(r, M) > 1
        res_to_flat = [-1] * M
        for r in range(1, M):
            if math.gcd(r, M) != 1:
                continue
            flat = 0
            dim_pos = 0
            for mod_pe, dmap, _, _, sub_dims in comp_info:
                coords = dmap[r % mod_pe]
                for c in coords:
                    flat += c * strides[dim_pos]
                    dim_pos += 1
            res_to_flat[r] = flat
        self.res_to_flat = res_to_flat

        # Precompute parity chi(-1) and exact conductor q_chi for each character index
        parities = [1] * self.phi
        conductors = [1] * self.phi
        for flat in range(self.phi):
            rem = flat
            par = 1
            cond = 1
            dim_pos = 0
            for _, _, p, e, sub_dims in comp_info:
                idxs = []
                for _ in sub_dims:
                    st = strides[dim_pos]
                    idxs.append(rem // st)
                    rem %= st
                    dim_pos += 1
                if p == 2:
                    if e == 2:
                        if idxs[0] == 1:
                            par = -par
                            cond *= 4
                    else:
                        k0, k1 = idxs
                        if k0 == 1:
                            par = -par
                        if k1 == 0:
                            if k0 == 1:
                                cond *= 4
                        else:
                            v2 = 0
                            tk = k1
                            while tk % 2 == 0:
                                tk //= 2
                                v2 += 1
                            cond *= 1 << (e - v2)
                else:
                    k = idxs[0]
                    if k % 2 == 1:
                        par = -par
                    if k != 0:
                        vp = 0
                        tk = k
                        while vp < e - 1 and tk % p == 0:
                            tk //= p
                            vp += 1
                        cond *= p ** (e - vp)
            parities[flat] = par
            conductors[flat] = cond
        self.parities = parities
        self.conductors = conductors

    def transform(self, vals_by_res):
        """
        Compute F_chi = sum_{r=1}^{M-1} vals_by_res[r] * chi(r) for all chi mod M.
        vals_by_res has length >= M (entries at r=0 or gcd(r,M)>1 ignored).
        """
        grid = [0j] * self.phi
        r2f = self.res_to_flat
        M = self.M
        for r in range(1, M):
            v = vals_by_res[r]
            if v != 0.0:
                idx = r2f[r]
                if idx >= 0:
                    grid[idx] = complex(v)
        # Multidimensional DFT with +2*pi*i (inverse-sign unnormalized) so chi(g^j) = e(+2pi i k j / ord)
        # Both + and - give identical orthogonality since chi and conj(chi) match.
        dims = self.dims
        strides = self.strides
        for ax, d in enumerate(dims):
            if d == 1:
                continue
            st = strides[ax]
            block = st * d
            for base in range(0, self.phi, block):
                for off in range(st):
                    line = [grid[base + off + j * st] for j in range(d)]
                    # Standard DFT with -2pi i: chi_k(g^j) = exp(-2pi i k j / d)
                    out = dft_arbitrary(line, invert=False)
                    for j in range(d):
                        grid[base + off + j * st] = out[j]
        return grid


# =============================================================================
# SECTION 1: Full Adversary Battery (All Univariate + Bivariate Models)
# =============================================================================

def build_models(N, is_p, spf, lam, seed=20261225):
    """
    Build TRUE and univariate zero-Goldbach adversaries on [0..N-1]:
      - TRUE: 1_P on [2, N-1]
      - A_del: IP-31 minimal random Goldbach-pair deletion sub-prime set
      - A_quarter: Nominal quarter-deletion Liouville-coupled sub-prime set
      - A_U_Sel: deterministic one-sided {q in P_U : lam(N-q) = +1}
      - A_rough_2: rough two-sided sub-prime set
      - local_neg_tilt: IP-30 Enemy E**(local-neg-tilt) (short-bin mod-3 balanced)
      - f_flip: IP-28 random {0,1,2} prime reflection flip
      - S_alpha: IP-31 Q_cut-rough Boolean set
      - f_bool: IP-29 mod-N unit Boolean reflection killer
    For odd N, returns {"TRUE": f_true} plus metadata.
    """
    f_true = [1.0 if (2 <= n < N and is_p[n]) else 0.0 for n in range(N)]
    r_true = int(round(sum(f_true[m] * f_true[N - m] for m in range(1, N))))
    if N % 2 == 1:
        return {"TRUE": f_true}, {"K0": 0, "has_mid": 0, "r_true": r_true}

    rng = random.Random(seed + 137 * N)
    M = N // 2
    G_minus = [p for p in range(2, M) if is_p[p] and is_p[N - p]]
    G_plus = [N - p for p in G_minus]
    G_plus_set = set(G_plus)
    G_all_set = set(G_minus) | G_plus_set
    K0 = len(G_minus)
    has_mid = 1 if is_p[M] else 0
    sigmas = {p: (1 if rng.random() < 0.5 else -1) for p in G_minus}

    # 1. A_del
    f_adel = list(f_true)
    if has_mid:
        f_adel[M] = 0.0
    for p in G_minus:
        if sigmas[p] == 1:
            f_adel[p] = 0.0
        else:
            f_adel[N - p] = 0.0

    # 2. A_quarter (Liouville-coupled: P(p in A) = 3/4 + (1/4)*lam(N-p), r=0)
    f_aquarter = [0.0] * N
    for p in G_minus:
        if sigmas[p] == 1:
            f_aquarter[N - p] = 1.0
        else:
            f_aquarter[p] = 1.0
    for p in range(2, N):
        if not is_p[p] or p == M or p in G_all_set:
            continue
        if lam[N - p] == 1:
            f_aquarter[p] = 1.0
        else:
            if rng.random() < 0.5:
                f_aquarter[p] = 1.0

    # 3. A_U_Sel (Liouville-coupled: deterministic A_L = P_L, A_U = {q in P_U : lam(N-q) = +1})
    f_ausel = [0.0] * N
    for p in range(2, M):
        if is_p[p]:
            f_ausel[p] = 1.0
    for q in range(M + 1, N):
        if is_p[q] and lam[N - q] == 1:
            f_ausel[q] = 1.0

    # 4. A_rough_2 (Liouville-coupled: keep rough non-Goldbach primes, 1 per Goldbach pair,
    #    thin smooth non-Goldbach primes to match rough density)
    z_r = 3 if N <= 1000 else (5 if N <= 5000 else 7)
    rough_nonG = [p for p in range(2, N) if is_p[p] and p != M and p not in G_all_set and spf[N - p] > z_r]
    smooth_nonG = [p for p in range(2, N) if is_p[p] and p != M and p not in G_all_set and spf[N - p] <= z_r]
    # Keep density on rough side = (|rough_nonG| + K0) / (|rough_nonG| + 2*K0)
    p_keep_smooth = (len(rough_nonG) + K0) / max(1, len(rough_nonG) + 2 * K0)
    f_arough2 = [0.0] * N
    for p in G_minus:
        if sigmas[p] == 1:
            f_arough2[N - p] = 1.0
        else:
            f_arough2[p] = 1.0
    for p in rough_nonG:
        f_arough2[p] = 1.0
    for p in smooth_nonG:
        if rng.random() < p_keep_smooth:
            f_arough2[p] = 1.0

    # 5. f_flip^rand
    f_flip = list(f_true)
    if has_mid:
        f_flip[M] = 0.0
    for p in G_minus:
        q = N - p
        if sigmas[p] == 1:
            f_flip[p] = 0.0
            f_flip[q] = 2.0
        else:
            f_flip[p] = 2.0
            f_flip[q] = 0.0

    # 6. Enemy E**(local-neg-tilt)
    f_local = list(f_true)
    if has_mid:
        f_local[M] = 0.0
    for q in G_plus:
        f_local[q] = 0.0
    P_U_nonG = [q for q in range(M + 1, N) if is_p[q] and q not in G_plus_set]
    bin_w = max(40, int(round((math.log(N)) ** 3)))
    bins_nonG = {}
    for q in P_U_nonG:
        key = ((q - M - 1) // bin_w, q % 3)
        bins_nonG.setdefault(key, []).append(q)
    for q in list(G_plus) + ([M] if has_mid else []):
        r3 = q % 3
        b0 = max(0, (q - M - 1) // bin_w)
        chosen = None
        for dist in range(0, (N // bin_w) + 5):
            for cand_b in (b0 + dist, b0 - dist):
                if (cand_b, r3) in bins_nonG:
                    chosen = bins_nonG[(cand_b, r3)]
                    break
            if chosen is not None:
                break
        if chosen is None:
            chosen = P_U_nonG
        add = 1.0 / len(chosen)
        for u in chosen:
            f_local[u] += add

    # 7. f_bool^{mod N}
    units = [a for a in range(1, N) if math.gcd(a, N) == 1]
    f_bool = [0.0] * N
    for a in units:
        if is_p[a]:
            f_bool[a] = 1.0
    if has_mid and math.gcd(M, N) == 1:
        f_bool[M] = 0.0
    deleted_b = 0
    for a in units:
        b = N - a
        if a < b and f_bool[a] == 1.0 and f_bool[b] == 1.0:
            if rng.random() < 0.5:
                f_bool[a] = 0.0
            else:
                f_bool[b] = 0.0
            deleted_b += 1
    cands_b = [a for a in units if a < N - a and f_bool[a] == 0.0 and f_bool[N - a] == 0.0]
    rng.shuffle(cands_b)
    for a in cands_b[:deleted_b]:
        f_bool[a] = 1.0

    # 8. S_alpha
    Q_cut = 2 if N <= 400 else (3 if N <= 1000 else (5 if N <= 3000 else 7))
    rough = [n for n in range(2, N) if spf[n] > Q_cut and n != M]
    rough_set = set(rough)
    B = max(50, N // 16)
    rho = {}
    for start in range(2, N, B):
        end = min(N, start + B)
        pr_cnt = sum(1 for x in range(start, end) if is_p[x])
        rg = [x for x in range(start, end) if x in rough_set]
        d = min(0.495, pr_cnt / max(1, len(rg)))
        for x in rg:
            rho[x] = d
    f_Salpha = [0.0] * N
    visited = set()
    for m in rough:
        if m in visited:
            continue
        n = N - m
        if n in rough_set and n != m:
            visited.add(m)
            visited.add(n)
            rm, rn = rho[m], rho[n]
            if rm + rn > 0.99:
                sc = 0.99 / (rm + rn)
                rm *= sc
                rn *= sc
            u = rng.random()
            if u < rm:
                f_Salpha[m] = 1.0
            elif u < rm + rn:
                f_Salpha[n] = 1.0
        else:
            visited.add(m)
            if rng.random() < rho[m]:
                f_Salpha[m] = 1.0

    models = {
        "TRUE": f_true,
        "A_del": f_adel,
        "A_quarter": f_aquarter,
        "A_U_Sel": f_ausel,
        "A_rough_2": f_arough2,
        "local_neg_tilt": f_local,
        "f_flip": f_flip,
        "S_alpha": f_Salpha,
        "f_bool": f_bool,
    }
    # Assert exact r_A(N) == 0 on every adversary
    for name, vec in models.items():
        if name == "TRUE":
            continue
        r_adv = sum(vec[m] * vec[N - m] for m in range(1, N))
        assert abs(r_adv) < 1e-12, f"Adversary {name} at N={N} has nonzero r={r_adv}"
    return models, {"K0": K0, "has_mid": has_mid, "r_true": r_true}


# =============================================================================
# SECTION 2: STRIKE 1 — Non-Commuting Modular Involutions mod (N+1) & (N-1)
# =============================================================================

def run_anti_strike1(spf, is_p, lam):
    t0 = time.perf_counter()
    print("=" * 88)
    print("STRIKE 1: NON-COMMUTING MODULAR INVOLUTIONS mod (N+1) and mod (N-1)")
    print("=" * 88)

    # 1A. Dihedral group verification: tau_0(x) = -x, R_N(x) = N - x mod M => tau_0 o R_N = x +/- 1
    print("\n[1A] Exact Dihedral Non-Commutation Check (mod N vs mod N+1 vs mod N-1):")
    for N in (1000, 1001, 2310, 2311, 10000, 10001):
        for sgn, M in ((+1, N + 1), (-1, N - 1)):
            # Verify (tau_0 o R_N)(x) == (x + sgn) mod M for all x in Z/MZ
            ok = True
            for x in range(M):
                rn = (N - x) % M
                comp = (-rn) % M
                if comp != (x + sgn) % M:
                    ok = False
                    break
            assert ok
        fac_p = factorize_int(N + 1, spf)
        fac_m = factorize_int(N - 1, spf)
        fp_str = "*".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in fac_p)
        fm_str = "*".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in fac_m)
        print(f"  N={N:5d} ({'EVEN' if N%2==0 else 'ODD '}): N+1={N+1:5d}={fp_str:14s} (phi={euler_phi(N+1,spf):5d}) | "
              f"N-1={N-1:5d}={fm_str:14s} (phi={euler_phi(N-1,spf):5d}) | <tau_0,R_N>=D_M OK")

    # 1B. Orthogonality identity and signed conductor-shell terms for M = N + 1.
    print("\n[1B] Shifted-Modulus Jacobi-Mirror Functional J_{N+1}(A; N) Conductor-Shell X-Ray:")
    print(f"  {'N':>5s} {'Par':>4s} {'Model':>14s} | {'r_exact':>7s} {'r_cop':>7s} {'J_tot':>8s} {'err':>8s} | "
          f"{'q=1':>8s} {'1<q<=sN':>8s} {'q>sN':>8s} | {'%>sN_can':>8s}")
    print("  " + "-" * 102)

    targets = [1000, 1001, 2310, 2311, 10000, 10001]
    max_ortho_err = 0.0
    s1_summary = {}

    for N in targets:
        models, meta = build_models(N, is_p, spf, lam)
        M = N + 1
        eng = ModMCharEngine(M, spf)
        sqN = math.sqrt(N)
        phi_M = eng.phi
        par = eng.parities
        cond = eng.conductors

        # Select models to audit (all active + odd TRUE)
        show_names = ["TRUE"] if N % 2 == 1 else [
            "TRUE", "f_bool", "A_del", "A_quarter", "local_neg_tilt", "f_flip", "S_alpha"
        ]
        for name in show_names:
            f = models[name]
            # Unshifted vector on [0..M-1]: a[n] = f[n] for 1 <= n <= N-1
            a_vec = [0.0] * M
            # Shifted vector on [0..M-1]: b[m+1] = f[m] for 1 <= m <= N-1 (so index r = m+1 in [2..N])
            b_vec = [0.0] * M
            for n in range(1, N):
                v = f[n]
                if v != 0.0:
                    a_vec[n] = v
                    b_vec[n + 1] = v
            Fa = eng.transform(a_vec)
            Fb = eng.transform(b_vec)

            j_q1 = 0.0
            j_med = 0.0
            j_hi = 0.0
            for idx in range(phi_M):
                term = (par[idx] * Fa[idx] * Fb[idx].conjugate()).real / phi_M
                q = cond[idx]
                if q == 1:
                    j_q1 += term
                elif q <= sqN:
                    j_med += term
                else:
                    j_hi += term
            j_tot = j_q1 + j_med + j_hi
            r_ex = sum(f[n] * f[N - n] for n in range(1, N))
            r_cop = sum(f[n] * f[N - n] for n in range(1, N) if math.gcd(n, M) == 1)
            err = abs(j_tot - r_cop)
            if err > max_ortho_err:
                max_ortho_err = err
            assert err < 1e-8, f"Orthogonality failed at N={N}, {name}: err={err}"

            # Signed ratio, not a fraction of positive energy. A cancellation
            # ratio above 100% means the intermediate term has the opposite sign.
            if name == "TRUE":
                denom, numer = r_cop, j_hi
            else:
                denom, numer = j_q1, -j_hi
            share = f"{100*numer/denom:.2f}%" if abs(denom) > 1e-6 else "n/a"
            print(f"  {N:5d} {'EVEN' if N%2==0 else 'ODD ':>4s} {name:>14s} | {r_ex:7.1f} {r_cop:7.1f} {j_tot:8.2f} {err:8.1e} | "
                  f"{j_q1:8.2f} {j_med:8.2f} {j_hi:8.2f} | {share:>8s}")
            s1_summary[(N, name)] = (r_ex, r_cop, j_q1, j_med, j_hi)

        # Also check bivariate w_- and w_evil on z-rough R_z for even N (and odd control)
        z = cube_root_floor(N)
        rz = [1.0 if (2 <= n < N and spf[n] > z) else 0.0 for n in range(N)]
        lrz = [lam[n] * rz[n] for n in range(N)]
        prz = [1.0 if (2 <= n < N and is_p[n] and spf[n] > z) else 0.0 for n in range(N)]
        a_rz, b_rz = [0.0] * M, [0.0] * M
        a_lrz, b_lrz = [0.0] * M, [0.0] * M
        a_prz, b_prz = [0.0] * M, [0.0] * M
        for n in range(1, N):
            a_rz[n], b_rz[n + 1] = rz[n], rz[n]
            a_lrz[n], b_lrz[n + 1] = lrz[n], lrz[n]
            a_prz[n], b_prz[n + 1] = prz[n], prz[n]
        Fa_rz, Fb_rz = eng.transform(a_rz), eng.transform(b_rz)
        Fa_lrz, Fb_lrz = eng.transform(a_lrz), eng.transform(b_lrz)
        Fa_prz, Fb_prz = eng.transform(a_prz), eng.transform(b_prz)

        # w_- on R_z: 1 - lam x lam; w_evil on R_z: 1 + 1_P x lam + lam x 1_P + 1_P x 1_P
        for bname in ("R_z(TRUE)", "R_z(w_-)", "R_z(w_evil)"):
            jq1 = jmed = jhi = 0.0
            for idx in range(phi_M):
                t_base = (par[idx] * Fa_rz[idx] * Fb_rz[idx].conjugate()).real / phi_M
                t_ll = (par[idx] * Fa_lrz[idx] * Fb_lrz[idx].conjugate()).real / phi_M
                t_pl = (par[idx] * Fa_prz[idx] * Fb_lrz[idx].conjugate()).real / phi_M
                t_lp = (par[idx] * Fa_lrz[idx] * Fb_prz[idx].conjugate()).real / phi_M
                t_pp = (par[idx] * Fa_prz[idx] * Fb_prz[idx].conjugate()).real / phi_M
                if bname == "R_z(TRUE)":
                    term = t_base
                elif bname == "R_z(w_-)":
                    term = t_base - t_ll
                else:
                    term = t_base + t_pl + t_lp + t_pp
                q = cond[idx]
                if q == 1:
                    jq1 += term
                elif q <= sqN:
                    jmed += term
                else:
                    jhi += term
            jtot = jq1 + jmed + jhi
            if bname == "R_z(TRUE)":
                r_cop_b = sum(rz[n] * rz[N - n] for n in range(1, N) if math.gcd(n, M) == 1)
            elif bname == "R_z(w_-)":
                r_cop_b = sum(rz[n] * rz[N - n] * (1.0 - lam[n] * lam[N - n]) for n in range(1, N) if math.gcd(n, M) == 1)
            else:
                r_cop_b = sum(rz[n] * rz[N - n] * (1.0 + prz[n] * lam[N - n]) * (1.0 + lam[n] * prz[N - n])
                              for n in range(1, N) if math.gcd(n, M) == 1)
            err_b = abs(jtot - r_cop_b)
            assert err_b < 1e-8
            print(f"  {N:5d} {'EVEN' if N%2==0 else 'ODD ':>4s} {bname:>14s} | {'---':>7s} {r_cop_b:7.1f} {jtot:8.2f} {err_b:8.1e} | "
                  f"{jq1:8.2f} {jmed:8.2f} {jhi:8.2f} | {'biv':>8s}")
    for n, bounds in ((1000, (84.83, 100.18)), (2310, (100.0, 100.0)), (10000, (98.46, 99.67))):
        ratios = [-100*high/q1 for (m, name), (_, _, q1, _, high) in s1_summary.items()
                  if m == n and name != "TRUE"]
        assert len(ratios) == 6
        assert (round(min(ratios), 2), round(max(ratios), 2)) == bounds
        print(f"  N={n}: signed cancellation ratios -J_hi/J_1 run from {min(ratios):.2f}% to {max(ratios):.2f}%.")

    # 1C. M=N-1 uses unshifted and -1 shifted vectors. C_q uses unit mass.
    print("\n[1C] M=N-1 orthogonality and a principal shift identity with mass restricted to units:")
    for N in (1000, 2310, 10000):
        models, _ = build_models(N, is_p, spf, lam)
        Mm = N - 1
        eng_m = ModMCharEngine(Mm, spf)
        f = models["TRUE"]
        a_vec = [0.0] * Mm
        b_vec = [0.0] * Mm
        for n in range(1, N):
            if f[n] != 0.0:
                if n < Mm:
                    a_vec[n] = f[n]
                if n - 1 >= 1:
                    b_vec[n - 1] = f[n]
        Fa = eng_m.transform(a_vec)
        Fb = eng_m.transform(b_vec)
        j_m = sum((eng_m.parities[i] * Fa[i] * Fb[i].conjugate()).real for i in range(eng_m.phi)) / eng_m.phi
        r_cop_m = sum(f[n] * f[N - n] for n in range(2, N - 1) if math.gcd(n, Mm) == 1)
        assert abs(j_m - r_cop_m) < 1e-8
        print(f"  N={N:5d}, M=N-1={Mm:5d}: r_cop(N-1)={r_cop_m:6.1f}, J_{{N-1}}={j_m:8.2f}, err={abs(j_m - r_cop_m):.1e}")

    # Check exact identity on N=1000, q=7 | 1001: S_A^{+1}(chi_0 mod 7) vs C_7(A; 1000)
    N = 1000
    models, _ = build_models(N, is_p, spf, lam)
    q = 7  # 7 | 1001, 7 nmid 1000
    print(f"  Exact Mod-(N+1) Principal-Shift = Mirror-Character Leak Identity at N=1000, q=7 | (N+1)=1001:")
    for name in ("TRUE", "f_bool", "A_del", "A_quarter", "local_neg_tilt", "f_flip"):
        f = models[name]
        # Both sums exclude every multiple of q, including any inserted composites.
        l1 = sum(f[n] for n in range(2, N) if n % q != 0)
        s_shift_chi0 = sum(f[n] for n in range(2, N) if n % q != 0 and (n + 1) % q != 0)
        cnt_mirror = sum(f[n] for n in range(2, N) if n % q == (N % q))
        c_q = cnt_mirror - l1 / (q - 1)
        rhs = (q - 2) / (q - 1) * l1 - c_q
        assert abs(s_shift_chi0 - rhs) < 1e-10
        if name == "TRUE":
            assert sum(f) - l1 == 1 and f[q] == 1
        comp_div_q = sum(f[n] for n in range(2, N) if n % q == 0 and n != q)
        print(f"    {name:>14s}: S^+1(chi0_7)={s_shift_chi0:6.2f}, (q-2)/(q-1)*unit_mass-C_7={rhs:6.2f}, "
              f"C_7={c_q:+7.2f}, comp(7|n)={comp_div_q:4.1f}")

    print(f"\n[STRIKE 1 DONE in {time.perf_counter()-t0:.2f}s | max orthogonality err = {max_ortho_err:.2e}]")
    return s1_summary


# =============================================================================
# SECTION 3: STRIKE 2 — Prime Reciprocal Polynomial P_A(z), Mahler Measure,
#            Complex Roots (Aberth-Ehrlich + Winding) & Hankel/Toeplitz Spectra
# =============================================================================

def eval_poly_fft(coeffs, M_fft):
    """Evaluate P_A(exp(2pi i k / M_fft)) for k = 0..M_fft-1."""
    buf = [0j] * M_fft
    for i, c in enumerate(coeffs):
        if c != 0.0:
            buf[i] = complex(c)
    # Note: fft_radix2 computes sum c_j e^{-2pi i j k / M}, same modulus set as +2pi i
    return fft_radix2(buf, invert=False)


def poly_norms_and_mahler(coeffs, M_fft):
    """Sample unit-circle L1, L2, L4, Linf norms and Mahler measure log M(P_A)."""
    vals = eval_poly_fft(coeffs, M_fft)
    mags = [abs(v) for v in vals]
    invM = 1.0 / M_fft
    l1 = sum(mags) * invM
    l2 = math.sqrt(sum(m * m for m in mags) * invM)
    l4 = (sum(m ** 4 for m in mags) * invM) ** 0.25
    linf = max(mags)
    # Regularize exact machine-zero hits only if < 1e-15
    log_m = sum(math.log(m) if m > 1e-15 else -34.538776394910684 for m in mags) * invM
    return l1, l2, l4, linf, log_m


def aberth_ehrlich_roots(coeffs, max_iter=80, tol=1e-11):
    """
    Numerical Aberth-Ehrlich complex root finder for Q(z) = sum c_j z^j
    with c_0 != 0 and c_d != 0 (strips leading/trailing zeros first).
    """
    # Strip trailing zero at z=0 and leading zeros
    k0 = 0
    while k0 < len(coeffs) and abs(coeffs[k0]) < 1e-15:
        k0 += 1
    d_hi = len(coeffs) - 1
    while d_hi >= k0 and abs(coeffs[d_hi]) < 1e-15:
        d_hi -= 1
    c = [complex(coeffs[i]) for i in range(k0, d_hi + 1)]
    deg = len(c) - 1
    assert deg >= 1
    c_rev = list(reversed(c))

    # Initialize near unit circle with small radial & angular asymmetry
    roots = [
        (1.0 + 0.04 * math.sin(7.0 * j + 0.3)) * cmath.exp(1j * (2.0 * math.pi * j / deg + 0.137))
        for j in range(deg)
    ]

    for it in range(max_iter):
        max_step = 0.0
        for j in range(deg):
            z = roots[j]
            az = abs(z)
            if az <= 1.0:
                # Horner from top
                p = c[deg]
                dp = 0j
                for k in range(deg - 1, -1, -1):
                    dp = dp * z + p
                    p = p * z + c[k]
                if abs(p) < 1e-15:
                    continue
                newton = p / dp
            else:
                # Overflow-proof reciprocal Horner using w = 1/z
                w = 1.0 / z
                r = c_rev[deg]
                dr = 0j
                for k in range(deg - 1, -1, -1):
                    dr = dr * w + r
                    r = r * w + c_rev[k]
                if abs(r) < 1e-15:
                    continue
                denom = deg * r - w * dr
                newton = (z * r) / denom

            # Aberth repulsion sum
            s = 0j
            for k in range(deg):
                if k != j:
                    diff = z - roots[k]
                    if abs(diff) > 1e-15:
                        s += 1.0 / diff
            step = newton / (1.0 - newton * s)
            roots[j] -= step
            st = abs(step)
            if st > max_step:
                max_step = st
        if max_step < tol:
            break
    return roots, c[0], c[deg], it + 1


def erdos_turan_discrepancy(angles):
    """Exact Kolmogorov-Smirnov / Erdos-Turan angular discrepancy on [0, 2pi)."""
    n = len(angles)
    u = sorted(((a % (2.0 * math.pi)) / (2.0 * math.pi)) for a in angles)
    # Discrepancy D = sup_{0<=a<b<=1} |F_n(b)-F_n(a) - (b-a)| = max_i (i/n - u_i) + max_i (u_i - (i-1)/n)
    d_plus = max((i + 1) / n - u[i] for i in range(n))
    d_minus = max(u[i] - i / n for i in range(n))
    return d_plus + d_minus


def argument_principle_winding(coeffs, radius, M_fft=8192, n_sectors=16):
    """
    Estimate the total interior zero count (via Cauchy phase winding on |z| = radius)
    and per-sector phase winding share across n_sectors angular bins.
    """
    # Scale coeffs by radius^k; strip leading z^{k0} so winding counts non-zero roots
    k0 = 0
    while k0 < len(coeffs) and abs(coeffs[k0]) < 1e-15:
        k0 += 1
    d_hi = len(coeffs) - 1
    while d_hi >= k0 and abs(coeffs[d_hi]) < 1e-15:
        d_hi -= 1
    deg = d_hi - k0
    buf = [0j] * M_fft
    rk = 1.0
    # Avoid overflow for radius > 1 by normalizing by radius^deg
    if radius > 1.0:
        inv_r = 1.0 / radius
        scale = 1.0
        for k in range(deg, -1, -1):
            c = coeffs[k0 + k]
            if c != 0.0:
                buf[k] = complex(c * scale)
            scale *= inv_r
    else:
        for k in range(deg + 1):
            c = coeffs[k0 + k]
            if c != 0.0:
                buf[k] = complex(c * rk)
            rk *= radius
    # Use invert=True without 1/M factor -> sum c_k exp(+2pi i k j / M)
    vals = fft_radix2(buf, invert=True)
    # Phase increments dtheta_j = arg(vals[j+1] / vals[j]) in (-pi, pi]
    sec_size = M_fft // n_sectors
    sector_wind = [0.0] * n_sectors
    total_wind = 0.0
    for j in range(M_fft):
        z1 = vals[j]
        z2 = vals[(j + 1) % M_fft]
        # arg(z2 / z1)
        dphi = math.atan2(z2.imag * z1.real - z2.real * z1.imag,
                          z2.real * z1.real + z2.imag * z1.imag)
        total_wind += dphi
        sector_wind[j // sec_size] += dphi
    total_zeros = total_wind / (2.0 * math.pi)
    sector_fracs = [w / (2.0 * math.pi) for w in sector_wind]
    return total_zeros, sector_fracs, deg


def hankel_spectral_norm(vec, n_dim, n_iter=35):
    """
    Estimate the top singular value (= operator norm) of symmetric n_dim x n_dim Hankel matrix
    (H)_{i,j} = vec[i + j + 2] for 0 <= i, j < n_dim (representing 1 <= r, c <= n_dim,
    entry A(r + c) with A(k)=0 if k >= len(vec)), using O(n log n) FFT matvec power iteration.
    """
    # Build extended sequence h[0..2*n_dim-2] where H_{i,j} = h[i + j]
    L = 2 * n_dim - 1
    h = [0.0] * L
    vlen = len(vec)
    for s in range(L):
        idx = s + 2  # r+c = (i+1)+(j+1) = i+j+2
        if idx < vlen:
            h[s] = vec[idx]
    # Matvec (H x)_i = sum_{j=0}^{n_dim-1} h[i + j] x[j] = sum_{j} h[i + j] x_rev[n_dim-1-j]
    # Standard linear convolution of h and reversed x!
    M = 1
    while M < L + n_dim:
        M <<= 1
    hf = [complex(h[i]) if i < L else 0j for i in range(M)]
    fft_radix2(hf, invert=False)

    # Deterministic non-trivial start vector
    x = [1.0 + 0.1 * math.sin(0.7 * i + 1.0) for i in range(n_dim)]
    norm_x = math.sqrt(sum(v * v for v in x))
    x = [v / norm_x for v in x]

    def matvec(v):
        # Reverse v into xrev
        buf = [0j] * M
        for j in range(n_dim):
            buf[n_dim - 1 - j] = complex(v[j])
        fft_radix2(buf, invert=False)
        for k in range(M):
            buf[k] *= hf[k]
        fft_radix2(buf, invert=True)
        # Coefficient at k = (n_dim - 1) + i equals sum_j h[i+j] v[j]
        return [buf[n_dim - 1 + i].real for i in range(n_dim)]

    # Power iteration on H^2 (since H is real symmetric, largest |lambda| = ||H||_op)
    sigma = 0.0
    for _ in range(n_iter):
        y = matvec(x)
        ny = math.sqrt(sum(v * v for v in y))
        if ny < 1e-15:
            return 0.0
        sigma = ny
        x = [v / ny for v in y]
    return sigma


def run_anti_strike2(spf, is_p, lam):
    t0 = time.perf_counter()
    print("\n" + "=" * 88)
    print("STRIKE 2: PRIME RECIPROCAL POLYNOMIAL P_A(z) — MAHLER, L^p, ROOTS & HANKEL SPECTRA")
    print("=" * 88)

    # 2A. Exact Odd-N Polynomial Identity + Mahler Measure & Littlewood L^1, L^2, L^4, L^inf Norms
    print("\n[2A] Sampled Unit-Circle Littlewood Norms (L1, L2, L4, Linf) & Mahler Measure log M(P_A):")
    print(f"  {'N':>5s} {'Model':>14s} | {'L1':>7s} {'L2':>7s} {'L4':>7s} {'Linf':>7s} {'logM':>8s} | "
          f"{'dL2/L2':>8s} {'dlogM':>8s} {'||P_D||2':>8s}")
    print("  " + "-" * 96)

    for N in (200, 400, 1000, 2310):
        M_fft = 8192 if N <= 1000 else 16384
        models, meta = build_models(N, is_p, spf, lam)
        # Verify EXACT odd-(N+1) polynomial identity: P_{P; N+1}(z) == P_{P; N}(z)
        models_odd, _ = build_models(N + 1, is_p, spf, lam)
        assert models_odd["TRUE"][:N] == models["TRUE"] and models_odd["TRUE"][N] == 0.0
        # Compute TRUE baseline
        l1_t, l2_t, l4_t, linf_t, logm_t = poly_norms_and_mahler(models["TRUE"], M_fft)
        # Gaussian prediction: 0.5*log(pi(N)) - gamma/2
        gamma_e = 0.5772156649015329
        gauss_logm = 0.5 * math.log(l2_t * l2_t) - 0.5 * gamma_e
        print(f"  {N:5d} {'TRUE (even)':>14s} | {l1_t:7.3f} {l2_t:7.3f} {l4_t:7.3f} {linf_t:7.1f} {logm_t:8.4f} | "
              f"{'+0.000%':>8s} {'+0.0000':>8s} {'0.000':>8s}  [Gauss={gauss_logm:.4f}]")
        # Odd N+1 is literally identical polynomial!
        l1_o, l2_o, l4_o, linf_o, logm_o = poly_norms_and_mahler(models_odd["TRUE"], M_fft)
        assert abs(logm_o - logm_t) < 1e-13 and abs(l1_o - l1_t) < 1e-13
        print(f"  {N+1:5d} {'TRUE (ODD!)':>14s} | {l1_o:7.3f} {l2_o:7.3f} {l4_o:7.3f} {linf_o:7.1f} {logm_o:8.4f} | "
              f"{'IDENTIC':>8s} {'0.0000':>8s} {'0.000':>8s}  [P_{{N+1}}==P_N EXACT!]")

        for name in ("A_del", "A_quarter", "f_flip", "local_neg_tilt", "S_alpha", "f_bool"):
            f = models[name]
            l1, l2, l4, linf, logm = poly_norms_and_mahler(f, M_fft)
            diff = [models["TRUE"][i] - f[i] for i in range(N)]
            d_l2 = math.sqrt(sum(v * v for v in diff))
            rel_l2 = (l2 - l2_t) / l2_t * 100.0
            dlogm = logm - logm_t
            print(f"  {N:5d} {name:>14s} | {l1:7.3f} {l2:7.3f} {l4:7.3f} {linf:7.1f} {logm:8.4f} | "
                  f"{rel_l2:+7.2f}% {dlogm:+8.4f} {d_l2:8.3f}")
        print("  " + "-" * 96)

    # 2B. Numerical Aberth-Ehrlich on N = 200 + Argument Principle Winding on N = 200, 400
    print("\n[2B] Numerical Complex Roots (Aberth-Ehrlich, N=200) & Argument Principle Sector Winding (N=200, 400):")
    models200, _ = build_models(200, is_p, spf, lam)
    for name in ("TRUE", "A_del", "f_flip"):
        f = models200[name]
        roots, c0, cd, n_it = aberth_ehrlich_roots(f)
        # Verify Vieta product: prod |alpha_j| == |c0 / cd|
        log_vieta = sum(math.log(abs(z)) for z in roots)
        vieta_err = abs(log_vieta - math.log(abs(c0 / cd)))
        assert vieta_err < 1e-7, f"Vieta error too large for {name}: {vieta_err}"
        # Jensen's formula: log M = log|cd| + sum_{|z|>1} log|z|
        logm_jensen = math.log(abs(cd)) + sum(math.log(abs(z)) for z in roots if abs(z) > 1.0)
        _, _, _, _, logm_fft = poly_norms_and_mahler(f, 16384)
        jensen_err = abs(logm_jensen - logm_fft)
        n_in = sum(1 for z in roots if abs(z) < 1.0)
        n_out = len(roots) - n_in
        mean_rad_dev = sum(abs(abs(z) - 1.0) for z in roots) / len(roots)
        angles = [cmath.phase(z) for z in roots]
        d_et = erdos_turan_discrepancy(angles)
        print(f"  N=200 {name:>7s} (deg={len(roots)}, it={n_it:2d}): logM_Jensen={logm_jensen:.5f} vs FFT={logm_fft:.5f} "
              f"(err={jensen_err:.2e}, Vieta={vieta_err:.1e}) | in/out={n_in}/{n_out} | mean||z|-1|={mean_rad_dev:.4f} | D_ET={d_et:.4f}")

    # Argument principle on |z| = 1 +/- 0.03 for N = 200, 400 (16 angular sectors)
    delta_r = 0.03
    for N in (200, 400):
        mods, _ = build_models(N, is_p, spf, lam)
        print(f"  Argument Principle Winding on |z| = 1 +/- {delta_r} (16 sectors) at N={N}:")
        for name in ("TRUE", "A_del", "f_flip"):
            z_in, sec_in, deg = argument_principle_winding(mods[name], 1.0 - delta_r, M_fft=8192, n_sectors=16)
            z_out, sec_out, _ = argument_principle_winding(mods[name], 1.0 + delta_r, M_fft=8192, n_sectors=16)
            n_ann = z_out - z_in
            # Sector uniform discrepancy on annulus (sec_out[k] - sec_in[k]) / n_ann vs 1/16
            ann_secs = [sec_out[k] - sec_in[k] for k in range(16)]
            max_sec_dev = max(abs(w / max(1e-9, n_ann) - 1.0 / 16.0) for w in ann_secs)
            print(f"    N={N:3d} {name:>7s} (deg={deg:3d}): Z(|z|<0.97)={z_in:6.2f}, Z(|z|<1.03)={z_out:6.2f}, "
                  f"Annulus={n_ann:6.2f} ({n_ann/deg*100:5.1f}%) | max_16sec_dev={max_sec_dev:.4f}")

    # 2C. Numerical Hankel Matrix H_A and Autoconvolution Hankel Matrix H_{r_A} Spectra
    print("\n[2C] Estimated Hankel Operator Norm ||H_A||_op, Perturbation ||H_P - H_A||_op & Autoconvolution Anti-Diagonal H_{r_A}:")
    print(f"  {'N':>5s} {'Model':>14s} | {'||H_A||_op':>10s} {'||H_D||_op':>10s} {'rel_H':>8s} | "
          f"{'||Hr_D||_op/||Hr||':>18s} {'||Hr_D||_F/||Hr||_F':>19s}")
    print("  " + "-" * 96)

    for N in (200, 400, 1000, 2310):
        mods, _ = build_models(N, is_p, spf, lam)
        f_t = mods["TRUE"]
        op_t = hankel_spectral_norm(f_t, N - 1, n_iter=18)
        # Autoconvolution r_TRUE[0..2N-2] via FFT
        M_conv = 1
        while M_conv < 2 * N:
            M_conv <<= 1

        def autoconv(v):
            buf = [complex(v[i]) if i < len(v) else 0j for i in range(M_conv)]
            fft_radix2(buf, invert=False)
            for k in range(M_conv):
                buf[k] *= buf[k]
            fft_radix2(buf, invert=True)
            return [buf[k].real for k in range(2 * N - 1)]

        r_t = autoconv(f_t)
        op_rt = hankel_spectral_norm(r_t, N - 1, n_iter=16)
        # Frobenius norm of (N-1)x(N-1) Hankel matrix (Hr)_{i,j} = r[i+j+2]: multiplicity of s=i+j+2 is min(s-1, 2N-1-s)
        def hankel_frob(seq):
            tot = 0.0
            for s in range(2, 2 * N - 1):
                mult = min(s - 1, 2 * N - 1 - s)
                tot += mult * seq[s] * seq[s]
            return math.sqrt(tot)

        frob_rt = hankel_frob(r_t)
        # A single anti-diagonal is a scalar times the full reversal matrix.
        r_punc_diff = [0.0] * (2 * N - 1)
        r_punc_diff[N] = r_t[N]
        op_punc = hankel_spectral_norm(r_punc_diff, N - 1, n_iter=10)  # exact = r_t[N]!
        assert abs(op_punc - r_t[N]) / max(1.0, r_t[N]) < 1e-4
        frob_punc = hankel_frob(r_punc_diff)
        assert abs(frob_punc - math.sqrt(N-1)*r_t[N]) < 1e-8
        assert abs(r_t[N] - sum(f_t[i]*f_t[N-i] for i in range(1, N))) < 1e-8
        if N == 2310:
            assert round(r_t[N]) == 228 and round(100*op_punc/op_rt, 3) == 0.293
            print("  N=2310 anti-diagonal matrix rank=2309; reported ratio is ||perturbation||/||original||.")
        print(f"  {N:5d} {'TRUE':>14s} | {op_t:10.3f} {'0.000':>10s} {'0.00%':>8s} | "
              f"{'pure-R_N: ' + f'{op_punc/op_rt*100:.3f}%':>18s} {'pure-R_N: ' + f'{frob_punc/frob_rt*100:.3f}%':>19s}")

        for name in ("A_del", "A_quarter", "f_flip", "local_neg_tilt", "f_bool"):
            f = mods[name]
            op_a = hankel_spectral_norm(f, N - 1, n_iter=16)
            diff = [f_t[i] - f[i] for i in range(N)]
            op_d = hankel_spectral_norm(diff, N - 1, n_iter=16)
            r_a = autoconv(f)
            r_diff = [r_t[k] - r_a[k] for k in range(2 * N - 1)]
            op_rd = hankel_spectral_norm(r_diff, N - 1, n_iter=14)
            frob_rd = hankel_frob(r_diff)
            print(f"  {N:5d} {name:>14s} | {op_a:10.3f} {op_d:10.3f} {op_d/op_t*100:7.2f}% | "
                  f"{op_rd/op_rt*100:17.3f}% {frob_rd/frob_rt*100:18.3f}%")

    print(f"\n[STRIKE 2 DONE in {time.perf_counter()-t0:.2f}s]")


# =============================================================================
# SECTION 4: STRIKE 3 — Real Quadratic Fields Q(sqrt(p(N-p))): Truncated L(1, chi_{4mn})
# =============================================================================

_EULER_GAMMA = 0.5772156649015328606


def e1_exact(x):
    """Numerical exponential integral E_1(x) = int_x^inf e^{-t}/t dt to < 1e-15."""
    if x > 36.0:
        return 0.0
    if x <= 2.0:
        # Rapidly convergent Taylor series: E1(x) = -gamma - log(x) - sum_{k>=1} (-x)^k / (k * k!)
        s = 0.0
        term = 1.0
        for k in range(1, 32):
            term *= -x / k
            s += term / k
            if abs(term) < 1e-17:
                break
        return -_EULER_GAMMA - math.log(x) - s
    # Continued fraction: E1(x) = e^{-x} / (x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))
    val = 0.0
    for k in range(32, 0, -1):
        val = k / (1.0 + k / (x + val))
    return math.exp(-x) / (x + val)


class FastE1Table:
    """
    O(1) quadratic-interpolated E_1(x) accurate to < 1e-10 on all x > 0.
    Tabulates ultra-smooth g(x) = E1(x) + log(x) + gamma on [0, 2.0]
    and h(x) = x * e^x * E1(x) on [2.0, 24.0].
    """

    def __init__(self):
        self.n1 = 1000
        self.h1 = 2.0 / self.n1
        self.g = [0.0] * (self.n1 + 2)
        for i in range(self.n1 + 2):
            x = i * self.h1
            if x == 0.0:
                self.g[i] = 0.0
            else:
                self.g[i] = e1_exact(x) + math.log(x) + _EULER_GAMMA

        self.n2 = 2200
        self.h2 = 22.0 / self.n2
        self.hx = [0.0] * (self.n2 + 2)
        for i in range(self.n2 + 2):
            x = 2.0 + i * self.h2
            self.hx[i] = x * math.exp(x) * e1_exact(x)

    def __call__(self, x):
        if x >= 24.0:
            return 0.0
        if x <= 2.0:
            pos = x / self.h1
            i = int(pos)
            if i >= self.n1:
                i = self.n1 - 1
            t = pos - i
            g0, g1, g2 = self.g[i], self.g[i + 1], self.g[i + 2]
            # 3-point Lagrange quadratic interpolation
            gv = g0 + t * (g1 - g0) + 0.5 * t * (t - 1.0) * (g2 - 2.0 * g1 + g0)
            return gv - math.log(x) - _EULER_GAMMA
        pos = (x - 2.0) / self.h2
        i = int(pos)
        if i >= self.n2:
            i = self.n2 - 1
        t = pos - i
        h0, h1, h2 = self.hx[i], self.hx[i + 1], self.hx[i + 2]
        hv = h0 + t * (h1 - h0) + 0.5 * t * (t - 1.0) * (h2 - 2.0 * h1 + h0)
        return hv * math.exp(-x) / x


def kronecker_prime(D0, p):
    """Exact Kronecker symbol (D0 / p) for fundamental discriminant D0 > 1 and prime p."""
    if p == 2:
        if D0 % 2 == 0:
            return 0
        r = D0 & 7
        return 1 if r == 1 else -1
    r = D0 % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) >> 1, p)
    return 1 if v == 1 else -1


def squarefree_kernel_and_f(m, n, spf):
    """
    For positive integers m, n, return (k0, f_primes) where m*n = k0 * s^2 with k0 squarefree,
    and f_primes is the set of primes dividing f = sqrt(4*m*n / D0) (where D0 = k0 if k0%4==1 else 4*k0).
    Returns (1, None) iff m*n is a perfect square.
    """
    exps = {}
    for x in (m, n):
        while x > 1:
            p = spf[x]
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            exps[p] = exps.get(p, 0) + c
    k0 = 1
    f_primes = set()
    for p, e in exps.items():
        if e & 1:
            k0 *= p
        if e >= 2:
            f_primes.add(p)
    if k0 == 1:
        return 1, None
    if k0 % 4 == 1:
        D0 = k0
        f_primes.add(2)
    else:
        D0 = 4 * k0
        # 2 divides D0 already so chi_{D0}(2) = 0; factor 2 in f has (1 - 0/2) = 1
        f_primes.discard(2)
    return D0, f_primes


def l1_real_quad_primitive(D0, spf, e1_fn, cutoff_mult=2.35):
    """
    Truncated Lavrik/Cohen evaluation of L(1, chi_{D0}) for positive fundamental discriminant D0 > 1:
      L(1, chi_{D0}) = sum_{n>=1} chi_{D0}(n) * [erfc(n*sqrt(pi/D0))/n + E1(pi*n^2/D0)/sqrt(D0)]
    Uses linear spf sieve to propagate chi_{D0}(n) in O(n_max) with only O(n_max/log n_max) Kronecker calls!
    """
    sqrt_D0 = math.sqrt(D0)
    inv_sqrt_D0 = 1.0 / sqrt_D0
    c = math.pi / D0
    s = math.sqrt(c)
    n_max = max(20, int(math.ceil(cutoff_mult / s)))
    erfc = math.erfc

    chi = [0] * (n_max + 1)
    chi[1] = 1
    total = erfc(s) + e1_fn(c) * inv_sqrt_D0
    for n in range(2, n_max + 1):
        p = spf[n]
        if p == n:
            val = kronecker_prime(D0, p)
        else:
            val = chi[p] * chi[n // p]
        chi[n] = val
        if val != 0:
            x = c * n * n
            term = erfc(n * s) / n + e1_fn(x) * inv_sqrt_D0
            if val == 1:
                total += term
            else:
                total -= term
    return total


def rq_local_constants(N, primes):
    """
    Truncated (p <= 5000) local-Euler-product constants C_RQ(N) (prime/rough pairs)
    and C_RQ_all(N) (all integer pairs 1 <= m < N/2) from Theorem 3.1.
    """
    c_prime = 1.0
    c_all = 1.0
    for p in primes:
        if p == 2:
            continue
        if p > 5000:
            break
        neg1 = 1.0 if (p % 4 == 1) else -1.0
        if N % p == 0:
            loc_p = 1.0 / (1.0 - neg1 / p)
            loc_all = (1.0 / p) + ((p - 1.0) / p) * loc_p
        else:
            loc_p = (1.0 - neg1 / (p * (p - 2.0))) / (1.0 - 1.0 / (p * p))
            loc_all = (2.0 / p) + ((p - 2.0) / p) * loc_p
        c_prime *= loc_p
        c_all *= loc_all
    return c_prime, c_all


def run_anti_strike3(primes, spf, is_p, lam):
    t0 = time.perf_counter()
    print("\n" + "=" * 88)
    print("STRIKE 3: REAL QUADRATIC FIELDS Q(sqrt(p(N-p))) — TRUNCATED L(1, chi_{4mn}) EVALUATION")
    print("=" * 88)

    e1_fast = FastE1Table()
    # Verify FastE1Table accuracy vs e1_exact across 200 points
    max_e1_err = 0.0
    for k in range(1, 200):
        x = 0.01 * k if k < 100 else 2.0 + 0.2 * (k - 100)
        err = abs(e1_fast(x) - e1_exact(x))
        if err > max_e1_err:
            max_e1_err = err
    assert max_e1_err < 1e-9, f"FastE1Table err={max_e1_err}"

    # 3A. Verify Lavrik formula on 8 classical fundamental real quadratic discriminants (h=1)
    # Exact formula: L(1, chi_{D0}) = 2 * h(D0) * log(eps_{D0}) / sqrt(D0)
    known = [
        (5, 1, (1.0 + math.sqrt(5.0)) / 2.0),
        (8, 1, 1.0 + math.sqrt(2.0)),
        (12, 1, 2.0 + math.sqrt(3.0)),
        (13, 1, (3.0 + math.sqrt(13.0)) / 2.0),
        (17, 1, 4.0 + math.sqrt(17.0)),
        (21, 1, (5.0 + math.sqrt(21.0)) / 2.0),
        (24, 1, 5.0 + 2.0 * math.sqrt(6.0)),
        (29, 1, (5.0 + math.sqrt(29.0)) / 2.0),
    ]
    max_l1_err = 0.0
    for D0, h, eps in known:
        exact_val = 2.0 * h * math.log(eps) / math.sqrt(D0)
        comp_val = l1_real_quad_primitive(D0, spf, e1_fast, cutoff_mult=3.0)
        err = abs(comp_val - exact_val)
        if err > max_l1_err:
            max_l1_err = err
    assert max_l1_err < 1e-9, f"L(1, chi) benchmark failed: max_err={max_l1_err}"
    print(f"\n[3A] Numerical Lavrik L(1, chi_D0) Benchmark (8 classical real quadratic fields, h=1): "
          f"max err = {max_l1_err:.2e} | FastE1 err = {max_e1_err:.2e} OK")

    # Cross-check one real Goldbach pair at N=1000 against direct truncated Euler product (p <= 4000)
    m_chk, n_chk = 3, 997  # 3 + 997 = 1000, both prime
    D0_chk, fp_chk = squarefree_kernel_and_f(m_chk, n_chk, spf)
    l1_lav = l1_real_quad_primitive(D0_chk, spf, e1_fast)
    for p in fp_chk:
        l1_lav *= (1.0 - kronecker_prime(D0_chk, p) / p)
    ep = 1.0
    for p in primes:
        if p == 2:
            continue
        if p > 4000:
            break
        kr = kronecker_prime(D0_chk, p) if p not in fp_chk else 0
        ep /= (1.0 - kr / p)
    print(f"  Cross-check pair (3, 997) at N=1000 (D0={D0_chk}): Lavrik={l1_lav:.6f} vs EulerProd(p<=4000)={ep:.6f} "
          f"(diff={abs(l1_lav-ep):.4f})")
    cut_short = l1_real_quad_primitive(D0_chk, spf, e1_fast, cutoff_mult=2.25)
    cut_long = l1_real_quad_primitive(D0_chk, spf, e1_fast, cutoff_mult=6.5)
    assert D0_chk == 11964 and 1.9e-5 < abs(cut_short - cut_long) < 2.1e-5
    print(f"  D0={D0_chk}: changing cutoff 2.25 -> 6.5 changes L by {abs(cut_short-cut_long):.3g}.")
    # 3B. Full Evaluation across Even & Odd N in {1000, 1001, 2310, 2311}
    print("\n[3B] Real Quadratic Goldbach Sum L_RQ(A; N) = sum_{1<=m<N/2, mn!=sq} A(m)A(N-m) L(1, chi_{4m(N-m)}):")
    print(f"  {'N':>5s} {'Par':>4s} | {'All_L_RQ':>9s} {'All_mean':>8s} {'C_all':>7s} | "
          f"{'P_L_RQ':>8s} {'P_mean':>7s} {'C_P':>7s} | {'Rz_T':>8s} {'Rz_w-':>8s} {'Rz_wev':>8s} | {'6Univ':>5s}")
    print("  " + "-" * 112)

    l1_cache = {}
    measured = {}
    for N in (1000, 1001, 2310, 2311):
        models, meta = build_models(N, is_p, spf, lam)
        half = (N - 1) // 2  # strict 1 <= m < N/2
        z = cube_root_floor(N)
        c_p_th, c_all_th = rq_local_constants(N, primes)

        all_sum = 0.0
        all_cnt = 0
        all_reg_sum = 0.0
        p_sum = 0.0
        p_cnt = 0
        p_reg_sum = 0.0
        rz_t = 0.0
        rz_wm = 0.0
        rz_wev = 0.0
        all_wm = 0.0
        all_wev = 0.0

        l1_vals = [0.0] * (half + 1)
        for m in range(1, half + 1):
            n = N - m
            D0, fp = squarefree_kernel_and_f(m, n, spf)
            if D0 == 1:
                continue  # m*n is a perfect square, pole excluded
            if D0 not in l1_cache:
                l1_cache[D0] = l1_real_quad_primitive(D0, spf, e1_fast, cutoff_mult=6.5)
            val = l1_cache[D0]
            for p in fp:
                val *= (1.0 - kronecker_prime(D0, p) / p)
            l1_vals[m] = val
            reg = math.sqrt(m * n) * val  # proportional to h * log(eps)

            all_sum += val
            all_cnt += 1
            all_reg_sum += reg
            wm = 1.0 - lam[m] * lam[n]
            pm = 1.0 if is_p[m] else 0.0
            pn = 1.0 if is_p[n] else 0.0
            wev = (1.0 + pm * lam[n]) * (1.0 + lam[m] * pn)
            all_wm += wm * val
            all_wev += wev * val

            if is_p[m] and is_p[n]:
                p_sum += val
                p_cnt += 1
                p_reg_sum += reg
            if m >= 2 and spf[m] > z and spf[n] > z:
                rz_t += val
                rz_wm += wm * val
                rz_wev += wev * val

        # Check all 6 univariate zero-Goldbach adversaries on even N
        max_univ = 0.0
        if N % 2 == 0:
            for name in ("A_del", "A_quarter", "local_neg_tilt", "f_flip", "S_alpha", "f_bool"):
                f = models[name]
                s_adv = sum(f[m] * f[N - m] * l1_vals[m] for m in range(1, half + 1))
                if abs(s_adv) > max_univ:
                    max_univ = abs(s_adv)
            assert max_univ < 1e-12

        all_mean = all_sum / max(1, all_cnt)
        p_mean = p_sum / p_cnt if p_cnt > 0 else 0.0
        measured[N] = all_sum, p_sum
        u_str = f"{max_univ:.1f}" if N % 2 == 0 else " --- "
        print(f"  {N:5d} {'EVEN' if N%2==0 else 'ODD ':>4s} | {all_sum:9.2f} {all_mean:8.4f} {c_all_th:7.4f} | "
              f"{p_sum:8.2f} {p_mean:7.4f} {c_p_th:7.4f} | {rz_t:8.2f} {rz_wm:8.2f} {rz_wev:8.2f} | {u_str:>5s}")
        print(f"        Regulator sum sum sqrt(mn)*L1 (=h*log(eps)): All={all_reg_sum:10.1f}, Primes={p_reg_sum:8.1f} "
              f"({p_reg_sum/all_reg_sum*100:5.2f}%) | All w_-/T={all_wm/all_sum:.4f}, w_evil/T={all_wev/all_sum:.4f}"
              + (f" | Rz w_-/T={rz_wm/rz_t:.4f}, w_evil/T={rz_wev/rz_t:.4f}" if rz_t > 0 else " | Rz=0 (odd N)"))
    all_ratio = measured[2311][0]/measured[2310][0]
    prime_ratio = measured[2311][1]/measured[2310][1]
    assert 1.47 < all_ratio < 1.48 and 0 < prime_ratio < 0.02
    print(f"  2311/2310: nonsquare-product sums {all_ratio:.6f}, prime-pair sums {prime_ratio:.6f}.")
    print(f"\n[STRIKE 3 DONE in {time.perf_counter()-t0:.2f}s | cached {len(l1_cache)} distinct D0]")


# =============================================================================
# SECTION 5: STRIKE 4 — Master 12-Adversary x 14-Axiom Classification &
#            Exhaustive Minimal Killing-Set Theorem (All 2^14 Subsets)
# =============================================================================

def run_anti_strike4(spf, is_p, lam):
    t0 = time.perf_counter()
    print("\n" + "=" * 88)
    print("STRIKE 4: COVERS OF THE SUPPLIED 12-ADVERSARY x 14-AXIOM TABLE")
    print("=" * 88)

    # 4A. Empirical Diagnostic Verification of the 12 Adversaries at N = 10000 (and N = 2310)
    N = 10000
    models, meta = build_models(N, is_p, spf, lam)
    f_t = models["TRUE"]
    pi_N = sum(f_t)
    M_conv = 1
    while M_conv < 2 * N:
        M_conv <<= 1

    def conv_at(v, target_x):
        # Direct O(N) sum_{m+n=target_x} v[m]*v[n]
        lo = max(1, target_x - (N - 1))
        hi = min(N - 1, target_x - 1)
        return sum(v[m] * v[target_x - m] for m in range(lo, hi + 1))

    r_t_neigh = conv_at(f_t, N - 2)
    print(f"\n[4A] Empirical Separation Audit of Univariate Adversaries at N={N} (pi={int(pi_N)}, r(N)={meta['r_true']}, r(N-2)={int(r_t_neigh)}):")
    print(f"  {'Adversary':>14s} | {'Bool':>4s} {'Comp':>5s} {'|A|/pi':>6s} | {'C_7/sN':>7s} {'C_11/sN':>7s} | "
          f"{'||D||2/||P||2':>13s} | {'r(N-2)/T':>8s}")
    print("  " + "-" * 86)

    for name in ("TRUE", "f_flip", "f_bool", "S_alpha", "A_del", "A_quarter", "A_U_Sel", "A_rough_2", "local_neg_tilt"):
        f = models[name]
        is_bool = all(abs(v) < 1e-12 or abs(v - 1.0) < 1e-12 for v in f[1:])
        comp_cnt = sum(1 for n in range(1, N) if f[n] > 1e-12 and not is_p[n])
        mass_ratio = sum(f[1:]) / pi_N
        # Mirror character C_ell(A; N) = sum_{n==N mod ell} f(n) - (1/(ell-1)) sum_{ell nmid n} f(n)
        c_vals = {}
        for ell in (7, 11):  # both nmid 10000
            l1_cop = sum(f[n] for n in range(2, N) if n % ell != 0)
            mir = sum(f[n] for n in range(2, N) if n % ell == (N % ell))
            c_vals[ell] = (mir - l1_cop / (ell - 1)) / math.sqrt(N)
        d_l2 = math.sqrt(sum((f_t[n] - f[n]) ** 2 for n in range(1, N))) / math.sqrt(pi_N)
        rn2 = conv_at(f, N - 2) / max(1.0, r_t_neigh)
        print(f"  {name:>14s} | {'YES' if is_bool else 'NO ':>4s} {comp_cnt:5d} {mass_ratio:6.3f} | "
              f"{c_vals[7]:+7.3f} {c_vals[11]:+7.3f} | {d_l2:13.4f} | {rn2:8.4f}")

    # Verify f_V = 1 + lam * V (proper-divisor tilt) at N = 10000 with proper-divisor V on P_U:
    # V(m) = 1 - 0.5 * sum_{p|m, p<m, p in (N^0.34, N^0.50]} 1 (so V(p)=1 on all primes => f_V(p)=0!)
    M_half = N // 2
    p_lo, p_hi = int(N ** 0.34), int(N ** 0.50)
    f_V_demo = list(f_t)
    if is_p[M_half]:
        f_V_demo[M_half] = 0.0
    for q in range(M_half + 1, N):
        if is_p[q]:
            m = N - q
            if is_p[m]:
                Vm = 1.0
            else:
                cnt_mid = sum(1 for p, _ in factorize_int(m, spf) if p_lo < p <= p_hi)
                Vm = 1.0 - 0.5 * cnt_mid
            f_V_demo[q] = max(0.0, 1.0 + lam[m] * Vm)
    assert sum(f_V_demo[m] * f_V_demo[N - m] for m in range(1, N)) < 1e-12
    fv_l2 = math.sqrt(sum((f_t[n] - f_V_demo[n]) ** 2 for n in range(1, N))) / math.sqrt(pi_N)
    fv_max = max(f_V_demo)
    print(f"  {'f_V (demo)':>14s} | {'NO ':>4s} {0:5d} {sum(f_V_demo)/pi_N:6.3f} | "
          f"  (max={fv_max:.2f})     | {fv_l2:13.4f} | {conv_at(f_V_demo, N-2)/r_t_neigh:8.4f}")

    # 4B. Complete 12 x 14 Axiom-vs-Adversary Input Matrix
    # Convention: True = Adversary SURVIVES (passes) the axiom; False = Adversary is KILLED (violates) the axiom.
    axioms = [
        ("A1",  "Univariate",            True),   # (code, name, is_intrinsic)
        ("A2",  "Non-negative",          True),
        ("A3",  "Boolean {0,1}",         True),
        ("A4",  "Prime-supp (A<=P_N)",   False),  # Comparative!
        ("A5",  "GL(1)-GRH q<=sqrt(N)",  True),
        ("A6",  "Full EH theta=1",       True),
        ("A7",  "Neighbor r(N+-2k)",     True),
        ("A8",  "Ternary r_3",           True),
        ("A9",  "Mult. Sidon W2.1",      True),
        ("A10", "Mirror-char C_ell",     True),
        ("A11", "Mod-(N+1) low cond.",   True),   # Composite N+1 (Note: collapses to all-True when N+1 is prime!)
        ("A12", "GL_2 Hecke",            True),
        ("A13", "Minor-arc L^p/FullPNT", True),   # Intrinsic Full PNT density (1-o(1)) + Minor-arc L^p sub-noise
        ("A14", "Odd-N consistency",     True),
    ]

    # Rows: 12 adversaries in fixed order for this classification
    # Value True = SURVIVES axiom, False = KILLED by axiom
    # Hostile self-audit note on Row 6 (S_alpha): pure non-principal mirror-char C_ell (A10) cancels
    # on S_alpha (verified empirically at N=10000: C_7/sN=+0.018, C_11/sN=-0.004!) because multiples of
    # ell > N^alpha enter symmetrically; S_alpha is killed by A4, A5/A6 (principal 1_{ell|n} != 0),
    # A9 (Sidon W2.1), A11 (composite N+1 principal chi_0 mod q), and comparative A13 (||P_P - P_A||_2).
    #                    A1     A2     A3     A4     A5     A6     A7     A8     A9     A10    A11    A12    A13    A14
    matrix = [
        ("1. w_-",          [False, True,  False, False, True,  True,  True,  True,  False, True,  True,  True,  False, True]),
        ("2. w_+",          [False, True,  False, False, True,  True,  True,  True,  False, True,  True,  True,  False, True]),
        ("3. w_evil",       [False, True,  False, False, True,  True,  True,  True,  False, True,  True,  True,  False, True]),
        ("4. f_flip^rand",  [True,  True,  False, True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  True]),
        ("5. f_bool^modN",  [True,  True,  True,  False, False, False, True,  True,  False, False, False, True,  True,  True]),
        ("6. S_alpha",      [True,  True,  True,  False, False, False, True,  True,  False, True,  False, True,  False, True]),
        ("7. A_del(N)",     [True,  True,  True,  True,  False, False, True,  True,  True,  False, False, True,  True,  True]),
        ("8. A_quarter",    [True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  False, True]),
        ("9. A_U_Sel",      [True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  True,  False, True]),
        ("10. A_rough_2",   [True,  True,  True,  True,  False, False, True,  True,  True,  False, False, True,  False, True]),
        ("11. E**(loc_t)",  [True,  True,  False, True,  False, False, True,  True,  True,  False, False, True,  True,  True]),
        ("12. f_V(M=3/2)",  [True,  True,  False, True,  False, False, True,  True,  True,  False, False, True,  False, True]),
    ]
    assert len(matrix) == 12
    assert all(len(row) == 14 for _, row in matrix)

    print("\n[4B] Complete 12 x 14 Axiom-vs-Adversary Input Matrix (. = Survives, K = Killed):")
    hdr = "  " + f"{'Adversary':<16s}| " + " ".join(f"{a[0]:>3s}" for a in axioms) + " | Surv"
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for name, row in matrix:
        cells = " ".join("  ." if v else "  K" for v in row)
        surv = sum(1 for v in row if v)
        print(f"  {name:<16s}| {cells} | {surv:2d}/14")

    # 4C. Exact Exhaustive Minimal Hitting-Set / Set-Cover Solver over ALL 2^14 = 16,384 subsets
    def solve_minimal_killing_sets(mat, allowed_cols, label):
        n_adv = len(mat)
        full_mask = (1 << n_adv) - 1
        kill_masks = []
        for col in range(14):
            m = 0
            for i, (_, row) in enumerate(mat):
                if not row[col]:
                    m |= (1 << i)
            kill_masks.append(m)

        k_cols = list(allowed_cols)
        n_k = len(k_cols)
        min_size = None
        min_sets = []
        all_minimal = []

        by_size = [[] for _ in range(n_k + 1)]
        for sub in range(1, 1 << n_k):
            cov = 0
            cnt = 0
            for bit in range(n_k):
                if (sub >> bit) & 1:
                    cov |= kill_masks[k_cols[bit]]
                    cnt += 1
            if cov == full_mask:
                by_size[cnt].append(sub)

        for sz in range(1, n_k + 1):
            for sub in by_size[sz]:
                if not any((prev & sub) == prev for prev in all_minimal):
                    all_minimal.append(sub)
                    if min_size is None:
                        min_size = sz
                    if sz == min_size:
                        min_sets.append(sub)

        print(f"\n  [{label}] Exhaustive Set-Cover over 2^{n_k} = {1<<n_k} subsets:")
        print(f"    Minimum killing-set size = {min_size} | Count of minimum sets = {len(min_sets)} | "
              f"Total inclusion-minimal sets (all sizes) = {len(all_minimal)}")
        for sub in all_minimal:
            names = [f"{axioms[k_cols[b]][0]}({axioms[k_cols[b]][1]})" for b in range(n_k) if (sub >> b) & 1]
            print(f"      size {len(names)}: {{ {', '.join(names)} }}")
        return min_size, min_sets, all_minimal

    # Case 1: Full 14 columns with comparative A13 (||P_P - P_A||_{L^p} = o(||P_P||_{L^p}), composite N+1)
    ms1, sets1, min1 = solve_minimal_killing_sets(matrix, range(14), "Case 1: All 14 Axioms (comparative A13, composite N+1)")
    assert ms1 == 3 and len(sets1) == 4 and len(min1) == 4

    # Case 2: Uniform-in-N (prime N+1 -> A11 inert, comparative A13)
    matrix_prime_np1 = [(nm, [True if c == 10 else v for c, v in enumerate(row)]) for nm, row in matrix]
    ms2, sets2, min2 = solve_minimal_killing_sets(matrix_prime_np1, range(14), "Case 2: Uniform-in-N (comparative A13, prime N+1 -> A11 inert)")
    assert ms2 == 3 and len(sets2) == 3 and len(min2) == 3

    # Case 3: Purely Intrinsic Non-Comparative Axioms (no A4, replace comparative A13 by intrinsic A13':
    # Full PNT density |A|=(1-o(1))N/log N + intrinsic minor-arc L^p bounds -> S_alpha SURVIVES A13'!)
    matrix_intrinsic = []
    for nm, row in matrix_prime_np1:
        r2 = list(row)
        if nm.startswith("6. S_alpha"):
            r2[12] = True
        matrix_intrinsic.append((nm, r2))
    intrinsic_cols = [i for i, a in enumerate(axioms) if a[2]]
    ms3, sets3, min3 = solve_minimal_killing_sets(matrix_intrinsic, intrinsic_cols, "Case 3: Purely Intrinsic Uniform-in-N (no A4, intrinsic A13')")
    assert ms3 == 3 and len(sets3) == 2 and len(min3) == 3

    # Case 4: What happens if you drop A3 (Boolean) OR drop A13 (Minor-arc L^p / Full PNT density)?
    # Check unique-killer bottlenecks!
    print("\n  [4C] Single-column covers within the input table:")
    for i, (nm, row) in enumerate(matrix_prime_np1):
        killers = [axioms[c][0] for c in range(14) if not row[c]]
        if len(killers) == 1:
            print(f"    BOTTLENECK: {nm:<16s} survives 13/14 axioms — KILLED UNIQUELY BY {killers[0]} ({axioms[int(killers[0][1:])-1][1]})!")
    # Check zero-kill axioms (kill 0 of the 12)
    zero_kill = [f"{axioms[c][0]}({axioms[c][1]})" for c in range(14) if all(row[c] for _, row in matrix_prime_np1)]
    print(f"    INERT AXIOMS (kill 0/12 in this table): {', '.join(zero_kill)}")

    print("    Cover counts are conditional on the input labels. No classification of all possible sets follows.")

    print(f"\n[STRIKE 4 DONE in {time.perf_counter()-t0:.2f}s]")

def main():
    t_all = time.perf_counter()
    print("=" * 90)
    print("IP-36 — FINITE MIRROR TESTS, DELETION MODELS AND GIVEN ADVERSARY TABLES")
    print("=" * 90)
    primes, spf, mu, lam, tau, is_p = sieve_all(105000)

    # Part I: Anti-Template Strikes (Mod-(N+/-1), P_A(z) Mahler/Roots/Hankel, Real Quadratic, 12-Adv)
    run_anti_strike1(spf, is_p, lam)
    run_anti_strike2(spf, is_p, lam)
    run_anti_strike3(primes, spf, is_p, lam)
    run_anti_strike4(spf, is_p, lam)

    # Part II: finite deletion diagnostics, Boolean examples, nonlinear probes and covers.
    run_adark_strike1(primes, spf, mu, is_p)
    run_adark_strike2(primes, spf, mu, lam, is_p)
    run_adark_strike3(primes, spf, mu, lam, tau, is_p)
    run_adark_strike4()

    elapsed = time.perf_counter() - t_all
    print("\n" + "=" * 90)
    print(f"IP-36 ALL 8/8 STRIKES VERIFIED & PASSED IN {elapsed:.2f}s (finite checks; 1+1 remains open)")
    print("=" * 90)


if __name__ == "__main__":
    main()
