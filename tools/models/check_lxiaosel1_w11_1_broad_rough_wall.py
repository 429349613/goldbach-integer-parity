#!/usr/bin/env python3
"""
Offline Verifier for W11-1 v5 (unnumbered supplement to IP-41 Sec. II).
External review candidate preserving all 31 closed prior findings (CATCH-W11W12-1-1 .. 1-10,
Batch-4 M1..M5, m1..m7, Batch-12 B12-T2-1..7, Batch-15 B15-T3-1, Batch-19 Residual B12-T2-6
& B19-T3-1) and closing Batch-23 minor B23-T2-1 (explicit separation of distinct-semiprime
R2 vs wider Rg pool counts at N=14,16 including 12=2^2*3 and at N=50000 including 1929 raw
and smallest extra 25327=19*31*43).

Pure Python 3.12 stdlib, offline, zero side effects, zero temp files.
Run: python3 -E -S -B -X utf8 tools/models/check_lxiaosel1_w11_1_broad_rough_wall.py
"""
from __future__ import annotations

import cmath
import math
import random
import time
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not run with -O).")

ASSERT_COUNT = 0


def check(cond: bool, msg: str = "") -> None:
    global ASSERT_COUNT
    ASSERT_COUNT += 1
    assert cond, msg


EULER_GAMMA = 0.577215664901532860606512090082402431
INV_EXP_GAMMA = math.exp(-EULER_GAMMA)
C2_TWIN = 0.660161815846869573927812110014555778


def linear_sieve(limit: int):
    spf = list(range(limit + 1))
    spf[0] = spf[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    is_p = bytearray(limit + 1)
    for p in primes:
        is_p[p] = 1
    return primes, spf, is_p


def distinct_prime_factors(n: int, spf: list[int]) -> list[int]:
    facs = []
    while n > 1:
        p = spf[n]
        facs.append(p)
        while n % p == 0:
            n //= p
    return facs


def max_prime_factor(n: int, spf: list[int]) -> int:
    m = 1
    while n > 1:
        p = spf[n]
        if p > m:
            m = p
        while n % p == 0:
            n //= p
    return m


def big_omega(n: int, spf: list[int]) -> int:
    cnt = 0
    while n > 1:
        p = spf[n]
        cnt += 1
        n //= p
    return cnt


def is_prime_power(n: int, spf: list[int]) -> bool:
    if n < 2:
        return False
    p = spf[n]
    while n % p == 0:
        n //= p
    return n == 1


def euler_phi_general(d: int) -> int:
    phi = d
    x = d
    p = 2
    while p * p <= x:
        if x % p == 0:
            phi = (phi // p) * (p - 1)
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        phi = (phi // x) * (x - 1)
    return phi


def singular_series(N: int, spf: list[int]) -> float:
    """Floating-point singular series S(N) using C2_TWIN."""
    if N % 2 != 0:
        return 0.0
    s = 2.0 * C2_TWIN
    for p in distinct_prime_factors(N, spf):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def e_delta_exact(d: int, N: int, D_set: list[int], C_set: list[int]) -> Fraction:
    """Exact rational E_Delta(d) = sum_{n} Delta(n) (1_{d|N-n} - 1_{(n,d)=1}/phi(d))."""
    phi_d = euler_phi_general(d)
    rem = N % d

    def part(seq: list[int]) -> Fraction:
        hit = 0
        cop = 0
        for n in seq:
            if math.gcd(n, d) == 1:
                cop += 1
                if n % d == rem:
                    hit += 1
        return Fraction(hit) - Fraction(cop, phi_d)

    return part(D_set) - part(C_set)


def build_exact_selberg_weights_rat(N: int, z: int, spf: list[int]):
    """Exact Fraction optimal Selberg sieve weights for (d, N)=1, mu^2(d)=1, d<=z."""
    sqf_cop = []
    psi_v = {}
    phi_v = {}
    mu_v = {}
    for d in range(1, z + 1):
        if math.gcd(d, N) != 1:
            continue
        x = d
        facs = []
        sqf = True
        while x > 1:
            p = spf[x]
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            if c > 1:
                sqf = False
                break
            facs.append(p)
        if not sqf:
            continue
        sqf_cop.append(d)
        ps = 1
        ph = 1
        for p in facs:
            ps *= (p - 2)
            ph *= (p - 1)
        psi_v[d] = ps
        phi_v[d] = ph
        mu_v[d] = -1 if (len(facs) & 1) else 1
    G_z = sum(Fraction(1, psi_v[d]) for d in sqf_cop)
    lam: dict[int, Fraction] = {}
    for d in sqf_cop:
        lim = z // d
        sub = sum(Fraction(1, psi_v[m]) for m in sqf_cop if m <= lim and math.gcd(m, d) == 1)
        lam[d] = Fraction(mu_v[d] * phi_v[d], psi_v[d]) * sub / G_z
    check(lam[1] == Fraction(1), "lam[1] != 1")
    for d, v in lam.items():
        if d > 1 and spf[d] == d:
            check(Fraction(-1) <= v <= Fraction(0), f"prime lam[{d}]={v} out of [-1,0]")
    return G_z, lam


def eval_wsel_rat(m: int, z: int, lam: dict[int, Fraction], spf: list[int]) -> Fraction:
    if m <= 0:
        return Fraction(0)
    facs = [p for p in distinct_prime_factors(m, spf) if p <= z and p in lam]
    divs = [1]
    for p in facs:
        divs += [d * p for d in divs if d * p <= z]
    s = sum((lam.get(d, Fraction(0)) for d in divs), Fraction(0))
    return s * s


def eval_wsel_float(m: int, z: int, lam_f: dict[int, float], spf: list[int]) -> float:
    if m <= 0:
        return 0.0
    facs = [p for p in distinct_prime_factors(m, spf) if p <= z and p in lam_f]
    divs = [1]
    for p in facs:
        divs += [d * p for d in divs if d * p <= z]
    s = sum(lam_f.get(d, 0.0) for d in divs)
    return s * s


def compute_model_p1_metrics(f: bytearray, N: int):
    """Exact direct Model P1 (lift): e_f, L1, DC, lower-half max (1..N/2-1), e(N), A(f), T_bilin(f)."""
    conv = [0.0] * (N + 1)
    div_cnt = [0] * (N + 1)
    for s in range(2, N + 1):
        if f[s]:
            ls = math.log(s)
            pk = s
            while pk <= N:
                for m in range(pk, N + 1, pk):
                    conv[m] += ls
                pk *= s
            for m in range(2 * s, N + 1, s):
                div_cnt[m] += 1
    e = [0.0] * (N + 1)
    l1 = 0.0
    dc = 0.0
    lo_strict_max = 0.0
    t_bilin = 0.0
    antichain = 0
    half = N // 2
    for n in range(2, N + 1):
        en = conv[n] - math.log(n)
        e[n] = en
        l1 += abs(en)
        dc += en
        if n < half and abs(en) > lo_strict_max:
            lo_strict_max = abs(en)
        dc_n = div_cnt[n]
        if dc_n:
            t_bilin += en * dc_n
            if f[n]:
                antichain += dc_n
    return e, l1, dc, lo_strict_max, e[N], antichain, t_bilin


def discrete_ivt_block(pool_sorted: list[int], K0: int, target_log_sum: float) -> list[int]:
    R = len(pool_sorted)
    check(R >= K0, f"pool short: {R} < {K0}")
    if K0 == 0:
        return []
    logs = [math.log(c) for c in pool_sorted]
    cur = sum(logs[:K0])
    best_s = 0
    best_err = abs(cur - target_log_sum)
    for s in range(1, R - K0 + 1):
        cur += logs[s + K0 - 1] - logs[s - 1]
        err = abs(cur - target_log_sum)
        if err < best_err:
            best_err = err
            best_s = s
    return pool_sorted[best_s : best_s + K0]


def build_reservoirs(N: int, p_cut: int, z_cop: int, spf: list[int], is_p: bytearray, require_cop_N: bool = False):
    """Upper-half (N/2, N-4] non-prime-power composites with spf(c) > p_cut and N-c composite.
    Strict coprime pools (r2_cop, rg_cop) impose spf(N-c) > z_cop (for W_Sel^(z) and Thm 2A).
    Use spf(N-c) >= z_cop for weak shift survival S_shift (M1); strict inclusion holds iff some
    raw point satisfies spf(N-c) == z_cop (B15-T3-1; equal identically for every prime z_cop | N
    with z_cop <= p_cut, including z_cop = 2 once p_cut >= 2)."""
    half = N // 2
    r2_all, rg_all, r2_cop, rg_cop = [], [], [], []
    for c in range(half + 1, N - 3):
        if is_p[c] or spf[c] <= p_cut or is_prime_power(c, spf):
            continue
        if require_cop_N and math.gcd(c, N) != 1:
            continue
        m = N - c
        if m < 4 or is_p[m]:
            continue
        is_semi = bool(is_p[c // spf[c]])
        rg_all.append(c)
        if is_semi:
            r2_all.append(c)
        if spf[m] > z_cop:
            rg_cop.append(c)
            if is_semi:
                r2_cop.append(c)
    return r2_all, rg_all, r2_cop, rg_cop


# ============================================================================
# SUITE 1: CATCH-5 (Pure-Fraction Enclosures) & CATCH-6 (15-Digit Joint-HL Roots)
# ============================================================================
def suite1_enclosures_and_joint_hl_roots() -> tuple[Fraction, Fraction]:
    """Pure-Fraction outward-rounded ZFC enclosures + 46-digit Decimal joint-HL roots."""
    Q = Fraction
    h = Q(1, 2)
    m = 22

    def poly_eval(coeffs: list[Fraction], x: Fraction) -> Fraction:
        v = Q(0)
        for c in reversed(coeffs):
            v = v * x + c
        return v

    def advance(k: int, a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        # On [k, k+1], t = k + 1/2 + x, t - 1 = c + x where c = k - 1/2 >= 3/2.
        # Approximate 1/(c + x) by m geometric terms: (1 - (-x/c)^m)/(c + x).
        c = Q(2 * k - 1, 2)
        neg_inv_c_m = (-Q(1) / c) ** m
        deriv: list[Fraction] = []
        for j in range(len(b) + m - 1):
            v = (b[j] if j < len(b) else Q(0)) - (b[j - m] * neg_inv_c_m if j >= m else Q(0))
            deriv.append((v - (deriv[-1] if j else Q(0))) / c)
        p = [Q(0)] + [v / (j + 1) for j, v in enumerate(deriv)]
        p[0] = poly_eval(a, h) - poly_eval(p, -h)
        return p

    # Y(t) = (t*omega(t), t*e^-gamma*F(t), t*e^-gamma*f(t))
    Y: dict[int, tuple[list[Fraction], list[Fraction], list[Fraction]]] = {1: ([Q(1)], [Q(2)], [Q(0)])}
    err: dict[int, Fraction] = {1: Q(0)}
    for k in range(2, 8):
        w_p, G_p, g_p = Y[k - 1]
        Y[k] = (advance(k, w_p, w_p), advance(k, G_p, g_p), advance(k, g_p, G_p))
        err[k] = (Q(1) + Q(2, k - 1)) * err[k - 1] + Q(2, 3**m)

    def y_interval(t: Fraction, idx: int) -> tuple[Fraction, Fraction]:
        k = int(t)
        center = poly_eval(Y[k][idx], t - k - h)
        return center - err[k], center + err[k]

    # c_{1/4}^{(2)} = (1/2) log 3 = artanh(1/2)
    c2_lo = sum(h ** (2 * j + 1) / (2 * j + 1) for j in range(m))
    c2_iv = (c2_lo, c2_lo + Q(4, 3) * h ** (2 * m + 1))
    w4_iv = y_interval(Q(4), 0)
    ca_iv = ((w4_iv[0] - 1) / 2, (w4_iv[1] - 1) / 2)

    def zfc_coeff_iv(c_iv: tuple[Fraction, Fraction], s: Fraction, idx: int) -> tuple[Fraction, Fraction]:
        y_iv = y_interval(s, idx)
        # 2 * (Y_idx(s) - 2) * c, both factors positive at all tested points
        lo = 2 * (y_iv[0] - 2) * c_iv[0]
        hi = 2 * (y_iv[1] - 2) * c_iv[1]
        check(lo > 0 and lo <= hi, f"invalid interval {lo}, {hi}")
        return lo, hi

    enclosure_specs = [
        ("coupled_R2_1/7.65", c2_iv, Q(153, 40), 1, "0.2379531", "0.2379533"),
        ("coupled_Rg_1/7.65", ca_iv, Q(153, 40), 1, "0.2698402", "0.2698405"),
        ("raw_R2_0.07348", c2_iv, h / Q("0.07348"), 2, "1.9999759", "1.9999760"),
        ("coupled_R2_0.07348", c2_iv, h / Q("0.07348"), 1, "2.0000533", "2.0000534"),
        ("raw_Rg_0.07786", ca_iv, h / Q("0.07786"), 2, "2.0001385", "2.0001387"),
        ("raw_R2_0.11343", c2_iv, h / Q("0.11343"), 2, "0.4999804", "0.4999806"),
        ("coupled_R2_0.11343", c2_iv, h / Q("0.11343"), 1, "0.5439415", "0.5439416"),
    ]
    for label, c_iv, s_val, idx, lo_s, hi_s in enclosure_specs:
        v_lo, v_hi = zfc_coeff_iv(c_iv, s_val, idx)
        check(Q(lo_s) < v_lo <= v_hi < Q(hi_s), f"{label} outside ({lo_s},{hi_s})")
    # Explicit Catch-5 directional checks: raw fails at 0.07348 & 0.11343, coupled rescues both!
    check(zfc_coeff_iv(c2_iv, h / Q("0.07348"), 2)[1] < Q(2), "raw at 0.07348 should be < 2")
    check(zfc_coeff_iv(c2_iv, h / Q("0.07348"), 1)[0] > Q(2), "coupled at 0.07348 should be > 2")
    check(zfc_coeff_iv(c2_iv, h / Q("0.11343"), 2)[1] < Q(1, 2), "raw at 0.11343 should be < 0.5")
    check(zfc_coeff_iv(c2_iv, h / Q("0.11343"), 1)[0] > Q(1, 2), "coupled at 0.11343 should be > 0.5")
    check(zfc_coeff_iv(c2_iv, Q(153, 40), 1)[1] < Q("0.2380"), "coupled at 1/7.65 must be < 0.2380")
    check(zfc_coeff_iv(c2_iv, Q(153, 40), 1)[0] > Q("0.23795"), "coupled at 1/7.65 must be > 0.23795")

    # Cross-check exact calculus identity: integral_delta^{1/6} e^-gamma f(1/(2b)-1)/b^2 db == 2*(s*e^-gamma*F(s)-2)
    # At s = 153/40 (delta = 1/7.65), 1/(2b)-1 is in (2, 2.825] where e^-gamma*f(u) = 2*log(u-1)/u!
    a0, b0 = 1.0 / 7.65, 1.0 / 6.0
    n_quad = 2000
    hb = (b0 - a0) / n_quad
    quad_val = 0.0
    for j in range(n_quad):
        b = a0 + (j + 0.5) * hb
        u = 1.0 / (2.0 * b) - 1.0
        quad_val += (2.0 * math.log(u - 1.0) / u) / (b * b) * hb
    y1_mid = float(sum(y_interval(Q(153, 40), 1)) / 2)
    check(abs(quad_val - 2.0 * (y1_mid - 2.0)) < 1e-7, "coupled integral identity mismatch")

    # Pure-Fraction strict-margin certification of the 4 joint-HL thresholds & delta=1/3 values
    def hl_fac_iv(u: Fraction) -> tuple[Fraction, Fraction]:
        w_iv = y_interval(u, 0)
        return w_iv[0] - 1, w_iv[1] - 1

    # Helper: ln(u-1)/2 = artanh((u-2)/u) for u > 2 (used at u = 1/delta in (3, 4))
    def half_log_u_minus_1_iv(u: Fraction) -> tuple[Fraction, Fraction]:
        x = (u - 2) / u  # in (1/3, 1/2) on u in (3, 4)
        s_lo = sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(m))
        tail = (x ** (2 * m + 1) / (2 * m + 1)) / (1 - x * x)
        return s_lo, s_lo + tail

    # Fixed alpha=1/4: hl_fac(u)*c2 crosses 1/2 between 1/0.293604460 and 1/0.293604459
    check(hl_fac_iv(Q(1) / Q("0.293604460"))[1] * c2_iv[1] < h, "d_hl_2 upper frac cert")
    check(hl_fac_iv(Q(1) / Q("0.293604459"))[0] * c2_iv[0] > h, "d_hl_2 lower frac cert")
    check(hl_fac_iv(Q(1) / Q("0.311522315"))[1] * ca_iv[1] < h, "d_hl_g upper frac cert")
    check(hl_fac_iv(Q(1) / Q("0.311522314"))[0] * ca_iv[0] > h, "d_hl_g lower frac cert")
    # Equal cutoffs alpha=delta:
    u_s2_hi, u_s2_lo = Q(1) / Q("0.275647760"), Q(1) / Q("0.275647761")
    check(hl_fac_iv(u_s2_lo)[1] * half_log_u_minus_1_iv(u_s2_lo)[1] < h, "d_self_2 upper frac cert")
    check(hl_fac_iv(u_s2_hi)[0] * half_log_u_minus_1_iv(u_s2_hi)[0] > h, "d_self_2 lower frac cert")
    check(hl_fac_iv(Q(1) / Q("0.275648"))[1] * half_log_u_minus_1_iv(Q(1) / Q("0.275648"))[1] < h,
          "0.275648 must be strictly in deficit zone")
    check(hl_fac_iv(Q(1) / Q("0.280438310"))[1] < Q(1), "d_self_g upper frac cert")
    check(hl_fac_iv(Q(1) / Q("0.280438309"))[0] > Q(1), "d_self_g lower frac cert")

    # High-precision Decimal midpoint series (48 vs 86 terms) for CATCH-6 joint-HL roots
    getcontext().prec = 46
    D = Decimal

    def dec_eval(coefs: list[Decimal], x: Decimal) -> Decimal:
        v = D(0)
        for c in reversed(coefs):
            v = v * x + c
        return v

    def solve_joint_hl(terms: int):
        half = D("0.5")
        init = [D((-1) ** i) / D("1.5") ** (i + 1) for i in range(terms)]
        W = {1: init}
        for k in range(2, 10):
            center = D(k) + half
            poly = [D(k) * dec_eval(W[k - 1], half)] + [v / D(i + 1) for i, v in enumerate(W[k - 1])]
            poly[0] -= dec_eval([D(0)] + poly[1:], -half)
            for j in range(terms):
                poly[j] = (poly[j] - (poly[j - 1] if j else D(0))) / center
            W[k] = poly[:terms]

        def w_fn(x: Decimal) -> Decimal:
            k = int(x)
            return dec_eval(W[k], x - D(k) - half)

        def hl_fac(u: Decimal) -> Decimal:
            return u * w_fn(u) - D(1)

        def bisect(fn, target: Decimal) -> Decimal:
            lo, hi = D(2), D(9)
            for _ in range(110):
                mid = (lo + hi) * half
                if fn(mid) < target:
                    lo = mid
                else:
                    hi = mid
            return (lo + hi) * half

        c2 = D(3).ln() * half
        ca = hl_fac(D(4)) * half
        d_hl_2 = D(1) / bisect(hl_fac, half / c2)
        d_hl_g = D(1) / bisect(hl_fac, half / ca)
        d_self_2 = D(1) / bisect(lambda u: hl_fac(u) * (u - D(1)).ln(), D(1))
        d_self_g = D(1) / bisect(hl_fac, D(1))
        val_third_2 = hl_fac(D(3)) * c2
        val_third_g = hl_fac(D(3)) * ca
        return ca, d_hl_2, d_hl_g, d_self_2, d_self_g, val_third_2, val_third_g

    r48 = solve_joint_hl(48)
    r86 = solve_joint_hl(86)
    for x48, x86 in zip(r48, r86):
        check(abs(x48 - x86) < D("1e-22"), f"Decimal convergence mismatch: {x48} vs {x86}")
    ca_val, d_hl_2, d_hl_g, d_self_2, d_self_g, v3_2, v3_g = r86
    # B12-T2-6: strict downward-prefix brackets & rounded 15-dp checks (no rounded-up ellipses)
    check(D("0.6229164828") < ca_val < D("0.6229164829") and f"{ca_val:.6f}" == "0.622916", f"ca={ca_val}")
    check(D("0.293604459286271710") < d_hl_2 < D("0.293604459286271711"), f"d_hl_2={d_hl_2}")
    check(D("0.311522314668728937") < d_hl_g < D("0.311522314668728938"), f"d_hl_g={d_hl_g}")
    check(D("0.275647760347381502") < d_self_2 < D("0.275647760347381503"), f"d_self_2={d_self_2}")
    check(D("0.280438309892353492") < d_self_g < D("0.280438309892353493"), f"d_self_g={d_self_g}")
    check(f"{d_hl_2:.15f}" == "0.293604459286272", f"d_hl_2={d_hl_2:.15f}")
    check(f"{d_hl_g:.15f}" == "0.311522314668729", f"d_hl_g={d_hl_g:.15f}")
    check(f"{d_self_2:.15f}" == "0.275647760347382", f"d_self_2={d_self_2:.15f}")
    check(f"{d_self_g:.15f}" == "0.280438309892353", f"d_self_g={d_self_g:.15f}")
    check(D("0.275648") > d_self_2, "0.275648 must be strictly above d_self_2")
    check(f"{v3_2:.7f}" == "0.3807500" and f"{v3_g:.7f}" == "0.4317728", "delta=1/3 values mismatch")

    print("[Suite 1] Certified Pure-Fraction ZFC Enclosures & 15-Digit Joint-HL Roots (CATCH-5, 6, B12-T2-6):")
    print("  ZFC (m=22 exact Fraction): a=1/4, d=0.07348 raw in (1.9999759,1.9999760)<2 vs coupled in (2.0000533,2.0000534)>2")
    print("  ZFC (m=22 exact Fraction): a=1/4, d=0.07786 Rg raw in (2.0001385,2.0001387)>2; d=0.11343 raw<0.5 vs coupled>0.5439415")
    print("  ZFC (m=22 exact Fraction): d=1/7.65 coupled R2 in (0.2379531,0.2379533) (>0.23795 H_N, <0.2380), Rg in (0.2698402,0.2698405)")
    print(f"  [CONDITIONAL JOINT-HL] c_(1/4)^(>=2)~={ca_val:.6f}; a=1/4: d*_2~={d_hl_2:.15f}, d*_g~={d_hl_g:.15f}; at d=1/3: ~={v3_2:.7f} vs ~={v3_g:.7f}")
    print(f"  [CONDITIONAL JOINT-HL] a=d: d_self_2~={d_self_2:.15f} (<0.275648), d_self_g~={d_self_g:.15f}")
    print("[Suite 1 PASS]\n", flush=True)
    return c2_iv


# ============================================================================
# SUITE 2: CATCH-1, CATCH-2, M1 (Weak >= z vs Strict > z), m6 (30032 & Prime-Only A)
# ============================================================================
def suite2_capacity_and_edge_cases(primes: list[int], spf: list[int], is_p: bytearray) -> None:
    print("[Suite 2] Capacity, Primorial Exclusion, Midpoint N=10006, M1 Weak-vs-Strict & m6:")
    # 2A. Capacity scaling with accurate UB subset label and exact ZFC delta=1/2 zero wall
    for N in (2310, 10000, 30030, 45000, 50000, 100000, 200000):
        half = N // 2
        K0 = sum(1 for q in range(half, N) if is_p[q] and is_p[N - q])
        z765 = int(N ** (1.0 / 7.65))
        z4 = int(N ** 0.25)
        z6 = int(N ** (1.0 / 6.0))
        r2_4, rg_4, r2_4_765, _ = build_reservoirs(N, z4, z765, spf, is_p)
        _, _, _, rg_6_765 = build_reservoirs(N, z6, z765, spf, is_p)
        # Accurate subset count: R2_{1/4}(N) intersected with P^-(c) > ceil(sqrt(N)/L)
        ub_cut = math.ceil(math.sqrt(N) / math.log(N))
        r2_ub_sub = sum(1 for c in r2_4 if spf[c] > ub_cut)
        # Exact ZFC delta=1/2 zero wall
        z_half = math.isqrt(N)
        r_zero = sum(1 for c in rg_4 if (N - c) >= 2 and spf[N - c] > z_half)
        check(r_zero == 0, f"delta=1/2 zero wall failed at N={N}")
        if N in (2310, 30030, 50000, 200000):
            print(f"  N={N:6d} S(N)={singular_series(N,spf):.2f} K0={K0:4d}: "
                  f"|R2_1/4|={len(r2_4):4d} |R2_1/4^cop765|={len(r2_4_765):4d}({len(r2_4_765)/K0:.2f}x) "
                  f"|Rg_1/6^cop765|={len(rg_6_765):4d} |R2_1/4 cap UB|={r2_ub_sub:4d} |z=sN|=0")

    # 2B. CATCH-1, m6 & B12-T2-2: p1 | N single-exception witness (c <= N-4 alone gives N-c >= 4, NOT compositeness!)
    p1_w, p2_w = 17, 229
    N_w = p1_w * (p2_w + 1)
    c_w = p1_w * p2_w
    check(N_w == 3910 and c_w == 3893 and N_w // 2 < c_w <= N_w - 4 and p1_w > int(N_w ** 0.25),
          "B12-T2-2 pre-exclusion reservoir membership failed")
    check(is_p[p1_w] and is_p[p2_w] and N_w % p1_w == 0 and N_w - c_w == p1_w >= 4 and is_p[N_w - c_w],
          "p1|N prime-complement witness failed")
    check(30032 == 16 * 1877 and is_p[1877], "30032 factorization check failed")

    # Count prime complements in S_{1/4}^{(2)} at primorial N=30030 vs nearby N=30032 (2^4 * 1877)
    def excl_prime_comp(N_val: int) -> tuple[int, int]:
        z_a = int(N_val ** 0.25)
        tot = 0
        excl = 0
        for c in range(N_val // 2 + 1, N_val - 3):
            if not is_p[c] and spf[c] > z_a and not is_prime_power(c, spf) and is_p[c // spf[c]]:
                tot += 1
                if is_p[N_val - c]:
                    excl += 1
        return tot, excl

    tot_p, ex_p = excl_prime_comp(30030)
    tot_n, ex_n = excl_prime_comp(30032)
    check(ex_p > 3.5 * ex_n and singular_series(30030, spf) > 3.8 * singular_series(30032, spf),
          f"primorial exclusion boost check failed: {ex_p} vs {ex_n}")
    # Raw cardinality vs weighted Selberg capacity at N = 50000, z = 11 (Residual B12-T2-6 exact Fractions; B23-T2-1 retains Rg!)
    r2_50_raw, rg_50_raw, _, _ = build_reservoirs(50000, int(50000**0.25), 11, spf, is_p)
    G50_tmp, lam50_tmp = build_exact_selberg_weights_rat(50000, 11, spf)
    wsel_cap_50_rat = sum((eval_wsel_rat(50000 - c, 11, lam50_tmp, spf) for c in r2_50_raw), Fraction(0))
    check(G50_tmp == Fraction(104, 45) and wsel_cap_50_rat == Fraction(86032, 169)
          and Fraction(len(r2_50_raw)) / G50_tmp == Fraction(9855, 13),
          f"Residual B12-T2-6 exact capacity mismatch: G={G50_tmp}, W={wsel_cap_50_rat}")
    # Batch-19 Residual B12-T2-6: exact 6-d.p. integer floors (509.065088..., NOT 509.065089...; 758.076923...)
    cap_ratio_50_rat = Fraction(len(r2_50_raw)) / G50_tmp
    check((wsel_cap_50_rat.numerator * 10**6) // wsel_cap_50_rat.denominator == 509065088
          and (cap_ratio_50_rat.numerator * 10**6) // cap_ratio_50_rat.denominator == 758076923,
          "Residual B12-T2-6 6-d.p. downward floor check failed")
    wsel_cap_50 = float(wsel_cap_50_rat)
    check(0.20 * len(r2_50_raw) < wsel_cap_50 < 0.35 * len(r2_50_raw) < float(len(r2_50_raw) / G50_tmp),
          f"raw vs Selberg capacity mismatch: {wsel_cap_50} vs {len(r2_50_raw)}")

    # 2B-M1, B15-T3-1 & B23-T2-1: Weak (>= z) vs strict (> z) pools, explicitly separating R2 (distinct semiprimes)
    # from the wider Rg (omega >= 2) pool at N in {14, 16} (p_cut = 1, z = 2) and at N = 50000 (alpha = 1/4).
    for N_sm in (14, 16):
        r2_sm_raw, rg_sm_raw, r2_sm_strict, rg_sm_strict = build_reservoirs(N_sm, 1, 2, spf, is_p)
        r2_sm_weak = [c for c in r2_sm_raw if spf[N_sm - c] >= 2]
        rg_sm_weak = [c for c in rg_sm_raw if spf[N_sm - c] >= 2]
        check(r2_sm_raw == [10] and r2_sm_weak == [10] and r2_sm_strict == [],
              f"B15-T3-1 R2 p_cut=1,z=2 witness failed at N={N_sm}: {r2_sm_raw}, {r2_sm_strict}")
        if N_sm == 14:
            check(rg_sm_raw == [10] and rg_sm_weak == [10] and rg_sm_strict == [],
                  f"B23-T2-1 Rg N=14 witness failed: {rg_sm_raw}, {rg_sm_strict}")
        else:
            check(12 == 2 * 2 * 3 and (N_sm - 12) == 4 and spf[4] == 2, "B23-T2-1 c=12 properties failed")
            check(rg_sm_raw == [10, 12] and rg_sm_weak == [10, 12] and rg_sm_strict == [],
                  f"B23-T2-1 Rg N=16 witness failed (must include 12): {rg_sm_raw}, {rg_sm_strict}")
    N50 = 50000
    d50 = [q for q in range(N50 // 2, N50) if is_p[q] and is_p[N50 - q]]
    K50 = len(d50)
    check(len(r2_50_raw) == 1752 and len(rg_50_raw) == 1929 and K50 == 450,
          f"M1/B23-T2-1 base mismatch: R2={len(r2_50_raw)}, Rg={len(rg_50_raw)}, K50={K50}")
    extra_rg_50 = sorted(set(rg_50_raw) - set(r2_50_raw))
    check(extra_rg_50[0] == 25327 and 25327 == 19 * 31 * 43 and (N50 - 25327) == 24673 == 11 * 2243
          and spf[24673] == 11 > 7, f"B23-T2-1 smallest extra wide-pool element mismatch: {extra_rg_50[0]}")
    for z_eq, exp_r2, exp_rg in ((2, 1752, 1929), (5, 655, 717), (163, 0, 0)):
        w2_eq = [c for c in r2_50_raw if spf[N50 - c] >= z_eq]
        s2_eq = [c for c in r2_50_raw if spf[N50 - c] > z_eq]
        h2_eq = [c for c in r2_50_raw if spf[N50 - c] == z_eq]
        check(len(w2_eq) == exp_r2 and len(s2_eq) == exp_r2 and len(h2_eq) == 0,
              f"B15-T3-1 R2 equality mismatch at z={z_eq}: weak={len(w2_eq)}, strict={len(s2_eq)}")
        wg_eq = [c for c in rg_50_raw if spf[N50 - c] >= z_eq]
        sg_eq = [c for c in rg_50_raw if spf[N50 - c] > z_eq]
        hg_eq = [c for c in rg_50_raw if spf[N50 - c] == z_eq]
        check(len(wg_eq) == exp_rg and len(sg_eq) == exp_rg and len(hg_eq) == 0,
              f"B23-T2-1 Rg equality mismatch at z={z_eq}: weak={len(wg_eq)}, strict={len(sg_eq)}")
    r2_50_strict7 = [c for c in r2_50_raw if spf[N50 - c] > 7]
    r2_50_weak7 = [c for c in r2_50_raw if spf[N50 - c] >= 7]
    eq7_hits = [c for c in r2_50_raw if spf[N50 - c] == 7]
    check(len(r2_50_strict7) == 470 and len(r2_50_weak7) == 655 and len(eq7_hits) == 185,
          f"M1 R2 survivor counts mismatch: strict={len(r2_50_strict7)}, weak={len(r2_50_weak7)}")
    check(eq7_hits[0] == 25213 and (N50 - 25213) == 24787 and spf[24787] == 7,
          f"M1 first equality hit mismatch: {eq7_hits[0]}")
    rg_50_strict7 = [c for c in rg_50_raw if spf[N50 - c] > 7]
    rg_50_weak7 = [c for c in rg_50_raw if spf[N50 - c] >= 7]
    eq7_hits_rg = [c for c in rg_50_raw if spf[N50 - c] == 7]
    check(len(rg_50_strict7) == 515 and len(rg_50_weak7) == 717 and len(eq7_hits_rg) == 202 and eq7_hits_rg[0] == 25213,
          f"B23-T2-1 Rg survivor counts mismatch: strict={len(rg_50_strict7)}, weak={len(rg_50_weak7)}")
    # Exact expected deficit under uniform K0-subset sampling from R2_{1/4}(50000):
    d_minus_lt7 = sum(1 for q in d50 if (N50 - q) < 7)
    exp_def_weak = Fraction(K50) * (1 - Fraction(len(r2_50_weak7), len(r2_50_raw))) - d_minus_lt7
    exp_def_strict_wrong = Fraction(K50) * (1 - Fraction(len(r2_50_strict7), len(r2_50_raw))) - d_minus_lt7
    # Direct identity check via linearity over all 1752 entries of r2_50_raw:
    direct_shift_def = (
        sum(1 for q in d50 if (N50 - q) >= 7)
        - Fraction(K50, len(r2_50_raw)) * sum(1 for c in r2_50_raw if spf[N50 - c] >= 7)
    )
    check(exp_def_weak == direct_shift_def, "M1 weak expected deficit identity mismatch")
    check(exp_def_strict_wrong - exp_def_weak == Fraction(13875, 292),
          f"M1 strict-vs-weak gap mismatch: {exp_def_strict_wrong - exp_def_weak}")

    # 2C. CATCH-2 & m6: Exact prime-midpoint witness N = 10006 (= 2 * 5003), alpha = 1/5, z = 5
    N_mid = 10006
    p_mid = N_mid // 2
    check(is_p[p_mid] and p_mid == 5003, "5003 must be prime")
    D_mid = [q for q in range(p_mid, N_mid) if is_p[q] and is_p[N_mid - q]]
    K_mid = len(D_mid)
    check(K_mid == 92 and D_mid[0] == 5003, f"expected K0=92 at N=10006, got {K_mid}")
    C_mid = [
        c for c in range(p_mid + 1, N_mid - 3)
        if not is_p[c] and spf[c] > 5 and not is_prime_power(c, spf) and is_p[c // spf[c]]
        and not is_p[N_mid - c] and spf[N_mid - c] > 5 and math.gcd(c, N_mid) == 1
    ][:K_mid]
    check(len(C_mid) == K_mid and min(spf[c] for c in C_mid) == 7, "N=10006 C_mid mismatch")
    f_mid = bytearray(N_mid + 1)
    for p in primes:
        if p < N_mid:
            f_mid[p] = 1
    for q in D_mid:
        f_mid[q] = 0
    for c in C_mid:
        f_mid[c] = 1
    # m6 check: only PRIMES in (N^alpha, N/2) belong to A; composite 100 is below midpoint and absent!
    check(f_mid[100] == 0 and f_mid[101] == 1, "m6 prime-only membership check at N=10006 failed")
    e_mid, l1_mid, dc_mid, lo_mid, eN_mid, anti_mid, tb_mid = compute_model_p1_metrics(f_mid, N_mid)
    M_mid = sum(math.log(q) for q in D_mid)
    dtheta_mid = sum(math.log(c) for c in C_mid) - M_mid
    log_5003 = math.log(5003)
    # Exact patched identities at N = 2p:
    check(lo_mid < 1e-11, f"e_mid on [1, N/2-1] nonzero: {lo_mid}")
    check(abs(eN_mid - (-log_5003)) < 1e-11, f"e(10006) != -log 5003: {eN_mid}")
    check(abs(dc_mid - (dtheta_mid - log_5003)) < 1e-10, "DC midpoint identity failed")
    check(abs(l1_mid - (2.0 * M_mid + dtheta_mid + log_5003)) < 1e-9, "L1 midpoint identity failed")
    # Proper divisors of N=10006 in A are strictly [2]
    prop_divs_A = [d for d in range(2, N_mid) if N_mid % d == 0 and f_mid[d]]
    check(prop_divs_A == [2], f"proper divisors of 10006 in A: {prop_divs_A}")
    # Exact T_bilin = 2*sum(log C) - log(5003), strictly BELOW unpatched 2*M_+ - 2*|dtheta| by exact log(5003)!
    old_lb_mid = 2.0 * M_mid - 2.0 * abs(dtheta_mid)
    exact_tb_mid = 2.0 * sum(math.log(c) for c in C_mid) - log_5003
    check(abs(tb_mid - exact_tb_mid) < 1e-9, f"T_bilin midpoint exact identity failed: {tb_mid} vs {exact_tb_mid}")
    check(abs((tb_mid - old_lb_mid) - (-log_5003)) < 1e-9 and tb_mid < old_lb_mid, "N=10006 violation check failed")

    # 2D. CATCH-2: K0 = 0 odd control N = 10001 (= 73 * 137) via norm identity (no 0/0)
    N_odd = 10001
    check(N_odd % 2 == 1 and not is_p[N_odd] and not is_p[N_odd - 2], "10001 control invalid")
    d_odd = [q for q in range(N_odd // 2, N_odd) if is_p[q] and is_p[N_odd - q]]
    check(len(d_odd) == 0, "10001 has Goldbach pair?")
    f_odd = bytearray(N_odd + 1)
    for p in primes:
        if p < N_odd:
            f_odd[p] = 1
    _, l1_odd, dc_odd, _, _, anti_odd, tb_odd = compute_model_p1_metrics(f_odd, N_odd)
    check(l1_odd < 1e-10 and abs(dc_odd) < 1e-10 and anti_odd == 0 and abs(tb_odd) < 1e-10, "odd control failed")

    # 2E. CATCH-2: Strip-partition Discrete-IVT advance bound + omega(p^2 q) = 2 != Omega(p^2 q) = 3
    M50 = sum(math.log(q) for q in d50)
    _, _, r2_50, _ = build_reservoirs(N50, int(N50**0.25), int(N50 ** (1.0 / 7.65)), spf, is_p)
    c_ivt = discrete_ivt_block(r2_50, len(d50), M50)
    dt_ivt = sum(math.log(c) for c in c_ivt) - M50
    max_step = max(math.log(r2_50[s + len(d50)] / r2_50[s]) for s in range(len(r2_50) - len(d50)))
    check(abs(dt_ivt) <= 0.5 * max_step + 1e-12 and max_step < math.log(2.0), "Discrete-IVT step bound failed")
    # Strip-partition small advance on N = 200000 with m = 4 strips (B12-T2-4: last strip intersected with (N/2, N-4])
    r2_200, _, _, _ = build_reservoirs(200000, int(200000**0.25), 1, spf, is_p)
    m_strips = 4
    K_bdd = 5
    strip_counts = [
        sum(
            1 for c in r2_200
            if (0.5 + j / (2 * m_strips)) * 200000 < c <= min((0.5 + (j + 1) / (2 * m_strips)) * 200000, 200000 - 4)
        )
        for j in range(m_strips)
    ]
    check(sum(strip_counts) == len(r2_200) and all(cnt > K_bdd for cnt in strip_counts), f"strip counts mismatch: {strip_counts}")
    max_bdd_step = max(math.log(r2_200[s + K_bdd] / r2_200[s]) for s in range(len(r2_200) - K_bdd))
    check(max_bdd_step <= math.log(1.0 + 2.0 / m_strips), f"bounded K0 step {max_bdd_step} too large")
    # omega(p^2 q) = 2 while Omega(p^2 q) = 3 witness: c = 17^2 * 19 = 5491
    c_ppq = 17 * 17 * 19
    check(len(distinct_prime_factors(c_ppq, spf)) == 2 and c_ppq == 5491, "omega(17^2*19) != 2")
    # B12-T2-5 witness: necessity of squarefree triples holds only for Omega <= 3; at N=50000, a=0.1, z=2,
    # 25143 = 3*17^2*29 (Omega=4, omega=3) + 449 sqf triples gives r_A=0, A=1350=3*K0, A cap (A*A) = empty!
    c_o4 = 25143
    check(c_o4 == 3 * 17 * 17 * 29 and big_omega(c_o4, spf) == 4 and len(distinct_prime_factors(c_o4, spf)) == 3,
          "B12-T2-5 Omega=4 factorization failed")
    check(spf[c_o4] > int(N50 ** 0.1) and not is_p[N50 - c_o4] and spf[N50 - c_o4] > 2, "B12-T2-5 25143 eligibility failed")
    sqf_triples_50 = [
        c for c in range(N50 // 2 + 1, N50 - 3)
        if c != c_o4 and spf[c] > int(N50 ** 0.1) and big_omega(c, spf) == 3
        and len(distinct_prime_factors(c, spf)) == 3 and not is_p[N50 - c] and spf[N50 - c] > 2
    ][: len(d50) - 1]
    check(len(sqf_triples_50) == 449 and len(d50) == 450, "B12-T2-5 sqf triple pool short")
    C_o4 = [c_o4] + sqf_triples_50
    f_o4 = bytearray(N50 + 1)
    for p in primes:
        if p < N50:
            f_o4[p] = 1
    for q in d50:
        f_o4[q] = 0
    for c in C_o4:
        f_o4[c] = 1
    r_a_o4 = sum(1 for n in range(1, N50) if f_o4[n] and f_o4[N50 - n])
    _, _, _, _, _, anti_o4, _ = compute_model_p1_metrics(f_o4, N50)
    # Check A cap (A * A) == empty (every c in C_o4 has Omega >= 3 and only primes < N/2 belong to A)
    a_set_o4 = {n for n in range(2, N50) if f_o4[n]}
    sidon_hits_o4 = sum(
        1 for c in C_o4
        for p in distinct_prime_factors(c, spf)
        if (c // p) in a_set_o4
    )
    check(r_a_o4 == 0 and anti_o4 == 3 * len(d50) == 1350 and sidon_hits_o4 == 0,
          f"B12-T2-5 Omega=4 check failed: r_A={r_a_o4}, anti={anti_o4}, sidon={sidon_hits_o4}")

    print(f"  CATCH-1 & m6: p1|N N={N_w}=17*230; excl(30030)={ex_p} vs excl(30032)={ex_n} (~={ex_p/ex_n:.2f}x); "
          f"N=50000 raw={len(r2_50_raw)} vs W_Sel^(11)={wsel_cap_50_rat}~={wsel_cap_50:.1f} (< 9855/13~=758.1).")
    print(f"  M1, B15-T3-1 & B23-T2-1 (N=50000, a=1/4): R2 raw=1752 [z=2:1752/1752, z=5:655/655, z=7:{len(r2_50_weak7)}/{len(r2_50_strict7)}, z=163:0/0, "
          f"first c={eq7_hits[0]}, gap={exp_def_strict_wrong - exp_def_weak}]; Rg raw=1929 [1929/1929, 717/717, 717/515, 0/0, min_extra=25327]; "
          f"N=16 p_cut=1,z=2: R2={{10}} vs Rg={{10,12}} (both strict empty).")
    print(f"  CATCH-2, m6 & B12-T2-5: N=10006=2*5003 (K0=92, 100 not in A): dt~={dtheta_mid:.5f}, T~={tb_mid:.5f} < old_lb by log 5003~={log_5003:.5f}; "
          f"odd 10001 L1={l1_odd:.1e}; IVT dt={dt_ivt:+.6f}; K=5 step={max_bdd_step:.5f}; omega(17^2*19)=2; B12-T2-5 N=50000 (25143) A=1350, sidon=0.")
    print("[Suite 2 PASS]\n", flush=True)


# ============================================================================
# SUITE 3: CATCH-3, M2 (Tilt Feasibility & Non-Monotonicity), CATCH-10 (IP-41 Replay)
# ============================================================================
def suite3_thm2a_upstream_replay_and_head_to_head(primes: list[int], spf: list[int], is_p: bytearray) -> None:
    print("[Suite 3] Thm 2A Audit, Exact c_15, M2 Tilt Feasibility, IP-41 Replay & Head-to-Head:")

    # 3A. CATCH-3: Exact rational audit at N = 50000, z = 11 (including non-squarefree d & d > N!)
    N50 = 50000
    D50 = [q for q in range(N50 // 2, N50) if is_p[q] and is_p[N50 - q]]
    K50 = len(D50)
    C50_arb = [
        c for c in range(N50 // 2 + 1, N50 - 3)
        if not is_p[c] and spf[c] > 11 and not is_prime_power(c, spf)
        and not is_p[N50 - c] and spf[N50 - c] > 11 and math.gcd(c, N50) == 1
    ][:K50]
    check(len(C50_arb) == K50, "N=50000 arbitrary C short")
    test_mods = (3, 7, 11, 9, 21, 33, 49, 77, 121, 231, 177147)
    ed_50 = {d: e_delta_exact(d, N50, D50, C50_arb) for d in test_mods}
    check(ed_50[7] == Fraction(1) and ed_50[3] == 0 and ed_50[11] == 0, f"prime E at 50000: {ed_50}")
    for d in (9, 21, 33, 49, 77, 121, 231, 177147):
        check(ed_50[d] == 0, f"composite E({d}) != 0: {ed_50[d]}")
    # B12-T2-3 & B19-T3-1: the two tested non-11-smooth controls, 169 and 221, have nonzero discrepancies on this support
    # (whereas non-11-smooth d = 150063 = 3 * 50021 > 50000 still satisfies E(150063) = 0 on this support).
    e169_50 = e_delta_exact(169, N50, D50, C50_arb)
    e221_50 = e_delta_exact(221, N50, D50, C50_arb)
    check(e169_50 == Fraction(-499, 78) and e221_50 == Fraction(-1067, 192),
          f"B12-T2-3 non-11-smooth check failed: E(169)={e169_50}, E(221)={e221_50}")
    check(150063 == 3 * 50021 and is_p[50021] and math.gcd(150063, N50) == 1
          and e_delta_exact(150063, N50, D50, C50_arb) == 0,
          "B19-T3-1 d=150063 non-11-smooth zero control failed")
    # B12-T2-1 (MAJOR): strict roughness P^-(N-c) > z is SUFFICIENT (not necessary) for W_Sel^(z)(N-c) = 1!
    # Exact counterexample to necessity even for rough c coprime to N: inner sum = -1 => W = (-1)^2 = +1.
    N_u = 29703771852974778
    m_u = 3451
    c_u = N_u - m_u
    z_u = 55
    check(N_u % 2 == 0 and c_u == 29703771852971327 and m_u == 7 * 17 * 29, "B12-T2-1 integer setup failed")
    check(55 ** 500 <= N_u ** 53 < 59 ** 500, "B12-T2-1 z=55 <= N^0.106 < 59 check failed")
    check(math.gcd(c_u, N_u) == 1 and all(c_u % p != 0 for p in primes if p <= z_u), "B12-T2-1 c roughness/coprimality failed")
    check(c_u % 59 == 0 and c_u % 61 == 0 and c_u > 59 * 61, "B12-T2-1 P^-(c)=59 composite check failed")
    G_u, lam_u = build_exact_selberg_weights_rat(N_u, z_u, spf)
    check(G_u == Fraction(50, 27), f"B12-T2-1 G_u={G_u} != 50/27")
    check(lam_u[7] == Fraction(-108, 125) and lam_u[17] == Fraction(-72, 125) and lam_u[29] == Fraction(-14, 25),
          f"B12-T2-1 lam_u mismatch: {lam_u}")
    inner_u = Fraction(1) + lam_u[7] + lam_u[17] + lam_u[29]
    w_u = eval_wsel_rat(m_u, z_u, lam_u, spf)
    check(inner_u == Fraction(-1) and w_u == Fraction(1), f"B12-T2-1 inner={inner_u}, W={w_u}")
    G50, lam50 = build_exact_selberg_weights_rat(N50, 11, spf)
    wsel_50_exact = (
        sum((eval_wsel_rat(N50 - q, 11, lam50, spf) for q in D50), Fraction(0))
        - sum((eval_wsel_rat(N50 - c, 11, lam50, spf) for c in C50_arb), Fraction(0))
    )
    check(wsel_50_exact == Fraction(-2079, 2704), f"expected -2079/2704, got {wsel_50_exact}")
    # Exact shifted gain at z = 11 under >= convention: #{p in D^- : p < 11}
    d_minus_50 = [N50 - q for q in D50]
    gain_shift_z11 = sum(1 for c in C50_arb if spf[N50 - c] >= 11) - sum(1 for q in D50 if (N50 - q) >= 11)
    expected_gain_z11 = sum(1 for p in d_minus_50 if p < 11)
    check(gain_shift_z11 == expected_gain_z11 and expected_gain_z11 == 1, "exact shifted gain mismatch")

    # 3B. CATCH-3: Exact c_15 at N = 2^k, z = 15 (pq <= z term 2*lam_pq*(1+lam_p+lam_q) + lam_pq^2)
    G15, lam15 = build_exact_selberg_weights_rat(1024, 15, spf)
    check(G15 == Fraction(1519, 495), f"G15={G15}")
    check(lam15[3] == Fraction(-1320, 1519) and lam15[5] == Fraction(-1320, 1519) and lam15[15] == Fraction(1320, 1519),
          "lam15 values mismatch")
    c15_naive = 2 * lam15[3] * lam15[5]
    bracket_15 = 2 * (1 + lam15[3] + lam15[5]) + lam15[15]
    check(lam15[15] != 0 and bracket_15 == Fraction(-922, 1519) != 0, f"B12-T2-7 bracket mismatch: {bracket_15}")
    c15_true = c15_naive + lam15[15] * bracket_15
    c15_direct = sum(
        (lam15[d1] * lam15[d2] for d1 in lam15 for d2 in lam15 if math.lcm(d1, d2) == 15),
        Fraction(0),
    )
    check(c15_direct == c15_true == Fraction(2267760, 2307361) and c15_true != c15_naive, f"c15 true mismatch: {c15_true}")
    check(c15_naive == Fraction(3484800, 2307361), f"c15 naive mismatch: {c15_naive}")

    # 3B-M2. Batch-4 M2: Tilt numerator growth vs decreasing discrepancy, marginal feasibility, and H_{D0} hit!
    def tilt_num(K0_t: int, Ku_t: int, k: int) -> Fraction:
        check(Ku_t > 0, "Ku must be > 0")
        r_t = Fraction(K0_t, Ku_t)
        return Ku_t * ((1 + r_t) ** k - 1) - K0_t

    # Case 1: K0 = Ku = 100 -> marginals at 3, 5, 7 are 1, 1/2, 1/3 (all feasible <= 1),
    # numerator grows (0, 200, 600), yet discrepancy DECREASES from 25 at d=15 to 25/2 at d=105!
    check(Fraction(1 + Fraction(100, 100), 2) == 1 and Fraction(1 + Fraction(100, 100), 4) == Fraction(1, 2),
          "M2 feasible marginals at K0=Ku=100 failed")
    n1_100, n2_100, n3_100 = tilt_num(100, 100, 1), tilt_num(100, 100, 2), tilt_num(100, 100, 3)
    check(n1_100 == 0 and n2_100 == 200 and n3_100 == 600 and n3_100 > n2_100 > 0, "M2 numerator check failed")
    ed_tilt_15 = n2_100 / euler_phi_general(15)
    ed_tilt_105 = n3_100 / euler_phi_general(105)
    check(ed_tilt_15 == Fraction(25) and ed_tilt_105 == Fraction(25, 2) and ed_tilt_105 < ed_tilt_15,
          f"M2 discrepancy decrease check failed: d=15 -> {ed_tilt_15}, d=105 -> {ed_tilt_105}")
    # Case 2: K0 = 450, Ku = 300 -> marginal at 3 is 5/4 > 1 (INFEASIBLE if 3 is active!), feasible for ell >= 5 (q_5 = 5/8 <= 1)
    q3_infeas = (1 + Fraction(450, 300)) / 2
    q5_feas = (1 + Fraction(450, 300)) / 4
    check(q3_infeas == Fraction(5, 4) > 1 and q5_feas == Fraction(5, 8) <= 1, "M2 feasibility witness mismatch")
    # Case 3: K0 = 0 gives zero expectation (strict positivity requires K0 > 0)
    check(tilt_num(0, 100, 2) == 0 and tilt_num(0, 100, 3) == 0, "M2 K0=0 check failed")
    # Case 4: Upper-end deletions D50 at N = 50000 contribute an extra hit H_{D0}(7) = 1 (from 49993) while H_{D0}(21) = 0
    h_d50_7 = sum(1 for q in D50 if (N50 - q) % 7 == 0)
    h_d50_21 = sum(1 for q in D50 if (N50 - q) % 21 == 0)
    check(h_d50_7 == 1 and h_d50_21 == 0 and (N50 - 7) in D50, "M2 exceptional hit at N=50000 failed")
    check(h_d50_7 + tilt_num(450, 450, 1) / euler_phi_general(7) == Fraction(1), "M2 N=50000 k=1 hit mismatch")
    check(h_d50_21 + tilt_num(450, 450, 2) / euler_phi_general(21) == Fraction(75), "M2 N=50000 d=21 mismatch")
    check(tilt_num(450, 450, 3) / euler_phi_general(231) == Fraction(45, 2) < Fraction(75), "M2 N=50000 d=231 mismatch")

    # 3C. CATCH-10: Faithful replay of upstream tools/spectral/check_iso_l_twin_and_transition_parity.py:119-179
    N45 = 45000
    G45, lam45 = build_exact_selberg_weights_rat(N45, 11, spf)
    check(G45 == Fraction(59, 45) and lam45[7] == Fraction(-54, 59) and lam45[11] == Fraction(-50, 59),
          f"upstream IP-41 weights mismatch: {lam45}")
    g_minus_45 = sorted({min(p, N45 - p) for p in primes if p < N45 and is_p[N45 - p]})
    K45 = len(g_minus_45)
    check(K45 == 839, f"K45={K45}")
    ub_p45 = [p for p in primes if 60 < p < N45 // 60]
    ub_pool_45 = []
    for i, q1 in enumerate(ub_p45):
        if q1 * q1 >= N45:
            break
        for q2 in ub_p45[i:]:
            c = q1 * q2
            if c >= N45:
                break
            ub_pool_45.append(c)
    check(len(ub_pool_45) == 1311 and len(ub_pool_45) > K45, f"upstream ub_pool len={len(ub_pool_45)}")
    w_gminus_up_rat = sum((eval_wsel_rat(N45 - p, 11, lam45, spf) for p in g_minus_45), Fraction(0))
    w_cplus_up_rat = sum((eval_wsel_rat(N45 - c, 11, lam45, spf) for c in ub_pool_45[:K45]), Fraction(0))
    g_set_45 = set(g_minus_45)
    u_minus_up = [p for p in primes if p < N45 and p not in g_set_45][:K45]
    w_uminus_up_rat = sum((eval_wsel_rat(N45 - p, 11, lam45, spf) for p in u_minus_up), Fraction(0))
    check(w_gminus_up_rat == Fraction(839) and w_cplus_up_rat == Fraction(2216295, 3481)
          and w_uminus_up_rat == Fraction(1897079, 3481),
          f"Residual B12-T2-6 exact upstream fractions mismatch: {w_gminus_up_rat}, {w_cplus_up_rat}, {w_uminus_up_rat}")
    w_gminus_up = float(w_gminus_up_rat)
    w_cplus_up = float(w_cplus_up_rat)
    w_uminus_up = float(w_uminus_up_rat)
    check(w_gminus_up >= K45 - 2.0 and w_gminus_up - w_cplus_up > (14.0 / 59.0 - 0.02) * K45 and w_uminus_up > 0.0,
          "upstream IP-41 Suite 2 replay failed")

    # 3D. CATCH-3 & CATCH-10: Separated upper-half head-to-head experiment (with explicit dMass & UNMEASURED P1)
    def build_lock13_plus_upper(N: int, d_plus: list[int], z_sel: int):
        rng = random.Random(20261227 + N)
        f = bytearray(N + 1)
        for p in primes:
            if p < N:
                f[p] = 1
        for q in d_plus:
            f[q] = 0
        K0 = len(d_plus)
        Ku = K0
        cop_p = [p for p in primes if p <= z_sel and N % p != 0]
        d_set = set(d_plus) | {N - q for q in d_plus}
        unpaired = [p for p in primes if p < N and p not in d_set]
        weighted = []
        for p in unpaired:
            w = 1.0
            for ell in cop_p:
                if p % ell == (N % ell):
                    w *= 2.0
                else:
                    w *= max(0.05, 1.0 - 1.0 / max(1, ell - 2))
            weighted.append((rng.random() ** (1.0 / w), p))
        weighted.sort(reverse=True)
        for _, p in weighted[:Ku]:
            f[p] = 0
        ub_cut = max(int(N ** (1.0 / 7.65)), int(math.sqrt(N) / (math.log(N) * 1.5)))
        pool = []
        for p1 in primes:
            if p1 <= ub_cut:
                continue
            if p1 * p1 >= N:
                break
            for p2 in primes:
                if p2 < p1:
                    continue
                c = p1 * p2
                if c >= N:
                    break
                if c > N // 2 and f[N - c] == 0:
                    pool.append(c)
        rng.shuffle(pool)
        need = K0 + Ku
        used_fb = False
        if len(pool) < need:
            used_fb = True
            for p1 in primes:
                if p1 <= 3 or p1 > ub_cut:
                    continue
                for p2 in primes:
                    if p2 < p1:
                        continue
                    c = p1 * p2
                    if c >= N:
                        break
                    if c > N // 2 and f[N - c] == 0:
                        pool.append(c)
        for c in pool[:need]:
            f[c] = 1
        return f, used_fb

    def eval_upper_model(name: str, f: bytearray, f_true: bytearray, N: int, z_sel: int,
                         lam_f: dict[int, float], comp_mods: list[int], compute_p1: bool):
        r_a = sum(1 for m in range(1, N) if f[m] and f[N - m])
        mass = sum(f[1:N])
        # Exact LPF-C4R integer criterion: minFac^153 >= N^20
        N20 = N ** 20
        s_dir_765 = sum(1 for a in range(2, N) if f[a] and (spf[a] ** 153 >= N20))
        s_shf_765 = sum(1 for a in range(1, N - 1) if f[a] and (N - a >= 2) and (spf[N - a] ** 153 >= N20))
        D_loc = [n for n in range(1, N) if f_true[n] and not f[n]]
        C_loc = [n for n in range(1, N) if f[n] and not f_true[n]]
        wsel = (
            sum(eval_wsel_float(N - n, z_sel, lam_f, spf) for n in D_loc)
            - sum(eval_wsel_float(N - n, z_sel, lam_f, spf) for n in C_loc)
        )
        max_ed = max((abs(float(e_delta_exact(d, N, D_loc, C_loc))) for d in comp_mods), default=0.0)
        if compute_p1:
            _, l1_e, _, lo_strict, _, anti, t_bilin = compute_model_p1_metrics(f, N)
        else:
            l1_e = None
            lo_strict = None
            anti = None
            t_bilin = None
        dtheta = sum(math.log(c) for c in C_loc) - sum(math.log(q) for q in D_loc)
        return {
            "name": name, "r_a": r_a, "mass": mass, "s_dir": s_dir_765, "s_shf": s_shf_765,
            "wsel": wsel, "max_ed": max_ed, "l1_e": l1_e, "lo_strict": lo_strict,
            "anti": anti, "t_bilin": t_bilin, "dtheta": dtheta,
            "D_loc": D_loc, "C_loc": C_loc,
        }

    print(f"  CATCH-3 & B12-T2-3/7: N=50000 z=11 exact: E(7)=1, E(9,21,33,49,77,121,231,177147)=0 (non-11-sm E(169)={e169_50}, E(221)={e221_50}), "
          f"W_Sel={wsel_50_exact} (~={float(wsel_50_exact):.6f}), shift_gain={gain_shift_z11}; c_15={c15_true} (naive {c15_naive}, brk={bracket_15}!=0).")
    print(f"  B12-T2-1 (non-necessity): N={N_u}, c=N-3451, z=55, G={G_u}, inner=1-108/125-72/125-14/25={inner_u} -> W(3451)={w_u}.")
    print(f"  M2 tilt: K0=Ku=100 -> E(15)={ed_tilt_15} > E(105)={ed_tilt_105} (num 200->600); "
          f"K0=450,Ku=300 -> q3={q3_infeas}>1 infeasible (q5={q5_feas}<=1); D50 H(7)={h_d50_7}.")
    print(f"  CATCH-10: IP-41 Suite 2 replay (N=45000, g_minus, q1>60, pool=1311, lam7=-54/59, lam11=-50/59): "
          f"W(G-)={w_gminus_up_rat} (1dp {w_gminus_up:.1f}), W(C+)={w_cplus_up_rat} (~={w_cplus_up:.1f}), W(U-)={w_uminus_up_rat} (~={w_uminus_up:.1f})>0.")

    configs = [
        (2310, 3, 7, 3),
        (10000, 4, 7, 7),
        (30030, 5, 13, 5),
        (45000, 11, 11, 11),
        (50000, 11, 11, 11),
    ]
    for N, p_cut, z_sel, z_cop in configs:
        half = N // 2
        f_true = bytearray(N + 1)
        for p in primes:
            if p < N:
                f_true[p] = 1
        d_plus = [q for q in range(half, N) if is_p[q] and is_p[N - q]]
        K0 = len(d_plus)
        M_plus = sum(math.log(q) for q in d_plus)
        _, lam_rat = build_exact_selberg_weights_rat(N, z_sel, spf)
        lam_f = {k: float(v) for k, v in lam_rat.items()}
        cop_p = [p for p in primes if p <= z_sel and N % p != 0]
        comp_mods = []
        for mask in range(1, 1 << len(cop_p)):
            if mask.bit_count() >= 2:
                d = 1
                for bit in range(len(cop_p)):
                    if (mask >> bit) & 1:
                        d *= cop_p[bit]
                comp_mods.append(d)
        comp_mods.sort()
        f_adel = bytearray(f_true)
        for q in d_plus:
            f_adel[q] = 0
        f_l13, l13_fb = build_lock13_plus_upper(N, d_plus, z_sel)
        _, rg_raw, _, rg_cop = build_reservoirs(N, p_cut, z_cop, spf, is_p)
        c_raw = discrete_ivt_block(rg_raw, K0, M_plus)
        f_raw = bytearray(f_adel)
        for c in c_raw:
            f_raw[c] = 1
        c_cop = discrete_ivt_block(rg_cop, K0, M_plus)
        f_cop = bytearray(f_adel)
        for c in c_cop:
            f_cop[c] = 1

        m_true = eval_upper_model("TRUE", f_true, f_true, N, z_sel, lam_f, comp_mods, False)
        m_l13 = eval_upper_model("Lock13+", f_l13, f_true, N, z_sel, lam_f, comp_mods, False)
        m_raw = eval_upper_model("f_raw", f_raw, f_true, N, z_sel, lam_f, comp_mods, True)
        m_cop = eval_upper_model("f_rough_cop", f_cop, f_true, N, z_sel, lam_f, comp_mods, True)

        check(m_l13["l1_e"] is None and m_l13["anti"] is None and m_l13["t_bilin"] is None, "disabled P1 not None")
        check(m_raw["r_a"] == 0 and m_cop["r_a"] == 0 and m_l13["r_a"] == 0, f"r_a != 0 at N={N}")
        check(m_raw["mass"] == m_true["mass"] and m_cop["mass"] == m_true["mass"], f"mass mismatch at N={N}")
        check(m_cop["s_dir"] == m_true["s_dir"] and m_cop["s_shf"] >= m_true["s_shf"], f"sieve deficit at N={N}")
        mid_pen = math.log(half) if is_p[half] else 0.0
        for mm in (m_raw, m_cop):
            check(mm["lo_strict"] < 1e-11, f"lower-half nonzero at N={N}")
            check(mm["anti"] >= 2 * K0, f"antichain < 2*K0 at N={N}")
            check(mm["t_bilin"] >= 2.0 * M_plus + 2.0 * mm["dtheta"] - mid_pen - 1e-6, f"T_bilin lb failed at N={N}")
        if N == 2310:
            dm_l13 = m_l13["mass"] - m_true["mass"]
            check(dm_l13 == -55 and abs(m_l13["wsel"] - 55.0) < 1e-12, f"N=2310 Lock13+ mass/W: {dm_l13}, {m_l13['wsel']}")
        extra_tag = ""
        if N == 10000:
            e21_10k = e_delta_exact(21, N, d_plus, c_cop)
            cnt7_10k = sum(1 for c in c_cop if c % 7 == 0)
            check(cnt7_10k == 37 and e21_10k == Fraction(-37, 12), f"N=10000 E(21)={e21_10k}, cnt7={cnt7_10k}")
            extra_tag = f" [E(21)={e21_10k}]"
        if p_cut >= z_sel and z_cop >= z_sel:
            pi_z = sum(1 for p in primes if p <= z_sel)
            check(m_cop["max_ed"] < 1e-12, f"N={N} comp E != 0")
            check(-pi_z - 1e-12 <= m_cop["wsel"] <= 1e-12, f"N={N} W_Sel={m_cop['wsel']} outside [-{pi_z}, 0]")
        print(f"  N={N:5d} (K0={K0:3d}, p>{p_cut:2d}, z={z_sel:2d}, zc={z_cop:2d}): "
              f"Lock13+[dM={m_l13['mass']-m_true['mass']:+3d}, fb={'Y' if l13_fb else 'N'}, W~={m_l13['wsel']:+6.2f}, P1=UNMEASURED] | "
              f"f_raw[dSh={m_raw['s_shf']-m_true['s_shf']:+4d}, W~={m_raw['wsel']:+6.2f}] | "
              f"f_cop[dSh={m_cop['s_shf']-m_true['s_shf']:+4d}, W~={m_cop['wsel']:+6.2f}, max|E|~={m_cop['max_ed']:.4f}]{extra_tag}")
    print("[Suite 3 PASS]\n", flush=True)


# ============================================================================
# SUITE 4: M3 (Tied P^+(m) Bijection), m1 (Half-Open Nyquist), m4 (Bookkeeping Example)
# ============================================================================
def suite4_lemma21_and_stratified_matching(primes: list[int], spf: list[int], is_p: bytearray) -> None:
    print("[Suite 4] Lemma 2.1 Repairs (M3 Tied P^+(m), m1 Nyquist) & Stratified Bookkeeping Example (m4):")

    # 4A. CATCH-4: 1/phi(rh) <= 1/(phi(r)*phi(h)) for all r, h in [1..80]
    for r in range(1, 81):
        pr = euler_phi_general(r)
        for h in range(1, 81):
            ph = euler_phi_general(h)
            prh = euler_phi_general(r * h)
            check(prh >= pr * ph, f"phi({r}*{h}) < phi({r})*phi({h})")

    # 4A-M3. Batch-4 M3: Exact tied-largest-prime-factor bijection at N = 10000, alpha = 1/5
    N3 = 10000
    pc3 = int(N3 ** 0.2)  # 6
    S_tilde = {c for c in range(N3 // 2 + 1, N3 - 3) if not is_p[c] and spf[c] > pc3}
    P_pow = {c for c in S_tilde if is_prime_power(c, spf)}
    S_ge2 = S_tilde - P_pow
    S_2 = {c for c in S_ge2 if is_p[c // spf[c]]}
    recon_tilde: set[int] = set()
    recon_strict_bug: set[int] = set()
    # k in {2, 3, 4} since 7^5 = 16807 > 10000
    m_lim = {2: math.isqrt(N3 - 4), 3: int((N3 - 4) ** (2.0 / 3.0)) + 1, 4: int((N3 - 4) ** 0.75) + 1}
    for k in (2, 3, 4):
        for m in range(pc3 + 1, m_lim[k] + 1):
            if spf[m] > pc3 and big_omega(m, spf) == k - 1:
                pm = max_prime_factor(m, spf)
                a_weak = max(pm - 1, (N3 // 2) // m)
                a_strict = max(pm, (N3 // 2) // m)
                b_hi = (N3 - 4) // m
                for p in primes:
                    if p > b_hi:
                        break
                    if p > a_weak:
                        prod = m * p
                        check(prod not in recon_tilde, f"M3 duplicate {prod}")
                        recon_tilde.add(prod)
                    if p > a_strict:
                        recon_strict_bug.add(m * p)
    recon_2: set[int] = set()
    for m in primes:
        if m <= pc3:
            continue
        if m * m >= N3 - 4:
            break
        a2 = max(m, (N3 // 2) // m)
        b2 = (N3 - 4) // m
        for p in primes:
            if p > b2:
                break
            if p > a2:
                recon_2.add(m * p)
    missed_non_pp = sorted(S_ge2 - recon_strict_bug)
    check(recon_tilde == S_tilde, "M3 weak P^+(m)-1 bijection failed")
    check((recon_tilde - P_pow) == S_ge2 and len(P_pow) == 7, "M3 prime-power subtraction mismatch")
    check(recon_2 == S_2, "M3 strict distinct-semiprime bijection failed")
    # Codex witness: c = 7 * 29^2 = 5887, m = 203, p_3 = 29 = P^+(203)
    check(5887 == 7 * 29 * 29 and 5887 in S_ge2 and 5887 in missed_non_pp and 5887 in recon_tilde,
          "M3 witness c=5887 check failed")
    check(max_prime_factor(203, spf) == 29 and len(missed_non_pp) == 11, "M3 witness count mismatch")

    # 4B. CATCH-4 & m1: Half-open -P/2 < t <= P/2 Fourier reconstruction, w_0 = 1, & Nyquist duplication witness
    P_cyc = 256
    a_lo, b_hi = 37, 179
    coeffs = []
    for t in range(-P_cyc // 2 + 1, P_cyc // 2 + 1):
        s_val = sum(cmath.exp(-2j * math.pi * t * x / P_cyc) for x in range(a_lo + 1, b_hi + 1)) / P_cyc
        w_t = 1.0 if t == 0 else min(1.0, 1.0 / (2.0 * abs(t)))
        check(abs(s_val) <= w_t + 1e-12, f"Fourier coeff bound failed at t={t}")
        coeffs.append((t, s_val))
    l1_fourier = sum(abs(c) for _, c in coeffs)
    check(l1_fourier <= 2.0 + math.log(P_cyc), f"Fourier L1 {l1_fourier} exceeded 2+log P")
    for p_test in (10, 37, 38, 100, 179, 180, 250):
        rec = sum(c * cmath.exp(2j * math.pi * t * p_test / P_cyc) for t, c in coeffs).real
        expected = 1.0 if a_lo < p_test <= b_hi else 0.0
        check(abs(rec - expected) < 1e-10, f"Fourier recon err at {p_test}: {rec} vs {expected}")

    # m1 witness: N = 10000, P = 20000, m = 19 -> integer interval [264, 526] has odd length 263;
    # half-open -P/2 < t <= P/2 is exact, while duplicating t = -P/2 adds exact (-1)^p / 20000!
    P_nyq = 20000
    a_nyq = (10000 // 2) // 19  # 263
    b_nyq = (10000 - 4) // 19   # 526
    check(a_nyq == 263 and b_nyq == 526 and (b_nyq - a_nyq) == 263, "m1 interval mismatch")
    nyq_coeffs = []
    w_sum_nyq = 0.0
    two_pi_i = -2j * math.pi / P_nyq
    for t in range(-P_nyq // 2 + 1, P_nyq // 2 + 1):
        if t == 0:
            ct = complex((b_nyq - a_nyq) / P_nyq, 0.0)
            wt = 1.0
        else:
            ct = (cmath.exp(two_pi_i * t * (a_nyq + 1)) - cmath.exp(two_pi_i * t * (b_nyq + 1))) / (
                P_nyq * (1.0 - cmath.exp(two_pi_i * t))
            )
            wt = min(1.0, 1.0 / (2.0 * abs(t)))
        check(abs(ct) <= wt + 1e-12, f"m1 coeff bound failed at t={t}")
        w_sum_nyq += wt
        nyq_coeffs.append((t, ct))
    check(w_sum_nyq <= 2.0 + math.log(P_nyq), f"m1 weight sum {w_sum_nyq} > 2+log P")
    c_nyq_top = nyq_coeffs[-1][1]  # t = +P/2 = 10000
    check(abs(c_nyq_top - 1.0 / P_nyq) < 1e-12, f"m1 Nyquist coeff != 1/20000: {c_nyq_top}")
    for p_test in (263, 264, 265, 526, 527):
        rec_half = sum(c * cmath.exp(2j * math.pi * t * p_test / P_nyq) for t, c in nyq_coeffs).real
        expected = 1.0 if a_nyq < p_test <= b_nyq else 0.0
        check(abs(rec_half - expected) < 1e-10, f"m1 half-open recon failed at {p_test}")
        # Closed |t| <= P/2 duplicates t = -P/2, adding (-1)^p / 20000:
        dup_err = (c_nyq_top * cmath.exp(2j * math.pi * (-P_nyq // 2) * p_test / P_nyq)).real
        check(abs(dup_err - ((-1.0) ** p_test) / P_nyq) < 1e-12, f"m1 Nyquist duplication err mismatch at {p_test}")

    # 4C. CATCH-4: Coupled sieve (q, d) -> q*d injectivity when P^+(d) < q
    seen_qd = set()
    for q in primes:
        if q > 60:
            break
        for d in range(1, 60):
            if d == 1 or max(distinct_prime_factors(d, spf)) < q:
                prod = q * d
                check(prod not in seen_qd, f"collision at {prod} = {q}*{d}")
                seen_qd.add(prod)

    # 4D. CATCH-7 & B12-T2-4: Term I 1D upper-sieve denominator lower bound & X >= sqrt(N)/2 - 1 witness
    X_9802 = sum(1 for n in range(9802 // 2 + 1, 9803) if n % 99 == 2)
    check(X_9802 == 49 and X_9802 < math.sqrt(9802) / 2.0 and X_9802 >= math.sqrt(9802) / 2.0 - 1.0,
          f"B12-T2-4 X(9802,99,2)={X_9802}")
    for q_test in (30, 210, 2310):
        z1 = 200
        lhs_s = sum(Fraction(1, euler_phi_general(r)) for r in range(1, z1 + 1)
                    if math.gcd(r, q_test) == 1 and all(r % (p * p) != 0 for p in distinct_prime_factors(r, spf)))
        rhs_s = Fraction(euler_phi_general(q_test), q_test) * sum(Fraction(1, n) for n in range(1, z1 + 1))
        check(lhs_s >= rhs_s, f"1D sieve denom bound failed at q={q_test}")

    # 4E. CATCH-7 & m4: Finite bookkeeping example at N=50000, M=21, z=7 (< log 50000) on wider all-composite pool
    # (Thm 2C asymptotically uses semiprimes and Q_0 >= L; check exact pool sizes 701 vs 579 at z=7, 426 at z=11!)
    N50 = 50000
    d_plus_50 = [q for q in range(N50 // 2, N50) if is_p[q] and is_p[N50 - q]]
    K50 = len(d_plus_50)
    _, _, r2_50_z7, pool_50_z7 = build_reservoirs(N50, 7, 7, spf, is_p)
    _, _, r2_50_z11, _ = build_reservoirs(N50, 11, 11, spf, is_p)
    check(len(pool_50_z7) == 701 and len(r2_50_z7) == 579 and len(r2_50_z11) == 426 < K50,
          f"m4 pool counts mismatch: {len(pool_50_z7)}, {len(r2_50_z7)}, {len(r2_50_z11)}")
    M = 21
    by_mod_d = defaultdict(list)
    exc_pairs = []
    for q in d_plus_50:
        if math.gcd(N50 - q, M) != 1:
            exc_pairs.append(q)
        else:
            by_mod_d[q % M].append(q)
    by_mod_r = defaultdict(list)
    for c in pool_50_z7:
        by_mod_r[c % M].append(c)
    c_core = []
    for a, qlist in by_mod_d.items():
        rlist = by_mod_r[a]
        check(len(rlist) >= len(qlist), f"class {a} mod 21 short")
        c_core.extend(discrete_ivt_block(rlist, len(qlist), sum(math.log(q) for q in qlist)))
    e_cnt = len(exc_pairs)
    check(e_cnt == 1 and exc_pairs == [49993], f"expected exc=[49993], got {exc_pairs}")
    used = set(c_core)
    c_full = list(c_core)
    for c in pool_50_z7:
        if len(c_full) == K50:
            break
        if c not in used:
            c_full.append(c)
            used.add(c)
    check(len(c_full) == K50, "c_full size mismatch")
    # Exhaustive check of ALL Dirichlet characters mod d | 21 (complex floating-point with 1e-11 tolerance):
    dlog3 = {1: 0, 2: 1}
    dlog7 = {pow(3, k, 7): k for k in range(6)}
    max_char_abs = 0.0
    for d in (1, 3, 7, 21):
        chars = []
        if d == 1:
            chars.append(lambda n: 1.0 + 0.0j)
        elif d == 3:
            for a3 in range(2):
                chars.append(lambda n, a3=a3: 0.0j if n % 3 == 0 else ((-1.0) ** (a3 * dlog3[n % 3]) + 0.0j))
        elif d == 7:
            for a7 in range(6):
                chars.append(lambda n, a7=a7: 0.0j if n % 7 == 0 else cmath.exp(2j * math.pi * a7 * dlog7[n % 7] / 6))
        else:
            for a3 in range(2):
                for a7 in range(6):
                    chars.append(
                        lambda n, a3=a3, a7=a7: 0.0j if math.gcd(n, 21) != 1
                        else ((-1.0) ** (a3 * dlog3[n % 3])) * cmath.exp(2j * math.pi * a7 * dlog7[n % 7] / 6)
                    )
        for chi in chars:
            s_val = sum(chi(q) for q in d_plus_50) - sum(chi(c) for c in c_full)
            max_char_abs = max(max_char_abs, abs(s_val))
    check(abs(max_char_abs - math.sqrt(3.0)) < 1e-11 and max_char_abs <= 2 * e_cnt + 1e-11,
          f"character bound/sqrt(3) violated: {max_char_abs} vs sqrt(3) <= {2*e_cnt}")

    print(f"  CATCH-4 & 7: phi(rh)>=phi(r)phi(h) (80x80), (q,d)->qd injective, 1D sieve denom verified.")
    print(f"  M3 (N=10000, a=1/5): weak P^+(m)-1 bijection exact ({len(S_tilde)}-{len(P_pow)}pp={len(S_ge2)}); "
          f"strict missed {len(missed_non_pp)} incl. 5887=7*29^2 (m=203).")
    print(f"  m1: P=256 L1={l1_fourier:.3f}<=2+log(256); N=10000,m=19 (P=20000,len=263): half-open exact, closed dup=(-1)^p/20000.")
    print(f"  m4 bookkeeping (N=50000, M=21, z=7, all-comp 701 vs semi 579; z=11 semi 426<450): "
          f"e={e_cnt}, max |S(chi)|=sqrt(3)~={max_char_abs:.6f}<=2e (complex float, tol 1e-11).")
    print("[Suite 4 PASS]\n", flush=True)


# ============================================================================
# SUITE 5: Thm 2E (m4 Uncentered Q), Thm 2F (M4 10082 vs 8 mod 15, M5 Relative o(K), m3, m5)
# ============================================================================
def suite5_thm2e_and_thm2f_refutation(
    primes: list[int], spf: list[int], is_p: bytearray, c2_iv: tuple[Fraction, Fraction]
) -> None:
    print("[Suite 5] Thm 2E (m4 Uncentered Q, N=384) & Thm 2F (M4, M5 Relative o(K0), m3, m5):")

    # 5A. CATCH-8, m4 & B12-T2-4: Theorem 2E on BOTH (z, floor(sqrt(N/2))] AND (z, Q] (BOTH signed & uncentered!)
    check(158 * 158 < 25000 < 159 * 159, "B12-T2-4 floor cutoff sanity failed")
    expected_unc_Q = {45000: 323, 50000: 178}
    for N_t in (45000, 50000):
        z_t = 11
        D_t = [q for q in range(N_t // 2, N_t) if is_p[q] and is_p[N_t - q]]
        K_t = len(D_t)
        _, _, _, pool_t = build_reservoirs(N_t, z_t, z_t, spf, is_p, require_cop_N=True)
        C_t = discrete_ivt_block(pool_t, K_t, sum(math.log(q) for q in D_t))
        lim_full = math.isqrt(N_t // 2)
        Q_bv = int(math.sqrt(N_t) / math.log(N_t))
        pi_full = sum(1 for p in primes if p <= lim_full)
        d_minus_set = {N_t - q for q in D_t}
        lhs_full = Fraction(0)
        lhs_Q = Fraction(0)
        uncentered_full = 0
        uncentered_Q = 0
        for ell in primes:
            if ell > lim_full:
                break
            if ell <= z_t or N_t % ell == 0:
                continue
            ed = e_delta_exact(ell, N_t, D_t, C_t)
            H_c = sum(1 for c in C_t if (N_t - c) % ell == 0)
            H_d = 1 if ell in d_minus_set else 0
            Z_c = sum(1 for c in C_t if c % ell == 0)
            rhs_id = Fraction(H_c - H_d) + Fraction(Z_c, ell - 1)
            check(-ed == rhs_id, f"exact -E({ell}) identity failed at N={N_t}")
            lhs_full += -ed
            uncentered_full += (H_c - H_d)
            if ell <= Q_bv:
                lhs_Q += -ed
                uncentered_Q += (H_c - H_d)
        case2_cnt = sum(1 for c in C_t if spf[N_t - c] > Q_bv)
        check(uncentered_Q == expected_unc_Q[N_t], f"m4 uncentered_Q at {N_t}: got {uncentered_Q}")
        check(lhs_full >= K_t - pi_full and uncentered_full >= K_t - pi_full, f"Thm 2E full violated at N={N_t}")
        check(lhs_Q + case2_cnt >= K_t - pi_full and uncentered_Q + case2_cnt >= K_t - pi_full,
              f"Thm 2E Q-decomposition violated at N={N_t}")
        print(f"  Thm 2E N={N_t} (z=11, fl_Q={Q_bv}, fl_sqrt(N/2)={lim_full}): full LHS~={float(lhs_full):.2f} (unc={uncentered_full}) >= {K_t-pi_full}; "
              f"Q signed~={float(lhs_Q):.2f}+{case2_cnt}={float(lhs_Q)+case2_cnt:.2f}, unc={uncentered_Q}+{case2_cnt}={uncentered_Q+case2_cnt} >= {K_t-pi_full}.")

    # 5B. CATCH-8: Necessity of gcd(c, N) = 1 at N = 384, z = 2 (59/20 = 2.95 < 13)
    N384 = 384
    D384 = [q for q in range(N384 // 2, N384) if is_p[q] and is_p[N384 - q]]
    K384 = len(D384)
    stop384 = math.isqrt(N384 // 2)
    ps384 = [p for p in primes if 2 < p <= stop384 and N384 % p != 0]
    pool384 = [
        c for c in range(N384 // 2 + 1, N384 - 3, 2)
        if not is_p[c] and not is_prime_power(c, spf) and not is_p[N384 - c]
    ]

    def missing384(c: int) -> bool:
        m = N384 - c
        return m % 3 == 0 and is_p[m // 3] and (m // 3) > stop384

    C384 = sorted(
        pool384,
        key=lambda c: (not missing384(c), sum((N384 - c) % q == 0 for q in ps384), sum(1.0 / (q - 1) for q in ps384 if c % q == 0)),
    )[:K384]
    lhs384 = sum((-e_delta_exact(q, N384, D384, C384) for q in ps384), Fraction(0))
    rhs384 = K384 - sum(1 for p in primes if p <= stop384)
    check(K384 == 19 and rhs384 == 13 and lhs384 == Fraction(59, 20) and lhs384 < rhs384,
          f"N=384 drop-gcd counterexample mismatch: {lhs384} vs {rhs384}")

    # 5C. CATCH-9 & M5: Theorem 2F FINITE refutation at N = 8192, alpha = 1/5, z = 5
    def select_thm2f_c_family(N_val: int, r_lo: int, r_hi: int, limit_cnt: int | None = None) -> list[int]:
        """Finite Thm 2F c = N - 3r selector with explicit prime window [r_lo, r_hi] (separate from (N/12, N/6))."""
        out = [
            N_val - 3 * r
            for r in range(r_lo, r_hi + 1)
            if is_p[r] and (N_val - 3 * r > N_val // 2)
            and spf[N_val - 3 * r] > 5 and not is_p[N_val - 3 * r]
            and not is_prime_power(N_val - 3 * r, spf) and math.gcd(N_val - 3 * r, N_val) == 1
        ]
        return out if limit_cnt is None else out[:limit_cnt]

    N8192 = 8192
    D8192 = [q for q in range(N8192 // 2, N8192) if is_p[q] and is_p[N8192 - q]]
    K8192 = len(D8192)
    check(K8192 == 76, f"expected K0=76 at N=8192, got {K8192}")
    C8192 = select_thm2f_c_family(N8192, math.isqrt(N8192) + 1, N8192 // 6, K8192)
    check(len(C8192) == 76 and min(spf[c] for c in C8192) == 7, "N=8192 witness pool mismatch")
    check(e_delta_exact(3, N8192, D8192, C8192) == Fraction(-76), "E(3) != -76 at N=8192")
    check(e_delta_exact(5, N8192, D8192, C8192) == 0, "E(5) != 0 at N=8192")
    for d_sm in (9, 15, 25, 27, 45, 75, 125, 225, 3375):
        check(e_delta_exact(d_sm, N8192, D8192, C8192) == 0, f"5-smooth composite E({d_sm}) != 0")
    stop8192 = math.isqrt(N8192 // 2)
    ps8192 = [p for p in primes if 5 < p <= stop8192 and N8192 % p != 0]
    for q_hi in ps8192:
        check(all((N8192 - c) % q_hi != 0 for c in C8192), f"N=8192 unexpected H_C({q_hi}) > 0")
    lhs8192 = sum((-e_delta_exact(q, N8192, D8192, C8192) for q in ps8192), Fraction(0))
    rhs8192 = K8192 - sum(1 for p in primes if p <= stop8192)
    check(rhs8192 == 58 and abs(float(lhs8192) - 5.222740184603003) < 1e-12 and lhs8192 < rhs8192,
          f"N=8192 Thm 2F LHS mismatch: {float(lhs8192)} vs {rhs8192}")
    # Relative check at N = 8192: |LHS|/K0 <= 5/(7-1) + pi(64)/76 (using alpha=1/5 -> omega<=5, min spf=7)
    pi64 = sum(1 for p in primes if p <= stop8192)
    check(abs(float(lhs8192)) / K8192 <= 5.0 / (7.0 - 1.0) + pi64 / K8192, "M5 relative bound at 8192 failed")

    # 5C-M4. Batch-4 M4: Exact E(3)=1_{N-3 prime}-K0, E(5)=1_{N-5 prime}; N=10082 (2 mod 15) vs N=10058 (8 mod 15)
    # Witness 1: N = 10082 == 2 mod 15 has 10079 prime => E(3) = 1 - K0 (counterexample to 2 mod 15!)
    N10082 = 10082
    check(N10082 % 15 == 2 and is_p[N10082 - 3] and not is_p[N10082 - 5], "M4 N=10082 setup failed")
    D10082 = [q for q in range(N10082 // 2, N10082) if is_p[q] and is_p[N10082 - q]]
    K10082 = len(D10082)
    C10082 = select_thm2f_c_family(N10082, math.isqrt(N10082) + 1, N10082 // 6, K10082)
    check(len(C10082) == K10082 == 99, f"M4 N=10082 pool mismatch: {len(C10082)}, {K10082}")
    check(e_delta_exact(3, N10082, D10082, C10082) == Fraction(1 - K10082), "M4 N=10082 E(3) != 1-K0")
    check(e_delta_exact(5, N10082, D10082, C10082) == 0, "M4 N=10082 E(5) != 0")
    for d_sm in (9, 15, 25, 45, 75, 225):
        check(e_delta_exact(d_sm, N10082, D10082, C10082) == 0, f"M4 N=10082 comp E({d_sm}) != 0")

    # Witness 2: N == 8 mod 15 (sum of two primes == 4 mod 15) => 5 | (N-3) AND 3 | (N-5) unconditionally!
    # Concrete instance N = 10058 = 19 + 10039 (both primes == 4 mod 15):
    N10058 = 10058
    check(N10058 == 19 + 10039 and is_p[19] and is_p[10039] and 19 % 15 == 4 and 10039 % 15 == 4,
          "M4 4+4=8 mod 15 summand check failed")
    check(N10058 % 15 == 8 and (N10058 - 3) % 5 == 0 and (N10058 - 5) % 3 == 0, "M4 8 mod 15 divisibility failed")
    D10058 = [q for q in range(N10058 // 2, N10058) if is_p[q] and is_p[N10058 - q]]
    K10058 = len(D10058)
    C10058 = select_thm2f_c_family(N10058, math.isqrt(N10058) + 1, N10058 // 6, K10058)
    check(len(C10058) == K10058 == 99, f"M4 N=10058 pool mismatch: {len(C10058)}, {K10058}")
    # Integration polish: separate finite r > sqrt(N) witness from asymptotic (N/12, N/6) window at N = 10058
    r_chosen_10058 = [(N10058 - c) // 3 for c in C10058]
    in_asymp_chosen_10058 = sum(1 for r in r_chosen_10058 if N10058 / 12.0 < r < N10058 / 6.0)
    in_asymp_all_10058 = len(select_thm2f_c_family(N10058, N10058 // 12 + 1, (N10058 - 1) // 6))
    check(in_asymp_chosen_10058 == 47 and in_asymp_all_10058 == 57,
          f"N=10058 (N/12,N/6) count mismatch: {in_asymp_chosen_10058}, {in_asymp_all_10058}")
    check(e_delta_exact(3, N10058, D10058, C10058) == Fraction(-K10058), "M4 N=10058 E(3) != -K0")
    check(e_delta_exact(5, N10058, D10058, C10058) == 0, "M4 N=10058 E(5) != 0")
    for d_sm in (9, 15, 25, 45, 75, 225):
        check(e_delta_exact(d_sm, N10058, D10058, C10058) == 0, f"M4 N=10058 comp E({d_sm}) != 0")
    stop10058 = math.isqrt(N10058 // 2)
    ps10058 = [p for p in primes if 5 < p <= stop10058 and N10058 % p != 0]
    for q_hi in ps10058:
        check(all((N10058 - c) % q_hi != 0 for c in C10058), f"N=10058 unexpected H_C({q_hi}) > 0")
    lhs10058 = sum((-e_delta_exact(q, N10058, D10058, C10058) for q in ps10058), Fraction(0))
    rhs10058 = K10058 - sum(1 for p in primes if p <= stop10058)
    check(lhs10058 < rhs10058 and abs(float(lhs10058)) / K10058 <= 5.0 / 6.0 + sum(1 for p in primes if p <= stop10058) / K10058,
          f"M4/M5 N=10058 high-prime check failed: {float(lhs10058)} vs {rhs10058}")
    # Also verify congruence rule across all N = p + q with p, q == 4 mod 15 (p, q > 4):
    p4_sample = [p for p in primes[:200] if p % 15 == 4]
    for p_a in p4_sample[:10]:
        for p_b in p4_sample[:10]:
            nn = p_a + p_b
            check(nn % 15 == 8 and (nn - 3) % 5 == 0 and (nn - 5) % 3 == 0 and not is_p[nn - 3] and not is_p[nn - 5],
                  f"M4 8 mod 15 exception check failed at {nn}")

    # 5D. CATCH-9, m3, m5: Outward pure-Fraction bound > 8.48 (strictly < 8.49) + 1st & 2nd moments of S(N)
    # Exact pure-Fraction check: (50*log(3) - 4)/6 = (100*(log(3)/2) - 4)/6 > 8.48 (and < 8.49)!
    asymp_lo_frac = (100 * c2_iv[0] - 4) / 6
    asymp_hi_frac = (100 * c2_iv[1] - 4) / 6
    check(Fraction(848, 100) < asymp_lo_frac <= asymp_hi_frac < Fraction(849, 100),
          f"m5 pure-Fraction enclosure failed: {float(asymp_lo_frac)}, {float(asymp_hi_frac)}")
    asymp_lb = (0.5 * math.log(3.0) / 0.01 - 4.0) / 6.0
    check(8.48 < asymp_lb < 8.49, f"m5 asymptotic constant check: {asymp_lb}")
    # Analytical 1st-moment divisor identity <= 4*X (exact!) & 2nd-moment Cauchy product (m3):
    # Finite sample below uses floating-point C2_TWIN (m5 caveat).
    X_chk = 10000
    s_sum = 0.0
    s2_sum = 0.0
    for n in range(2, 4 * X_chk + 1, 2):
        sn = singular_series(n, spf)
        s_sum += sn
        s2_sum += sn * sn
    check(3.9 * X_chk < s_sum < 4.0 * X_chk, f"singular series 1st moment {s_sum} outside (3.9X, 4.0X)")
    # Partial Euler product up to 200000 (< full infinite product by < 1.1e-5) using float C2_TWIN:
    prod_2nd = 1.0
    for p in primes:
        if p > 2:
            prod_2nd *= 1.0 + (((p - 1.0) / (p - 2.0)) ** 2 - 1.0) / p
    s2_ub_partial = 8.0 * C2_TWIN * C2_TWIN * prod_2nd
    check(s2_sum / X_chk < s2_ub_partial < 9.3, f"m3 2nd moment bound failed: {s2_sum/X_chk} vs {s2_ub_partial}")

    print(f"  CATCH-8 (drop gcd): N=384 (z=2, K0=19): LHS={float(lhs384):.2f} ({lhs384}) < RHS={rhs384}.")
    print(f"  Thm 2F (N=8192, M5 rel): all 5-sm comp E=0, E(3)=-76, LHS~={float(lhs8192):.5f}<58 (LHS/K0~={float(lhs8192)/K8192:.5f}).")
    print(f"  M4 (finite r>sqrt(N)): N=10082 (2 mod 15, 10079 prime) -> E(3)={1-K10082}=1-K0; "
          f"N=10058 (8 mod 15, 47/99 & 57 tot in (N/12,N/6)) -> E(3)={-K10058}=-K0, E(5)=0, LHS~={float(lhs10058):.5f}<{rhs10058}.")
    print(f"  m3, m5 & B12-T2-6: (50 log 3-4)/6 ~= {asymp_lb:.5f} > 8.48 (exact Frac, <8.49); "
          f"float-C2 sample: sum S(N)/X~={s_sum/X_chk:.5f}<4, sum S(N)^2/X~={s2_sum/X_chk:.5f}<{s2_ub_partial:.5f} (partial prod).")
    print("[Suite 5 PASS]\n", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    primes, spf, is_p = linear_sieve(200000)
    c2_iv = suite1_enclosures_and_joint_hl_roots()
    suite2_capacity_and_edge_cases(primes, spf, is_p)
    suite3_thm2a_upstream_replay_and_head_to_head(primes, spf, is_p)
    suite4_lemma21_and_stratified_matching(primes, spf, is_p)
    suite5_thm2e_and_thm2f_refutation(primes, spf, is_p, c2_iv)
    dt = time.perf_counter() - t0
    print(f"ALL 5 W11-1 v5 SUITES PASSED ({ASSERT_COUNT} dynamic assertions) in {dt:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
