#!/usr/bin/env python3
"""SV-75 finite checks.

Verify polygon areas, selected boundary probes, numerical transforms, CRT
examples, the three-factor Jam certificate and both midpoint grids. These
tests neither prove spectral estimates nor validate HB coefficient transfers.
"""
from fractions import Fraction as F
from pathlib import Path
import cmath
import math
import random
import runpy

GEOMETRY = Path(__file__).resolve().parents[2] / 'certificates' / 'finite' / 'geometry'
GRID = runpy.run_path(str(GEOMETRY / 'grid.py'))
b4_afe_exact = GRID['b4_afe_exact']
smooth_kuz_hecke4_d_intervals = GRID['smooth_kuz_hecke4_d_intervals']
prop52_all_ok = GRID['prop52_all_ok']


# =============================================================================
# SHARED EXACT RATIONAL GEOMETRY & COMPLEX UTILITIES
# =============================================================================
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


def bessel_j_series(nu: complex, x: float) -> complex:
    hx = 0.5 * x
    nq = -(hx * hx)
    term = (hx ** nu) / cgamma(nu + 1.0)
    tot = term
    for k in range(1, 130):
        term *= nq / (k * (nu + k))
        tot += term
        if k > 10 and abs(term) < 1e-16 * max(1.0, abs(tot)):
            break
    return tot


def feasible_2d(ineqs):
    """Exact 2D Fourier-Motzkin for a*x + b*y <= c. Returns (ok, (x, y))."""
    pos, neg, zero = [], [], []
    for a, b, c in ineqs:
        if b > 0:
            pos.append((a / b, c / b))
        elif b < 0:
            neg.append((a / (-b), c / (-b)))
        else:
            zero.append((a, c))
    x_ineqs = list(zero)
    for ap, cp in pos:
        for an, cn in neg:
            x_ineqs.append((ap + an, cp + cn))
    lo, hi = None, None
    for a, c in x_ineqs:
        if a > 0:
            v = c / a
            hi = v if hi is None else min(hi, v)
        elif a < 0:
            v = c / a
            lo = v if lo is None else max(lo, v)
        elif c < 0:
            return False, None
    if lo is not None and hi is not None and lo > hi:
        return False, None
    if lo is not None and hi is not None:
        xv = (lo + hi) / 2
    elif lo is not None:
        xv = lo
    elif hi is not None:
        xv = hi
    else:
        xv = F(0)
    ylo, yhi = None, None
    for a, b, c in ineqs:
        rem = c - a * xv
        if b > 0:
            v = rem / b
            yhi = v if yhi is None else min(yhi, v)
        elif b < 0:
            v = rem / b
            ylo = v if ylo is None else max(ylo, v)
    if ylo is not None and yhi is not None and ylo > yhi:
        return False, None
    yv = (ylo + yhi) / 2 if (ylo is not None and yhi is not None) else (ylo if ylo is not None else (yhi if yhi is not None else F(0)))
    return True, (xv, yv)


# =============================================================================
# SUITE 1: EXACT 3-SEGMENT KEY C POLYGON Z_5^{AFE} (8459/7616, 249/224, 505/448)
# =============================================================================
def check_t1xt2_exact(a, b, b4_b, h, b7_ok):
    da_t1 = max(F(0), 1 - F(3, 2) * b)
    if da_t1 > h or b < 2 * b4_b:
        return False
    base_12 = [
        (F(-1), F(0), -da_t1), (F(1), F(0), h),
        (F(0), F(-1), F(0)), (F(0), F(1), min(h, b - 2 * b4_b)),
    ]
    if b7_ok:
        base_12.append((F(1), F(1), h))
    m_a_t1 = [
        [(F(0), F(-3), 7 * a - 4)],
        [(F(-1), F(-2), 3 * a - 2)],
        [(F(1), F(-1), 4 * a - 2), (F(1), F(-2), 4 * a - 2)],
        [(F(-1), F(-1), 3 * a - 2)],
    ]
    t3split_fail_da = [
        [(F(1), F(-1), 4 * a - 2 - h)],
        [(F(1), F(-2), 3 * a - 2)],
        [(F(1), F(-1), F(3, 2) * a + h - 1)],
        [(F(-1), F(-2), 3 * a + 2 * h - 2)],
    ]
    di12_fail = [
        [(F(-1), F(-1, 2), b / 2 - F(25, 64))],
        [(F(-25, 16), F(-43, 64), F(71, 64) * b - 1)],
        [(F(0), F(-1, 2), 2 * a + b / 2 - 2)],
    ]
    if b4_b >= F(1, 4):
        sm_fail = [
            [(F(-1), F(3, 2), F(3, 2) * b - F(57, 64))],
            [(F(1), F(0), a - F(1, 2)), (F(1), F(3, 2), 2 * a + F(3, 2) * b - F(121, 64))],
        ]
    else:
        sm_fail = [[]]
    for mi in m_a_t1:
        for tsf in t3split_fail_da:
            for df in di12_fail:
                for sf in sm_fail:
                    ok, _ = feasible_2d(base_12 + mi + tsf + df + sf)
                    if ok:
                        return True
    return False


def exact_r6_survived(a, b):
    h = a + b - 1
    if not (a + b / 2 < 1 and b + a / 2 < 1):
        return True
    b4_a = b4_afe_exact(a, b)
    b4_b = b4_afe_exact(b, a)
    if not (2 * h < b4_a and 2 * h < b4_b and 3 * b4_a > a and 3 * b4_b > b):
        return True
    b7_ok = (2 * a + 3 * b < F(185, 64) and 3 * a + 2 * b < F(185, 64))
    da_t1 = max(F(0), 1 - F(3, 2) * b)
    db_t1 = max(F(0), 1 - F(3, 2) * a)
    if da_t1 <= h and db_t1 <= h and (not b7_ok or da_t1 + db_t1 <= h):
        if not (2 * h < F(25, 32) and 2 * h + F(7, 16) * b < 1 and 2 * b + h < 2):
            return True
    if check_t1xt2_exact(a, b, b4_b, h, b7_ok) or check_t1xt2_exact(b, a, b4_a, h, b7_ok):
        return True
    if a >= 2 * b4_a and b >= 2 * b4_b:
        def side_modes(s_a, s_b, b4, swap=False):
            lo_list = [(F(0), F(0), b4), (F(-1), F(0), 1 - F(3, 2) * s_b)]
            hi_list = [(F(-1, 2), F(0), s_a / 2)]
            raw = [
                ([], [], [(F(0), F(-3), 7 * s_a - 4)]),
                ([(F(0), F(-2), 2 - 3 * s_a)], [], []),
                ([(F(-1), F(-2), 2 - 3 * s_a)], [(F(0), F(1), 4 * s_a - 2)], []),
                ([], [(F(-1), F(1), 4 * s_a - 2), (F(0), F(2), 4 * s_a - 2)], []),
                ([(F(-1), F(-1), 2 - 3 * s_a)], [(F(0), F(2), 4 * s_a - 2)], []),
            ]
            out = []
            for add_lo, add_hi, ex in raw:
                ineqs = list(ex)
                for lx, ly, l0 in lo_list + add_lo:
                    for hx, hy, h0 in hi_list + add_hi:
                        ineqs.append((lx - hx, ly - hy, h0 - l0))
                if swap:
                    ineqs = [(cy, cx, r) for (cx, cy, r) in ineqs]
                out.append(ineqs)
            return out
        base = [
            (F(-1), F(0), F(0)), (F(1), F(0), min(h, a - 2 * b4_a)),
            (F(0), F(-1), F(0)), (F(0), F(1), min(h, b - 2 * b4_b)),
        ]
        if b7_ok:
            base.append((F(1), F(1), h))
        for ia in side_modes(a, b, b4_a, False):
            for ib in side_modes(b, a, b4_b, True):
                ok, _ = feasible_2d(base + ia + ib)
                if ok:
                    return True
    return False


def suite1_exact_keyc_z5_afe():
    print("[1/5] Key C 3-segment exact continuous polygon Z_5^{AFE} (8459/7616, 249/224, 505/448)...")
    V0 = (F(1, 2), F(281, 448))
    V1 = (F(57, 112), F(277, 448))
    V2 = (F(1039, 1904), F(4303, 7616))
    V3 = (F(249, 448), F(249, 448))
    assert V0[0] + V0[1] == F(505, 448) > F(9, 8)
    assert V2[0] + V2[1] == F(8459, 7616) > F(13, 12) > F(1101, 1072)
    assert V3[0] + V3[1] == F(249, 224) > F(10, 9)
    assert 29 * V2[0] + 20 * V2[1] == F(217, 8) and 10 * V2[0] + 11 * V2[1] == F(747, 64)
    eps = F(1, 10**7)
    segs = [
        (V0, V1, lambda x: F(505, 448) - x),
        (V1, V2, lambda x: (F(217, 8) - 29 * x) / 20),
        (V2, V3, lambda x: (F(747, 64) - 10 * x) / 11),
    ]
    checked = 0
    for p1, p2, fn in segs:
        for j in range(1, 21):
            x = p1[0] + (p2[0] - p1[0]) * F(j, 21)
            y = fn(x)
            assert not exact_r6_survived(x, y - eps)
            assert exact_r6_survived(x, y + eps)
            checked += 1
    trap = lambda x1, x2, y1, y2: (x2 - x1) * (y1 + y2) / 2
    extra = (
        trap(V0[0], V1[0], V0[1] - V0[0], V1[1] - V1[0])
        + trap(V1[0], V2[0], V1[1] - V1[0], V2[1] - V2[0])
        + trap(V2[0], V3[0], V2[1] - V2[0], V3[1] - V3[0])
    )
    area_afe = (F(3, 8) + extra) / F(1, 2)
    assert area_afe == F(2582991, 3411968)
    print(f"  PASS ({checked}/60 tight +/-1e-7 FM checks; Wall=505/448, Unif=8459/7616, Diag=249/224, Area={area_afe}={float(area_afe)*100:.6f}%)")
    return area_afe


def suite2_hostile_patches_mellin_barnes_oldforms_smoothmod():
    print("[2/5] Numerical checks: Mellin-Barnes Kuznetsov (<1e-8), input exponents, d_v=7 CRT, SmoothMod...")
    # Patch 1A: sampled Mellin-Barnes at sigma = 1/3 for tempered r=0.7 & exceptional r=i*7/64
    for r_param in (0.7 + 0j, 1j * (7.0 / 64.0)):
        # Direct integral: int_0^inf ((J_{2ir}(x)-J_{-2ir}(x))/(2i sinh(pi r))) exp(-3(log x)^2) dx/x
        Nu = 260
        u_lo, u_hi = -3.0, 2.45
        du = (u_hi - u_lo) / Nu
        direct_int = 0j
        denom = 2j * cmath.sinh(math.pi * r_param)
        for i in range(Nu + 1):
            u = u_lo + i * du
            wt = 0.5 if i in (0, Nu) else 1.0
            x = math.exp(u)
            kval = (bessel_j_series(2j * r_param, x) - bessel_j_series(-2j * r_param, x)) / denom
            direct_int += wt * kval * math.exp(-3.0 * u * u) * du
        sigma = 1.0 / 3.0
        Nt = 1200
        T = 20.0
        dt = 2.0 * T / Nt
        mb_int = 0j
        for i in range(Nt + 1):
            tau = -T + i * dt
            wt = 0.5 if i in (0, Nt) else 1.0
            w = complex(sigma, tau)
            kern = -(2.0 ** (w - 1.0) / math.pi) * cmath.cos(0.5 * math.pi * w) * cgamma(0.5 * w + 1j * r_param) * cgamma(0.5 * w - 1j * r_param)
            psi_tilde = math.sqrt(math.pi / 3.0) * cmath.exp(w * w / 12.0)
            mb_int += wt * kern * psi_tilde
        mb_int = mb_int * dt / (2.0 * math.pi)
        error = abs(direct_int - mb_int)
        assert error < 1e-8
        print(f"  sampled MB discrepancy at r={r_param}: {error:.5e}")

    # Patch 1B & 2B: Check supplied exponent lists only; no oldform derivation.
    # B4/B7-AFE (8 exponents)
    r1_b4 = (F(-1, 4), F(-41, 64), F(-41, 64), F(-1, 4), F(-1, 4), F(-41, 64), F(-41, 64), F(-1, 4))
    r2_b4 = (F(-1, 4), F(-25, 64), F(-41, 64), F(0), F(0), F(-41, 64), F(-25, 64), F(-1, 4))
    assert max(r1_b4) == F(-1, 4) and max(r2_b4) == F(0)
    # SmoothMod-Disp-Hecke4 with e2_tilde | k (||a^(e2)||_2 <= e2^{-1/2} K^{1/2}) kills c_r=+1/4 blowup
    r2_sm_raw_cr = F(1, 4)
    r2_sm_patched_cr = r2_sm_raw_cr - F(1, 4)
    assert r2_sm_raw_cr > 0 and r2_sm_patched_cr == 0

    # Patch 2S: d_v = 7 CRT factorization showing genuine q22^2 mod 7 dependence
    dv, v1p, v2p, q1, k_val, Nr, j_val = 7, 11, 5, 1, 3, 5, 2
    ellp = (v1p - v2p) // q1
    s_dv_vals = set()
    for q22 in (2, 3, 13):
        M_tot = dv * v1p * q22
        lhs = 0j
        for q21 in range(1, M_tot):
            if math.gcd(q21, M_tot) != 1:
                continue
            # Phase from exact BFI reciprocity: -k*Nr*ellp*inv(dv*v2p)/(v1p*q22*q21)? Check direct CRT product:
            # Direct Kloosterman sum S(A, j; M_tot) with A = -k*Nr*ellp*inv(dv^2*v2p) mod v1p*q22 and k*Nr*inv(q1) mod dv
            inv_q21 = pow(q21, -1, M_tot)
            # Build exact residue A_tot mod M_tot via CRT
            a1 = (-k_val * Nr * ellp * pow(dv * dv * v2p, -1, v1p * q22)) % (v1p * q22)
            a2 = (k_val * Nr * pow(q1, -1, dv)) % dv
            # Solve A_tot == a1 mod (v1p*q22), A_tot == a2 mod dv
            t_crt = ((a2 - a1) * pow(v1p * q22, -1, dv)) % dv
            A_tot = a1 + v1p * q22 * t_crt
            lhs += cmath.exp(2j * math.pi * (A_tot * inv_q21 + j_val * q21) / M_tot)
        # CRT product: S(a1 * inv(dv), j*inv(dv); v1p*q22) * S(a2 * inv(v1p*q22), j*inv(v1p*q22); dv)
        # Equivalent to S(a1, j*inv(dv^2)?): standard twisted multiplicativity S(A, B; m1*m2) = S(A*inv(m2), B*inv(m2); m1) * S(A*inv(m1), B*inv(m1); m2)
        m1, m2 = v1p * q22, dv
        s1 = sum(cmath.exp(2j * math.pi * (a1 * pow(m2, -1, m1) * pow(x, -1, m1) + j_val * pow(m2, -1, m1) * x) / m1)
                 for x in range(1, m1) if math.gcd(x, m1) == 1)
        s2 = sum(cmath.exp(2j * math.pi * (a2 * pow(m1, -1, m2) * pow(x, -1, m2) + j_val * pow(m1, -1, m2) * x) / m2)
                 for x in range(1, m2) if math.gcd(x, m2) == 1)
        assert abs(lhs - s1 * s2) < 1e-8
        s_dv_vals.add(round(s2.real, 5))
    assert len(s_dv_vals) == 3  # 3 distinct values across q22 in {2,3,6} mod 7.

    # 1,764 exact pointwise interval checks for SmoothMod-Disp-Hecke4
    tested = 0
    for p_fix in (F(1, 16), F(3, 16), F(5, 16)):
        for p_split in (F(5, 16), F(7, 16), F(9, 16)):
            for v in (F(3, 16), F(1, 4), F(5, 16), F(3, 8)):
                ivs = smooth_kuz_hecke4_d_intervals(p_fix, p_split, v)
                for k in range(1, 50):
                    d = p_split * F(k, 50)
                    in_iv = any(l < d < r for (l, r) in ivs)
                    q1v, q2v = p_fix + d, p_split - d
                    if q1v >= v or q2v <= 0:
                        direct = False
                    elif q1v + 2 * q2v + v < 1:
                        direct = True
                    else:
                        e_old = F(7, 64) + max(F(0), q2v - F(1, 2))
                        e_424 = F(7, 128) + max(F(0), F(1, 8) - v / 2) + max(F(0), q2v - F(1, 2))
                        e_244 = max(F(0), F(1, 4) - v) + max(F(0), q2v + v / 2 - F(1, 2))
                        direct = (3 * v + q1v + 2 * min(e_old, e_424, e_244) < 1)
                    assert in_iv == direct
                    tested += 1
    assert tested == 1764
    print(f"  PASS (Mellin-Barnes r=0.7 & r=i*7/64 <1e-8; supplied exponents <=0; d_v=7 3 values {sorted(s_dv_vals)}; {tested} SmoothMod checks)")


def prime_rad(n):
    rad, d, x = 1, 2, n
    while d * d <= x:
        if x % d == 0:
            rad *= d
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        rad *= x
    return rad


def suite3_z5_jam_smdi12_and_combined_area(area_afe):
    print("[3/5] Z_5^{Jam} corner, SM-DI12 Patch B1/B3, 6D three-factor margin 1/24 & combined area...")
    # Patch B1: Unified (q_asym, g_tilde_1, g_tilde_2)-CRT on counterexample + 200 h1!=h2 tuples
    rng = random.Random(2026122575)
    test_cases = [(1, 2, 4, 5, 7, 11, 9, 1)]
    while len(test_cases) < 201:
        da = rng.choice([1, 2, 3, 5, 6])
        h1 = rng.choice([1, 2, 3, 4, 6])
        h2 = rng.choice([1, 2, 3, 4, 6])
        if h1 == h2:
            continue
        r1 = rng.choice([5, 7, 11, 13, 17])
        r2 = rng.choice([5, 7, 11, 13, 17])
        if r1 == r2 or math.gcd(r1, da * h1 * h2) > 1 or math.gcd(r2, da * h1 * h2) > 1:
            continue
        g_dh = math.gcd(da * h1, da * h2)
        n1 = rng.randint(2, 40)
        n2 = n1 + g_dh * rng.randint(1, 8)
        if math.gcd(n1, da * h1 * r1) > 1 or math.gcd(n2, da * h2 * r2) > 1:
            continue
        test_cases.append((da, h1, h2, r1, r2, n1, n2, rng.choice([1, 5, 11])))
    for da, h1, h2, r1, r2, n1, n2, Nr in test_cases:
        L = math.lcm(da * h1, da * h2)
        M = L * r1 * r2
        # Solve m0*n1 == Nr mod (da*h1*r1) and m0*n2 == Nr mod (da*h2*r2)
        m1 = (Nr * pow(n1, -1, da * h1 * r1)) % (da * h1 * r1)
        m2 = (Nr * pow(n2, -1, da * h2 * r2)) % (da * h2 * r2)
        g_mod = math.gcd(da * h1 * r1, da * h2 * r2)
        assert (m2 - m1) % g_mod == 0
        k_crt = (((m2 - m1) // g_mod) * pow((da * h1 * r1) // g_mod, -1, (da * h2 * r2) // g_mod)) % ((da * h2 * r2) // g_mod)
        m0 = (m1 + (da * h1 * r1) * k_crt) % M
        # Unified Patch B1 factorization
        q_asym = 1
        tmp = L
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                pe = 1
                while tmp % p == 0:
                    tmp //= p
                    pe *= p
                if (h1 * h2) % p == 0:
                    q_asym *= pe
            p += 1
        if tmp > 1 and (h1 * h2) % tmp == 0:
            q_asym *= tmp
        q_sym = L // q_asym
        assert (n1 - n2) % q_sym == 0
        rad_base = prime_rad(math.gcd(n1, n2) * q_asym)
        def split_smooth(x, rad):
            g, y = 1, x
            for q in range(2, rad + 1):
                if rad % q == 0:
                    while y % q == 0:
                        y //= q
                        g *= q
            return g, y
        gt1, nt1 = split_smooth(n1, rad_base)
        gt2, nt2 = split_smooth(n2, rad_base)
        g_act = math.gcd(gt1, gt2)
        Q_small = q_asym * gt1
        q_star = (gt1 * gt2) // g_act
        f_til = (n1 - n2) // (q_sym * g_act)
        m_asym = m0 % q_asym
        lhs = F(m0, M)
        rhs = (
            F((m_asym * n1 - Nr) * pow(nt1 * q_sym * r1 * r2, -1, Q_small), Q_small)
            + F(Nr * f_til * pow(q_asym * q_star * nt2 * r1, -1, nt1 * r2), nt1 * r2)
            + F(Nr, n1 * M)
        )
        assert (lhs - rhs).denominator == 1

    # Patch B3: True Term B - Term A == (2/3)*(1/2 - y1) >= 0 across Regime II
    for a_v, da_v in [(F(1, 2), F(0)), (F(105, 208), F(1, 100)), (F(51, 100), F(1, 100))]:
        y1 = a_v - da_v
        term_a = F(25, 96) - da_v / 3
        term_b = F(19, 32) - F(2, 3) * a_v + da_v / 3
        assert term_b - term_a == F(2, 3) * (F(1, 2) - y1) >= 0

    assert len(test_cases) == 201
    runpy.run_path(str(GEOMETRY / 'jam.py'))['check']()

    # Disjointness & combined Key C area:
    area_jam = F(1, 26624)
    assert F(127, 128) > F(281, 448)  # strictly disjoint from Z_5^{AFE}
    combined = area_afe + area_jam
    assert combined == F(33580549, 44355584)
    sv74_ex = F(849491, 1132032) - F(3, 4)
    comb_ex = combined - F(3, 4)
    print(f"  PASS (201 CRT samples, three B3 examples, 6D three-factor margin >=1/24; Combined Area={combined}={float(combined)*100:.6f}% [{float(comb_ex/sv74_ex):.2f}x SV-74 excess])")


def suite4_t_gamma_and_aie_zero_gl2():
    print("[4/5] Literal beta=1 T_{<=gamma} (153/256) & Zero-GL_2 AIE (20/19, Z_{2A}-corrected)...")
    # Adaptive-greedy Prop 5.2 across 500 interior (a, u, d) samples
    rng = random.Random(202612254)
    checked = 0
    for _ in range(500):
        a = F(1, 2) + F(rng.randint(1, 999), 1000) * (F(153, 256) - F(1, 2))
        delta = F(153, 256) - a
        gamma = F(4, 5) * delta - F(1, 10000)
        if gamma <= 0:
            continue
        u = F(rng.randint(1, 333), 1000)
        d = F(rng.randint(1, 999), 1000) * min(gamma, u)
        A = u - d
        B_lo = max(F(0), 2 * a + 2 * d - 1)
        B_hi = min(a - A - F(1, 10**6), (F(57, 32) - 2 * a - d) / 3)
        assert B_hi - B_lo > gamma
        B = (B_lo + B_hi) / 2
        C = a - A - B
        assert prop52_all_ok(u, A, B, C)
        checked += 1
    assert 0 < checked <= 500
    print(f"  feasible exponent checks: {checked}/500 draws")
    slab_area = 1 - (1 - F(153, 256)) ** 2
    assert slab_area == F(54927, 65536)
    assert 1 - F(3, 2) * F(153, 256) == F(53, 512) > 0  # 1-line trivial 2D Poisson+Weil margin!

    # AIE Theorem A p-adic L = M0*B0 energy check (ell=3, U=6) & Theorem B all 25 (k,l) g-powers
    for u1 in range(4, 9):
        for u2 in range(u1, 9):
            for u3 in range(u2, 9):
                L = math.lcm(u1, u2, u3)
                # Compute M0, B0 prime by prime
                M0, B0 = 1, 1
                for p in (2, 3, 5, 7):
                    vs = sorted([0 if x % p else (1 if x % (p * p) else (2 if x % (p ** 3) else 3)) for x in (u1, u2, u3)], reverse=True)
                    M0 *= p ** vs[1]
                    B0 *= p ** (vs[0] - vs[1])
                assert L == M0 * B0
                q0 = (F(1, u1) + F(1, u2) + F(1, u3)).denominator
                assert q0 % B0 == 0 and (u1 * u2 * u3) % (M0 * M0 * B0) == 0
    for k in range(1, 6):
        for l in range(1, 6):
            g_pows = [-(1 + F(1, 2 * k * l)), F(-1), F(-1), -(1 - F(1, 2 * k * l))]
            assert max(g_pows) <= F(-1, 2)

    # Zero-GL_2 AIE exact areas (including referee 3-split K=2 HB triangle: geom 1/132192 => 1/66096 of T!)
    area_aie_grh = F(457, 608) + F(1, 132192) / F(1, 2)
    assert area_aie_grh == F(1887905, 2511648)
    # Exact area with the no-GRH baseline Z_0 U Z_{2A} U Z_{AIE}* (reproducing Patch C1: 244783/405080 = 60.42831%):
    # Z_0 U Z_{2A} upper boundary on [0, 1/2]: b=1-a/2 on [0,2/5], b=2-3a on [2/5,1/2] -> area_T = 3/5
    # Z_{AIE}* protrudes beyond Z_0 U Z_{2A} on [4/9, 10/19]:
    #   V2=(4/9,2/3) [on Z_{2A}: 3a+b=2], V3=(6/13,8/13), V4=(20/41,24/41), V5=(1/2,9/16), V6=(10/19,10/19)
    #   Z_{2A} meets diagonal at (1/2, 1/2), so extra beyond Z_0 U Z_{2A} is:
    #   on [4/9, 6/13]: b_AIE == 2-3a == b_{2A} (0 extra!);
    #   on [6/13, 20/41]: b_AIE=(8-8a)/7 vs b_{2A}=2-3a;
    #   on [20/41, 1/2]: b_AIE=(12-15a)/8 vs b_{2A}=2-3a;
    #   on [1/2, 10/19]: b_AIE=(10-11a)/8 vs b=a.
    trap = lambda x1, x2, y1, y2: (x2 - x1) * (y1 + y2) / 2
    ex1 = trap(F(6, 13), F(20, 41), F(0), F(24, 41) - (2 - 3 * F(20, 41)))
    ex2 = trap(F(20, 41), F(1, 2), F(24, 41) - (2 - 3 * F(20, 41)), F(9, 16) - F(1, 2))
    ex3 = trap(F(1, 2), F(10, 19), F(9, 16) - F(1, 2), F(0))
    uncond_aie = F(3, 5) + (ex1 + ex2 + ex3) / F(1, 2)
    assert uncond_aie == F(244783, 405080)
    print(f"  PASS (T_{{<=gamma}} slab={slab_area}={float(slab_area)*100:.4f}%, 2D-Weil +53/512; AIE model with GRH-area={area_aie_grh}={float(area_aie_grh)*100:.6f}%, area without GRH input={uncond_aie}={float(uncond_aie)*100:.5f}%)")


def suite5_grids():
    print("[5/5] Exact S22 midpoint grids; W8 pooled for historical comparison only")
    GRID['check']()


if __name__ == "__main__":
    area_afe = suite1_exact_keyc_z5_afe()
    suite2_hostile_patches_mellin_barnes_oldforms_smoothmod()
    suite3_z5_jam_smdi12_and_combined_area(area_afe)
    suite4_t_gamma_and_aie_zero_gl2()
    suite5_grids()
    print("\nSV-75: 5 finite suites passed. Analytic hypotheses remain separate.")
