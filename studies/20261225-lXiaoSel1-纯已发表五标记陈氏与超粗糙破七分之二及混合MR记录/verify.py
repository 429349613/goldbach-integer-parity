#!/usr/bin/env python3
"""SV-87. Finite checks, diagnostics and arithmetic from stated inputs.

The L6 levels, the 2K, L and J data, and the analytic transfers are not
derived by this program. The integer quadrature lives in the public
Chen certificates. No assertion here proves binary Goldbach.
"""

from __future__ import annotations

import cmath
from fractions import Fraction as Q
import math
import random
import sys
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

CERT = Path(__file__).resolve().parents[2] / "certificates" / "finite" / "chen"
OUTWARD_LOG: list[tuple[str, str, str]] = []

GAMMA = 0.5772156649015328606
E_GAMMA = math.exp(GAMMA)


# =============================================================================
# SHARED EXACT ARITHMETIC, OUTWARD ROUNDING, & NUMBER-THEORY HELPERS
# =============================================================================
def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def fmt_ceil_checked(q: Q, digits: int, label: str) -> str:
    p = 10 ** digits
    n = ceil_div(q.numerator * p, q.denominator)
    q_s = Q(n, p)
    assert q <= q_s and q_s - q < Q(1, p), f"OUTWARD CEIL FAIL [{label}]"
    s = f"{n // p}.{n % p:0{digits}d}"
    OUTWARD_LOG.append((label, "<=", s))
    return s


def fmt_floor_checked(q: Q, digits: int, label: str) -> str:
    p = 10 ** digits
    n = (q.numerator * p) // q.denominator
    q_s = Q(n, p)
    assert q >= q_s and q - q_s < Q(1, p), f"OUTWARD FLOOR FAIL [{label}]"
    s = f"{n // p}.{n % p:0{digits}d}"
    OUTWARD_LOG.append((label, ">=", s))
    return s


def fmt_sqrt_ceil_checked(q: Q, digits: int, label: str) -> tuple[str, Q]:
    assert q >= 0
    p = 10 ** digits
    n = isqrt_ceil(ceil_div(q.numerator * p * p, q.denominator))
    q_s = Q(n, p)
    assert q_s * q_s >= q and (n == 0 or Q(n - 1, p) ** 2 < q), f"SQRT CEIL FAIL [{label}]"
    s = f"{n // p}.{n % p:0{digits}d}"
    OUTWARD_LOG.append((label, "<=", s))
    return s, q_s


def log_bounds_q(val: Q) -> tuple[Q, Q]:
    """Exact certified rational interval [lo, hi] for log(val) with val >= 1."""
    assert val >= 1
    if val == 1:
        return Q(0), Q(0)
    if val > 2:
        k = 0
        v = val
        while v > 2:
            v /= 2
            k += 1
        l2l, l2h = log_bounds_q(Q(2))
        lvl, lvh = log_bounds_q(v)
        return k * l2l + lvl, k * l2h + lvh
    y = (val - 1) / (val + 1)
    y2 = y * y
    p = y
    lo = Q(0)
    for k in range(1, 50, 2):
        lo += 2 * p / k
        p *= y2
    return lo, lo + 2 * p / (51 * (1 - y2))


def exp_bounds_q(x: Q) -> tuple[Q, Q]:
    """Exact certified rational interval [lo, hi] for exp(x) with x <= 0."""
    assert -35 < x <= 0
    y = -x
    term = Q(1)
    s = Q(1)
    for n in range(1, 35):
        term = term * y / n
        s += term
    rem = term * y / (35 - y)
    return Q(1) / (s + rem), Q(1) / s


def build_sieve_arrays(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    big_om = [0] * (limit + 1)
    phi = list(range(limit + 1))
    is_prime = [False] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        big_om[n] = big_om[m] + 1
        lam[n] = -lam[m]
        if p == n:
            is_prime[n] = True
            mu[n] = -1
            phi[n] = n - 1
        elif m % p == 0:
            mu[n] = 0
            phi[n] = phi[m] * p
        else:
            mu[n] = -mu[m]
            phi[n] = phi[m] * (p - 1)
    return spf, is_prime, mu, lam, big_om, phi


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def divisors_of(n: int) -> list[int]:
    ds = [1]
    for p, e in factorize(n).items():
        nxt = []
        pk = 1
        for _ in range(e + 1):
            for d in ds:
                nxt.append(d * pk)
            pk *= p
        ds = nxt
    return ds


def hecke_eval(n: int, satake: dict[int, tuple[complex, complex]]) -> complex:
    val = 1.0 + 0.0j
    for p, e in factorize(n).items():
        a, b = satake[p]
        if abs(a - b) < 1e-12:
            val *= (e + 1) * (a ** e)
        else:
            val *= (a ** (e + 1) - b ** (e + 1)) / (a - b)
    return val


# =============================================================================
# DIRECTED-INTEGER LINEAR SIEVE (F, f) & BUCHSTAB OMEGA TABLES (ZERO CLAMPS!)
# =============================================================================
def build_omega_tables(den: int = 200):
    """Buchstab diagnostics only. The integer sieve uses a separate table."""
    ULO, UHI = 1.0 - 1e-11, 1.0 + 1e-11
    # Floating-point enclosure heuristic with a trapezoid cushion.
    # u*omega(u) = 1 on [1, 2]; (u*omega(u))' = omega(u-1) for u > 2; |omega'(u)| <= 1 on [1, 6].
    om_max = 6
    n_om = om_max * den
    om_lo = [0.0] * (n_om + 1)
    om_hi = [0.0] * (n_om + 1)
    uom_lo = [0.0] * (n_om + 1)
    uom_hi = [0.0] * (n_om + 1)
    h = 1.0 / den
    for i in range(den, 2 * den + 1):
        u = i * h
        uom_lo[i] = ULO
        uom_hi[i] = UHI
        om_lo[i] = ULO / u
        om_hi[i] = UHI / u
    # Exact closed form on [2, 3]: u*omega(u) = 1 + log(u - 1)
    for i in range(2 * den + 1, 3 * den + 1):
        u = i * h
        val = 1.0 + math.log(u - 1.0)
        uom_lo[i] = val * ULO
        uom_hi[i] = val * UHI
        om_lo[i] = uom_lo[i] / u
        om_hi[i] = uom_hi[i] / u
    # Trapezoid propagation for the auxiliary GL8 comparison.
    for i in range(3 * den + 1, n_om + 1):
        u = i * h
        j0, j1 = i - 1 - den, i - den
        # On [2, 3], omega'(t) = (1/(t-1) - omega(t))/t, |omega''| <= 2
        cush_om = 0.5 * h * h * h
        uom_lo[i] = uom_lo[i - 1] + 0.5 * h * (om_lo[j0] + om_lo[j1]) * ULO - cush_om
        uom_hi[i] = uom_hi[i - 1] + 0.5 * h * (om_hi[j0] + om_hi[j1]) * UHI + cush_om
        om_lo[i] = uom_lo[i] / u
        om_hi[i] = uom_hi[i] / u

    # Verify against e^{-gamma} = 0.5614594836 at u = 6
    e_mg = math.exp(-GAMMA)
    assert om_lo[n_om] <= e_mg + 2e-4 and om_hi[n_om] >= e_mg - 2e-4

    # Exact unimodal peak of omega(u) = (1+log(u-1))/u on [2, 3]: u_* = 2.7632228343518967
    U_STAR = 2.7632228343518967
    OM_USTAR = (1.0 + math.log(U_STAR - 1.0)) / U_STAR

    def om_exact_13(u: float) -> float:
        return (1.0 / u) if u <= 2.0 else ((1.0 + math.log(u - 1.0)) / u)

    # Endpoint/enlargement diagnostics on [1, 6].
    def om_ilo_f(w0: float, w1: float) -> float:
        assert 1.0 - 1e-9 <= w0 <= w1 + 1e-12
        w0 = max(1.0, w0)
        w1 = max(w0, w1)
        if w1 <= 3.0:
            vals = [om_exact_13(w0), om_exact_13(w1)]
            if w0 < 2.0 < w1:
                vals.append(0.5)
            return min(vals) * ULO
        if w0 >= om_max:
            return 0.555
        cand = []
        if w0 < 3.0:
            cand.append(om_ilo_f(w0, 3.0))
            w0_g = 3.0
        else:
            w0_g = w0
        i0 = max(3 * den, int(math.floor(w0_g * den)))
        i1 = min(n_om, int(math.ceil(w1 * den)))
        # On [3, 6], |omega'(u)| <= 0.04 strictly (|omega(u)-e^{-gamma}| < 0.005)
        m = min(om_lo[k] for k in range(i0, i1 + 1)) - 0.02 * h
        cand.append(m)
        return max(0.5, min(cand))

    def om_ihi_f(w0: float, w1: float) -> float:
        assert 1.0 - 1e-9 <= w0 <= w1 + 1e-12
        w0 = max(1.0, w0)
        w1 = max(w0, w1)
        if w1 <= 3.0:
            vals = [om_exact_13(w0), om_exact_13(w1)]
            if w0 < U_STAR < w1:
                vals.append(OM_USTAR)
            return max(vals) * UHI
        if w0 >= om_max:
            return 0.570
        cand = []
        if w0 < 3.0:
            cand.append(om_ihi_f(w0, 3.0))
            w0_g = 3.0
        else:
            w0_g = w0
        i0 = max(3 * den, int(math.floor(w0_g * den)))
        i1 = min(n_om, int(math.ceil(w1 * den)))
        m = max(om_hi[k] for k in range(i0, i1 + 1)) + 0.02 * h
        cand.append(m)
        return max(cand)

    return {
        "den": den, "om_lo": om_lo, "om_hi": om_hi,
        "om_ilo_f": om_ilo_f, "om_ihi_f": om_ihi_f, "ULO": ULO, "UHI": UHI,
    }


# =============================================================================
# SUITE 1: FIVE-MARK ARITHMETIC AND EXPONENT CHECKS
# =============================================================================
def v_l6_ext(t: Q, reg: str) -> Q:
    """Exact evaluation of the proposed piecewise-affine L6 model."""
    if reg == "gen":
        base = Q(329, 624) if t <= Q(295, 1248) else Q(1, 2)
        conc = min((1 + t) / 2, Q(51, 64) - Q(5, 6) * t, Q(185, 192) - Q(3, 2) * t, Q(185, 96) - 5 * t)
    elif reg == "sm":
        base = Q(287, 540) if t <= Q(253, 1080) else Q(1, 2)
        conc = min((1 + t) / 2, Q(57, 64) - Q(29, 24) * t, Q(57, 32) - Q(53, 12) * t)
    else:  # aa
        base = Q(329, 624) if t <= Q(295, 1248) else Q(1, 2)
        conc = min((1 + t) / 2, Q(185, 192) - Q(3, 2) * t, Q(185, 96) - 5 * t)
    return max(Q(1, 2), base, conc)


def u_s1_reg(v: Q, reg: str) -> Q:
    if reg == "gen":
        return max(Q(5, 3) * v - Q(185, 288), Q(11, 5) * v - Q(153, 160))
    if reg == "sm":
        return Q(53, 29) * v - Q(171, 232)
    return Q(5, 3) * v - Q(185, 288)


def suite1_chen_5mark_and_log0() -> None:
    print("=== Suite 1: five-mark model, finite identities and conditional rounding ===")

    # 1A. Exact Prop 5.2-L6 peaks & Prop 6.1-L6-ext curves (all 3 regimes)
    peaks = {"gen": (Q(57, 256), Q(313, 512)), "sm": (Q(75, 328), Q(403, 656)), "aa": (Q(89, 384), Q(473, 768))}
    t_exts = {"gen": Q(137, 480), "sm": Q(123, 424), "aa": Q(137, 480)}
    v_2wfs = {"gen": Q(329, 624), "sm": Q(287, 540), "aa": Q(329, 624)}
    t_flats = {"gen": Q(17, 312), "sm": Q(17, 270), "aa": Q(17, 312)}

    for reg in ("gen", "sm", "aa"):
        b_star, v_star = peaks[reg]
        assert v_l6_ext(b_star, reg) == v_star
        assert v_l6_ext(Q(0), reg) == v_2wfs[reg]
        assert v_l6_ext(t_flats[reg], reg) == v_2wfs[reg] == (1 + t_flats[reg]) / 2
        assert v_l6_ext(t_exts[reg], reg) == Q(1, 2)
        # Positive +4*eps overlap margin at v = v_2wf - eps
        eps = Q(1, 10000)
        v_back = v_2wfs[reg] - eps
        margin = (1 - v_back) - 2 * u_s1_reg(v_back, reg)
        assert margin > 4 * eps
        # An exact envelope check. On each affine piece of v the gap is
        # concave, so it suffices to check endpoints. The base switch lies
        # where the uncut envelope already exceeds the elevated base.
        switch = Q(253, 1080) if reg == "sm" else Q(295, 1248)
        lines = [(Q(1, 2), Q(0)), (v_2wfs[reg], Q(0)), (Q(1, 2), Q(1, 2))]
        if reg == "sm":
            lines += [(Q(57, 64), -Q(29, 24)), (Q(57, 32), -Q(53, 12))]
        else:
            lines += [(Q(185, 192), -Q(3, 2)), (Q(185, 96), -Q(5))]
            if reg == "gen":
                lines.append((Q(51, 64), -Q(5, 6)))
        assert min(p + q * switch for p, q in lines[2:]) > v_2wfs[reg]
        xs = {t_flats[reg], switch, t_exts[reg]}
        for (p, q), (a, b) in combinations(lines, 2):
            if q != b:
                x = (a - p) / (q - b)
                if t_flats[reg] <= x <= t_exts[reg]:
                    xs.add(x)
        for t in xs:
            v = v_l6_ext(t, reg)
            assert Q(1, 2) <= v <= v_star
            assert (1 - t) / 2 >= max(t, u_s1_reg(v, reg))
        assert v_star > Q(3, 5)  # Beyond the total cap assumed in WZS §3.3.

    # 1B. Lemma 1 greedy 2-bin packing (r = 1..6 boundary tuples) & CATCH-147-2b witnesses
    rng = random.Random(62001)
    for r in range(1, 7):
        for _ in range(150):
            xs = sorted([Q(rng.randint(1, 40), 100) for _ in range(r)], reverse=True)
            R = max(sum(xs[:k]) + 2 * xs[k] for k in range(r))
            for frac in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
                U = R * frac
                c1, c2 = U, R - U
                for x in xs:
                    if c1 >= c2:
                        assert c1 >= x
                        c1 -= x
                    else:
                        assert c2 >= x
                        c2 -= x
    # Verify CATCH-147-2b exact k>=3 witnesses (0.10, 0.45, 0.45) and (0.10, 0.10, 0.80) at t = 0.02
    for reg in ("gen", "sm", "aa"):
        v = v_2wfs[reg] - Q(1, 10000)
        u_lo = u_s1_reg(v, reg)
        u_max = 1 - v
        u_ti2 = 1 - Q(3, 2) * v
        K_hb = 13 if reg != "aa" else 14
        assert Q(9, 100) > 2 * v_2wfs[reg] - 1  # alpha = 0.090 > 2*v_2wf - 1
        assert Q(45, 100) >= u_lo and Q(45, 100) <= u_max  # Subcase B1 witness (0.10, 0.45, 0.45)
        assert Q(20, 100) < u_lo and Q(1, K_hb) < u_ti2 and (2 * v - 1) < u_ti2  # Subcase B2 (0.10, 0.10, 0.80)

    # 1C. CATCH-147-4 sharpened p^e >= N^{1/M^2} LPT bucket spread & non-sqf Hecke square identity
    M_b = 20
    for name, logs in [
        ("P(101)", [math.log(p) for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]]),
        ("2^200", [200 * math.log(2)]),
        ("mixed19", [20 * math.log(2), 15 * math.log(3), 8 * math.log(5), 5 * math.log(7), 2 * math.log(11), math.log(13), math.log(17), math.log(19)]),
        ("adv_M2", [0.99 / (M_b * M_b)] * (M_b * M_b)),
    ]:
        logN = sum(logs)
        small = sorted([x for x in logs if x < logN / (M_b * M_b)], reverse=True)
        if small:
            buckets = [0.0] * M_b
            for x in small:
                idx = min(range(M_b), key=lambda j: buckets[j])
                buckets[idx] += x
            spread = max(buckets) - min(buckets)
            assert spread <= logN / (M_b * M_b) + 1e-12
            # Worst m2 = M_b // 2 overshoot <= 1/(4*M_b) * logN
            top_half = sum(sorted(buckets, reverse=True)[: M_b // 2])
            ov = (top_half - 0.5 * sum(buckets)) / logN
            assert ov <= 1.0 / (4.0 * M_b) + 1e-12
    # Floating regression for the non-squarefree Hecke square identity.
    sat = {2: (cmath.exp(0.7j), cmath.exp(-0.7j)), 3: (cmath.exp(1.1j), cmath.exp(-1.1j)), 5: (1.07, 1.0 / 1.07)}
    for b in (4, 12, 18, 25, 36, 60, 72, 100):
        lhs = hecke_eval(b, sat) ** 2
        rhs = sum(hecke_eval(d * d, sat) for d in divisors_of(b))
        assert abs(lhs - rhs) < 1e-12

    # 1D. Exact 5-interval Chen weight identity across ALL 4,367 occupancy vectors (1 <= Omega <= 11)
    n_vec = 0
    n_om2 = 0
    for v1 in range(12):
        for v2 in range(12 - v1):
            for v3 in range(12 - v1 - v2):
                for v4 in range(12 - v1 - v2 - v3):
                    for v5 in range(12 - v1 - v2 - v3 - v4):
                        om = v1 + v2 + v3 + v4 + v5
                        if om == 0:
                            continue
                        n_vec += 1
                        r = v1
                        d = v1 + v2
                        s = d + v3
                        t = s + v4
                        W1 = 6 + (1 if r == 0 else 0) - 2 * t - d - s + r * (d + s - r - 1) + ((d - r) * (d - r - 1)) // 2
                        W2 = 6 + (1 if v1 == 0 else 0) - 4 * (v1 + v2) - 3 * v3 - 2 * v4 + v1 * (v1 - 1) + 2 * v1 * v2 + v1 * v3 + (v2 * (v2 - 1)) // 2
                        assert W1 == W2
                        E = max(0, W1) if om >= 3 else 0
                        if om <= 2:
                            n_om2 += 1
                            assert W1 - E <= 7
                        else:
                            assert W1 - E <= 0
    assert n_vec == 4367 and n_om2 == 20

    # 1E. Treat 2K, L and J as inputs and round only their consequences.
    # The D values and the balanced box are dimensionless coefficients of H_N.
    print("  WZS units: H_N=C_0 D_N N/log^2(N), U_full=2H_N, U_mid=H_N.")
    ln_box_lo, ln_box_hi = log_bounds_q(Q(53, 47))  # exact int_{0.47}^{0.50} du/(u(1-u)) = log(53/47)
    configs_62 = [
        ("Gen 313/512", Q(66293707, 10**7), Q(5252991, 10**6), Q(4421309896, 10**10),
         "0.796482", "2.321940", "1.704512", Q(4992980, 10**6), Q(4103600719, 10**10), "2.272550", "1.709780"),
        ("Sm  403/656 (Mj=8000)", Q(66057475, 10**7), Q(5230454, 10**6), Q(4350909285, 10**10),
         "0.793643", "2.356353", "1.699974", Q(5008473, 10**6), Q(4103600719, 10**10), "2.297737", "1.706213"),
        ("AA  473/768", Q(65976855, 10**7), Q(5262986, 10**6), Q(4421309896, 10**10),
         "0.792675", "2.345944", "1.700774", Q(5003859, 10**6), Q(4103600719, 10**10), "2.296432", "1.706053"),
    ]
    for lbl, twoK, L5, J5, exp_box, exp_D5, exp_c5, L73, J73, exp_D73, exp_c73 in configs_62:
        box_hi = twoK * ln_box_hi
        D5_lo = L5 - twoK * J5
        # c = 1 + exp(-(L/(2K) - J))
        _, exp_hi5 = exp_bounds_q(-(L5 / twoK - J5))
        c5_hi = 1 + exp_hi5
        D73_lo = L73 - twoK * J73
        _, exp_hi73 = exp_bounds_q(-(L73 / twoK - J73))
        c73_hi = 1 + exp_hi73
        s_box = fmt_ceil_checked(box_hi, 6, f"62_box_{lbl}")
        s_D5 = fmt_floor_checked(D5_lo, 6, f"62_D5_{lbl}")
        s_c5 = fmt_ceil_checked(c5_hi, 6, f"62_c5_{lbl}")
        s_D73 = fmt_floor_checked(D73_lo, 6, f"62_D73_{lbl}")
        s_c73 = fmt_ceil_checked(c73_hi, 6, f"62_c73_{lbl}")
        # A one-unit mismatch can reverse an inequality. Do not allow it.
        assert (s_box, s_D5, s_c5, s_D73, s_c73) == (exp_box, exp_D5, exp_c5, exp_D73, exp_c73)
        assert Q(s_D5) <= D5_lo and Q(s_D73) <= D73_lo
        assert Q(s_c5) >= c5_hi and Q(s_c73) >= c73_hi
        print(f"  [{lbl}] input 2K_5={twoK} | conditional H_N coefficients: "
              f"box<={s_box}, D_73>={s_D73}, D_5>={s_D5} | c_73<={s_c73}, c_5<={s_c5}")
        if lbl.startswith("Sm "):
            assert D5_lo == Q("2.35635318678844625")
            assert (10**4 * D5_lo) // 1 == 23563
            assert Q(s_D5) / 2 == Q("1.1781765")
            print("  Smooth conditional main term: 2.356353 H_N = 1.1781765 U_full.")
    # The supplied smooth inputs give a conditional exponent below 1.7000.
    _, exp_sm_hi = exp_bounds_q(-(Q(5230454, 10**6) / Q(66057475, 10**7) - Q(4350909285, 10**10)))
    assert 1 + exp_sm_hi < Q(17, 10)

    # Active Selberg extremal re-optimization floors
    for lbl, v_pk, exp_2k, exp_bx in [
        ("Gen", Q(313, 512), "6.543130", "0.786119"),
        ("Sm",  Q(403, 656), "6.511166", "0.782279"),
        ("AA",  Q(473, 768), "6.494714", "0.780303"),
    ]:
        s2k = fmt_floor_checked(Q(4) / v_pk, 6, f"selberg_2k_{lbl}")
        sbx = fmt_floor_checked((Q(4) / v_pk) * ln_box_lo, 6, f"selberg_bx_{lbl}")
        assert s2k == exp_2k and sbx == exp_bx and (Q(4) / v_pk) * ln_box_lo > Q(697, 1000)

    # 1F. The independent one-mark interval comparison is in Suite 2.
    # 1G. Exponent values at the corner A=1/4, B=1/3.
    D_e, F_e = Q(3, 2000), Q(139, 2000)
    ls1 = Q(1, 3) + D_e + 2 * F_e - Q(1, 2)
    ls2 = 3 * Q(1, 3) + 3 * D_e + 2 * F_e - 1 - Q(1, 4)
    rnd_e = F_e - Q(1, 4)
    assert ls1 == Q(-157, 6000) and ls2 == Q(-213, 2000) and rnd_e == Q(-361, 2000)
    delta_f57 = 1.0 - (1.0 + math.log(math.log(2.0))) / math.log(2.0)
    assert abs(delta_f57 - 0.086071332) < 1e-8
    # The first local factor has identical numerator and denominator.
    # Only the strict second-factor comparison supplies a test here.
    for p in (17, 19, 23):
        assert Q(p, p - 1) / Q(p - 1, p - 2) == 1 - Q(1, (p - 1)**2) < 1
    # Flagship #57 Part B exact 233/384 5-mark check
    D57_lo = Q(51135051738, 10**10) - Q(66746387556, 10**10) * Q(447544842815, 10**12)
    assert fmt_floor_checked(D57_lo, 6, "57_D12_peak") == "2.126305"
    print(f"  [Suite 1] 4367 vectors, input-based ceilings, corner exponents; delta~{delta_f57:.6f}")


# =============================================================================
# SUITE 2: DIRECTED TWO-MARK INTEGRALS, AUXILIARY FLOATING DIAGNOSTICS
# =============================================================================
def cert_S1_crossing_safe(th: float, delta: float, tables, n1: int = 1200, n2: int = 400) -> tuple[float, float]:
    """Numerical S_1step bracket, without a rigorous quadrature error claim."""
    om_ilo, om_ihi = tables["om_ilo_f"], tables["om_ihi_f"]
    ULO, UHI = tables["ULO"], tables["UHI"]
    K_lo, K_hi = (2.0 / th) * ULO, (2.0 / th) * UHI
    a, b = 0.25 * th, 0.5 * th
    h1 = (b - a) / n1
    glo = ghi = 0.0
    for i in range(n1):
        t0, t1 = a + i * h1, a + (i + 1) * h1
        lg = math.log((t1 * (th - t0)) / (t0 * (th - t1)))
        fl_v, fh_v = ULO * (2.0 / th) * lg, UHI * (2.0 / th) * lg
        w0, w1 = (1.0 - t1) / t1, (1.0 - t0) / t0
        inv = 1.0 / t0 - 1.0 / t1
        sl = ULO * K_lo * om_ilo(w0, w1) * inv
        sh = UHI * K_hi * om_ihi(w0, w1) * inv
        if fl_v > sh:
            glo += fl_v - sh
        pt_f_lo = ULO * 2.0 / (t1 * (th - t1))
        pt_s_hi = UHI * K_hi * om_ihi(w0, w1) / (t0 * t0)
        if pt_f_lo >= pt_s_hi:
            ghi += fh_v - sl
        else:
            pt_f_hi = UHI * 2.0 / (t0 * (th - t0))
            pt_s_lo = ULO * K_lo * om_ilo(w0, w1) / (t1 * t1)
            if pt_f_hi > pt_s_lo:
                ghi += (pt_f_hi - pt_s_lo) * h1 * UHI
    llo = lhi = 0.0
    if delta > b:
        h2 = (delta - b) / n2
        for i in range(n2):
            t0, t1 = b + i * h2, b + (i + 1) * h2
            w0, w1 = (1.0 - t1) / t1, (1.0 - t0) / t0
            inv = 1.0 / t0 - 1.0 / t1
            llo += ULO * K_lo * om_ilo(w0, w1) * inv
            lhi += UHI * K_hi * om_ihi(w0, w1) * inv
    return glo - lhi, ghi - llo


def gl8_D3_direct_3d(th: float, tables) -> float:
    """Direct 3D Gauss-Legendre-8 evaluation of Depth-3 switched Buchstab bonus D3(th)."""
    GL8_X = (-0.96028985649753623, -0.79666647741362674, -0.52553240991632899, -0.18343464249564980,
              0.18343464249564980,  0.52553240991632899,  0.79666647741362674,  0.96028985649753623)
    GL8_W = (0.10122853629037626, 0.22238103445337447, 0.31370664587788729, 0.36268378337836198,
             0.36268378337836198, 0.31370664587788729, 0.22238103445337447, 0.10122853629037626)
    om_lo, om_hi, den = tables["om_lo"], tables["om_hi"], tables["den"]

    def om_mid(w: float) -> float:
        if w <= 2.0:
            return 1.0 / w
        if w <= 3.0:
            return (1.0 + math.log(w - 1.0)) / w
        assert 3 < w < (len(om_lo) - 1) / den
        idx = int(w * den)
        frac = w * den - idx
        v0 = 0.5 * (om_lo[idx] + om_hi[idx])
        v1 = 0.5 * (om_lo[idx + 1] + om_hi[idx + 1])
        return v0 + frac * (v1 - v0)

    K = 2.0 / th
    # Find reversal point trev where 2/(t*(th-t)) == K*omega((1-t)/t)/t^2
    lo, hi = 0.25 * th, 0.5 * th
    for _ in range(55):
        m = 0.5 * (lo + hi)
        if 2.0 / (m * (th - m)) < K * om_mid((1.0 - m) / m) / (m * m):
            lo = m
        else:
            hi = m
    trev = 0.5 * (lo + hi)
    t_min = th / (3.0 + 2.0 * th)

    def g_int(t: float, u: float, vb_lim: float) -> float:
        R = th - t - u
        va = R / (1.0 + 2.0 * th)
        if vb_lim <= va:
            return 0.0
        st = (vb_lim - va) / 3.0
        tot = 0.0
        for ii in range(3):
            m, hf = va + (ii + 0.5) * st, 0.5 * st
            for gx, gw in zip(GL8_X, GL8_W):
                vv = m + hf * gx
                val = 2.0 / (vv * (R - vv)) - K * om_mid((1.0 - t - u - vv) / vv) / (vv * vv)
                if val > 0.0:
                    tot += gw * val * hf
        return tot

    tot_lz = tot_dz = 0.0
    nt, nu = 6, 5
    st_t = (trev - t_min) / nt
    for it in range(nt):
        mt, hft = t_min + (it + 0.5) * st_t, 0.5 * st_t
        for gxt, gwt in zip(GL8_X, GL8_W):
            t = mt + hft * gxt
            u_sp = (th - t) / 3.0
            u_min = (th - t) / (2.0 + 2.0 * th)
            u_hi_lz = min(t, u_sp)
            if u_hi_lz > u_min:
                st_u = (u_hi_lz - u_min) / nu
                for iu in range(nu):
                    mu_u, hfu = u_min + (iu + 0.5) * st_u, 0.5 * st_u
                    for gxu, gwu in zip(GL8_X, GL8_W):
                        u = mu_u + hfu * gxu
                        tot_lz += gwt * hft * gwu * hfu * g_int(t, u, min(u, 0.5 * (th - t - u))) / (t * u)
            if t > u_sp:
                u_hi_dz = min(t, u_sp + 0.0024)
                st_u = (u_hi_dz - u_sp) / nu
                for iu in range(nu):
                    mu_u, hfu = u_sp + (iu + 0.5) * st_u, 0.5 * st_u
                    for gxu, gwu in zip(GL8_X, GL8_W):
                        u = mu_u + hfu * gxu
                        R = th - t - u
                        gdz = g_int(t, u, 0.5 * R)
                        if gdz <= 0.0:
                            continue
                        m_l, hf_l = 0.5 * (0.5 * R + u), 0.5 * (u - 0.5 * R)
                        ldz = sum(
                            gw * min(K * om_mid((1.0 - t - u - vv) / vv) / (vv * vv),
                                     2.0 / (vv * (R - vv)) if R > vv else 1e30) * hf_l
                            for gx, gw in zip(GL8_X, GL8_W) for vv in (m_l + hf_l * gx,)
                        )
                        if gdz > ldz:
                            tot_dz += gwt * hft * gwu * hfu * (gdz - ldz) / (t * u)
    return tot_lz + tot_dz


def suite2_ultra_rough_and_fubini(tables, spf, is_prime, mu, big_om) -> None:
    print("=== Suite 2: given L6 and two-mark inputs; flat and depth-3 diagnostics ===")
    print("  D(eta) below is a model coefficient of H_N. Exact counts are checked separately.")
    # The integer verifier integrates both D(2/7) and D(eta) with signed
    # rounding and no clipping. The former three-sample and midpoint
    # calculations do not certify either an extremum or an integral bound.
    run_path(str(CERT / "sieve_repair.py"))["main"]()

    # The flat-profile scan below is reported as numerical only.
    def T3_flat_coeff(eta_v: float) -> float:
        if eta_v >= 1.0 / 3.0:
            return 0.0
        n_u = 200
        du = (1.0 / 3.0 - eta_v) / n_u
        return sum(math.log((1.0 - 2.0 * (eta_v + (i + 0.5) * du)) / (eta_v + (i + 0.5) * du))
                   / ((eta_v + (i + 0.5) * du) * (1.0 - (eta_v + (i + 0.5) * du))) for i in range(n_u)) * du


    # Check unweighted S_1step at 153/256 matches IP-32 §3.1 (0.29914)
    lo, hi = 0.29, 0.31
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        sl, sh = cert_S1_crossing_safe(153.0 / 256.0, mid, tables, n1=400, n2=200)
        if 0.5 * (sl + sh) > 0.0:
            lo = mid
        else:
            hi = mid
    assert abs(0.5 * (lo + hi) - 0.29914) < 0.0005

    # Seventeen sampled points per slice, not a continuous optimum.
    # The explicit f expression is valid here because 2 <= th/z <= 8/3.
    for th_q, exp_ceil in [
        (Q(153, 256), 0.2942), (Q(233, 384), 0.3003), (Q(313, 512), 0.3033),
        (Q(403, 656), 0.3053), (Q(473, 768), 0.3063), (Q(5, 8), 0.3123), (Q(2, 3), 0.3386),
    ]:
        th = float(th_q)
        K_fl = 2.0 / th

        def flat_p2_lb(eta_v: float) -> float:
            z_hi = min(eta_v, 0.5 * th - 5e-4)
            best = -1e9
            for k_z in range(17):
                z = 0.25 + (z_hi - 0.25) * (k_z / 16.0)
                s_v = th / z
                assert 2 <= s_v <= 4
                S_lo = 2.0 * math.log(s_v - 1.0) / th
                p2_band = K_fl * math.log((eta_v * (1.0 - z)) / (z * (1.0 - eta_v))) if eta_v > z else 0.0
                val = S_lo - K_fl * T3_flat_coeff(z) - p2_band
                if val > best:
                    best = val
            return best

        lo, hi = 0.28, 0.36
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            if flat_p2_lb(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        eta_flat = 0.5 * (lo + hi)
        assert abs(eta_flat - exp_ceil) < 0.0004, f"Flat ceiling {th_q}: got {eta_flat:.4f} vs {exp_ceil}"
        print(f"  flat grid theta={th_q}, eta~{eta_flat:.7f}")
    # 2B. Numerical GL8 consistency, with no enclosure of the GL8 remainder.
    d3_65788 = gl8_D3_direct_3d(0.65788, tables)
    d3_65792 = gl8_D3_direct_3d(0.65792, tables)
    d3_58 = gl8_D3_direct_3d(0.625, tables)
    assert 0.00095 < d3_65788 < 0.00118 and abs(d3_65788 - 0.0010543) < 2e-5
    assert 0.00095 < d3_65792 < 0.00118 and abs(d3_65792 - 0.0010554) < 2e-5
    assert 0.00030 < d3_58 < 0.00042 and abs(d3_58 - 0.0003506) < 2e-5

    s1_lo_88, s1_hi_88 = cert_S1_crossing_safe(0.65788, 1.0 / 3.0, tables)
    s1_lo_92, s1_hi_92 = cert_S1_crossing_safe(0.65792, 1.0 / 3.0, tables)
    s1_lo_01, s1_hi_01 = cert_S1_crossing_safe(0.65801, 1.0 / 3.0, tables)
    s1_lo_04, s1_hi_04 = cert_S1_crossing_safe(0.65804, 1.0 / 3.0, tables)
    assert s1_hi_01 < 0.0 < s1_lo_04, f"Depth-1 bracket failed: {s1_hi_01}, {s1_lo_04}"
    assert s1_hi_88 + d3_65788 < 0.0 < s1_lo_92 + d3_65792, "Depth-1+3 bracket failed!"

    s1_58_98 = cert_S1_crossing_safe(0.625, 0.31398, tables)
    s1_58_99 = cert_S1_crossing_safe(0.625, 0.31399, tables)
    s1_58_00 = cert_S1_crossing_safe(0.625, 0.31400, tables)
    s1_58_02 = cert_S1_crossing_safe(0.625, 0.31402, tables)
    assert s1_58_98[0] > 0.0 and s1_58_99[1] < 0.0
    assert s1_58_00[0] + d3_58 > 0.0 and s1_58_02[1] + d3_58 < 0.0

    # Cutoff inequality at the two displayed parameter pairs only.
    om0 = 0.555
    for th_c, R_min in [(0.65804, 0.2360), (0.625, 0.2200)]:
        R_bound = 2.0 * 0.0024 * (2.0 * om0 * om0 / ((th_c - om0) ** 2) - 1.0)
        assert R_min < R_bound

    # 2C. Use exact powers for both cutoffs. Remove primes AND semiprimes
    # with factors in [N^0.270,N^(2/7)); m=1 is outside the definition.
    lost_primes = []
    for N in (210, 2310, 10000, 10002, 20004, 30030, 36036, 10001, 15015):
        V4 = D_eta = S_sw = T3 = P2_band = P1_band = nsq_sw = 0
        direct = sum(1 for m in range(2, N - 1)
                     if is_prime[N - m] and mu[m] and big_om[m] <= 2 and spf[m]**7 >= N**2)
        for p in range(2, N - 1):
            if not is_prime[p]:
                continue
            m = N - p
            if m <= 1:
                continue
            pmin = spf[m]
            if pmin**100 >= N**27:
                S_sw += 1
                if mu[m] == 0:
                    nsq_sw += 1
                elif big_om[m] >= 4:
                    V4 += 1
                elif big_om[m] == 3:
                    T3 += 1
                elif pmin**7 < N**2:
                    if big_om[m] == 1:
                        lost_primes.append((N, p, m))
                        P1_band += 1
                    else:
                        assert big_om[m] == 2
                        P2_band += 1
                else:
                    D_eta += 1
        assert V4 == 0, f"V_4 != 0 at N={N}"
        assert D_eta == direct == S_sw - nsq_sw - T3 - P2_band - P1_band
        if N in (10001, 30030, 36036):
            assert D_eta == {10001: 0, 30030: 2833, 36036: 2521}[N]
    assert lost_primes == [(30030, 30011, 19), (30030, 30013, 17), (36036, 36017, 19)]
    print(f"  [Suite 2] GL8 diagnostic D3~{d3_65788:.7f}/{d3_65792:.7f}/{d3_58:.7f}; "
          "9 exact switch counts, 3 small-prime exclusions.")


# =============================================================================
# SUITE 3: FLAGSHIP #78 — MIXED-MR 1.2874 N / 1.2851 N, +43.991%, & 2-ADIC LAWS
# =============================================================================
def suite3_mixed_mr_and_2adic(spf, is_prime, lam) -> None:
    print("=== Suite 3: conditional mixed MR arithmetic and 2-adic tests ===")

    # 3A. Strict outward sqrt(C/2) certification (exact isqrt_ceil Fraction proofs)
    mr_rows = [
        ("SV-78 BV (C=4)",          Q(8),               "1.4142136"),
        ("Flagship #58 2-mk Gen",   Q(68411559, 10**7), "1.3077802"),
        ("Flagship #62 5-mk GEN",   Q(66293707, 10**7), "1.2873783"),
        ("Flagship #62 5-mk SMOOTH",Q(66057475, 10**7), "1.2850825"),
        ("Flagship #62 5-mk AA*",   Q(65976855, 10**7), "1.2842981"),
    ]
    for lbl, twoK, exp_mr in mr_rows:
        C_q = twoK / 2
        s_mr, q_mr = fmt_sqrt_ceil_checked(C_q / 2, 7, f"78_mr_{lbl}")
        assert s_mr == exp_mr
    # Gap cut to 1.000 N vs sqrt(2) > 30.6% (Gen) and > 31.1% (Sm)
    gap_gen = (math.sqrt(2.0) - 1.2873783) / (math.sqrt(2.0) - 1.0)
    gap_sm = (math.sqrt(2.0) - 1.2850825) / (math.sqrt(2.0) - 1.0)
    assert gap_gen > 0.3061 and gap_sm > 0.3117

    # 3B. CM counterexample and numerical Hecke inversion on 200 pairs.
    sat_cm = {2: (1j, -1j), 3: (cmath.exp(0.9j), cmath.exp(-0.9j)), 5: (cmath.exp(1.3j), cmath.exp(-1.3j)),
              7: (cmath.exp(0.4j), cmath.exp(-0.4j)), 11: (cmath.exp(1.7j), cmath.exp(-1.7j)), 13: (cmath.exp(2.1j), cmath.exp(-2.1j))}
    for N_pr in (30, 210, 2310, 30030):
        assert abs(hecke_eval(N_pr, sat_cm)) < 1e-12 and abs(hecke_eval(2 * N_pr, sat_cm)) > 0.05
    rng = random.Random(78001)
    sat_gen = {p: ((cmath.exp(rng.uniform(0, 6.28) * 1j), None) if p != 5 else (1.08, 1.0 / 1.08))
               for p in (2, 3, 5, 7, 11, 13)}
    sat_gen = {p: (ab[0], ab[0].conjugate() if ab[1] is None else ab[1]) for p, ab in sat_gen.items()}
    max_hecke_err = 0.0
    for _ in range(200):
        h = math.prod(p ** rng.randint(0, 2) for p in (2, 3, 5))
        n_v = math.prod(p ** rng.randint(0, 2) for p in (2, 3, 5, 7))
        lhs = hecke_eval(h * n_v, sat_gen)
        rhs = sum(
            (0 if any(e >= 2 for e in factorize(g).values()) else ((-1) ** len(factorize(g))))
            * hecke_eval(h // g, sat_gen) * hecke_eval(n_v // g, sat_gen)
            for g in divisors_of(math.gcd(h, n_v))
        )
        max_hecke_err = max(max_hecke_err, abs(lhs - rhs))
    assert max_hecke_err < 1e-13

    # Ramp derivative bound on x >= 2 (m <= N/(2*Q_min)) & k=1..5 local cancellation === 1
    ramp_bound = (2.0 * math.log(2.0)) / (2.0 * math.log(2.0) - 1.0)
    assert abs(ramp_bound - 3.589) < 0.001
    for x_i in range(20, 200):
        x = x_i / 10.0
        assert (x * math.log(x)) / (x * math.log(x) - x + 1.0) <= ramp_bound + 1e-12
    for ell in (3, 5, 7, 11, 13, 17, 19, 23):
        for k_m in range(1, 6):
            # Exact local cancellation at odd ell \nmid N
            g_div = Q(ell, ell - 1)
            g_ndiv = Q(ell * (ell - 2), (ell - 1) ** 2)
            mean_gk = Q(1, ell) * (g_div ** (1 - k_m)) * (Q(ell, ell - 1) ** k_m) + Q(ell - 1, ell) * (g_ndiv ** (1 - k_m)) * (Q(ell * (ell - 2), (ell - 1) ** 2) ** k_m)
            # Check exact expectation of g_ell: 1/ell * ell/(ell-1) + (ell-1)/ell * ell(ell-2)/(ell-1)^2 == 1
            assert mean_gk == Q(1, ell) * g_div + Q(ell - 1, ell) * g_ndiv == 1

    # 3C. Local coefficient 3*2^(1/3)/112, rational variant, and a finite witness.
    tau = 2.0 ** (1.0 / 3.0)
    gam = 1.0 + tau
    assert Q(15, 448) / Q(3, 128) == Q(10, 7)
    coeff_opt = (3.0 * tau) / 112.0
    assert abs(coeff_opt - 0.03374789) < 1e-8
    assert abs((coeff_opt / (3.0 / 128.0) - 1.0) * 100.0 - 43.991) < 0.002

    # Exact Fraction verification of 15/448 sibling identity + 2,000 piecewise cubic (2.2) checks
    for i in range(400):
        a_q, b_q = (Q(3), Q(4)) if i == 0 else (Q(rng.randint(0, 40), rng.randint(1, 15)), Q(rng.randint(0, 40), rng.randint(1, 15)))
        u_q, d_q = min(a_q, b_q), abs(a_q - b_q)
        assert 8 * (a_q**3 + b_q**3 - d_q**3) * u_q - 15 * (a_q * b_q) ** 2 == (u_q**2) * (u_q - 3 * d_q) ** 2 >= 0
    for a, b in [(0.0, 0.0), (0.0, 4.0), (1.0, tau), (tau, 1.0), (2.0, 5.0)] + [(rng.uniform(0, 30), rng.uniform(0, 30)) for _ in range(2000)]:
        u, v = min(a, b), max(a, b)
        w = max(0.0, v - tau * u)
        lhs = (tau * tau / 3.0) * u * (a**3 + b**3 - w**3) - (a * b) ** 2
        rhs = 0.0 if u == 0.0 else ((u**4 / 3.0) * ((tau - v / u) ** 2) * (tau * tau * (v / u) + 1.0) if v / u <= tau else (u**4) * ((v / u - tau) ** 2))
        assert abs(lhs - rhs) <= 1e-10 * max(1.0, a**4 + b**4) and lhs >= -1e-10 * max(1.0, a**4 + b**4)
    for k in range(0, 1001):
        x = k / 100.0
        assert max(0.0, 2.0 - x) ** 3 >= 8.0 - 12.0 * x - 1e-14

    # For fixed c>0 the square-root expression is strictly below its
    # first-order term in c^2. In particular, do not use the latter as a bound.
    saving_at_one = (math.sqrt(196 + 4.5 * tau * gam) - 14) / (6 * gam)
    assert 0 < saving_at_one < coeff_opt
    # A feasible four-block sample. Global sharpness does not follow.
    c_sm = 0.001
    M_ext = (56.0 * tau) / (3.0 * c_sm)
    d_ext = c_sm / (tau * M_ext * M_ext)
    A_bg = (1.0 - 0.5 * d_ext * (1.0 + tau) * M_ext) / (0.5 * (1.0 - d_ext))
    M3_ext = 0.5 * d_ext * (1.0 + tau**3) * (M_ext ** 3) + 0.5 * (1.0 - d_ext) * (A_bg ** 3)
    L1_ext = d_ext * M_ext
    assert M3_ext < 32.0 and abs(M3_ext - 31.99999954) < 1e-6 and abs(L1_ext / (c_sm**2) - coeff_opt) < 1e-9

    # Distinct-residue CRT reciprocity (2.1) on 400 admissible tuples.
    n_crt = 0
    while n_crt < 400:
        e2 = rng.randint(2, 25)
        e2p = rng.randint(2, 25)
        e3 = rng.randint(2, 25)
        n1 = rng.randint(2, 35)
        t_v = rng.choice([-3, -2, -1, 1, 2, 3])
        n2 = n1 + e3 * t_v
        if n2 <= 1:
            continue
        if any(math.gcd(x, y) != 1 for x, y in [(e2, e2p), (e2, e3), (e2p, e3), (n1, e2 * e2p * e3), (n2, e2p)]):
            continue
        a2, a3 = rng.randint(1, 30), rng.randint(1, 30)
        mod = e2 * e2p * e3
        # Solve m0*n1 == a2 (mod e2), m0*n2 == a2 (mod e2p), m0*n1 == a3 (mod e3)
        r1 = (a2 * pow(n1, -1, e2)) % e2
        r2 = (a2 * pow(n2, -1, e2p)) % e2p
        r3 = (a3 * pow(n1, -1, e3)) % e3
        m0 = (r1 * (e2p * e3) * pow(e2p * e3, -1, e2)
              + r2 * (e2 * e3) * pow(e2 * e3, -1, e2p)
              + r3 * (e2 * e2p) * pow(e2 * e2p, -1, e3)) % mod
        rhs_q = (Q(a2, n1 * mod)
                 - Q(a2 * pow(mod, -1, n1), n1)
                 - Q(a2 * t_v * pow(n1 * n2 * e2, -1, e2p), e2p)
                 + Q((a3 - a2) * pow(n1 * e2 * e2p, -1, e3), e3))
        assert (Q(m0, mod) - rhs_q).denominator == 1
        n_crt += 1
    # A sum of candidate multipliers does not certify the 10/19 optimum.
    # Check only the numerical comparison until the constraint rows are supplied.
    assert Q(10, 19) > Q(1, 2) > Q(7, 15)
    run_path(str(CERT / "check.py"))["overlap_boundary"]()

    # 3D. Theorem B2: Exact 2-Adic Ultrametric Selection Law, CATCH-158-4 Primorial Witness, & Q_tilde_{2,4}
    # Witness for CATCH-158-4: N = 30030, e = 30 (e' = 15 | N), m = 450, P = {5, 3}
    N_w, e_w, m_w = 30030, 30, 450
    v1_w, v2_w = (N_w - 5 * m_w) // (2 * e_w), (N_w - 3 * m_w) // (4 * e_w)
    assert v1_w == 463 and v2_w == 239 and is_prime[v1_w] and is_prime[v2_w]
    assert (N_w - 5 * m_w) == 2 * e_w * v1_w and (N_w - 3 * m_w) == 4 * e_w * v2_w
    ep = e_w // (2 ** v2(e_w))
    assert ep == 15 and (5 - 3) % ep != 0  # old false claim e' | (p2 - p1) FAILS!
    assert (5 - 3) % (ep // math.gcd(ep, m_w)) == 0 and (ep // math.gcd(ep, m_w)) % (ep // math.gcd(ep, N_w)) == 0

    # Real-integer check of Q_{2,4} == 0 vs Q_tilde_{2,4} > 0 on N = 10,000 (0 mod 4) & N = 65,536 (2^16)
    P_set = [p for p in range(29, 72) if is_prime[p]]
    for N_t in (10000, 30030, 65536):
        U0 = int(N_t ** 0.35)
        V0 = int(N_t ** 0.25)
        e_list = [e for e in range(U0 // 2 + 1, U0 + 1) if all(ex == 1 for ex in factorize(e).values())]
        M_lo, M_hi = max(2, N_t // (2 * 71)), N_t // 71
        Q24_true = 0.0
        Qt24_true = 0.0
        Qt24_wm = 0.0
        Qt24_wp = 0.0
        Qt24_evil = 0.0
        for m in range(M_lo, min(M_hi, M_lo + 450)):
            B2 = {1: 0.0, -1: 0.0}
            B4 = {1: 0.0, -1: 0.0}
            B2_wm = {1: 0.0, -1: 0.0}
            B4_wm = {1: 0.0, -1: 0.0}
            B2_wp = {1: 0.0, -1: 0.0}
            B4_wp = {1: 0.0, -1: 0.0}
            B2_ev = {1: 0.0, -1: 0.0}
            B4_ev = {1: 0.0, -1: 0.0}
            for e in e_list:
                a2 = a4 = 0.0
                for p in P_set:
                    n_val = N_t - p * m
                    if n_val <= 0:
                        continue
                    if n_val % (2 * e) == 0:
                        q2 = n_val // (2 * e)
                        if q2 > V0 and q2 % 2 == 1 and is_prime[q2]:
                            wt = math.log(p) * math.log(q2)
                            a2 += wt
                            se = lam[e]
                            B2[se] += wt
                            # w_-(n, pm) = 1 - lam(n)*lam(pm) = 1 + lam(m)*lam(n)
                            w_m = 1.0 + lam[m] * lam[n_val]
                            w_p = 1.0 - lam[m] * lam[n_val]
                            # w_evil(n, pm) == 1 because both n = 2*e*q2 and pm (m>=2) are composite!
                            B2_wm[se] += wt * w_m
                            B2_wp[se] += wt * w_p
                            B2_ev[se] += wt * 1.0
                    if n_val % (4 * e) == 0:
                        q4 = n_val // (4 * e)
                        if q4 > V0 and q4 % 2 == 1 and is_prime[q4]:
                            wt = math.log(p) * math.log(q4)
                            a4 += wt
                            se = lam[e]
                            B4[se] += wt
                            w_m = 1.0 + lam[m] * lam[n_val]
                            w_p = 1.0 - lam[m] * lam[n_val]
                            B4_wm[se] += wt * w_m
                            B4_wp[se] += wt * w_p
                            B4_ev[se] += wt * 1.0
                if a2 > 0.0 and a4 > 0.0:
                    assert v2(N_t) == v2(m) <= 1 + v2(e) - 1
                    Q24_true += a2 * a4
            for se in (1, -1):
                Qt24_true += B2[se] * B4[se]
                Qt24_wm += B2_wm[se] * B4_wm[se]
                Qt24_wp += B2_wp[se] * B4_wp[se]
                Qt24_evil += B2_ev[se] * B4_ev[se]
        if N_t in (10000, 65536):
            assert Q24_true == 0.0 and Qt24_true > 0.0
        assert Qt24_wm == 0.0 and Qt24_wp == 0.0 and abs(Qt24_evil - Qt24_true) < 1e-9
    print(f"  [Suite 3] conditional MR 1.2873783 / 1.2850825 (gap change ~{gap_gen*100:.2f}%/"
          f"{gap_sm*100:.2f}%); local slope~{coeff_opt:.9f}, sample M3={M3_ext:.10f}<32; "
          f"Hecke error={max_hecke_err:.1e}; k=1 overlap checks.")


# =============================================================================
# SUITE 4: FLAGSHIP #73 — PURE-WEIL 8/15, BLOCK-PARSEVAL, 14/14 CS, & -1 LAW
# =============================================================================
def suite4_sign_preserving_8_15(lam, is_prime) -> None:
    print("=== Suite 4: exponent LP, reciprocity samples, corrected block bound ===")

    # 4A. Exact Fraction Farkas dual (1/3, 2/15, 2/15) -> theta* = 8/15 & semiprime CE1/CE2
    c_rho, c_c4, c_c7 = Q(1, 3), Q(2, 15), Q(2, 15)
    # Verify exact linear combination: c_rho*(rho - beta) + c_c4*(4*eta + 3*rho) + c_c7*(7/2*eta + 2*rho + 5/2*beta) == eta + rho <= 8/15
    assert c_c4 * 4 + c_c7 * Q(7, 2) == 1
    assert c_rho + c_c4 * 3 + c_c7 * 2 == 1
    assert -c_rho + c_c7 * Q(5, 2) == 0
    assert c_c4 * 2 + c_c7 * 2 == Q(8, 15)
    # Verify peak point (beta*, eta*, rho*) = (2/15, 2/5, 2/15) hits 8/15 tightly
    b_s, eta_s, rho_s = Q(2, 15), Q(2, 5), Q(2, 15)
    assert eta_s + rho_s == Q(8, 15)
    assert rho_s == b_s and 4 * eta_s + 3 * rho_s == 2 and Q(7, 2) * eta_s + 2 * rho_s + Q(5, 2) * b_s == 2
    # Semiprime CE1 (e ~ 4/15, v ~ 4/15, r ~ 7/15) violates (2.4) on ALL 3 factorizations!
    for e_ce, r_ce in [(Q(4, 15), Q(4, 15)), (Q(8, 15), Q(0)), (Q(0), Q(8, 15))]:
        viols = [r_ce - b_s, 4 * e_ce + 3 * r_ce - 2, Q(7, 2) * e_ce + 2 * r_ce + Q(5, 2) * b_s - 2]
        assert max(viols) > 0

    # 4B. Conditional reciprocity, 300 g=1 and 150 g>1 exact tests.
    rng = random.Random(73001)
    n1 = n2 = n_noncop = 0
    while n1 < 300 or n2 < 150:
        q1, q2, r, v2_v, t_v = rng.randint(2, 45), rng.randint(2, 45), rng.randint(2, 25), rng.randint(2, 55), rng.randint(1, 12)
        g = math.gcd(q1, q2)
        Rg = g * r
        v1 = v2_v + Rg * t_v
        if math.gcd(v1, q1 * r) != 1 or math.gcd(v2_v, q2 * r) != 1:
            continue
        if (g == 1 and n1 >= 300) or (g > 1 and n2 >= 150):
            continue
        tq1, tq2 = q1 // g, q2 // g
        r1, r2 = Rg, 1
        tmp = math.gcd(r1, tq2)
        while tmp > 1:
            r1 //= tmp
            r2 *= tmp
            tmp = math.gcd(r1, tq2)
        assert r1 * r2 == Rg and (v1 - v2_v) % Rg == 0
        assert math.gcd(tq1 * r1, tq2 * r2) == 1
        assert math.gcd(tq2 * r2, tq1 * v2_v) == 1
        lhs = Q(pow(v1 * tq2 * r2, -1, tq1 * r1), tq1 * r1) + Q(pow(v2_v * tq1 * r1, -1, tq2 * r2), tq2 * r2)
        x_inv = pow(v1, -1, tq1 * r1)
        assert (v2_v * x_inv - 1) % r1 == 0
        A0 = (v2_v * x_inv - 1) // r1
        rhs = Q(1, v2_v * tq1 * tq2 * Rg) + Q(pow(tq2 * r2, -1, tq1 * v2_v) * A0, tq1 * v2_v)
        assert (lhs - rhs).denominator == 1
        if g == 1:
            n1 += 1
            if math.gcd(v2_v, tq1) > 1 or math.gcd(tq2, Rg) > 1:
                n_noncop += 1
        else:
            n2 += 1
    assert n_noncop >= 100

    # Dropping the congruence v1 = v2 (mod r1) need not give an integer A0.
    assert Q(3 * pow(2, -1, 21) - 1, 7) == Q(32, 7)
    # 4C. Shifted block reconstruction, L(n) = theta(n), elementary H-loss.
    X_bp, H_bp = 256, 16
    Lam = [math.log(n) if is_prime[n] else 0.0 for n in range(2 * X_bp + 2 * H_bp)]
    F_arr = [0.0] * (2 * X_bp + 2 * H_bp)
    P_bp = [3, 5, 7]
    for m in range(2, X_bp // 3):
        for p in P_bp:
            if p * m < len(F_arr):
                F_arr[p * m] += lam[m] * math.log(p)
    # True LHS = sum_{X < N <= X+H} |sum_{n + k = N} Lam(n) F(k)|^2
    lhs_bp = 0.0
    for N in range(X_bp + 1, X_bp + H_bp + 1):
        s_n = sum(Lam[n] * F_arr[N - n] for n in range(1, N))
        lhs_bp += s_n * s_n
    # Every target is reconstructed for each shift. Sum H pointwise bounds.
    recon_max_err = 0.0
    avg_par = 0.0
    for u in range(H_bp):
        # Partition into blocks I_j = (u + j*H, u + (j+1)*H]
        blocks_L = []
        blocks_F = []
        j_min = -1
        j_max = (2 * X_bp) // H_bp + 1
        for j in range(j_min, j_max + 1):
            a_j, b_j = max(1, u + j * H_bp + 1), min(len(Lam) - 1, u + (j + 1) * H_bp)
            if a_j <= b_j:
                # Corresponding k = N - n lies in [X + 1 - b_j, X + H - a_j]
                ka, kb = max(1, X_bp + 1 - b_j), min(len(F_arr) - 1, X_bp + H_bp - a_j)
                if ka <= kb:
                    blocks_L.append((a_j, b_j))
                    blocks_F.append((ka, kb))
        K_b = len(blocks_L)
        for N in range(X_bp + 1, X_bp + H_bp + 1):
            rec = sum(sum(Lam[n] * F_arr[N - n] for n in range(a_j, b_j + 1) if ka <= N - n <= kb)
                      for (a_j, b_j), (ka, kb) in zip(blocks_L, blocks_F))
            tru = sum(Lam[n] * F_arr[N - n] for n in range(1, N))
            recon_max_err = max(recon_max_err, abs(rec - tru))
        # Each N costs at most B_u by Cauchy, hence sum_N <= H * B_u.
        # Parseval alone cannot separate the integral of the product.
        par_u = K_b * sum(
            sum(Lam[n] ** 2 for n in range(a_j, b_j + 1)) * sum(F_arr[k] ** 2 for k in range(ka, kb + 1))
            for (a_j, b_j), (ka, kb) in zip(blocks_L, blocks_F)
        )
        assert lhs_bp <= H_bp * par_u + 1e-9
        avg_par += par_u / H_bp
    assert recon_max_err < 1e-12 and lhs_bp <= H_bp * avg_par + 1e-9
    # The H-free inequality holds for this one example. The large support
    # test below disproves it even after averaging over all shifts.
    assert lhs_bp <= avg_par + 1e-9
    audit = run_path(str(CERT / "block_parseval.py"))["audit"]
    audit("long-script", 8192, 6144, range(2, 8192 // 3), "counterexample")

    # 4D. Dirichlet Derivative Conservation (6/pi^2)*sum_{r>=2} lam(r)*log(r)/r = -1 & 14/14 CS Parallelogram Law!
    R_dir = 100000
    dir_sum = (6.0 / (math.pi ** 2)) * sum(lam[r] * math.log(r) / r for r in range(2, R_dir + 1))
    assert abs(dir_sum - (-1.0)) < 0.025, f"Dirichlet sum={dir_sum}"

    # Verify ALL 14/14 non-empty proper subsets S of {e, m, p, v} on slice r = 2 (N = 20,000)
    N_cs = 20000
    U0_cs, V0_cs = 60, 15
    P_cs = [p for p in range(17, 48) if is_prime[p]]
    tuples_r2 = []  # (e, m, p, v, t_true, t_wm, t_wp, t_coh)
    for e in range(U0_cs // 2 + 1, U0_cs + 1):
        if any(ex >= 2 for ex in factorize(e).values()):
            continue
        mu_e = (-1) ** len(factorize(e))
        for m in range(2, N_cs // 47):
            for p in P_cs:
                rem = N_cs - p * m
                if rem > 0 and rem % (2 * e) == 0:
                    v = rem // (2 * e)
                    if v > V0_cs and is_prime[v]:
                        # base term = -mu(e)*lam(m)*log(p)*log(v)
                        base = -mu_e * lam[m] * math.log(p) * math.log(v)
                        # w_-(2ev, pm) = 1 + lam(m)*lam(2ev); w_+ = 1 - lam(m)*lam(2ev)
                        coh = base * (lam[m] * lam[rem])
                        tuples_r2.append((e, m, p, v, base, base + coh, base - coh, coh))
    assert len(tuples_r2) > 50
    max_para_err = 0.0
    n_sat = 0
    for mask in range(1, 15):  # all 14 non-empty proper subsets of {0:e, 1:m, 2:p, 3:v}
        g_t, g_m, g_p, g_c = {}, {}, {}, {}
        for rec in tuples_r2:
            key = tuple(rec[idx] for idx in range(4) if (mask >> idx) & 1)
            g_t[key] = g_t.get(key, 0.0) + rec[4]
            g_m[key] = g_m.get(key, 0.0) + rec[5]
            g_p[key] = g_p.get(key, 0.0) + rec[6]
            g_c[key] = g_c.get(key, 0.0) + rec[7]
        Et = sum(v * v for v in g_t.values())
        Em = sum(v * v for v in g_m.values())
        Ep = sum(v * v for v in g_p.values())
        Ec = sum(v * v for v in g_c.values())
        err = abs(0.5 * (Em + Ep) - (Et + Ec)) / max(1.0, Et + Ec)
        max_para_err = max(max_para_err, err)
        if Em > 0.5 * Ec and Ep > 0.5 * Ec:
            n_sat += 1
    assert max_para_err < 1e-13 and n_sat == 14
    print(f"  [Suite 4] LP 8/15; 450 reciprocity tests ({n_noncop} non-coprime in first group); "
          f"reconstruction error={recon_max_err:.1e}, partial series={dir_sum:.4f}, "
          f"14 parallelogram tests (error={max_para_err:.1e}).")


# =============================================================================
# SUITE 5: SR-1 ARITHMETIC AND BETA-SIEVE NUMERICAL DIAGNOSTICS
# =============================================================================
def ein_int(t: float) -> float:
    """Entire exponential integral Ein(t) = int_0^t (1 - e^{-u})/u du = gamma + log(t) + E_1(t)."""
    if t <= 0.0:
        return 0.0
    if t <= 12.0:
        s = 0.0
        term = t
        n = 1
        while True:
            add = term / n
            s += add
            if abs(add) < 1e-16 * (abs(s) + 1e-30):
                break
            n += 1
            term = -term * t / n
        return s
    # Laguerre continued fraction for E_1(t)
    res = 0.0
    for k in range(60, 0, -1):
        res = k / (1.0 + k / (t + res))
    return GAMMA + math.log(t) + math.exp(-t) / (t + res)


def q_kappa_hadamard(kappa: float, s: float) -> float:
    p = 1.0 / (1.0 - kappa)
    N1 = 300
    du = 1.0 / N1
    s1 = 0.0
    for i in range(1, N1 + 1):
        u = i * du
        w = 1.0 if i == N1 else (4.0 if i % 2 == 1 else 2.0)
        t = u ** p
        s1 += w * math.expm1(-s * t + kappa * ein_int(t)) * p * (u ** (p * (1.0 - 2.0 * kappa) - 1.0))
    part1 = s1 * du / 3.0
    X_max = math.log(max(55.0 / max(s, 0.02), 55.0))
    N2 = 600
    dx = X_max / N2
    s2 = 0.0
    for i in range(N2 + 1):
        x = i * dx
        w = 1.0 if (i == 0 or i == N2) else (4.0 if i % 2 == 1 else 2.0)
        t = math.exp(x)
        ex = -s * t + kappa * ein_int(t) + (1.0 - 2.0 * kappa) * x
        if ex > -700.0:
            s2 += w * math.exp(ex)
    return (part1 + s2 * dx / 3.0 - 1.0 / (2.0 * kappa - 1.0)) / math.gamma(1.0 - 2.0 * kappa)


def suite5_sr1_cone_and_beta_sieve(is_prime) -> None:
    print("=== Suite 5: SR-1 input transformations and beta-sieve diagnostics ===")

    # 5A. Exact ZFC Identity A_N(h1,h2) + I_N(h1,h2) == 2(1-c1)(1-c2) r_P(N) + 2*c1*c2*sum(b1-f)(b2-f)
    N_zfc = 100
    f_v = [1 if is_prime[n] else 0 for n in range(N_zfc)]
    b1_v = [1 if (is_prime[n] or (n >= 2 and n % 2 == 1 and n % 3 != 0)) else 0 for n in range(N_zfc)]
    b2_v = [1 if (is_prime[n] or (n >= 2 and n % 2 == 1 and n % 5 != 0)) else 0 for n in range(N_zfc)]
    r_p_100 = sum(f_v[n] * f_v[N_zfc - n] for n in range(1, N_zfc))
    assert r_p_100 == 12
    for c1, c2 in [(Q(0), Q(0)), (Q(3, 10), Q(3, 10)), (Q(1, 2), Q(1, 2)), (Q(1, 4), Q(2, 5)), (Q(1), Q(1))]:
        A_n = sum(abs(f_v[n] - c1 * b1_v[n]) * abs(f_v[N_zfc - n] - c2 * b2_v[N_zfc - n]) for n in range(1, N_zfc))
        I_n = sum((f_v[n] - c1 * b1_v[n]) * (f_v[N_zfc - n] - c2 * b2_v[N_zfc - n]) for n in range(1, N_zfc))
        rhs = 2 * (1 - c1) * (1 - c2) * r_p_100 + 2 * c1 * c2 * sum((b1_v[n] - f_v[n]) * (b2_v[N_zfc - n] - f_v[N_zfc - n]) for n in range(1, N_zfc))
        assert A_n + I_n == rhs and rhs >= 0

    # 5B. Exact Fraction Verification of Zero-GL_2 SR-1 Exponents (Asym beta < 5/8, Sym u=theta/3 => theta < 6/11)
    for beta_q in (Q(233, 384), Q(313, 512)):
        assert beta_q < Q(5, 8)
        for ig in range(6):
            g = Q(ig, 20)
            for ie in range(6):
                e = Q(ie, 20)
                if g + e > Q(1, 4):
                    continue
                rem = Q(1, 4) - g - e
                for iu in range(5):
                    u = rem * Q(iu, 4)
                    for iv in range(iu + 1):
                        v = rem * Q(iv, 4)
                        assert beta_q + g + e + v + u / 2 < 1          # Diagonal
                        assert beta_q + (g + v) / 2 < 1                 # m = 0
                        assert beta_q / 2 + Q(5, 4) * g + Q(3, 2) * e + Q(5, 4) * v + Q(3, 2) * u < 1  # m != 0
    th_sym = Q(6, 11) - Q(1, 10000)
    assert Q(11, 6) * th_sym < 1 and Q(4, 3) * th_sym < 1

    # Outward verification of Zero-GL_2 SR-1 L^1 cone ratios A_N / K_0 = 3 - 2/K1 - 2/K2 < 2.000!
    cone_rows = [
        ("Sym SR-1 (6/11)",          Q(36685639, 10**7), Q(36685639, 10**7), "1.9096551"),
        ("Asym (given BV, 2-mk)",   Q(4),               Q(34205780, 10**7), "1.9153035"),
        ("Asym Tier II (BV, 4-mk)",  Q(4),               Q(33443230, 10**7), "1.9019717"),
    ]
    for lbl, K1, K2, exp_a in cone_rows:
        A_val = 3 - Q(2) / K1 - Q(2) / K2
        s_a = fmt_ceil_checked(A_val, 7, f"58_cone_{lbl}")
        assert s_a == exp_a and A_val < Q(192, 100) and A_val < 2
        print(f"  given K1={K1} K2={K2} ({lbl}), ratio<={s_a}")

    # 5C. Sampled negative values for H_5 and H_6.
    def eval_H_tilde(primes_list: list[int], k: int) -> float:
        n_prod = math.prod(primes_list)
        half_log = 0.5 * math.log(n_prod)
        lim = math.isqrt(n_prod)
        # Enumerate all 2^omega divisors of squarefree n_prod
        s_val = 0.0
        for mask in range(1 << len(primes_list)):
            d = 1
            bits = 0
            for j, p in enumerate(primes_list):
                if (mask >> j) & 1:
                    d *= p
                    bits += 1
                    if d > lim:
                        break
            if d <= lim:
                s_val += ((-1) ** bits) * ((half_log - math.log(d)) ** k)
        return s_val / (half_log ** k)

    h5_val = eval_H_tilde([2, 3, 5, 7, 11, 101, 103, 107], 5)
    h6_val = eval_H_tilde([2, 3, 5, 7, 11, 13, 101, 103, 107], 6)
    assert abs(h5_val - (-0.008853)) < 1e-5 and h5_val < 0.0
    assert abs(h6_val - (-0.005931)) < 1e-5 and h6_val < 0.0

    # 5D. Floating-point Hadamard/Laplace root search; not an RK4 proof.
    lo, hi = 1e-5, 0.99
    assert q_kappa_hadamard(0.75, lo) < 0 < q_kappa_hadamard(0.75, hi)
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if q_kappa_hadamard(0.75, mid) < 0:
            lo = mid
        else:
            hi = mid
    beta34 = 1.0 + 0.5 * (lo + hi)
    assert abs(beta34 - 1.3981115252) < 1e-6 and abs(beta34 - 1.44) > 0.04

    # Bracket the positivity roots independently with exact rational powers.
    for K, exp_r in [(1, 5.0 / 6.0), (2, 0.915250), (3, 0.957177), (4, 0.978467)]:
        lo, hi = 500000000, 1000000000
        while hi - lo > 1:
            m = (lo + hi) // 2
            t = Q(m, 10**9)
            if (3 * t - 1) * ((2 * t - 1) ** (2**K - 1)) < 1:
                lo = m
            else:
                hi = m
        assert abs((lo + hi) / (2 * 10**9) - exp_r) < 1e-6
        assert (3 * Q(lo, 10**9) - 1) * (2 * Q(lo, 10**9) - 1)**(2**K-1) < 1
        assert (3 * Q(hi, 10**9) - 1) * (2 * Q(hi, 10**9) - 1)**(2**K-1) >= 1

    # Stationary point of the two-variable cost with a1+a2=1.
    lo, hi = 0.0, 1.0
    for _ in range(70):
        a1 = 0.5 * (lo + hi)
        if 2.0 * math.sinh(2.0 * (1.0 - a1)) - 3.0 * math.sinh(2.0 * a1) > 0.0:
            lo = a1
        else:
            hi = a1
    a1_o = 0.5 * (lo + hi)
    th_min_K1 = 0.5 * (math.cosh(a1_o) ** 2) + (1.0 / 3.0) * (math.cosh(1.0 - a1_o) ** 2)
    th_min_K2 = 1.0 / 3.0 + 0.5 * beta34
    assert abs(th_min_K1 - 1.0521146074) < 1e-8 and th_min_K1 > 1.05211
    assert abs(th_min_K2 - 1.0323890959) < 1e-6 and th_min_K2 > 1.0323890
    assert Q(1, 3) + Q("1.3981115252") / 2 < Q("1.0323891")
    print(f"  [Suite 5] H_5~{h5_val:.6f}, H_6~{h6_val:.6f}, "
          f"beta(3/4)~{beta34:.10f}; product estimates ~{th_min_K1:.10f} / {th_min_K2:.10f}.")


# =============================================================================
# SUITE 6: FINITE MOMENTS AND PARITY TESTS
# =============================================================================
def suite6_l2_4prime_and_adversaries(spf, is_prime, mu, lam, big_om, phi) -> None:
    print("=== Suite 6: complementary divisor identities and finite parity tests ===")

    # 6A. Flagship #49 Exact Fraction Lemma 2.1 IBP & Non-Squarefree log Q-Cancellation Identity (2.7b)
    for M_ibp, t_ibp in [(100, 14), (100, 20), (144, 18), (120, 15)]:
        lim_d = (M_ibp - 1) // t_ibp
        # LHS = sum_{d1,d2 < M/t} mu(d1)mu(d2)/[d1,d2] * (M - max(M/2, t*max(d1,d2)))
        lhs_q = Q(0)
        for d1 in range(1, lim_d + 1):
            if mu[d1] == 0:
                continue
            for d2 in range(1, lim_d + 1):
                if mu[d2] == 0:
                    continue
                lcm = (d1 * d2) // math.gcd(d1, d2)
                lhs_q += Q(mu[d1] * mu[d2], lcm) * (Q(M_ibp) - max(Q(M_ibp, 2), Q(t_ibp * max(d1, d2))))
        # RHS = t * int_{M/(2t)}^{M/t} Q_DIT(u) du (exact piecewise constant step integral!)
        pts = sorted({Q(M_ibp, 2 * t_ibp), Q(M_ibp, t_ibp)} | {Q(k) for k in range(M_ibp // (2 * t_ibp) + 1, lim_d + 1)})
        rhs_q = Q(0)
        for a_p, b_p in zip(pts[:-1], pts[1:]):
            u_int = int(a_p)
            q_dit = sum(Q(mu[d1] * mu[d2], (d1 * d2) // math.gcd(d1, d2))
                        for d1 in range(1, u_int + 1) if mu[d1] != 0
                        for d2 in range(1, u_int + 1) if mu[d2] != 0)
            rhs_q += Q(t_ibp) * (b_p - a_p) * q_dit
        assert lhs_q == rhs_q

    # Numerical test of the log cancellation identity for non-squarefree n <= 2000.
    def S_lin_direct(n: int, Q_v: int) -> float:
        lq = math.log(Q_v)
        return sum(mu[d] * (1.0 - math.log(d) / lq) for d in divisors_of(n) if d <= Q_v and mu[d] != 0)

    def S_lin_identity(n: int, Q_v: int) -> float:
        fac = factorize(n)
        s = math.prod(p ** e for p, e in fac.items() if e >= 2)
        m = n // s
        rs = math.prod(p for p, e in fac.items() if e >= 2)
        lam_rs = math.log(rs) if len([p for p, e in fac.items() if e >= 2]) == 1 else 0.0
        divs_m = [b for b in divisors_of(m) if mu[b] != 0]
        divs_rs = [a for a in divisors_of(rs) if mu[a] != 0]
        # Term 1: Lambda(rs) * sum_{b|m, b <= Q/rs} mu(b)
        t1 = lam_rs * sum(mu[b] for b in divs_m if b * rs <= Q_v)
        # Term 2: sum_{a|rs} mu(a) * int_{Q/rs}^{Q/a} (sum_{b|m, Q/rs < b <= t} mu(b)) dt/t
        t2 = 0.0
        for a in divs_rs:
            hi = Q_v / a
            lo = Q_v / rs
            if hi <= lo:
                continue
            for b in divs_m:
                if b > lo and b <= hi:
                    t2 += mu[a] * mu[b] * math.log(hi / b)
        return (t1 + t2) / math.log(Q_v)

    max_id_err = 0.0
    for n in list(range(4, 2001)) + [4 * 9 * 25 * 49]:
        if mu[n] != 0:
            continue
        Q_t = 10 if n == 900 else (20 if n == 4 * 9 * 25 * 49 else 40)
        err = abs(S_lin_direct(n, Q_t) - S_lin_identity(n, Q_t))
        max_id_err = max(max_id_err, err)
    assert max_id_err < 1e-13

    # Finite-product diagnostic for C_P(1/2) and diagonalization of P_Q(s).
    cp0 = 105.0 / (math.pi ** 4)
    assert abs(cp0 - 1.0779281373) < 1e-9
    zeta_3_2 = sum(n ** (-1.5) for n in range(1, 50000)) + 2.0 / math.sqrt(50000.0)
    cp_half = (24.0 * zeta_3_2 / (math.pi ** 2)) * math.prod(1.0 + 1.0 / ((p ** 2.5) * (p + 1.0)) for p in range(2, 1000) if is_prime[p])
    assert abs(cp_half - 6.8647926113) < 2e-5

    Q_diag = 30
    G_q = sum(1.0 / phi[r] for r in range(1, Q_diag + 1) if mu[r] != 0)
    rho = [0.0] * (Q_diag + 1)
    for d in range(1, Q_diag + 1):
        if mu[d] != 0:
            sub = sum(1.0 / phi[r] for r in range(d, Q_diag + 1, d) if mu[r] != 0)
            rho[d] = mu[d] * d * sub / G_q
    s_test = 0.5 + 14.134725j
    pq_dir = sum(rho[d1] * rho[d2] * lam[(d1 * d2) // math.gcd(d1, d2)] * (((d1 * d2) // math.gcd(d1, d2)) ** (-s_test))
                 for d1 in range(1, Q_diag + 1) if mu[d1] != 0 for d2 in range(1, Q_diag + 1) if mu[d2] != 0)
    pq_diag = sum(mu[r] * math.prod(1.0 + (p ** s_test) for p in factorize(r))
                  * (sum(rho[d] * mu[d] * (d ** (-s_test)) for d in range(r, Q_diag + 1, r) if mu[d] != 0) ** 2)
                  for r in range(1, Q_diag + 1) if mu[r] != 0)
    assert abs(pq_dir - pq_diag) < 1e-12

    # Finite piecewise fourth-moment comparison and 4pk tests.
    N_l2 = 30000
    Q_l2 = isqrt_ceil(N_l2)
    sc2 = N_l2 / (math.log(N_l2) ** 2)
    # Exact 4pk witness at N_4pk = 100,000: S_Q^{lin}(4pk) == -log(2)/log(Q)
    N_4pk = 100000
    Q_4pk = isqrt_ceil(N_4pk)
    max_4pk_err = 0.0
    n_4pk = 0
    for p in range(int(0.375 * Q_4pk) + 1, int(0.5 * math.sqrt(N_4pk)) + 1):
        if not is_prime[p]:
            continue
        for k in range(int(Q_4pk / 3.0) + 1, int(0.5 * math.sqrt(N_4pk)) + 1):
            if k % 2 == 1 and mu[k] == 1:
                n_w = 4 * p * k
                assert N_4pk // 2 < n_w <= N_4pk
                # Verify coefficients of log p algebraically before the floating test.
                coeff = {}
                for d in divisors_of(n_w):
                    if d <= Q_4pk and mu[d] != 0:
                        for x, sign in ((Q_4pk, 1), (d, -1)):
                            for prime, power in factorize(x).items():
                                coeff[prime] = coeff.get(prime, 0) + sign * mu[d] * power
                assert {x: y for x, y in coeff.items() if y} == {2: -1}
                max_4pk_err = max(max_4pk_err, abs(S_lin_direct(n_w, Q_4pk) + math.log(2.0) / math.log(Q_4pk)))
                n_4pk += 1
    assert n_4pk == 70 and max_4pk_err < 1e-14

    # Piecewise compression M = 1 -> 8 -> 32 on (N/2, N]
    l2_vals = []
    for M_bl in (1, 8, 32):
        # Floating geometric ratio for this finite diagnostic.
        ratio = 2.0 ** (-1.0 / M_bl)
        err_l2 = 0.0
        for j in range(M_bl):
            N_hi = int(math.floor(N_l2 * (ratio ** j)))
            N_lo = max(N_l2 // 2, int(math.floor(N_l2 * (ratio ** (j + 1)))))
            Qj = isqrt_ceil(N_hi)
            for n in range(N_lo + 1, N_hi + 1):
                if mu[n] == -1 and not is_prime[n]:
                    val = min(1.0, S_lin_direct(n, Qj) ** 2)
                    err_l2 += val * val
        l2_vals.append(err_l2 / sc2)
    assert l2_vals[2] < l2_vals[1] < l2_vals[0] and l2_vals[2] < 1e-7

    # Exact w_- orthogonality: b_pw(n) * b_pw(N - n) * w_-(n, N - n) === 0 identically!
    for n in range(N_l2 // 2 + 1, N_l2):
        if mu[n] == -1 and mu[N_l2 - n] == -1:
            assert (1 - lam[n] * lam[N_l2 - n]) == 0

    # 6B. Cross-Scale 4-Prime Variance exact closed forms (#2 & #18)
    v_glob = 8.0 + 16.0 * math.log(2.0) - 6.0 * math.log(3.0)
    v_hi = 6.0 * math.log(3.0) - 4.0 * math.log(2.0) - 0.5
    assert abs(v_glob - 12.498681157) < 1e-8 and abs(v_hi - 3.319085010) < 1e-8

    # 6C. Prime, semiprime and flip tests across nine integers.
    rng = random.Random(87006)
    for N in (210, 2310, 10000, 10002, 20004, 30030, 36036, 10001, 15015):
        N2 = N * N
        rP = D_true = D_wm = D_wp = D_evil = D_hyb = 0
        comp_diff = 0
        # Build 100%-prime-supported f_flip^rand in {0, 1, 2} with r_{f_flip}(N) == 0
        f_flip = {}
        for p in range(2, N // 2 + 1):
            if is_prime[p]:
                q = N - p
                if is_prime[q]:
                    if p == q:
                        f_flip[p] = 0
                    else:
                        b = rng.randint(0, 1)
                        f_flip[p] = 2 * b
                        f_flip[q] = 2 * (1 - b)
                else:
                    f_flip[p] = 1
        for p in range(N // 2 + 1, N):
            if is_prime[p] and p not in f_flip:
                f_flip[p] = 1
        r_flip = sum(f_flip[p] * f_flip[N - p] for p in f_flip if (N - p) in f_flip)
        assert r_flip == 0

        for m in range(2, N - 1):
            n = N - m
            if not is_prime[m] and not is_prime[n]:
                w_ev_cc = (1 + (1 if is_prime[m] else 0) * lam[n]) * (1 + lam[m] * (1 if is_prime[n] else 0))
                if w_ev_cc != 1:
                    comp_diff += 1
            if not is_prime[m]:
                continue
            if mu[n] != 0 and big_om[n] <= 2 and spf[n]**7 >= N2:
                if is_prime[n]:
                    rP += 1
                D_true += 1
                wm = 1 - lam[m] * lam[n]
                wp = 1 + lam[m] * lam[n]
                we = (1 + (1 if is_prime[m] else 0) * lam[n]) * (1 + lam[m] * (1 if is_prime[n] else 0))
                D_wm += wm
                D_wp += wp
                D_evil += we
                D_hyb += (wm + we) // 2
        assert comp_diff == 0
        assert D_wm == 2 * (D_true - rP) and D_evil == 2 * (D_true - rP) and D_wp == 2 * rP and D_hyb == 2 * (D_true - rP)
    # Explicit 2*sinh / tanh(z) hyperbolic-addition check on odd/even parity family
    for z_h in (0.5, 1.0, 2.0):
        rho0 = -0.141
        th_z = math.tanh(z_h)
        # Weight (cosh z - sinh z * lam(m)*lam(n)) = cosh z * (1 - tanh z * lam(m)*lam(n))
        rho_z = (rho0 - th_z) / (1.0 - rho0 * th_z)
        assert abs(rho_z - (rho0 * math.cosh(z_h) - math.sinh(z_h)) / (math.cosh(z_h) - rho0 * math.sinh(z_h))) < 1e-14
    print(f"  [Suite 6] 4 IBP identities, non-squarefree error={max_id_err:.1e}, "
          f"70 exact 4pk checks, log error={max_4pk_err:.1e}, "
          f"finite fourth moment={l2_vals[0]:.2e}->{l2_vals[2]:.2e}, "
          "9 parity samples and 3 independent hyperbolic evaluations.")


# =============================================================================
# SUITE 7: FINITE 11-DIMENSIONAL LADDER AND LOCAL IDENTITIES
# =============================================================================
def suite7_flagship85_block12_zero_gl2() -> None:
    print("=== Suite 7: finite ladder, divisor closure and CRT samples ===")

    # 7A. Catch #0 exact rational counterexample D = {1, 2, 3, 5, 30}: 1/Q_min = 129/44 > 23/8 = G(D) <= 15/4 = G(bar D)
    D_set = [1, 2, 3, 5, 30]
    m_n = len(D_set)
    # Solve M * rho = e1 (scaled so rho_1 = 1 => 1/Q_min = (M^{-1})_{0,0})
    A = [[Q(1, (D_set[i] * D_set[j]) // math.gcd(D_set[i], D_set[j])) for j in range(m_n)]
         + [Q(1 if i == 0 else 0)] for i in range(m_n)]
    for col in range(m_n):
        piv = next(r for r in range(col, m_n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(m_n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(m_n + 1)]
    inv_Qmin = A[0][m_n]
    G_D = sum(Q(1, math.prod(p - 1 for p in factorize(d))) for d in D_set)
    bar_D = sorted({r for d in D_set for r in divisors_of(d)})
    G_bar = sum(Q(1, math.prod(p - 1 for p in factorize(r))) for r in bar_D)
    assert inv_Qmin == Q(129, 44) and G_D == Q(23, 8) and G_bar == Q(15, 4)
    assert G_D < inv_Qmin < G_bar

    # 7B. Check Polymath8a Thm 2.4(ii) parameter conditions for r=2, m=11.
    varpi = Q(201, 50000)
    delta = Q(67, 10000)
    theta = Q(1, 2) + 2 * varpi
    assert 168 * varpi + 48 * delta == Q(6231, 6250) < 1 and theta == Q(50804, 100000)
    al = [Q(x, 100000) for x in (16120, 11165, 7444, 4963, 3309, 2206, 1471, 981, 552, 494, 434)]
    be = [Q(x, 100000) for x in (16158, 11203, 7481, 5000, 3346, 2243, 1508, 1018, 590, 531, 477)]
    m_len = len(al)
    assert m_len == 11 and be[0] < Q(1, 6)
    for i in range(m_len - 1):
        assert be[i] > al[i] > be[i + 1]
    # 1. Strict RI odd validity up to m - 2: sum_{i < j} be[i] + 3*be[j] < 1/2
    for j in range(0, m_len - 2, 2):
        assert sum(be[:j]) + 3 * be[j] < Q(1, 2)
    # 2. RI stopping at m: sum_{i < m-1} al[i] + 3*al[m-1] >= 1/2
    assert sum(al[:-1]) + 3 * al[-1] >= Q(1, 2)
    # 3. Theorem A1 recursive r = 2 densely-divisible prime ladder: r*be[k] <= delta + sum_{j > k} al[j]
    assert be[-1] <= delta
    for k in range(m_len):
        if be[k] > delta:
            assert 2 * be[k] <= delta + sum(al[k + 1 :])
    # Rational atanh certificates also handle the constants after cancelling e^gamma.
    run_path(str(CERT / "check.py"))["ladder"]()

    # 7C. Catch #1B exact identity (1 - 1/p)*(1 - 1/(p-1)) === 1 - 2/p & Catch #2 exact Kloosterman lift
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        assert (1 - Q(1, p)) * (1 - Q(1, p - 1)) == 1 - Q(2, p)

    def kl2(x: int, q: int) -> complex:
        s = sum(cmath.exp(2j * math.pi * (x * a + pow(a, -1, q)) / q) for a in range(1, q) if math.gcd(a, q) == 1)
        return s / math.sqrt(q)

    for g, qp, x in [(3, 5, 2), (3, 7, 4), (5, 7, 3), (3, 11, 5)]:
        mu_g = -1  # prime g
        lhs = kl2(g * x, g * qp)
        rhs = mu_g * (g ** -0.5) * kl2(x * pow(g, -1, qp), qp)
        assert abs(lhs - rhs) < 1e-13
    print("  [Suite 7] 129/44>23/8, r=2 finite box and four Kloosterman samples.")


def main() -> int:
    print("SV-87: finite checks and conditional arithmetic only.")
    spf, is_prime, mu, lam, big_om, phi = build_sieve_arrays(100005)
    tables = build_omega_tables(den=200)

    suite1_chen_5mark_and_log0()
    suite2_ultra_rough_and_fubini(tables, spf, is_prime, mu, big_om)
    suite3_mixed_mr_and_2adic(spf, is_prime, lam)
    suite4_sign_preserving_8_15(lam, is_prime)
    suite5_sr1_cone_and_beta_sieve(is_prime)
    suite6_l2_4prime_and_adversaries(spf, is_prime, mu, lam, big_om, phi)
    suite7_flagship85_block12_zero_gl2()

    assert len(OUTWARD_LOG) == 30
    print("PASS: seven finite/diagnostic suites and 30 directed roundings. "
          "No marked distribution theorem or short-interval cancellation is certified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
