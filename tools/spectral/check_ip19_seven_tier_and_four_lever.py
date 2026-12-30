#!/usr/bin/env python3
"""IP-52: numerical model checks and exact finite row comparisons.

Default run uses only the Python standard library and no external data.
Pass --source-json to supply the nine PR #26 cases on stdin (see the card).
No fixed-N asymptotics or joint optimization claims are tested here.
"""
from __future__ import annotations

import json
import math
import sys


class CheckCounter:
    def __init__(self) -> None:
        self.count = 0

    def check(self, cond: bool, msg: str = "") -> None:
        self.count += 1
        if not cond:
            raise AssertionError(msg or f"Assertion #{self.count} failed")


def sieve_primes(limit: int) -> tuple[bytearray, list[int]]:
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i :: i] = bytearray((limit - i * i) // i + 1)
    primes = [i for i in range(2, limit + 1) if s[i]]
    return s, primes


def factor_sqf_omega_lpf(n: int) -> tuple[bool, int, int]:
    """Return (is_squarefree, Omega(n), least_prime_factor)."""
    if n <= 1:
        return True, 0, n
    sqf = True
    om = 0
    lpf = 0
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            if lpf == 0:
                lpf = d
            e = 0
            while x % d == 0:
                e += 1
                om += 1
                x //= d
            if e >= 2:
                sqf = False
        d += 1 if d == 2 else 2
    if x > 1:
        if lpf == 0:
            lpf = x
        om += 1
    return sqf, om, lpf


def gl_nodes_weights(n: int = 32) -> list[tuple[float, float]]:
    out: list[tuple[float, float]] = []
    for i in range(1, (n + 1) // 2 + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, z
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * z * p1 - (k - 1) * p0) / k
            dp = n * (z * p1 - p0) / (z * z - 1.0)
            z -= p1 / dp
        w = 2.0 / ((1.0 - z * z) * dp * dp)
        out.append((-z, w))
        if abs(z) > 1e-15:
            out.append((z, w))
    return out


GL32 = gl_nodes_weights(32)


def quad(fn, a: float, b: float) -> float:
    if b <= a:
        return 0.0
    m = 0.5 * (a + b)
    h = 0.5 * (b - a)
    return h * sum(w * fn(m + h * x) for x, w in GL32)


def compute_gamma_em() -> float:
    n = 10000
    h = sum(1.0 / k for k in range(1, n + 1))
    return h - math.log(n) - 1.0 / (2.0 * n) + 1.0 / (12.0 * n * n) - 1.0 / (120.0 * n ** 4)


def j_g_box(a: float, b: float) -> float:
    """Ordered 3-prime simplex volume / 6 on x_i in [a, b], sum x_i = 1."""
    def f(x: float) -> float:
        lo = max(a, 1.0 - b - x)
        hi = min(b, 1.0 - a - x)
        if hi <= lo:
            return 0.0
        return math.log((hi / (1.0 - x - hi)) / (lo / (1.0 - x - lo))) / (x * (1.0 - x))

    cuts = sorted({a, b} | {c for c in (1.0 - 2.0 * a, 1.0 - 2.0 * b, 1.0 - a - b) if a < c < b})
    return sum(quad(f, cuts[i], cuts[i + 1]) for i in range(len(cuts) - 1)) / 6.0


def j_4_quad(a: float) -> float:
    def f2(s: float) -> float:
        return (2.0 / s) * math.log((s - a) / a) if s > 2.0 * a else 0.0

    def f3(s: float) -> float:
        return quad(lambda x: f2(s - x) / x, a, s - 2.0 * a) if s > 3.0 * a else 0.0

    return quad(lambda x: f3(1.0 - x) / x, a, 1.0 - 3.0 * a) / 24.0


def j_5_quad(a: float) -> float:
    def f2(s: float) -> float:
        return (2.0 / s) * math.log((s - a) / a) if s > 2.0 * a else 0.0

    def f3(s: float) -> float:
        return quad(lambda x: f2(s - x) / x, a, s - 2.0 * a) if s > 3.0 * a else 0.0

    def f4(s: float) -> float:
        return quad(lambda x: f3(s - x) / x, a, s - 3.0 * a) if s > 4.0 * a else 0.0

    return quad(lambda x: f4(1.0 - x) / x, a, 1.0 - 4.0 * a) / 120.0


def e_and_a4_quad(a: float) -> tuple[float, float]:
    def f2(s: float) -> float:
        return (2.0 / s) * math.log((s - a) / a) if s > 2.0 * a else 0.0

    def f3(s: float) -> float:
        return quad(lambda x: f2(s - x) / x, a, s - 2.0 * a) if s > 3.0 * a else 0.0

    e_val = quad(lambda s: f2(s) * f3(1.0 - s), 0.5, 1.0 - 3.0 * a) / 12.0

    def f4_lb(s_tot: float, b_lo: float) -> float:
        if s_tot <= 4.0 * b_lo:
            return 0.0

        def g2(t: float) -> float:
            return (2.0 / t) * math.log((t - b_lo) / b_lo) if t > 2.0 * b_lo else 0.0

        def g3(t: float) -> float:
            return quad(lambda u: g2(t - u) / u, b_lo, t - 2.0 * b_lo) if t > 3.0 * b_lo else 0.0

        return quad(lambda u: g3(s_tot - u) / u, b_lo, s_tot - 3.0 * b_lo)

    kink = 0.5 - a
    a4_val = (
        quad(lambda x5: f4_lb(1.0 - x5, 0.5 - x5) / x5, 1.0 / 3.0, kink)
        + quad(lambda x5: f4_lb(1.0 - x5, a) / x5, kink, 1.0 - 4.0 * a)
    ) / 24.0
    return e_val, a4_val


def dickman_rho_eval(u_val: float, u_max: int = 8, order: int = 50) -> float:
    """Approximate Dickman-de Bruijn rho(u) via midpoint Taylor
    expansion on each unit interval [k, k+1] around u_0 = k + 0.5 (|s| <= 1/2).
    """
    if u_val <= 1.0:
        return 1.0
    # coeffs[k][n] = n-th Taylor coeff of rho(k + 0.5 + s) on [k, k+1]
    coeffs: list[list[float]] = [[0.0] * (order + 1) for _ in range(u_max)]
    coeffs[0][0] = 1.0
    for k in range(1, u_max):
        c = coeffs[k]
        prev = coeffs[k - 1]
        mid_u = k + 0.5
        # Notice c[1..] depend only on prev[0..] (not on c[0]!)
        for n in range(order):
            c[n + 1] = -(n * c[n] + prev[n]) / ((n + 1) * mid_u)
        # Enforce exact continuity at u = k: sum c[n]*(-0.5)^n == sum prev[n]*(+0.5)^n
        rhs_k = sum(prev[n] * (0.5 ** n) for n in range(order + 1))
        tail_k = sum(c[n] * ((-0.5) ** n) for n in range(1, order + 1))
        c[0] = rhs_k - tail_k
    k_idx = min(int(u_val), u_max - 1)
    s = u_val - (k_idx + 0.5)
    c = coeffs[k_idx]
    return sum(c[n] * (s ** n) for n in range(order + 1))


def suite1_seven_tier_continuum(ck: CheckCounter, primes: list[int]) -> tuple[float, float]:
    # Tier 1: 6*J_4(1/5) < 1/10 < 5/48
    j4_15 = j_4_quad(0.2)
    ck.check(abs(6.0 * j4_15 - 0.089318080364) < 1e-10, "T1 6*J_4(1/5)")
    ck.check(6.0 * j4_15 < 0.1 < 5.0 / 48.0, "T1 6*J_4 < 1/10 < 5/48")

    # Tier 2: gamma = 8*log(3/2)
    gamma_t2 = 8.0 * math.log(1.5)
    ck.check(abs(gamma_t2 - 3.243720864865) < 1e-11, "T2 gamma=8*log(3/2)")

    # Tier 3 (ip19_plain): 2*J_G(1/5) & transcendental root tau(0)
    jg_15 = j_g_box(0.2, 0.5)
    ck.check(abs(2.0 * jg_15 - 0.637828193310) < 1e-10, "T3 2*J_G(1/5)")

    def psi_plain(tau: float) -> float:
        s_rough = math.log((1.0 - tau) / tau)

        def f_k2(x1: float) -> float:
            lo2, hi2 = 0.2, min(tau, 1.0 - tau - x1)
            if hi2 <= lo2:
                return 0.0
            return math.log((hi2 / (1.0 - x1 - hi2)) / (lo2 / (1.0 - x1 - lo2))) / (x1 * (1.0 - x1))

        def f_g(x1: float) -> float:
            lo_g, hi_g = max(0.2, 1.0 - x1 - tau), min(tau, 0.8 - x1)
            if hi_g <= lo_g:
                return 0.0
            return math.log((hi_g / (1.0 - x1 - hi_g)) / (lo_g / (1.0 - x1 - lo_g))) / (x1 * (1.0 - x1))

        cuts_k2 = sorted({0.2, tau} | {c for c in (1.0 - 2.0 * tau, 0.8 - tau) if 0.2 < c < tau})
        k2 = 0.5 * sum(quad(f_k2, cuts_k2[i], cuts_k2[i + 1]) for i in range(len(cuts_k2) - 1))
        cuts_g = sorted({0.2, tau} | {c for c in (0.8 - tau, 1.0 - 2.0 * tau) if 0.2 < c < tau})
        g_v = sum(quad(f_g, cuts_g[i], cuts_g[i + 1]) for i in range(len(cuts_g) - 1)) / 6.0

        def i3(s_val: float) -> float:
            if s_val <= 0.6:
                return 0.0
            return quad(lambda x2: math.log(((s_val - x2 - 0.2) / 0.2) ** 2) / (x2 * (s_val - x2)), 0.2, s_val - 0.4)

        q_tot = quad(lambda x1: i3(1.0 - x1) / x1, 0.2, 0.4) / 24.0
        q_hit = quad(lambda x1: i3(1.0 - x1) / x1, 0.2, min(tau, 0.4)) / 6.0
        return 1.0 - s_rough - k2 - 2.0 * g_v - (q_hit - q_tot)

    lo, hi = 0.350, 0.352
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        if psi_plain(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    tau0 = 0.5 * (lo + hi)
    ck.check(abs(tau0 - 0.351052865367) < 1e-10, f"T3 tau(0)={tau0}")

    # Tier 4 & Tier 7 shared J_G(1/8, 197/400) > 1/2 & Tier 7 constants
    jg_t4 = j_g_box(0.125, 197.0 / 400.0)
    ck.check(abs(jg_t4 - 0.502841165285) < 1e-10 and jg_t4 > 0.5, "T4/T7 J_G(1/8, 197/400)")
    ck.check(abs(math.log(4.0) - 1.386294361120) < 1e-11, "T7 J_2(1/5) = log 4")
    # The piecewise monotone g attains its extrema at endpoints or its kink.
    a, b, beta = 1 / 8, 197 / 400, 1 / 5
    values = []
    for x in (beta, 1 - a - b, b):
        c = max(a, 1 - b - x)
        values.append(math.log((1 - x - c) / c))
    ck.check(abs(max(values) - min(values) - math.log(123 / 50)) < 1e-11, "T7 osc = log(123/50)")
    # Harmonic sum on P_9# = 23# = 223,092,870
    h_p9 = sum(1.0 / (p - 1.0) for p in primes if 23 < p <= math.isqrt(223092870))
    ck.check(abs(h_p9 - 1.034892160285) < 1e-10 and h_p9 > 1.0, "T7 P_9# harmonic sum > 1")

    # Tier 5 (c2cb35c, sixth.py): kappa_6 = 2*J_G(1/6) + 6*J_5(1/6)
    jg_16 = j_g_box(1.0 / 6.0, 0.5)
    j5_16 = j_5_quad(1.0 / 6.0)
    kappa6 = 2.0 * jg_16 + 6.0 * j5_16
    ck.check(abs(jg_16 - 0.420663120207) < 1e-10, "T5 J_G(1/6)")
    ck.check(abs(j5_16 - 0.000874477750) < 1e-10, "T5 J_5(1/6)")
    ck.check(abs(kappa6 - 0.846573106911) < 1e-10, "T5 kappa_6")

    # Tier 6 (d52a4c0 -> f367835): a_* (<=4 factors) & a_all (all-composite 5-prime long-edge)
    lo, hi = 0.138, 0.139
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if 2.0 * j_g_box(mid, 0.5) > 1.0:
            lo = mid
        else:
            hi = mid
    a_star = 0.5 * (lo + hi)
    ck.check(abs(a_star - 0.138501013818) < 1e-10, f"T6a a_*={a_star}")

    # Test the residual at the quoted point, without solving for this root.
    a_all = 0.145031901029018
    jg_aa = j_g_box(a_all, 0.5)
    j5_aa = j_5_quad(a_all)
    e_aa, a4_aa = e_and_a4_quad(a_all)
    lam_aa = 2.0 * jg_aa + 6.0 * j5_aa - 2.0 * e_aa + 4.0 * a4_aa
    ck.check(abs(a4_aa - 0.00017813491569) < 1e-10 and abs(lam_aa - 1.0) < 1e-10, f"T6b Lambda={lam_aa}")
    ck.check(0.125 < a_star < 1.0 / 7.0 < a_all < 1.0 / 6.0 < 0.2, "Numerical threshold ordering")
    print(f"  [Suite 1] PASS: 6J4={6*j4_15:.9f}, tau0={tau0:.9f}, k6={kappa6:.9f}, a*={a_star:.9f}, a_all={a_all:.9f}, P9#={h_p9:.4f}>1")
    return a_star, a_all


TARGETS = (2038, 2310, 4096, 15658, 16384, 20014, 30030)


def window(n: int, is_p: bytearray) -> list[int]:
    return [m for m in range(n // 4 + 1, (3 * n - 1) // 4 + 1) if is_p[n - m]]


def first_mismatch(n: int, removed: list[int], added: list[int], is_p: bytearray) -> int:
    """Compare all ordinary rows, including the mass row, from source sites."""
    original = set(window(n, is_p))  # Targets m with N-m prime.
    pp = {n - m for m in original if is_p[m]}
    gone = pp | set(removed)
    if (len(gone) != len(pp) + len(removed) or len(added) != len(set(added))
            or any(n - s not in original for s in gone)
            or any(not n < 4 * s < 3 * n or is_p[s] or is_p[n - s] for s in added)):
        raise ValueError(f"Invalid replacement sites at N={n}")
    return next((d for d in range(1, n)
                 if sum((n - s) % d == 0 for s in gone)
                 != sum((n - s) % d == 0 for s in added)), n)


def check_source_cases(ck: CheckCounter, is_p: bytearray) -> None:
    cases = json.load(sys.stdin)["cases"]
    expected = [(194, 15), (2978, 57), (1838, 43), (15658, 127), (15658, 127),
                (15898, 127), (15898, 127), (16622, 129), (16622, 129)]
    misses_at_floor = 0
    for case, (n, d) in zip(cases, expected, strict=True):
        ck.check(n == case["n"], "Unexpected order of source.json cases")
        first = first_mismatch(n, case["removed"], case["added"], is_p)
        ck.check(first == d and d > math.isqrt(n) and (d - 1)**1000 < n**507,
                 f"N={n} first mismatch d={first}")
        misses_at_floor += first**1000 <= n**507
    ck.check(misses_at_floor == 8, "Failures at floor(N^0.507)")
    print(f"  [Optional] PASS: first mismatches (N,d)={expected}, failures at floor={misses_at_floor}")


def suite2_finite_rows(ck: CheckCounter, is_p: bytearray) -> None:
    triad = [(15658, 868, 119, (3, 5)), (16384, 905, 138, (3, 5)), (30030, 1566, 846, ())]
    for n, exp_m, exp_p, exp_act in triad:
        w0 = window(n, is_p)
        act = tuple(p for p in range(2, n) if p**6 <= n and is_p[p] and any(m % p == 0 for m in w0))
        ck.check((len(w0), sum(is_p[m] for m in w0), act) == (exp_m, exp_p, exp_act), f"triad {n}")

    for n in TARGETS:
        factors = (factor_sqf_omega_lpf(m) for m in window(n, is_p))
        ck.check(not any(sqf and om == 5 and lpf > n**0.145031901029018 for sqf, om, lpf in factors),
                 f"0 rough squarefree 5-primes N={n}")

    # On this window C1-C3-C7-C11 is 3, supported on the two primes and 85.
    w128 = window(128, is_p)
    coeff = {m: 1 - sum(m % d == 0 for d in (3, 7, 11)) for m in w128}
    ck.check({m: v for m, v in coeff.items() if v} == {61: 1, 67: 1, 85: 1}, "N=128 cap-2 obstruction")
    delta = {61: -1, 67: -1, 85: 2, 45: -1, 75: -1, 81: 1, 87: 1}
    ck.check(delta.keys() <= set(w128) and all(0 <= 1 + delta.get(m, 0) <= 3 for m in w128)
             and all(delta.get(m) == -1 for m in w128 if is_p[m]), "N=128 cap-3 witness")
    for d in range(1, 13):
        ck.check(sum(delta.get(m, 0) for m in w128 if m % d == 0) == 0, f"N=128 row {d}")

    # PR #26, Boolean source replacement, section 6.
    ck.check(first_mismatch(194, [89, 103, 139], [51, 65, 69, 75, 99, 145], is_p) == 15,
             "N=194 first mismatched row")
    print("  [Suite 2] PASS: three families, seven rough counts, N=128 caps, N=194 first mismatch d=15")


def suite3_model_and_hybrid(
    ck: CheckCounter, is_p: bytearray, primes: list[int], a_star: float, a_all: float
) -> None:
    # 3A. Continuous model: rho(r - 1) at five cutoffs (r=5, 6, 1/a_all, 1/a_*, 8)
    r_vals = [5.0, 6.0, 1.0 / a_all, 1.0 / a_star, 8.0]
    rho_vals = [dickman_rho_eval(r - 1.0) for r in r_vals]
    # Five decreasing values from rho(4) ~ 4.9109e-3 down to rho(7) ~ 8.7457e-7 (>5600x drop!)
    for i in range(len(rho_vals) - 1):
        ck.check(rho_vals[i] > rho_vals[i + 1] > 0.0, f"Dickman monotone drop {i}")
    drop_ratio = rho_vals[0] / rho_vals[-1]
    ck.check(abs(rho_vals[0] - 0.004910925648) < 1e-11 and abs(rho_vals[-1] - 8.74566995e-7) < 1e-12, "rho(4) & rho(7)")
    ck.check(drop_ratio > 5615.0, f"Model rho(4) / rho(7) ratio={drop_ratio:.1f}x")

    # Two different perturbations. Compare every row required by joint.py.
    w = window(15658, is_p)
    for sqf_only, expected in ((False, (19, 12)), (True, (29, 15))):
        changes = {}
        for m in w:
            sqf, om, lpf = factor_sqf_omega_lpf(m)
            active = lpf**6 > 15658 and (sqf or not sqf_only)
            changes[m] = (-1)**om if active else 0
        ck.check(all(changes[m] == -1 for m in w if is_p[m]), "Zero prime mass")
        ck.check(all(changes[m] == 0 for m in w if m % 3 == 0 or m % 5 == 0), "Two frozen rows")
        dc = {d: sum(v for m, v in changes.items() if m % d == 0) for d in range(1, 126)}
        ck.check((dc[1], dc[7]) == expected and sum(v != 0 for v in dc.values()) == 31,
                 f"N=15658 squarefree only={sqf_only} row mismatches")
    # 3C. Exact Primorial Activation Ladder: smallest r with p_{r+1} <= (P_r#)^a
    thresholds = [(0.2, 8), (1.0 / 6.0, 10), (a_all, 11), (a_star, 12), (0.125, 13)]
    for a_exp, exp_r in thresholds:
        log_pr = 0.0
        first_r = None
        for r in range(1, 20):
            log_pr += math.log(primes[r - 1])
            p_next = primes[r]
            if math.log(p_next) <= a_exp * log_pr:
                first_r = r
                break
        ck.check(first_r == exp_r, f"Primorial activation a={a_exp:.6f} -> P_{first_r}# != P_{exp_r}#")
    print(f"  [Suite 3] PASS: rho(4)/rho(7)={drop_ratio:.1f}, both hybrid weights fail 31/125 rows, ladder 8/10/11/12/13")


def suite4_deletion_and_reference(
    ck: CheckCounter, is_p: bytearray, gamma_em: float, a_star: float, a_all: float
) -> None:
    total_rows = 0
    for n in TARGETS:
        w = set(window(n, is_p))
        composites = {m for m in w if not is_p[m]}
        covered = set()
        for d in range(2, n // 4 + 1):
            # Pointwise equality on the entire row implies equality for any
            # signed weights and zero quadratic deviations there.
            row = {m for m in range((n // (4 * d) + 1) * d, (3 * n - 1) // 4 + 1, d) if m in w}
            ck.check(row <= composites, f"A_del N={n} d={d}")
            covered.update(row)
            total_rows += 1
        ck.check(covered == composites, f"Composite coverage N={n}")
    ck.check(total_rows == 22623, "A_del row count")

    # Reference scale only. No SV-122, SV-123 or joint constraints enter here.
    ratios = []
    for a, expected in ((a_all, 10811.57), (a_star, 21462.60)):
        r = 1.0 / a
        ck.check(2 <= r / 2 <= 4, "Linear sieve formula range")
        gap = r * math.exp(-gamma_em) - 4 * math.log(r / 2 - 1)
        ratios.append(gap / dickman_rho_eval(r - 1))
        ck.check(abs(ratios[-1] - expected) < 0.01, f"Model ratio at a={a}")
    print(f"  [Suite 4] PASS: A_del {total_rows} rows, reference ratios {ratios[0]:.2f}, {ratios[1]:.2f}")


def main() -> None:
    if sys.argv[1:] not in ([], ["--source-json"]):
        raise SystemExit("Usage: check_ip19_seven_tier_and_four_lever.py [--source-json]")
    ck = CheckCounter()
    is_p, primes = sieve_primes(60000)
    gamma_em = compute_gamma_em()
    ck.check(abs(gamma_em - 0.5772156649015329) < 1e-13, "gamma_EM")
    print("=== IP-52: numerical models and finite row checks ===")
    a_star, a_all = suite1_seven_tier_continuum(ck, primes)
    suite2_finite_rows(ck, is_p)
    suite3_model_and_hybrid(ck, is_p, primes, a_star, a_all)
    suite4_deletion_and_reference(ck, is_p, gamma_em, a_star, a_all)
    if sys.argv[1:]:
        check_source_cases(ck, is_p)
    print(f"PASS ({ck.count} checks). No fixed-N asymptotic estimate.")


if __name__ == "__main__":
    main()
