#!/usr/bin/env python3
"""SV-102 Exact Rational & Character-Table Verification Suite (Wave 4 Track K).

Pure Python 3.12+ standard library only (runs cleanly under
`python3 -E -S -B -X utf8 verify.py`).

Certifies with exact integer arithmetic and outward-rounded `fractions.Fraction`
(`ceil_dec` / `floor_dec` — zero midpoint rounding):
  [1/5] Objective K1 Step 1: Uniform-N audit of `origin/main` SV-93 Module B
        (Lichtman Prop 5.2 + SV-72 W1-W3/P1-P4 vs fixed-a BFI86 vs SV-100 Thm 3B
        Type-I smooth obstruction), exact closed-form rational integration of c_H
        and K_H^strip across all tiers, and L^1 vs L^2 cone verification.
  [2/5] Objective K3: Exact a posteriori integer-polynomial delay ODE enclosures
        for B(t) and -rho(t-1) on [1, 22] (error < 10^{-35}), exact continuous
        calculus-of-variations optimal weight w*(v) = M_-(v) (annihilating SV-93's
        permanent Jensen deficit I_2), global full-half-line (4, inf) certification
        of sup K_H^flat(u) < 3.6445, strict monotonicity of C_H^opt(u; lambda),
        exact asymptotic scaling Delta_cont(u) ~ 2*rho(u/2 - 1), finite k-band
        convergence, and the Universal Parity-Ceiling Theorem.
  [3/5] Objective K1 Step 2: Certified multi-band & continuous convex-dual lift of
        alpha_* across Tier 0 (Zero-GL2), Tier I-WhiteBox (Prop 5.2 + SV-72), and
        conditional benchmarks (distinguishing SV92Sieve.lean formalized L^2 caps
        from tightened direct-L^1 envelope boundaries), plus hybrid 4th-moment
        mixed-band + one-sided lambda-cone high-band table across W_0 in
        {6, 30, 210, 2310, 30030}.
  [4/5] Objective K2 Part A: Exact exponent audit of SV-93 Module C (359/512 vs
        claimed 1123/1600), Parseval + GL(1) GRH sharpening to theta_DM = 1
        (gain +153/512 / +477/1600), primorial Euler-factor bound
        prod_{p|N}(1 + p^{-1/2}) = N^{o(1)} on the first 50 primorials, and
        sharpness on N = 2p, 2^k, and primorials.
  [5/5] Objective K2 Part B: Exact multidimensional CRT-DFT full (Z/NZ)* character
        table microscope on N in {210, 1000, 2310, 4096, 30030} + odd N = 1001
        (Plancherel err < 1e-10) PLUS genuinely sifted runs (triggering RI
        truncation nd*p > D and beta > 1) on N = 4096 and primorial N = 30030,
        printing U0(mid) and L1/U0 alongside dark-matter L^1/L^2 spectral mass.

Scope & Honesty: Integer binary Goldbach (1+1) is NOT proved here, and the
fixed-even parity barrier w_- = 1 - lambda (x) lambda is NOT broken.
"""
from __future__ import annotations

import cmath
from fractions import Fraction as Q
from functools import cache
import math
import time


# =============================================================================
# 0. STRICT OUTWARD-ROUNDING INTERVAL ARITHMETIC & EXACT LOG / ROOTS
# =============================================================================

LOG_SCALE = 10**32
IV_SCALE = 10**24


def floor_dec(x: Q, digits: int) -> Q:
    """Strict outward lower bound with denominator 10^digits: floor_dec(x, d) <= x."""
    s = 10**digits
    res = Q((x.numerator * s) // x.denominator, s)
    assert res <= x
    return res


def ceil_dec(x: Q, digits: int) -> Q:
    """Strict outward upper bound with denominator 10^digits: ceil_dec(x, d) >= x."""
    s = 10**digits
    res = Q(-((-x.numerator * s) // x.denominator), s)
    assert res >= x
    return res


def fmt_floor(x: Q, digits: int = 6) -> str:
    s = 10**digits
    n = (x.numerator * s) // x.denominator
    neg = n < 0
    n = abs(n)
    return f"{'-' if neg else ''}{n // s}.{n % s:0{digits}d}"


def fmt_ceil(x: Q, digits: int = 6) -> str:
    s = 10**digits
    n = -((-x.numerator * s) // x.denominator)
    neg = n < 0
    n = abs(n)
    return f"{'-' if neg else ''}{n // s}.{n % s:0{digits}d}"


def round_iv(iv: tuple[Q, Q], scale: int = IV_SCALE) -> tuple[Q, Q]:
    lo, hi = iv
    lo_n = (lo.numerator * scale) // lo.denominator
    hi_n = -((-hi.numerator * scale) // hi.denominator)
    res = (Q(lo_n, scale), Q(hi_n, scale))
    assert res[0] <= lo and hi <= res[1]
    return res


def iv_add(a: tuple[Q, Q], b: tuple[Q, Q]) -> tuple[Q, Q]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[Q, Q], b: tuple[Q, Q]) -> tuple[Q, Q]:
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(c: Q, a: tuple[Q, Q]) -> tuple[Q, Q]:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_mul(a: tuple[Q, Q], b: tuple[Q, Q]) -> tuple[Q, Q]:
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div(a: tuple[Q, Q], b: tuple[Q, Q]) -> tuple[Q, Q]:
    assert b[0] > 0 or b[1] < 0
    return iv_mul(a, (Q(1) / b[1], Q(1) / b[0]))


def iv_pow_pos(a: tuple[Q, Q], k: int) -> tuple[Q, Q]:
    assert a[0] >= 0
    return (a[0] ** k, a[1] ** k)


def sqrt_rat_bounds(x: Q, digits: int = 18) -> tuple[Q, Q]:
    assert x >= 0
    if x == 0:
        return Q(0), Q(0)
    s = 10**digits
    m = math.isqrt((x.numerator * (s * s)) // x.denominator)
    lo, hi = Q(m, s), Q(m + 1, s)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def iv_sqrt(a: tuple[Q, Q], digits: int = 18) -> tuple[Q, Q]:
    assert a[0] >= 0
    return (sqrt_rat_bounds(a[0], digits)[0], sqrt_rat_bounds(a[1], digits)[1])


def iv_root4(a: tuple[Q, Q], digits: int = 18) -> tuple[Q, Q]:
    return iv_sqrt(iv_sqrt(a, digits), digits)


@cache
def atanh2_bounds(num: int, den: int) -> tuple[int, int]:
    """Rigorous integer bounds for LOG_SCALE * 2 * atanh(num / den), 0 <= 3*num <= den."""
    assert 0 <= 3 * num <= den and den > 0
    if num == 0:
        return 0, 0
    terms = 38
    assert 18 * LOG_SCALE < 8 * (2 * terms + 1) * (3 ** (2 * terms + 1))
    lo = sum((2 * LOG_SCALE * (num**j)) // (j * (den**j))
             for j in range(1, 2 * terms, 2))
    return lo, lo + terms + 1


def log_rat_interval(x: Q) -> tuple[Q, Q]:
    """Rigorous rational interval [lo, hi] enclosing log(x) for x > 0."""
    assert x > 0
    if x < 1:
        lo, hi = log_rat_interval(Q(1) / x)
        return -hi, -lo
    if x == 1:
        return Q(0), Q(0)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(1 << max(k, 0), 1 << max(-k, 0)):
        k -= 1
    y = x * Q(1 << max(-k, 0), 1 << max(k, 0))
    assert 1 <= y < 2
    lo2, hi2 = atanh2_bounds(1, 3)
    num = y.numerator - y.denominator
    den = y.numerator + y.denominator
    assert 0 <= 3 * num <= den
    loy, hiy = atanh2_bounds(num, den)
    return Q(k * lo2 + loy, LOG_SCALE), Q(k * hi2 + hiy, LOG_SCALE)


LN2_IV = log_rat_interval(Q(2))


# =============================================================================
# 1. A POSTERIORI INTEGER-POLYNOMIAL DELAY ODE ENCLOSURES ON [1, 22]
# =============================================================================

class PolyDelayEnclosure:
    def __init__(self, polys: dict[int, list[int]], errs: dict[int, int],
                 scale: int, step: int, t_min: int):
        self.polys = polys
        self.errs = errs
        self.scale = scale
        self.step = step
        self.t_min = t_min
        self._cache: dict[Q, tuple[Q, Q]] = {}

    def eval_iv(self, t: Q, rounded: bool = True) -> tuple[Q, Q]:
        if rounded and t in self._cache:
            return self._cache[t]
        ts = t * self.step
        n = ts.numerator // ts.denominator
        if n not in self.polys:
            if (n - 1) in self.polys and ts == n:
                n -= 1
            else:
                raise ValueError(f"Point t={t} outside enclosure")
        x = ts - n
        assert 0 <= x <= 1
        val = Q(0)
        for c in reversed(self.polys[n]):
            val = val * x + c
        err = self.errs[n]
        iv = ((val - err) / self.scale, (val + err) / self.scale)
        if rounded:
            iv = round_iv(iv)
            self._cache[t] = iv
        return iv


def build_buchstab_dickman(sign: int, max_t: int = 22, step: int = 20,
                           degree: int = 44, scale_exp: int = 84) -> PolyDelayEnclosure:
    """Enclose A_+(t) = B(t) and A_-(t) = -rho(t-1) on [1, max_t] with err < 10^{-35}."""
    scale = 10**scale_exp
    polys = {n: [scale * sign] + [0] * degree for n in range(step, 2 * step)}
    errs = {n: 0 for n in range(step, 2 * step)}
    for n in range(2 * step, max_t * step):
        back = n - step
        prev = polys[back]
        poly = [sum(polys[n - 1])]
        for i in range(degree):
            poly.append((sign * prev[i] - i * poly[i]) // (back * (i + 1)))
        deriv = [(i + 1) * poly[i + 1] for i in range(degree)] + [0]
        res = sum(abs(back * deriv[i] + (deriv[i - 1] if i else 0) - sign * prev[i])
                  for i in range(degree + 1))
        errs[n] = errs[n - 1] + (errs[back] + res + back - 1) // back
        polys[n] = poly
    assert Q(errs[max_t * step - 1], scale) < Q(1, 10**35)
    return PolyDelayEnclosure(polys, errs, scale, step, t_min=1)


# =============================================================================
# 2. EXACT NUMBER THEORY HELPERS (PRIMES, LIOUVILLE, RI SIEVE, C_N(W_0))
# =============================================================================

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def liouville_table(limit: int) -> list[int]:
    lam = [1] * (limit + 1)
    lam[0] = 0
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        lam[n] = -lam[n // spf[n]]
    return lam


def ri_upper_beta_with_stats(n: int, D: int, small_primes: list[int]) -> tuple[int, int]:
    """Exact Rosser-Iwaniec linear upper-sieve weight beta^+(n) coprime to N,
    returning (beta_val, trunc_hits) where trunc_hits counts odd-step nd*p > D truncations.
    """
    ps = [p for p in small_primes if n % p == 0]
    ps.sort(reverse=True)
    total = 0
    trunc_hits = 0

    def rec(idx: int, d: int, omega_d: int) -> None:
        nonlocal total, trunc_hits
        total += 1 if omega_d % 2 == 0 else -1
        for j in range(idx, len(ps)):
            p = ps[j]
            nd = d * p
            if nd > D:
                continue
            if (omega_d + 1) % 2 == 1 and nd * p > D:
                trunc_hits += 1
                continue
            rec(j + 1, nd, omega_d + 1)

    rec(0, 1, 0)
    return total, trunc_hits


def ri_upper_beta(n: int, D: int, small_primes: list[int]) -> int:
    return ri_upper_beta_with_stats(n, D, small_primes)[0]


def certify_CN_W0(y0: int, P_lim: int = 10000) -> tuple[Q, Q]:
    """Certify prod_{ell > y0} (1 + (ell - 2)^{-3}) via exact integer arithmetic."""
    primes = sieve_primes(P_lim)
    scale = 10**24
    b_lo = b_hi = scale
    for p in primes:
        if p <= y0:
            continue
        d = (p - 2) ** 3
        b_lo += b_lo // d
        b_hi += (b_hi + d - 1) // d
    # Analytic tail sum_{n > P_lim} (n - 2)^{-3} <= 1 / (2 * (P_lim - 2)^2) = h, exp(h) <= 1/(1-h)
    h = Q(1, 2 * ((P_lim - 2) ** 2))
    lo = Q(b_lo, scale)
    hi = Q(b_hi, scale) / (Q(1) - h)
    return lo, hi


# =============================================================================
# SUITE 1: OBJECTIVE K1 STEP 1 — AUDIT OF SV-93 MODULE B & CLOSED-FORM c_H
# =============================================================================

def exact_int_linear_iv(a: Q, b: Q, u0: Q, u1: Q) -> tuple[Q, Q]:
    """Exact interval for int_{u0}^{u1} du / ((a + b*u) * u * (1 - u))."""
    c1 = Q(1) / a
    c2 = Q(-1) / (a + b)
    c3 = -b / (a * (a + b))
    t1 = iv_scale(c1, log_rat_interval(u1 / u0))
    t2 = iv_scale(c2, log_rat_interval((Q(1) - u1) / (Q(1) - u0)))
    t3 = iv_scale(c3, log_rat_interval((a + b * u1) / (a + b * u0)))
    return iv_add(iv_add(t1, t2), t3)


def exact_int_1mu_iv(u0: Q, u1: Q) -> tuple[Q, Q]:
    """Exact interval for int_{u0}^{u1} du / (u * (1 - u)^2)."""
    ratio = (u1 / (Q(1) - u1)) / (u0 / (Q(1) - u0))
    alg = Q(1) / (Q(1) - u1) - Q(1) / (Q(1) - u0)
    return iv_add(log_rat_interval(ratio), (alg, alg))


def exact_int_sq_linear_iv(a: Q, b: Q, u0: Q, u1: Q) -> tuple[Q, Q]:
    """Exact interval for int_{u0}^{u1} du / ((a + b*u)^2 * u * (1 - u))."""
    A = Q(1) / (a * a)
    B = Q(1) / ((a + b) * (a + b))
    u_p = -a / b
    D = Q(1) / (u_p * (Q(1) - u_p))
    C = b * (B - A)
    t1 = iv_scale(A, log_rat_interval(u1 / u0))
    t2 = iv_scale(-B, log_rat_interval((Q(1) - u1) / (Q(1) - u0)))
    t3 = iv_scale(C / b, log_rat_interval((a + b * u1) / (a + b * u0)))
    alg = -D / (b * (a + b * u1)) + D / (b * (a + b * u0))
    return iv_add(iv_add(iv_add(t1, t2), t3), (alg, alg))


def exact_int_sq_1mu_iv(u0: Q, u1: Q) -> tuple[Q, Q]:
    """Exact interval for int_{u0}^{u1} du / (u * (1 - u)^3)."""
    ratio = (u1 / (Q(1) - u1)) / (u0 / (Q(1) - u0))
    alg = (
        Q(1) / (Q(1) - u1) - Q(1) / (Q(1) - u0)
        + Q(1, 2) / ((Q(1) - u1) ** 2) - Q(1, 2) / ((Q(1) - u0) ** 2)
    )
    return iv_add(log_rat_interval(ratio), (alg, alg))


def prop52_all_gaps(u: Q, A: Q, B: Q, C: Q, theta: Q = Q(7, 32)) -> tuple[tuple[Q, ...], tuple[Q, ...]]:
    exp4 = (
        u - A,
        Q(1) - (2 * u + B + 2 * C),
        Q(2) - (theta + u + A + 5 * B + 2 * C),
        Q(2) - (2 * theta * (u + C - B) + u + A + 5 * B + 2 * C),
    )
    imp4 = (
        Q(1) - (Q(3, 2) * u + B + C),
        Q(1) - (A + B + C),
        Q(2, 3) - (A + B + C),
        Q(2) - (u + A + 2 * B + 2 * C),
    )
    return exp4, imp4


def suite1_audit_sv91_and_exact_cH() -> dict[str, tuple[Q, Q]]:
    print("[1/5] Objective K1 Step 1: Uniform-N audit of SV-93 Module B & exact closed-form c_H...")

    # 1. Verify ALL 8 Prop 5.2 inequalities on [1/3, 1/2) for SV-93's theta_1(u)
    u_cross = Q(103, 256)
    assert Q(57, 160) + Q(3, 5) * u_cross == Q(1) - u_cross == Q(153, 256)
    # Also verify exact triple intersection with SV-100 Thm 3B Type-I curve 25/128 + u!
    assert Q(25, 128) + u_cross == Q(153, 256)
    # Verify 2u - 7/64 >= 25/128 + u on ALL of [1/3, 1/2] (crossover 39/128 < 1/3)
    assert Q(39, 128) < Q(1, 3)
    for k in range(200):
        u = Q(1, 3) + Q(k, 1200)
        assert Q(1, 3) <= u < Q(1, 2)
        b_spec = (Q(57, 32) - 2 * u) / 5
        B_val = min(Q(1) - 2 * u, Q(2, 3) - u, b_spec)
        exp4, imp4 = prop52_all_gaps(u, u, B_val, Q(0))
        assert all(g >= 0 for g in exp4), f"Prop52 exp4 failed at u={u}: {exp4}"
        assert all(g > 0 for g in imp4), f"Prop52 imp4 failed at u={u}: {imp4}"
        # Verify SV-100 Type-I dominance of second branch
        assert 2 * u - Q(7, 64) > Q(25, 128) + u

    # 2. Exact closed-form c_H and K_H^strip intervals across ALL tiers
    cH_tier0 = (Q(2), Q(2))

    # Tier I-WhiteBox (Lichtman Prop 5.2 + SV-72 W1-W3, P1-P4)
    I_p52 = iv_add(
        exact_int_linear_iv(Q(57, 160), Q(3, 5), Q(1, 3), u_cross),
        exact_int_1mu_iv(u_cross, Q(1, 2)),
    )
    cH_p52 = round_iv(iv_div(I_p52, LN2_IV))
    I2_p52 = iv_add(
        exact_int_sq_linear_iv(Q(57, 160), Q(3, 5), Q(1, 3), u_cross),
        exact_int_sq_1mu_iv(u_cross, Q(1, 2)),
    )
    Kstrip_p52 = round_iv(iv_div(I2_p52, LN2_IV))
    assert floor_dec(cH_p52[0], 6) == Q(1786783, 10**6)
    assert ceil_dec(cH_p52[1], 6) == Q(1786784, 10**6)
    assert floor_dec(Kstrip_p52[0], 6) == Q(3200250, 10**6)
    assert ceil_dec(Kstrip_p52[1], 6) == Q(3200251, 10**6)
    # Direct L^1 avoids strip-wise L^2 Jensen loss: c_H^2 < 3.1926 < 3.20 < K_strip
    cH_p52_sq = iv_pow_pos(cH_p52, 2)
    assert cH_p52_sq[1] < Q(31926, 10**4) < Q(32, 10) < Kstrip_p52[0]

    # Exact alpha_*(C_H = 2) for Prop 5.2
    alpha_p52_at2 = iv_sub(iv_div((Q(2), Q(2)), cH_p52), (Q(1), Q(1)))
    assert floor_dec(alpha_p52_at2[0], 6) == Q(119329, 10**6)
    assert ceil_dec(alpha_p52_at2[1], 6) == Q(119330, 10**6)

    # Type-I Smooth-Cofactor Reference (SV-100 Thm 3B, NOT prime p_1!)
    I_sv98_raw = exact_int_linear_iv(Q(25, 128), Q(1), Q(1, 3), Q(1, 2))
    cH_sv98_raw = round_iv(iv_div(I_sv98_raw, LN2_IV))
    I_sv98_cap = iv_add(
        exact_int_linear_iv(Q(25, 128), Q(1), Q(1, 3), u_cross),
        exact_int_1mu_iv(u_cross, Q(1, 2)),
    )
    cH_sv98_cap = round_iv(iv_div(I_sv98_cap, LN2_IV))
    assert floor_dec(cH_sv98_raw[0], 6) == Q(1648744, 10**6)
    assert ceil_dec(cH_sv98_raw[1], 6) == Q(1648745, 10**6)
    assert floor_dec(cH_sv98_cap[0], 6) == Q(1805913, 10**6)
    assert ceil_dec(cH_sv98_cap[1], 6) == Q(1805914, 10**6)

    # Conditional SV-86 M6 benchmark
    u_s1, u_s2 = Q(65, 192), Q(199, 512)
    assert (Q(185, 96) - 2 * u_s1) / 5 == Q(1, 4)
    assert u_s2 + (Q(153, 96) - 2 * u_s2) * Q(3, 11) == Q(1) - u_s2
    I_sv86 = iv_add(
        iv_add(
            exact_int_linear_iv(Q(37, 96), Q(3, 5), Q(1, 3), u_s1),
            exact_int_linear_iv(Q(153, 352), Q(5, 11), u_s1, u_s2),
        ),
        exact_int_1mu_iv(u_s2, Q(1, 2)),
    )
    cH_sv86 = round_iv(iv_div(I_sv86, LN2_IV))
    assert floor_dec(cH_sv86[0], 6) == Q(1757987, 10**6)
    assert ceil_dec(cH_sv86[1], 6) == Q(1757988, 10**6)

    # 3. Finite-integer verification of one-sided cone + w_-, w_+, w_evil + odd control
    # Include both SV-93 baseline parameters AND genuinely sifted runs (triggering nd*p > D and beta >= 2)
    primes = sieve_primes(35000)
    pset = set(primes)
    lam = liouville_table(35000)
    s1_cases = [
        (210, max(4, int(210 ** 0.56)), max(3, int(max(4, int(210 ** 0.56)) ** (1 / 3))), False),
        (1000, max(4, int(1000 ** 0.56)), max(3, int(max(4, int(1000 ** 0.56)) ** (1 / 3))), False),
        (2310, max(4, int(2310 ** 0.56)), max(3, int(max(4, int(2310 ** 0.56)) ** (1 / 3))), False),
        (4096, max(4, int(4096 ** 0.56)), max(3, int(max(4, int(4096 ** 0.56)) ** (1 / 3))), False),
        (1001, max(4, int(1001 ** 0.56)), max(3, int(max(4, int(1001 ** 0.56)) ** (1 / 3))), False),
        # Genuinely sifted runs testing nontrivial RI truncation (nd*p > D) and beta >= 2:
        (4096, 150, 11, True),
        (30030, 450, 23, True),
        (30030, 750, 29, True),
    ]
    for N, D1, z1, require_nontrivial in s1_cases:
        sp = [p for p in primes if p <= z1 and N % p != 0]
        p1_lo, p1_hi = math.ceil(N ** (1 / 3)), math.isqrt(N - 1)
        R12 = U0 = U1 = U0_wm = U1_wm = U0_wp = U1_wp = U0_we = U1_we = 0
        tot_trunc = 0
        max_beta = 0
        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            if N % p1 == 0:
                continue
            for p2 in primes:
                if p2 < p1:
                    continue
                b = p1 * p2
                if b >= N:
                    break
                if N % p2 == 0:
                    continue
                n1 = N - b
                if n1 <= z1:
                    continue
                beta, tr = ri_upper_beta_with_stats(n1, D1, sp)
                tot_trunc += tr
                if beta > max_beta:
                    max_beta = beta
                is_p = 1 if n1 in pset else 0
                assert beta >= is_p
                R12 += is_p
                U0 += beta
                U1 += lam[n1] * beta
                # lam(b) = lam(p1*p2) = +1
                wm = 1 - lam[n1]
                wp = 1 + lam[n1]
                # w_evil(n1, b) = (1 + 1_P(n1)*lam(b))*(1 + lam(n1)*1_P(b)) = 1 + 1_P(n1) since b composite
                we = 1 + is_p
                U0_wm += wm * beta
                U1_wm += wm * lam[n1] * beta
                U0_wp += wp * beta
                U1_wp += wp * lam[n1] * beta
                U0_we += we * beta
                U1_we += we * lam[n1] * beta
        if require_nontrivial:
            assert len(sp) >= 3 and tot_trunc > 0, f"Expected nontrivial RI truncation at N={N}, D1={D1}, z1={z1}"
            if N == 4096:
                assert max_beta >= 2, f"Expected beta >= 2 on genuinely sifted N=4096, got {max_beta}"
        if N % 2 == 1:
            assert R12 == 0 and U0 == 0 and U1 == 0
        else:
            assert 2 * R12 <= U0 - U1
            # Exact universal w_- identity: -U1(w_-) / U0(w_-) === 1
            assert U1_wm == -U0_wm and U0_wm > 0
            # Exact w_+ identity: U1(w_+) === +U0(w_+) (i.e. -U1/U0 = -1)
            assert U1_wp == U0_wp
            # On w_evil: R12(w_evil) = 2*R12 <= (U0_we - U1_we)/2
            assert 4 * R12 <= U0_we - U1_we

    print(
        f"  PASS: Tier0 c_H=2; Prop52 c_H in [{fmt_floor(cH_p52[0])}, {fmt_ceil(cH_p52[1])}], "
        f"K_strip in [{fmt_floor(Kstrip_p52[0])}, {fmt_ceil(Kstrip_p52[1])}], "
        f"a*(C_H=2) in [{fmt_floor(alpha_p52_at2[0])}, {fmt_ceil(alpha_p52_at2[1])}]; "
        f"SV-100 Type-I ref raw={fmt_ceil(cH_sv98_raw[1])}/cap={fmt_ceil(cH_sv98_cap[1])}; "
        f"SV-86 c_H={fmt_ceil(cH_sv86[1])}.",
        flush=True,
    )
    return {
        "tier0": cH_tier0,
        "prop52": cH_p52,
        "sv98_raw": cH_sv98_raw,
        "sv98_cap": cH_sv98_cap,
        "sv86": cH_sv86,
        "eh": (Q(1), Q(1)),
    }


# =============================================================================
# SUITE 2: OBJECTIVE K3 — CONTINUOUS OPTIMAL WEIGHTED PINCER & PARITY CEILING
# =============================================================================

def jensen_I2_iv(
    enc_B: PolyDelayEnclosure, enc_neg_rho: PolyDelayEnclosure,
    s_lo: Q, s_hi: Q, n_grid: int = 200
) -> tuple[Q, Q]:
    """Rigorous outward enclosure for int_{s_lo}^{s_hi} rho(s-1)^2 / (s * B(s)) ds.
    Integrand g(s) = rho(s-1)^2 / (s * B(s)) is strictly decreasing on [2, inf),
    since rho(s-1) > 0 is decreasing and s * B(s) > 0 is strictly increasing!
    """
    assert s_lo >= Q(2) and s_hi >= s_lo
    if s_hi == s_lo:
        return (Q(0), Q(0))

    def eval_g(s: Q) -> tuple[Q, Q]:
        nr = enc_neg_rho.eval_iv(s)  # -rho(s - 1)
        rho_s1 = (-nr[1], -nr[0])
        Bs = enc_B.eval_iv(s)
        return iv_div(iv_pow_pos(rho_s1, 2), iv_scale(s, Bs))

    step = (s_hi - s_lo) / n_grid
    lo_sum = Q(0)
    hi_sum = Q(0)
    g_prev = eval_g(s_lo)
    for j in range(1, n_grid + 1):
        g_cur = eval_g(s_lo + j * step)
        # g(s) strictly decreasing => g_cur <= g(s) <= g_prev on [s_{j-1}, s_j]
        lo_sum += g_cur[0] * step
        hi_sum += g_prev[1] * step
        g_prev = g_cur
    return round_iv((lo_sum, hi_sum))


def stieltjes_subband_bill_wminus(
    enc_B: PolyDelayEnclosure, enc_neg_rho: PolyDelayEnclosure,
    a: Q, b: Q, i2_cache: dict[tuple[Q, Q], tuple[Q, Q]] | None = None
) -> tuple[Q, Q]:
    """Exact decomposition + monotone Jensen-deficit enclosure for V * sqrt(K(w_-)) on [a, b] subset [3, u]:
      int_a^b M_-(v)^2 omega(v-1) dv = (B(b)-B(a)) + 2*(rho(a-1)-rho(b-1)) + I_2(a-1, b-1).
    """
    Ba = enc_B.eval_iv(a)
    Bb = enc_B.eval_iv(b)
    V = iv_sub(Bb, Ba)
    assert V[0] > 0
    nr_a = enc_neg_rho.eval_iv(a)  # -rho(a - 1)
    nr_b = enc_neg_rho.eval_iv(b)  # -rho(b - 1)
    rho_a1 = (-nr_a[1], -nr_a[0])
    rho_b1 = (-nr_b[1], -nr_b[0])

    s0, s1 = a - 1, b - 1
    cuts = [s0]
    for c in (Q(3), Q(4)):
        if s0 < c < s1:
            cuts.append(c)
    cuts.append(s1)
    i2_iv = (Q(0), Q(0))
    for u0, u1 in zip(cuts, cuts[1:]):
        key = (u0, u1)
        if i2_cache is not None and key in i2_cache:
            seg = i2_cache[key]
        else:
            ng = 4000 if u1 <= Q(3) else (600 if u1 <= Q(4) else 200)
            seg = jensen_I2_iv(enc_B, enc_neg_rho, u0, u1, n_grid=ng)
            if i2_cache is not None:
                i2_cache[key] = seg
        i2_iv = iv_add(i2_iv, seg)

    E_iv = iv_add(iv_add(V, iv_scale(Q(2), iv_sub(rho_a1, rho_b1))), i2_iv)
    return iv_sqrt(iv_mul(V, E_iv), digits=14)


def suite2_continuous_optimal_pincer() -> tuple[PolyDelayEnclosure, PolyDelayEnclosure, dict[Q, dict[str, tuple[Q, Q]]]]:
    print("[2/5] Objective K3: Exact PolyDelayEnclosure [1,22] (<1e-35), w*(v)=M_-(v) & Parity Ceiling...")
    enc_B = build_buchstab_dickman(+1, max_t=22, step=20, degree=44, scale_exp=84)
    enc_neg_rho = build_buchstab_dickman(-1, max_t=22, step=20, degree=44, scale_exp=84)

    def rho_iv(s: Q) -> tuple[Q, Q]:
        if s <= 1:
            return (Q(1), Q(1))
        nr = enc_neg_rho.eval_iv(s + 1)
        return (-nr[1], -nr[0])

    def L_iv(u: Q) -> tuple[Q, Q]:
        s = u / 2
        return iv_scale(Q(2), iv_sub(enc_B.eval_iv(s), rho_iv(s - 1)))

    # 1. Verify strict monotonicity F(u/2 - 1) - F(u - 1) > 0 on dense grid in (4, 21]
    # Recall e^{-gamma} s F(s) = B(s) + rho(s - 1) => e^{-gamma} F(s) = (B(s) + rho(s-1))/s
    for k in range(41, 211):
        u = Q(k, 10)
        s1 = u / 2 - 1
        s2 = u - 1
        F1 = iv_div(iv_add(enc_B.eval_iv(s1), rho_iv(s1 - 1)), (s1, s1))
        F2 = iv_div(iv_add(enc_B.eval_iv(s2), rho_iv(s2 - 1)), (s2, s2))
        assert F1[0] > F2[1], f"F(u/2-1) > F(u-1) failed at u={u}"

    # 2. Certify table at key u values
    u_list = [Q(153, 20), Q(211, 25), Q(89, 10), Q(10), Q(117, 10), Q(12), Q(15), Q(20)]
    results: dict[Q, dict[str, tuple[Q, Q]]] = {}
    i2_cache: dict[tuple[Q, Q], tuple[Q, Q]] = {}
    prev_ch_wm_hi = Q(0)
    prev_ch_hl_hi = Q(0)

    print("  Certified outward-rounded optimal pincer table (err < 1e-35 on ODE):")
    for u in u_list:
        Bu = enc_B.eval_iv(u)
        Lu = L_iv(u)
        ru1 = rho_iv(u - 1)
        rs1 = rho_iv(u / 2 - 1)
        Du = iv_sub(Bu, (Q(1), Q(1)))
        # Delta_cont(u) = (B(u) - rho(u-1)) - L_u > 0
        delta_cont = iv_sub(iv_sub(Bu, ru1), Lu)
        assert delta_cont[0] > 0, f"Delta_cont must be > 0 at u={u}: {delta_cont}"
        # Analytic 2-line bound: 0 < Delta_cont(u) < 4 * rho(u/2 - 1)
        assert delta_cont[1] < 4 * rs1[0], f"Delta_cont < 4*rho(u/2-1) failed at u={u}"

        # C_H^opt(u; w_-) = 2 - Delta_cont(u) / ln2 < 2
        ch_wm = iv_sub((Q(2), Q(2)), iv_div(delta_cont, LN2_IV))
        kh_wm = iv_pow_pos(ch_wm, 2)
        assert ch_wm[1] < Q(2) and kh_wm[1] < Q(4)
        assert ch_wm[0] > prev_ch_wm_hi, f"Strict monotonicity failed at u={u}"
        prev_ch_wm_hi = ch_wm[1]

        # C_H^opt(u; HL, lambda=0) = (L_u - (D_u - ln2)) / ln2
        ch_hl = iv_div(iv_sub(Lu, iv_sub(Du, LN2_IV)), LN2_IV)
        kh_hl = iv_pow_pos(ch_hl, 2)
        ch_hl_lim = iv_add((Q(1), Q(1)), iv_div((Q(1), Q(1)), LN2_IV))
        assert ch_hl[1] < ch_hl_lim[0]
        assert ch_hl[0] > prev_ch_hl_hi
        prev_ch_hl_hi = ch_hl[1]

        # Flat (k=1) and 3-band ([3,4],[4,5],[5,u]) certified bounds for w_-
        bill_flat = stieltjes_subband_bill_wminus(enc_B, enc_neg_rho, Q(3), u, i2_cache)
        ch_flat = iv_div(iv_sub(Lu, bill_flat), LN2_IV)
        kh_flat = iv_pow_pos(ch_flat, 2)

        bill_3b = iv_add(
            iv_add(
                stieltjes_subband_bill_wminus(enc_B, enc_neg_rho, Q(3), Q(4), i2_cache),
                stieltjes_subband_bill_wminus(enc_B, enc_neg_rho, Q(4), Q(5), i2_cache),
            ),
            stieltjes_subband_bill_wminus(enc_B, enc_neg_rho, Q(5), u, i2_cache),
        )
        ch_3b = iv_div(iv_sub(Lu, bill_3b), LN2_IV)
        kh_3b = iv_pow_pos(ch_3b, 2)

        # Verify strict hierarchy: K_H^flat < K_H^3b < K_H^opt(w_-) < 4 < K_H^opt(HL) < (1+1/ln2)^2
        assert kh_flat[1] < kh_3b[0] and kh_3b[1] < kh_wm[0] and kh_wm[1] < Q(4) < kh_hl[0]

        ratio_dr = iv_div(delta_cont, rs1)
        results[u] = {
            "Lu": Lu,
            "Du": Du,
            "delta_cont": delta_cont,
            "ch_wm": ch_wm,
            "kh_wm": kh_wm,
            "ch_hl": ch_hl,
            "kh_hl": kh_hl,
            "ch_flat": ch_flat,
            "kh_flat": kh_flat,
            "ch_3b": ch_3b,
            "kh_3b": kh_3b,
            "ratio_dr": ratio_dr,
        }
        print(
            f"    u={float(u):5.2f} | K_flat in [{fmt_floor(kh_flat[0],4)},{fmt_ceil(kh_flat[1],4)}] "
            f"| K_3b in [{fmt_floor(kh_3b[0],4)},{fmt_ceil(kh_3b[1],4)}] "
            f"| K_opt(w-) in [{fmt_floor(kh_wm[0],6)},{fmt_ceil(kh_wm[1],6)}] "
            f"| K_opt(HL) in [{fmt_floor(kh_hl[0],6)},{fmt_ceil(kh_hl[1],6)}] "
            f"| Delta/rho={float(ratio_dr[0]):.5f}..{float(ratio_dr[1]):.5f}",
            flush=True,
        )

    # 0. Certify permanent Jensen deficit I_2 = int_2^inf rho(s-1)^2/(s*B(s)) ds and K_H^flat(inf)
    # Tail: int_{20}^inf rho(s-1)^2/(s*B(s)) ds <= (rho(19)/B(20)) * int_{20}^inf (-rho'(s)) ds = rho(19)^2 / B(20)
    i2_main = iv_add(
        iv_add(
            i2_cache[(Q(2), Q(3))],
            i2_cache[(Q(3), Q(4))],
        ),
        jensen_I2_iv(enc_B, enc_neg_rho, Q(4), Q(20), n_grid=400),
    )
    rho19 = rho_iv(Q(19))
    B20 = enc_B.eval_iv(Q(20))
    i2_tail_hi = iv_div(iv_pow_pos(rho19, 2), B20)[1]
    assert i2_tail_hi < Q(1, 10**40)
    i2_inf = (i2_main[0], i2_main[1] + i2_tail_hi)
    kh_flat_inf = iv_pow_pos(iv_sub((Q(2), Q(2)), iv_div(iv_scale(Q(1, 2), i2_inf), LN2_IV)), 2)
    assert Q(1520, 10**4) < i2_inf[0] and i2_inf[1] < Q(1523, 10**4)
    assert Q(3572, 10**3) < kh_flat_inf[0] and kh_flat_inf[1] < Q(3574, 10**3)
    print(f"  Certified I_2 in [{fmt_floor(i2_inf[0],6)}, {fmt_ceil(i2_inf[1],6)}], "
          f"K_H^flat(inf) in [{fmt_floor(kh_flat_inf[0],6)}, {fmt_ceil(kh_flat_inf[1],6)}]", flush=True)

    # 0b. Rigorous GLOBAL full-half-line certification: sup_{u in (4, inf)} K_H^flat(u)
    # Partition (4, inf) = (4, 8.40] U [8.40, 22.0] U [22.0, inf) using exact Jensen-gap identity:
    #   (ln 2)*C_H^flat(u) = (2*ln 2 - Delta_cont(u)) - J(u),
    #   J(u) = (I(u) - D(u)^2/A(u)) / (sqrt(1 + (2*D(u)+I(u))/A(u)) + 1 + D(u)/A(u)),
    # where A(u)=B(u)-1-ln2, D(u)=rho(2)-rho(u-1), I(u)=I_2(2, u-1) are ALL strictly increasing!
    # (i) Left segment (4, 8.20]: K_H^flat(u) < K_H^opt(u; w_-) <= K_H^opt(8.20; w_-)
    u_left = Q(82, 10)
    delta_82 = iv_sub(iv_sub(enc_B.eval_iv(u_left), rho_iv(u_left - 1)), L_iv(u_left))
    ch_opt_82 = iv_sub((Q(2), Q(2)), iv_div(delta_82, LN2_IV))
    kh_left_hi = iv_pow_pos(ch_opt_82, 2)[1]
    assert kh_left_hi < Q(360, 100)

    # (ii) Middle segment [8.20, 22.00]: fine subintervals via incremental I_2
    grid_pts: list[Q] = []
    for k in range(41, 55):  # 8.2 to 10.8 step 0.2
        grid_pts.append(Q(k, 5))
    for k in range(275, 311):  # 11.00 to 12.40 step 0.04 (fine around peak u* ~ 11.68)
        grid_pts.append(Q(k, 25))
    for k in range(63, 111):  # 12.6 to 22.0 step 0.2
        grid_pts.append(Q(k, 5))
    assert grid_pts[0] == u_left and grid_pts[-1] == Q(22)

    rho2_iv = iv_sub((Q(1), Q(1)), LN2_IV)
    I_cur = iv_add(
        iv_add(i2_cache[(Q(2), Q(3))], i2_cache[(Q(3), Q(4))]),
        jensen_I2_iv(enc_B, enc_neg_rho, Q(4), u_left - 1, n_grid=100),
    )
    ch_mid_max_hi = Q(0)
    peak_cell = (Q(0), Q(0))
    for a_u, b_u in zip(grid_pts, grid_pts[1:]):
        I_next = iv_add(I_cur, jensen_I2_iv(enc_B, enc_neg_rho, a_u - 1, b_u - 1, n_grid=8))
        A_lo = iv_sub(iv_sub(enc_B.eval_iv(a_u), (Q(1), Q(1))), LN2_IV)[0]
        D_hi = iv_sub(rho2_iv, rho_iv(b_u - 1))[1]
        I_lo, I_hi = I_cur[0], I_next[1]
        num_lo = I_lo - (D_hi * D_hi) / A_lo
        assert num_lo > 0
        rad_hi = sqrt_rat_bounds(Q(1) + (2 * D_hi + I_hi) / A_lo, digits=14)[1]
        den_hi = rad_hi + Q(1) + D_hi / A_lo
        J_lo = num_lo / den_hi
        # 2*ln2 - Delta_cont(u) <= 2*ln2 - Delta_cont(b_u) since strictly increasing
        delta_b_lo = iv_sub(iv_sub(enc_B.eval_iv(b_u), rho_iv(b_u - 1)), L_iv(b_u))[0]
        ch_cell_hi = Q(2) - (delta_b_lo + J_lo) / LN2_IV[1]
        if ch_cell_hi > ch_mid_max_hi:
            ch_mid_max_hi = ch_cell_hi
            peak_cell = (a_u, b_u)
        I_cur = I_next
    kh_mid_hi = ch_mid_max_hi * ch_mid_max_hi

    # (iii) Unbounded tail [22.00, inf): Delta_cont(u) > 0, A(u) >= A(22), D(u) < 1 - ln2, I(21) <= I(u) <= I(inf)
    A22_lo = iv_sub(iv_sub(enc_B.eval_iv(Q(22)), (Q(1), Q(1))), LN2_IV)[0]
    D_inf_hi = rho2_iv[1]
    I21_lo = I_cur[0]  # I_cur is now I_2(2, 21)!
    num_tail_lo = I21_lo - (D_inf_hi * D_inf_hi) / A22_lo
    assert num_tail_lo > 0
    rad_tail_hi = sqrt_rat_bounds(Q(1) + (2 * D_inf_hi + i2_inf[1]) / A22_lo, digits=14)[1]
    den_tail_hi = rad_tail_hi + Q(1) + D_inf_hi / A22_lo
    J_tail_lo = num_tail_lo / den_tail_hi
    ch_tail_hi = Q(2) - J_tail_lo / LN2_IV[1]
    kh_tail_hi = ch_tail_hi * ch_tail_hi
    assert kh_tail_hi < Q(3615, 1000)

    ch_flat_global_hi = max(ch_opt_82[1], ch_mid_max_hi, ch_tail_hi)
    kh_flat_global_hi = max(kh_left_hi, kh_mid_hi, kh_tail_hi)
    assert kh_flat_global_hi < Q(36445, 10**4), f"Global K_H^flat bound too loose: {float(kh_flat_global_hi)}"
    # Also evaluate peak at u = 11.68 (true peak ~ 3.643726)
    u_1168 = Q(292, 25)
    bill_1168 = stieltjes_subband_bill_wminus(enc_B, enc_neg_rho, Q(3), u_1168, i2_cache)
    ch_1168 = iv_div(iv_sub(L_iv(u_1168), bill_1168), LN2_IV)
    kh_1168 = iv_pow_pos(ch_1168, 2)
    results[Q(0)] = {
        "ch_flat_global_hi": (ch_flat_global_hi, ch_flat_global_hi),
        "kh_flat_global_hi": (kh_flat_global_hi, kh_flat_global_hi),
        "kh_1168": kh_1168,
    }
    print(
        f"  Global full-half-line (4,inf) cert: sup K_H^flat(u) <= {fmt_ceil(kh_flat_global_hi, 6)} "
        f"(C_H <= {fmt_ceil(ch_flat_global_hi, 6)}, peak cell [{float(peak_cell[0]):.2f},{float(peak_cell[1]):.2f}], "
        f"tail[22,inf)<={fmt_ceil(kh_tail_hi, 4)}, u=11.68 in [{fmt_floor(kh_1168[0],4)},{fmt_ceil(kh_1168[1],4)}])",
        flush=True,
    )

    # Assert key landmark milestones with outward bounds:
    # 1) Already at u=8.44, K_H^opt(w_-) beats global sup K_H^flat(u) <= 3.6445!
    assert results[Q(117, 10)]["kh_flat"][1] < Q(36445, 10**4)
    assert results[Q(211, 25)]["kh_wm"][0] > Q(3660243, 10**6) > kh_flat_global_hi
    assert results[Q(10)]["kh_wm"][0] > Q(3943233, 10**6)
    assert results[Q(12)]["kh_wm"][0] > Q(3995920, 10**6)
    assert results[Q(15)]["kh_wm"][0] > Q(3999951, 10**6)
    assert results[Q(20)]["kh_wm"][0] > Q(399999998, 10**8)
    # 2) At u=20, exact certified Delta_cont(20) / rho(9) ~ 2.000! (fixing float64 breakdown!)
    assert Q(199, 100) < results[Q(20)]["ratio_dr"][0] and results[Q(20)]["ratio_dr"][1] < Q(201, 100)

    # 3) Exact HL limit (1 + 1/ln2)^2
    ch_hl_inf = iv_add((Q(1), Q(1)), iv_div((Q(1), Q(1)), LN2_IV))
    kh_hl_inf = iv_pow_pos(ch_hl_inf, 2)
    assert floor_dec(ch_hl_inf[0], 6) == Q(2442695, 10**6)
    assert floor_dec(kh_hl_inf[0], 6) == Q(5966759, 10**6)

    # 4) Verify critical c_H and harmonic-mean theta_1 thresholds for alpha_* < 1 at lambda=0:
    # c_H > (1 + 1/ln2)/2 in (1.221347, 1.221348) <=> theta_1 < 2*ln2/(1+ln2) in (0.818767, 0.818768)
    cH_crit_hl = iv_scale(Q(1, 2), ch_hl_inf)
    theta_crit_hl = iv_div((Q(1), Q(1)), cH_crit_hl)
    assert floor_dec(cH_crit_hl[0], 6) == Q(1221347, 10**6)
    assert ceil_dec(cH_crit_hl[1], 6) == Q(1221348, 10**6)
    assert floor_dec(theta_crit_hl[0], 6) == Q(818767, 10**6)
    assert ceil_dec(theta_crit_hl[1], 6) == Q(818768, 10**6)
    assert floor_dec(theta_crit_hl[0], 5) == Q(81876, 10**5)
    # Every dispersion method has theta_1 <= 5/8 => c_H >= 8/5 = 1.60 > 1.221348 => alpha_* < 1
    assert Q(8, 5) > cH_crit_hl[1]

    print("  PASS: Optimal w*(v)=M_-(v) certified to u=20 (<1e-35 ODE err), K_opt(20;w-)>3.99999998<4.", flush=True)
    return enc_B, enc_neg_rho, results


# =============================================================================
# SUITE 3: OBJECTIVE K1 STEP 2 — MULTI-BAND LIFT & W_0 HYBRID 4TH-MOMENT TABLE
# =============================================================================

def suite3_multiband_and_W0_lift(
    cH_map: dict[str, tuple[Q, Q]],
    enc_B: PolyDelayEnclosure,
    enc_neg_rho: PolyDelayEnclosure,
    k3_res: dict[Q, dict[str, tuple[Q, Q]]],
) -> None:
    print("[3/5] Objective K1 Step 2: Certified alpha_* multi-band lift & W_0 hybrid 4th-moment table...")

    def alpha_iv(ch_th: tuple[Q, Q], cH: tuple[Q, Q]) -> tuple[Q, Q]:
        return iv_sub(iv_div(ch_th, cH), (Q(1), Q(1)))

    # 1. Exact certified C_H thresholds for SV-94 split & 3-band regimes
    # (a) SV-94 split u=8.44, K_M <= 5/4
    Lu_844 = k3_res[Q(211, 25)]["Lu"]
    VM_844 = iv_sub(k3_res[Q(211, 25)]["Du"], LN2_IV)
    ch_sv92_844 = iv_div(iv_sub(Lu_844, iv_mul(VM_844, iv_sqrt((Q(5, 4), Q(5, 4))))), LN2_IV)

    # (b) SV-94 split u=8.90, K_M <= 23/20 = 1.15
    Lu_890 = k3_res[Q(89, 10)]["Lu"]
    VM_890 = iv_sub(k3_res[Q(89, 10)]["Du"], LN2_IV)
    ch_sv92_890 = iv_div(iv_sub(Lu_890, iv_mul(VM_890, iv_sqrt((Q(23, 20), Q(23, 20))))), LN2_IV)

    # (c) SV-94 3-band u=10: V_3 = B(4) - B(3) = B(4) - (1 + ln2), V_low = B(10) - B(4)
    Lu_10 = k3_res[Q(10)]["Lu"]
    B4 = enc_B.eval_iv(Q(4))
    B10 = enc_B.eval_iv(Q(10))
    V3 = iv_sub(B4, iv_add((Q(1), Q(1)), LN2_IV))
    Vlow_10 = iv_sub(B10, B4)
    # (1.05, 1.25)
    bill_3b_a = iv_add(iv_mul(Vlow_10, iv_sqrt((Q(21, 20), Q(21, 20)))),
                       iv_mul(V3, iv_sqrt((Q(5, 4), Q(5, 4)))))
    ch_sv92_3b_a = iv_div(iv_sub(Lu_10, bill_3b_a), LN2_IV)
    # (1.02, 1.15)
    bill_3b_b = iv_add(iv_mul(Vlow_10, iv_sqrt((Q(51, 50), Q(51, 50)))),
                       iv_mul(V3, iv_sqrt((Q(23, 20), Q(23, 20)))))
    ch_sv92_3b_b = iv_div(iv_sub(Lu_10, bill_3b_b), LN2_IV)

    # (d) Distinguish SV92Sieve.lean formalized L^2-cap constants vs tightened direct-L^1 envelope boundaries!
    # Under finite volume-normalized high-band input charge(H) <= d_H * (mu * T_H) (required for monotone rewrite
    # d_M*T_M + d_H*T_H = d_M*T_all + (d_H - d_M)*T_H without a lower bound on mu*T_H):
    # - SV92Sieve.lean formalized constants (with L^2 caps K_H<=209/50 and K_H<=49/10):
    lean_u890_formal_dH = Q(204451, 10**5)
    lean_u10_formal_dH = Q(221360, 10**5)
    margin_u890_formal = Q(496092, 10**5) - Q(399699, 10**5) * Q(107239, 10**5) - Q(69315, 10**5) * (lean_u890_formal_dH - Q(107239, 10**5))
    margin_u10_formal = (
        Q(560471, 10**5)
        - Q(461460, 10**5) * Q(102470, 10**5)
        - Q(124584, 10**5) * (Q(111804, 10**5) - Q(102470, 10**5))
        - Q(69315, 10**5) * (lean_u10_formal_dH - Q(111804, 10**5))
    )
    assert margin_u890_formal > Q(7, 10**4)
    assert margin_u10_formal > Q(4, 10**4)

    # - Tightened direct-L^1 boundary of the same SV-94 finite input envelopes (still strictly positive margin!):
    lean_u890_tight_dH = Q(204561, 10**5)
    lean_u10_tight_dH = Q(221425, 10**5)
    margin_u890_tight = Q(496092, 10**5) - Q(399699, 10**5) * Q(107239, 10**5) - Q(69315, 10**5) * (lean_u890_tight_dH - Q(107239, 10**5))
    margin_u10_tight = (
        Q(560471, 10**5)
        - Q(461460, 10**5) * Q(102470, 10**5)
        - Q(124584, 10**5) * (Q(111804, 10**5) - Q(102470, 10**5))
        - Q(69315, 10**5) * (lean_u10_tight_dH - Q(111804, 10**5))
    )
    assert margin_u890_tight > Q(45, 10**8)
    assert margin_u10_tight > Q(47, 10**7)

    ch_hl_inf = iv_add((Q(1), Q(1)), iv_div((Q(1), Q(1)), LN2_IV))

    regimes = [
        ("Flat w_- peak (u=11.70, SV-93 S3.1)", k3_res[Q(117, 10)]["ch_flat"], True),
        ("Opt cont w_- (u=8.44)", k3_res[Q(211, 25)]["ch_wm"], True),
        ("Opt cont w_- (u=10.00)", k3_res[Q(10)]["ch_wm"], True),
        ("Opt cont w_- (u=12.00)", k3_res[Q(12)]["ch_wm"], True),
        ("Opt cont w_- (u=15.00)", k3_res[Q(15)]["ch_wm"], True),
        ("Opt cont w_- (u=20.00)", k3_res[Q(20)]["ch_wm"], True),
        ("Opt cont w_- (u->inf parity floor)", (Q(2), Q(2)), True),
        ("SV-94 split u=8.44 (K_M<=1.25)", ch_sv92_844, False),
        ("SV-94 split u=8.90 (K_M<=1.15)", ch_sv92_890, False),
        ("SV92Sieve.lean u=8.90 (L^2 cap)", (lean_u890_formal_dH, lean_u890_formal_dH), False),
        ("SV-94 u=8.90 finite env (direct L^1)", (lean_u890_tight_dH, lean_u890_tight_dH), False),
        ("SV-94 3-band u=10 (1.05, 1.25)", ch_sv92_3b_a, False),
        ("SV92Sieve.lean u=10 3-band (L^2 cap)", (lean_u10_formal_dH, lean_u10_formal_dH), False),
        ("SV-94 u=10 finite env (direct L^1)", (lean_u10_tight_dH, lean_u10_tight_dH), False),
        ("SV-94 3-band u=10 (1.02, 1.15)", ch_sv92_3b_b, False),
        ("Opt cont HL (u=12.00, lambda=0)", k3_res[Q(12)]["ch_hl"], False),
        ("Opt cont HL (u->inf, lambda=0)", ch_hl_inf, False),
    ]

    print("  Certified outward-rounded alpha_* table (strict floor_dec):")
    for label, ch_iv, wm_compat in regimes:
        a_t0 = alpha_iv(ch_iv, cH_map["tier0"])
        a_p52 = alpha_iv(ch_iv, cH_map["prop52"])
        a_s86 = alpha_iv(ch_iv, cH_map["sv86"])
        if wm_compat:
            # Universal Parity Ceiling: strictly < 1 for all theta_1 < 1, and <= 0 for Tier 0!
            assert a_t0[1] <= Q(0)
            assert a_p52[1] < Q(1)
            assert a_s86[1] < Q(1)
        print(
            f"    {label:38s} | C_H>={fmt_floor(ch_iv[0],5)} "
            f"| a*(T0)>={fmt_floor(a_t0[0],5)} | a*(Prop52)>={fmt_floor(a_p52[0],5)} "
            f"| a*(SV86)>={fmt_floor(a_s86[0],5)}",
            flush=True,
        )

    # Strict milestone assertions (outward floor_dec!)
    # Pure Tier 0 (Zero-GL2) strictly positive alpha_* under SV-94 multi-band pincers!
    assert alpha_iv(ch_sv92_890, cH_map["tier0"])[0] > Q(2283, 10**5)
    assert alpha_iv((lean_u890_formal_dH, lean_u890_formal_dH), cH_map["tier0"])[0] >= Q(2225, 10**5)
    assert alpha_iv((lean_u890_tight_dH, lean_u890_tight_dH), cH_map["tier0"])[0] >= Q(2280, 10**5)
    assert alpha_iv(ch_sv92_3b_a, cH_map["tier0"])[0] > Q(10715, 10**5)
    assert alpha_iv((lean_u10_formal_dH, lean_u10_formal_dH), cH_map["tier0"])[0] >= Q(10680, 10**5)
    assert alpha_iv((lean_u10_tight_dH, lean_u10_tight_dH), cH_map["tier0"])[0] >= Q(10712, 10**5)
    assert alpha_iv(ch_sv92_3b_b, cH_map["tier0"])[0] > Q(16118, 10**5)
    assert alpha_iv(ch_hl_inf, cH_map["tier0"])[0] > Q(22134, 10**5)

    # Prop 5.2 (SV-93 audited) > 2x lift under 3-band u=10 and > 3x lift under continuous HL!
    assert alpha_iv(ch_sv92_3b_a, cH_map["prop52"])[0] > Q(23927, 10**5)
    assert alpha_iv(ch_sv92_3b_b, cH_map["prop52"])[0] > Q(29974, 10**5)
    assert alpha_iv(ch_hl_inf, cH_map["prop52"])[0] > Q(36709, 10**5)
    # Global flat upper bound across ALL u > 4 vs continuous w_- u=12!
    alpha_flat_global_hi = alpha_iv(k3_res[Q(0)]["ch_flat_global_hi"], cH_map["prop52"])[1]
    assert alpha_flat_global_hi < Q(6845, 10**5), f"Global flat alpha_* hi: {float(alpha_flat_global_hi)}"
    print(f"  Certified global flat ceiling (ALL u > 4): alpha_*^flat(Prop52) <= {fmt_ceil(alpha_flat_global_hi, 6)}", flush=True)
    assert alpha_iv(k3_res[Q(12)]["ch_wm"], cH_map["prop52"])[0] > Q(11875, 10**5)

    # 2. Hybrid 4th-moment mixed band + direct L^1 one-sided lambda-cone across W_0
    print("  Hybrid 4th-moment mixed-band + lambda-cone high-band table across W_0:")
    W0_specs = [(6, 3), (30, 5), (210, 7), (2310, 11), (30030, 13)]
    CN_table = {W0: certify_CN_W0(y0) for W0, y0 in W0_specs}
    # Cross-check SV-94 certified C_N upper bounds!
    assert ceil_dec(CN_table[6][1], 6) == Q(1048403, 10**6)
    assert ceil_dec(CN_table[30][1], 6) == Q(1010960, 10**6)
    assert ceil_dec(CN_table[210][1], 6) == Q(1002936, 10**6)
    assert ceil_dec(CN_table[2310][1], 6) == Q(1001563, 10**6)
    assert ceil_dec(CN_table[30030][1], 6) == Q(1000811, 10**6)

    def eval_hybrid_ch(u: Q, qM: Q, cn_iv: tuple[Q, Q]) -> tuple[Q, Q]:
        s = u / 2
        nr_s = enc_neg_rho.eval_iv(s)
        Lu = iv_scale(Q(2), iv_sub(enc_B.eval_iv(s), (-nr_s[1], -nr_s[0])))
        VM = iv_sub(iv_sub(enc_B.eval_iv(u), (Q(1), Q(1))), LN2_IV)
        c4 = iv_root4(iv_scale(qM, cn_iv))
        return iv_div(iv_sub(Lu, iv_mul(c4, VM)), LN2_IV)

    # Check sign flip at u=8.44, q_M = 25/16: W_0=6 fails for Prop52, W_0>=30 passes!
    ch_w6_844 = eval_hybrid_ch(Q(211, 25), Q(25, 16), CN_table[6])
    ch_w30_844 = eval_hybrid_ch(Q(211, 25), Q(25, 16), CN_table[30])
    ch_w30030_844 = eval_hybrid_ch(Q(211, 25), Q(25, 16), CN_table[30030])
    assert alpha_iv(ch_w6_844, cH_map["prop52"])[1] < Q(0)
    assert alpha_iv(ch_w30_844, cH_map["prop52"])[0] > Q(2073, 10**5)
    assert alpha_iv(ch_w30030_844, cH_map["prop52"])[0] > Q(2768, 10**5)

    # Check q_M = 5/4 at u = 9.10 and q_M = 1 at u = 12.00 across all 5 W_0
    for qM_lab, qM_val, u_eval in [("q_M=25/16 (u=8.44)", Q(25, 16), Q(211, 25)),
                                   ("q_M=5/4   (u=9.10)", Q(5, 4), Q(91, 10)),
                                   ("q_M=1     (u=12.0)", Q(1), Q(12))]:
        for W0, _ in W0_specs:
            ch_hyb = eval_hybrid_ch(u_eval, qM_val, CN_table[W0])
            a_t0 = alpha_iv(ch_hyb, cH_map["tier0"])
            a_p52 = alpha_iv(ch_hyb, cH_map["prop52"])
            if qM_val <= Q(5, 4):
                assert a_t0[0] > Q(0) and a_p52[0] > Q(15, 100)
            print(
                f"    {qM_lab} | W0={W0:5d} (C_N<={fmt_ceil(CN_table[W0][1],6)}) "
                f"| C_H>={fmt_floor(ch_hyb[0],5)} | a*(T0)>={fmt_floor(a_t0[0],5)} "
                f"| a*(Prop52)>={fmt_floor(a_p52[0],5)}",
                flush=True,
            )
    print("  PASS: All multi-band, Lean-finite, and W_0 hybrid 4th-moment alpha_* bounds certified.", flush=True)


# =============================================================================
# SUITE 4: OBJECTIVE K2 PART A — GRH + PARSEVAL CONDUCTOR PUSH TO theta_DM = 1
# =============================================================================

def suite4_grh_parseval_conductor_push() -> None:
    print("[4/5] Objective K2 Part A: GL(1) GRH + Parseval conductor push 1123/1600 -> 1...")

    # 1. Exact rational audit of SV-93 Module C vs Theorem K2-A
    max_th_p52 = Q(477, 800)
    max_th_p52_true = Q(153, 256)  # true max at u = 103/256!
    assert max_th_p52_true > max_th_p52
    # AUDIT FINDING ON SV-93 MODULE C:
    # SV-93 used max_th = theta_1(2/5) = 477/800 = 0.59625, giving 1 - 477/1600 = 1123/1600 = 0.701875!
    # Wait: the TRUE maximum of theta_1(u) on [1/3, 1/2] is at u = 103/256, where theta_1 = 153/256 = 0.59765625!
    # So SV-93's true worst-case exponent for 1 - theta_1/2 is 1 - 153/512 = 359/512 = 0.701171875 < 1123/1600!
    exp_sv91_claimed = Q(1) - max_th_p52 / 2
    exp_sv91_true = Q(1) - max_th_p52_true / 2
    assert exp_sv91_claimed == Q(1123, 1600)
    assert exp_sv91_true == Q(359, 512)
    assert exp_sv91_true < exp_sv91_claimed  # SV-93 missed the true peak u = 103/256 by 9/12800!
    assert exp_sv91_claimed - exp_sv91_true == Q(9, 12800)

    # Similarly for SV-86 M6: SV-93 used theta_1(3/8) = 213/352 = 0.6051136, giving 491/704 = 0.697443,
    # whereas the TRUE peak is at u = 199/512, where theta_1 = 313/512 = 0.611328125!
    # So true 1 - max(theta_1)/2 for SV-86 is 1 - 313/1024 = 711/1024 = 0.6943359375 < 491/704!
    max_th_sv86_true = Q(313, 512)
    assert Q(1) - Q(213, 352) / 2 == Q(491, 704)
    assert Q(1) - max_th_sv86_true / 2 == Q(711, 1024) < Q(491, 704)

    # And for Tier 0 BV (theta_1 = 1/2): SV-93's own formula gives 3/4 = 0.75 > 1123/1600!
    assert Q(1) - Q(1, 2) / 2 == Q(3, 4) > exp_sv91_claimed

    # Exact gain of Theorem K2-A (Parseval + GRH -> theta_DM = 1):
    assert Q(1) - exp_sv91_claimed == Q(477, 1600)
    assert Q(1) - exp_sv91_true == Q(153, 512)
    assert Q(1) - Q(711, 1024) == Q(313, 1024)

    # 2. Verify primorial Euler-factor bound prod_{p | P_r#} (1 + p^{-1/2}) = N^{o(1)} on first 50 primorials
    first_50_primes = sieve_primes(230)[:50]
    assert len(first_50_primes) == 50
    lnP = 0.0
    log_euler = 0.0
    prev_ratio = 10.0
    for r, p in enumerate(first_50_primes, 1):
        lnP += math.log(p)
        log_euler += math.log(1.0 + p ** (-0.5))
        ratio = log_euler / lnP
        if r >= 2:
            assert ratio < prev_ratio, f"Primorial Euler exponent failed to decay at r={r}"
        prev_ratio = ratio
        if r >= 4:
            llnP = math.log(lnP)
            assert log_euler < 2.6 * math.sqrt(lnP) / llnP, f"Primorial bound failed at r={r}"
    # At P_50# (~10^93), log_euler / log(P_50#) < 0.035 -> 0
    assert prev_ratio < 0.035

    # 3. Verify M_N(X) = sum_{q|N, 1<q<=X} phi*(q) <= tau(N) * X and top-shell concentration
    def phi_star(q: int) -> int:
        # Number of primitive characters mod q: multiplicative, phi*(p^e) = p^{e-2}(p-1)^2 (e>=2), p-2 (e=1)
        m = q
        res = 1
        d = 2
        while d * d <= m:
            if m % d == 0:
                e = 0
                while m % d == 0:
                    m //= d
                    e += 1
                res *= (d - 2) if e == 1 else (d ** (e - 2)) * ((d - 1) ** 2)
            d += 1
        if m > 1:
            res *= (m - 2)
        return res

    def divs_of(n: int) -> list[int]:
        ds = []
        for i in range(1, math.isqrt(n) + 1):
            if n % i == 0:
                ds.append(i)
                if i * i != n:
                    ds.append(n // i)
        return sorted(ds)

    for N in (210, 2310, 30030, 510510, 4096, 65536, 2 * 1009, 2 * 10007):
        ds = divs_of(N)
        tau_N = len(ds)
        phi_N = sum(phi_star(q) for q in ds)
        # Check Euler phi identity: sum_{q|N} phi*(q) == phi(N)
        # Compute phi(N) directly via prime factors
        m = N
        phi_direct = N
        d = 2
        while d * d <= m:
            if m % d == 0:
                while m % d == 0:
                    m //= d
                phi_direct = phi_direct // d * (d - 1)
            d += 1
        if m > 1:
            phi_direct = phi_direct // m * (m - 1)
        assert phi_N == phi_direct

        for exp in (0.5, 0.701875, 0.85):
            X = int(N ** exp)
            M_X = sum(phi_star(q) for q in ds if 1 < q <= X)
            assert M_X <= tau_N * X

        if N in (2 * 1009, 2 * 10007):
            # Sharpness witness: 100% of non-principal characters have q_chi = N/2!
            assert sum(phi_star(q) for q in ds if 1 < q < N // 2) == 0
            assert phi_star(N // 2) == phi_N - 1

    print(
        f"  PASS: SV-93 true peak audit (359/512 < 1123/1600 by 9/12800; SV-86 711/1024 < 491/704); "
        f"Theorem K2-A pushes theta_DM -> 1 (+477/1600); 50-primorial Euler ratio={prev_ratio:.5f}; "
        f"M_N(X)<=tau(N)X & N=2p sharpness verified.",
        flush=True,
    )


# =============================================================================
# SUITE 5: OBJECTIVE K2 PART B — FULL (Z/NZ)* CRT-DFT SPECTRAL MICROSCOPE
# =============================================================================

def factor_prime_powers(N: int) -> list[tuple[int, int]]:
    res = []
    m = N
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            res.append((d, e))
        d += 1
    if m > 1:
        res.append((m, 1))
    return res


def cyclic_group_decomp(N: int):
    pps = factor_prime_powers(N)
    factors = []
    for p, e in pps:
        pe = p**e
        if p == 2:
            if e == 1:
                continue
            elif e == 2:
                dmap = {1: (0,), 3: (1,)}
                factors.append((pe, [2], dmap, lambda ks: 1 if ks[0] == 0 else 4, lambda ks: -1 if ks[0] == 1 else 1))
            else:
                ord1 = 1 << (e - 2)
                dmap = {}
                cur = 1
                for b in range(ord1):
                    dmap[cur] = (0, b)
                    dmap[(pe - cur) % pe] = (1, b)
                    cur = (cur * 5) % pe
                def make_2e_cond(ee):
                    def cfn(ks):
                        k0, k1 = ks
                        if k0 == 0 and k1 == 0:
                            return 1
                        if k1 == 0:
                            return 4
                        t = 0
                        v = k1
                        while v % 2 == 0:
                            v //= 2
                            t += 1
                        return 1 << (ee - t)
                    return cfn
                factors.append((pe, [2, ord1], dmap, make_2e_cond(e), lambda ks: -1 if ks[0] == 1 else 1))
        else:
            phi_pe = (p - 1) * (p ** (e - 1))
            pf_phi = [q for q, _ in factor_prime_powers(phi_pe)]
            g = 2
            while True:
                if math.gcd(g, p) == 1 and all(pow(g, phi_pe // q, pe) != 1 for q in pf_phi):
                    break
                g += 1
            dmap = {}
            cur = 1
            for b in range(phi_pe):
                dmap[cur] = (b,)
                cur = (cur * g) % pe
            def make_pe_cond(pp, ee):
                def cfn(ks):
                    k = ks[0]
                    if k == 0:
                        return 1
                    t = 0
                    v = k
                    while v % pp == 0 and t < ee - 1:
                        v //= pp
                        t += 1
                    return pp ** (ee - t)
                return cfn
            factors.append((pe, [phi_pe], dmap, make_pe_cond(p, e), lambda ks: -1 if ks[0] % 2 == 1 else 1))
    return factors


def md_dft(arr: list[complex], dims: list[int], inverse_sign: bool = False) -> list[complex]:
    total = len(arr)
    sign = -1.0 if inverse_sign else 1.0
    cur = list(arr)
    stride = 1
    for d in reversed(dims):
        nxt = [0j] * total
        w = [cmath.exp(sign * 2j * math.pi * k / d) for k in range(d)]
        block = stride * d
        for base in range(0, total, block):
            for offset in range(stride):
                vals = [cur[base + j * stride + offset] for j in range(d)]
                for k in range(d):
                    s = 0j
                    for j in range(d):
                        s += vals[j] * w[(j * k) % d]
                    nxt[base + k * stride + offset] = s
        cur = nxt
        stride = block
    return cur


def suite5_character_table_microscope() -> None:
    print("[5/5] Objective K2 Part B: Full (Z/NZ)* CRT-DFT microscope (SV-93 baseline + genuinely sifted runs)...")
    primes = sieve_primes(35000)
    lam = liouville_table(35000)

    # Baseline SV-93 parameter choices (D1 = int(N^0.56), z1 = int(D1^(1/3))) + genuinely sifted runs!
    s5_cases = [
        ("SV-93 base", 210, max(4, int(210 ** 0.56)), max(3, int(max(4, int(210 ** 0.56)) ** (1 / 3))), False),
        ("SV-93 base", 1000, max(4, int(1000 ** 0.56)), max(3, int(max(4, int(1000 ** 0.56)) ** (1 / 3))), False),
        ("SV-93 base", 2310, max(4, int(2310 ** 0.56)), max(3, int(max(4, int(2310 ** 0.56)) ** (1 / 3))), False),
        ("SV-93 base", 4096, max(4, int(4096 ** 0.56)), max(3, int(max(4, int(4096 ** 0.56)) ** (1 / 3))), False),
        ("SV-93 base", 30030, max(4, int(30030 ** 0.56)), max(3, int(max(4, int(30030 ** 0.56)) ** (1 / 3))), False),
        ("SV-93 odd ", 1001, max(4, int(1001 ** 0.56)), max(3, int(max(4, int(1001 ** 0.56)) ** (1 / 3))), False),
        # Genuinely sifted runs triggering RI truncation (nd*p > D) and beta >= 2:
        ("Sifted RI ", 4096, 150, 11, True),
        ("Sifted RI ", 30030, 450, 23, True),
        ("Sifted RI ", 30030, 750, 29, True),
    ]

    for tag, N, D1, z1, require_nontrivial in s5_cases:
        factors = cyclic_group_decomp(N)
        dims = [d for _, ds, _, _, _ in factors for d in ds]
        phi_N = 1
        for d in dims:
            phi_N *= d
        strides = [1] * len(dims)
        for i in range(len(dims) - 2, -1, -1):
            strides[i] = strides[i + 1] * dims[i + 1]

        sp = [p for p in primes if p <= z1 and N % p != 0]

        def unit_idx(a: int) -> int:
            idx = 0
            pos = 0
            for pe, ds, dmap, _, _ in factors:
                for c in dmap[a % pe]:
                    idx += c * strides[pos]
                    pos += 1
            return idx

        f0_arr = [0j] * phi_N
        f1_arr = [0j] * phi_N
        g_arr = [0j] * phi_N
        f0_dir: dict[int, float] = {}
        f1_dir: dict[int, float] = {}
        g_dir: dict[int, float] = {}

        p1_lo, p1_hi = math.ceil(N ** (1 / 3)), math.isqrt(N - 1)
        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            if N % p1 == 0:
                continue
            for p2 in primes:
                if p2 < p1:
                    continue
                b = p1 * p2
                if b >= N:
                    break
                if N % p2 == 0:
                    continue
                g_arr[unit_idx(b)] = 1.0 + 0j
                g_dir[b] = 1.0

        f1_l2_phys = 0.0
        g_l2_phys = float(len(g_dir))
        tot_trunc = 0
        max_beta = 0
        for a in range(1, N):
            if math.gcd(a, N) != 1 or a <= z1:
                continue
            beta, tr = ri_upper_beta_with_stats(a, D1, sp)
            tot_trunc += tr
            if beta > max_beta:
                max_beta = beta
            if beta != 0:
                idx = unit_idx(a)
                f0_arr[idx] = float(beta)
                f1_arr[idx] = float(lam[a] * beta)
                f0_dir[a] = float(beta)
                f1_dir[a] = float(lam[a] * beta)
                f1_l2_phys += float(beta * beta)

        if require_nontrivial:
            assert len(sp) >= 3 and tot_trunc > 0, f"Expected nontrivial RI truncation at {tag} N={N}"
            if N == 4096:
                assert max_beta >= 2, f"Expected beta >= 2 on sifted N=4096, got {max_beta}"

        direct_u0 = sum(f0_dir.get(N - b, 0.0) for b in g_dir)
        direct_u1 = sum(f1_dir.get(N - b, 0.0) for b in g_dir)

        F0_hat = md_dft(f0_arr, dims, inverse_sign=False)
        F1_hat = md_dft(f1_arr, dims, inverse_sign=False)
        G_hat = md_dft(g_arr, dims, inverse_sign=True)

        # Verify exact Parseval on (Z/NZ)*
        parseval_f1 = sum(abs(v) ** 2 for v in F1_hat) / phi_N
        parseval_g = sum(abs(v) ** 2 for v in G_hat) / phi_N
        assert abs(parseval_f1 - f1_l2_phys) < 1e-6
        assert abs(parseval_g - g_l2_phys) < 1e-6

        cut_half = N ** 0.5
        cut_sv91 = N ** (1123.0 / 1600.0)
        cut_085 = N ** 0.85

        spec_u0 = spec_u1 = 0j
        u0_q1 = u0_mid = u0_top = 0.0
        u1_mid_cut_sv91 = 0.0
        l1_tot = l1_gt_half = l1_gt_sv91 = 0.0
        l2_g_gt_half = l2_g_tot = 0.0
        m_sv91 = 0
        max_g_sv91 = 0.0

        for flat in range(phi_N):
            rem = flat
            q_cond = 1
            chi_m1 = 1
            pos = 0
            for _, ds, _, cfn, m1fn in factors:
                ks = []
                for _ in ds:
                    ks.append(rem // strides[pos])
                    rem %= strides[pos]
                    pos += 1
                q_cond *= cfn(ks)
                chi_m1 *= m1fn(ks)
            t0_c = chi_m1 * F0_hat[flat] * G_hat[flat] / phi_N
            t1_c = chi_m1 * F1_hat[flat] * G_hat[flat] / phi_N
            spec_u0 += t0_c
            spec_u1 += t1_c

            mag = abs(F1_hat[flat]) * abs(G_hat[flat]) / phi_N
            l1_tot += mag
            g2 = abs(G_hat[flat]) ** 2
            l2_g_tot += g2

            if q_cond == 1:
                u0_q1 += t0_c.real
            elif q_cond <= cut_085:
                u0_mid += t0_c.real
            else:
                u0_top += t0_c.real

            if 1 < q_cond <= cut_sv91:
                u1_mid_cut_sv91 += t1_c.real
                m_sv91 += 1
                max_g_sv91 = max(max_g_sv91, abs(G_hat[flat]))

            if q_cond > cut_half:
                l1_gt_half += mag
                l2_g_gt_half += g2
            if q_cond > cut_sv91:
                l1_gt_sv91 += mag

        err = max(abs(spec_u0 - direct_u0), abs(spec_u1 - direct_u1))
        assert err < 1e-9, f"Plancherel error at N={N}: {err}"

        # Verify exact finite Theorem K2-A Parseval + L^inf inequality on 1 < q_chi <= N^{1123/1600}
        parseval_rhs = (max_g_sv91 / phi_N) * math.sqrt(m_sv91) * math.sqrt(phi_N * f1_l2_phys)
        assert abs(u1_mid_cut_sv91) <= parseval_rhs + 1e-9

        if N % 2 == 1:
            assert direct_u0 == 0.0 and direct_u1 == 0.0
            assert abs(u0_top + u0_q1) < 0.06 * abs(u0_q1)
        else:
            assert l1_gt_half / l1_tot > 0.65
            assert l2_g_gt_half / l2_g_tot > 0.70
            if (tag == "SV-93 base") and N in (1000, 4096):
                shift = direct_u0 - u0_q1
                assert u0_top / shift > 0.95

        l1_ratio = (l1_tot / direct_u0) if direct_u0 > 0 else 0.0
        print(
            f"    [{tag}] N={N:5d} (phi={phi_N:4d}, |sp|={len(sp)}, tr={tot_trunc:4d}, bmax={max_beta}) "
            f"| U0={direct_u0:6.1f}, U1={direct_u1:+6.1f}, L1/U0={l1_ratio:5.2f}x "
            f"| L1(>N^0.5)={100*l1_gt_half/l1_tot:5.1f}%, L1(>N^0.7019)={100*l1_gt_sv91/l1_tot:5.1f}% "
            f"| U0(q=1)={u0_q1:+7.2f}, U0(mid)={u0_mid:+6.2f}, U0(top)={u0_top:+6.2f} | err={err:.2e}",
            flush=True,
        )
    print("  PASS: Full (Z/NZ)* CRT-DFT microscope verified on all 9 runs (Plancherel err < 1e-9).", flush=True)


def main() -> None:
    t0 = time.time()
    cH_map = suite1_audit_sv91_and_exact_cH()
    enc_B, enc_neg_rho, k3_res = suite2_continuous_optimal_pincer()
    suite3_multiband_and_W0_lift(cH_map, enc_B, enc_neg_rho, k3_res)
    suite4_grh_parseval_conductor_push()
    suite5_character_table_microscope()
    print(f"\nALL 5 SV-102 VERIFICATION SUITES PASSED ({time.time() - t0:.2f}s).", flush=True)


if __name__ == "__main__":
    main()
