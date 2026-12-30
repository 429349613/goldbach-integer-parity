#!/usr/bin/env python3
"""
Offline Verification Suite (`tools/models/check_lxiaosel1_w13_1_2d_selberg_floor_wall.py`, Pure Python 3.12 Stdlib Only).
Zero file writes, zero third-party imports, deterministic execution.

Precision distinction:
  - Pure-Fraction rational proofs (zero float dependence in assertions):
    * Suite 1A, 1C: local Euler factors L_p(s)=1 & truncated averages, C4
                    high-power index restriction Q_p | s (empty at s=1),
                    exact small-D (D=45) 2D & 3D Selberg diagonalization.
    * Suite 2A, 2D: Theorem 1B dual lower bound > 767343/10^7, exact G2 vs
                    triangular cross-section agreement, per-cell BT inactivity.
    * Suite 3A(LB), 3B, 3C, 3D: analytic pi_XOR box/pair lower bounds, N1 exact
                    rounded-operand discrepancy 17/(9*10^10), closed-threshold
                    corner bound, 16*ln(17/16) < 1, c0_lo, S3*_hi, C3'_hi,
                    c_2(2,-2) > 2e-30, exact f_3 divisor identity with gcd(d, 6) = 1.
    * Suite 4C, 4D, 4E: Theorem 2B Cantelli+Mertens Phi_quant(p_K) enclosures,
                    exact decimal-gap checks (C8), conditional HL_disc(K)
                    simplex enclosures (K=1..6), 2-of-3 slice caps & variance.
  - Exact-integer / float sanity / heuristic search / empirical diagnostics:
    * Suite 1B, 1D, 2B, 2C, 3A(grid), 3E, 4A, 4B, 4F: finite root-count &
      algebraic sanity checks, heuristic float dual search, large-D float
      checks, Mertens threshold samples, floating discrete pi_XOR grid with
      grouped within-bin variance check (C7/N1), exact integer-key divisibility,
      range-scope witnesses (C5), CRT & literal singleton-predictor tests (C1),
      both nonsmooth-only & full-window lcm counts (C2), window-gap checks (C3),
      N2 inclusive endpoint witnesses (N=92926, m=61771 & N=112762, m=69749),
      and finite-scale PL-all tables (N = 10,000, 30,000, 100,000, 100,001).
"""

from collections import defaultdict
from fractions import Fraction
import math
import time

ASSERTS = 0


def check(cond, msg=""):
    global ASSERTS
    ASSERTS += 1
    if not cond:
        raise AssertionError(f"Check #{ASSERTS} failed: {msg}")


def frac_str_lo(q, digits=12):
    """Exact floor (outward lower) decimal string of nonnegative Fraction q."""
    check(q >= 0, "frac_str_lo expects q >= 0")
    scale = 10**digits
    val = (q.numerator * scale) // q.denominator
    ip = val // scale
    fp = val % scale
    return f"{ip}.{fp:0{digits}d}"


def frac_str_hi(q, digits=12):
    """Exact ceil (outward upper) decimal string of nonnegative Fraction q."""
    check(q >= 0, "frac_str_hi expects q >= 0")
    scale = 10**digits
    val = (q.numerator * scale + q.denominator - 1) // q.denominator
    ip = val // scale
    fp = val % scale
    return f"{ip}.{fp:0{digits}d}"


def sieve_primes_and_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return primes, spf


def ln_lo_frac(r, terms=6):
    """Exact rational lower bound on ln(r) for rational r > 1."""
    check(r > 1, "ln_lo_frac requires r > 1")
    y = (r - 1) / (r + 1)
    y2 = y * y
    acc = Fraction(0)
    yp = y
    for k in range(terms):
        acc += 2 * yp / (2 * k + 1)
        yp *= y2
    return acc


def ln_hi_frac(r, terms=6):
    """Exact rational upper bound on ln(r) for rational r >= 1 (with 2^k reduction)."""
    check(r >= 1, "ln_hi_frac requires r >= 1")
    if r == 1:
        return Fraction(0)
    k = 0
    rr = r
    while rr > 2:
        rr /= 2
        k += 1
    y = (rr - 1) / (rr + 1)
    y2 = y * y
    acc = Fraction(0)
    yp = y
    for j in range(terms):
        acc += 2 * yp / (2 * j + 1)
        yp *= y2
    acc += 2 * yp / ((2 * terms + 1) * (1 - y2))
    if k > 0:
        acc += k * ln_hi_frac(Fraction(2), terms=max(terms, 15))
    return acc


def exp_bounds_frac(x, terms=19):
    """Exact rational enclosure (lo, hi) for exp(x), 0 <= x < 1."""
    check(Fraction(0) <= x < Fraction(1), "exp_bounds_frac requires 0 <= x < 1")
    lo = Fraction(0)
    term = Fraction(1)
    for r in range(terms):
        lo += term
        term = term * x / (r + 1)
    # Remainder = sum_{r>=terms} x^r/r! <= term / (1 - x/(terms+1))
    hi = lo + term / (1 - x / (terms + 1))
    return lo, hi


def sqrt_hi_frac(q, scale=10**7):
    """Exact rational R > 0 with R*R >= q via pure integer isqrt."""
    check(q > 0, "sqrt_hi_frac requires q > 0")
    s2 = scale * scale
    num = q.numerator * s2
    den = q.denominator
    cv = (num + den - 1) // den
    k = math.isqrt(cv)
    if k * k < cv:
        k += 1
    r = Fraction(k, scale)
    check(r * r >= q, "sqrt_hi_frac failed R^2 >= q")
    return r


def g2_poly(x, r):
    """Exact 2nd antiderivative of (r^2 - s^2)_+ in pure Fraction."""
    if x <= -r:
        return Fraction(0)
    if x >= r:
        return Fraction(4, 3) * r * r * r * x
    r2 = r * r
    x2 = x * x
    return (
        Fraction(1, 4) * r2 * r2
        + Fraction(2, 3) * r2 * r * x
        + Fraction(1, 2) * r2 * x2
        - Fraction(1, 12) * x2 * x2
    )


def tri_xsec_integral(mid, h, r):
    """Independent exact Fraction integral of (h - |x - mid|)_+ * (r^2 - x^2)_+."""
    r2 = r * r
    total = Fraction(0)
    for l_end, r_end, slope, const in (
        (mid - h, mid, Fraction(1), h - mid),
        (mid, mid + h, Fraction(-1), mid + h),
    ):
        lo = -r if -r > l_end else l_end
        hi = r if r < r_end else r_end
        if hi <= lo:
            continue
        lo2, hi2 = lo * lo, hi * hi
        lo3, hi3 = lo2 * lo, hi2 * hi
        lo4, hi4 = lo2 * lo2, hi2 * hi2
        total += (
            const * r2 * (hi - lo)
            + slope * r2 * (hi2 - lo2) / 2
            - const * (hi3 - lo3) / 3
            - slope * (hi4 - lo4) / 4
        )
    return total


def sigma_minus1_frac(n):
    """Exact Fraction sigma_{-1}(n) = sum_{d | n} 1/d for integer n >= 1."""
    check(n >= 1, "sigma_minus1_frac requires n >= 1")
    res = Fraction(1)
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            p_pow = 1
            term = Fraction(1)
            while x % d == 0:
                x //= d
                p_pow *= d
                term += Fraction(1, p_pow)
            res *= term
        d += 1 if d == 2 else 2
    if x > 1:
        res *= Fraction(x + 1, x)
    return res


def vp_int(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


# ============================================================================
# SUITE 1: Part I - 2D/3D Selberg Exact Identities & Finite Shift Averaging
# ============================================================================
def suite_1():
    print("[Suite 1] Part I: Exact L_p(s)=1, C4 Tail Index, Selberg Diag & Shift Avg")

    # 1A. Pure-Fraction local valuation mass check including truncated B <= e (405 cases)
    local_cases = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        for e in range(9):
            for b_cut in range(e + 1):
                mass = [Fraction(p - 1, p ** (r + 1)) for r in range(b_cut + 1)]
                mass.append(Fraction(1, p ** (b_cut + 1)))
                check(sum(mass) == 1, f"mass sum != 1 at p={p}, B={b_cut}")
                avg = Fraction(0)
                for i, mi in enumerate(mass):
                    for j, mj in enumerate(mass):
                        v = i if i < j else j
                        if v > b_cut:
                            continue
                        hits = (1 if i > v else 0) + (1 if j > v else 0) + (1 if e > v else 0)
                        if hits > 1 or (p == 2 and hits != 1):
                            continue
                        if p == 2:
                            fac = Fraction(2)
                        else:
                            c2p = Fraction(p * (p - 2), (p - 1) ** 2)
                            fac = c2p * (Fraction(p - 1, p - 2) if hits else Fraction(1))
                        avg += (p**v) * mi * mj * fac
                expected = Fraction(1) if b_cut == e else Fraction(1) - Fraction(1, p ** (b_cut + 1))
                check(avg == expected, f"local avg mismatch at p={p}, e={e}, B={b_cut}")
                local_cases += 1

    # C4: Pure-Fraction check of high-power tail index restriction Q_p | s (B_p < v_p(|s|))
    z_primes_c4 = (2, 3, 5, 7, 11, 13, 17, 19)
    l6_thresh = 100
    # At s = 1: B_p = 0, Q_p = p; unrestricted sum >= 1/2, restricted {Q_p | 1} is EMPTY
    unrestricted_s1 = Fraction(0)
    restricted_s1 = []
    for p in z_primes_c4:
        b_p = 0
        q_p = p ** (b_p + 1)
        unrestricted_s1 += Fraction(1, q_p)
        if 1 % q_p == 0:
            restricted_s1.append(p)
    check(unrestricted_s1 > Fraction(1, 2), "C4 unrestricted sum at s=1 must exceed 1/2")
    check(len(restricted_s1) == 0, "C4 restricted {Q_p | s} must be empty at s=1")

    # At high-power shift s_hp: verify (Q_p | s) <=> (B_p < v_p(s)), Q_p > l6_thresh,
    # and exact divisor-tail inequality sum_{g|s, Q_p|g} 1/g <= sigma_{-1}(|s|) / Q_p
    s_hp = (2**10) * (3**7) * (5**2) * 7
    sig_hp = sigma_minus1_frac(s_hp)
    active_c4 = []
    for p in z_primes_c4:
        e = vp_int(s_hp, p)
        b_cap = 0
        while p ** (b_cap + 1) <= l6_thresh:
            b_cap += 1
        check(p**b_cap <= l6_thresh < p ** (b_cap + 1), f"C4 b_cap mismatch at p={p}")
        b_p = e if e < b_cap else b_cap
        q_p = p ** (b_p + 1)
        divides = (s_hp % q_p == 0)
        check(divides == (b_p < e), f"C4 equivalence failed at p={p}")
        if divides:
            active_c4.append((p, q_p))
            check(q_p > l6_thresh, f"C4 active Q_{p}={q_p} <= {l6_thresh}")
            exact_tail = sigma_minus1_frac(s_hp // q_p) / q_p
            check(exact_tail <= sig_hp / q_p, f"C4 divisor bound failed at p={p}")
    check(active_c4 == [(2, 128), (3, 243)], f"C4 active list mismatch: {active_c4}")

    # 1B. [EXACT INTEGER] Direct root count nu_M(p) check on F(n) = (q0 + j' n)(r0 + k' n)
    for k, j, s in ((1, 1, 2), (3, 1, 2), (5, 7, 6), (6, 10, 4), (15, 21, 6)):
        g = math.gcd(k, j)
        check(s % g == 0, "test case must have g | s")
        kp, jp, sp = k // g, j // g, s // g
        check(math.gcd(kp, jp) == 1 and math.gcd(kp, sp) == 1 and math.gcd(jp, sp) == 1)
        m_val = kp * jp * abs(sp)
        check(m_val % 2 == 0)
        q0 = (sp * pow(kp, -1, jp)) % jp if jp > 1 else sp
        r0 = (kp * q0 - sp) // jp
        check(kp * q0 - jp * r0 == sp)
        for p in (2, 3, 5, 7, 11, 13):
            roots = sum(1 for n in range(p) if ((q0 + jp * n) * (r0 + kp * n)) % p == 0)
            expected = 1 if (p == 2 or m_val % p == 0) else 2
            check(roots == expected, f"nu({p}) mismatch for ({k},{j},{s})")

    # 1C. Pure-Fraction exact Selberg diagonalization & G_M bound for 2D & 3D (D=45)
    d_exact = 45
    primes_sm, _ = sieve_primes_and_spf(d_exact)
    facs = {i: [p for p in primes_sm if i % p == 0] for i in range(1, d_exact + 1)}
    sqf_map = {i: ps for i, ps in facs.items() if math.prod(ps) == i}
    diag_checks = 0
    for dim in (2, 3):
        for bad in (2, 6, 30, 210):
            nu = {p: (1 if bad % p == 0 else min(p - 1, dim)) for p in primes_sm}
            h_map = {
                i: math.prod((Fraction(nu[p], p - nu[p]) for p in ps), start=Fraction(1))
                for i, ps in sqf_map.items()
            }
            g_tot = sum(h_map.values(), Fraction(0))
            lam = {}
            for i, ps in sqf_map.items():
                pf = math.prod((Fraction(p, p - nu[p]) for p in ps), start=Fraction(1))
                s_cop = sum(
                    (h_map[j] for j in sqf_map if i * j <= d_exact and math.gcd(i, j) == 1),
                    Fraction(0),
                )
                lam[i] = ((-1) ** len(ps)) * pf * s_cop / g_tot
            check(lam[1] == 1, "lambda_1 != 1")
            check(max(abs(v) for v in lam.values()) == 1, "max |lambda_d| != 1")
            qform = Fraction(0)
            for i, ps1 in sqf_map.items():
                li = lam[i]
                for j, ps2 in sqf_map.items():
                    union_p = set(ps1) | set(ps2)
                    a_lcm = math.prod((Fraction(nu[p], p) for p in union_p), start=Fraction(1))
                    qform += li * lam[j] * a_lcm
            check(qform == Fraction(1) / g_tot, f"Selberg diag form != 1/G (dim={dim}, bad={bad})")
            g_star = [Fraction(0), Fraction(1)]
            for n in range(2, d_exact + 1):
                p0 = facs[n][0]
                g_star.append(g_star[n // p0] * Fraction(min(p0 - 1, dim), p0))
            scale = math.prod(
                (Fraction(p - min(dim, p - 1), p - nu[p]) for p in primes_sm if bad % p == 0),
                start=Fraction(1),
            )
            check(g_tot >= sum(g_star[1:], Fraction(0)) * scale, "exact G >= scale*sum g* failed")
            diag_checks += 1

    # 1D. [FLOAT SANITY] Larger-D G_M(D) bound (D=2000) & finite shift averaging
    primes, spf = sieve_primes_and_spf(10000)
    c2 = 1.0
    for p in primes[1:]:
        c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    s2 = 2.0 * c2

    d_lim = 2000
    g2_arr = [0.0] * (d_lim + 1)
    g2_arr[1] = 1.0
    for n in range(2, d_lim + 1):
        p = spf[n]
        g2_arr[n] = g2_arr[n // p] * (0.5 if p == 2 else 2.0 / p)
    sum_g2 = sum(g2_arr[1:])
    asymp_g2 = (math.log(d_lim) ** 2) / (2.0 * s2)
    check(sum_g2 > asymp_g2 and sum_g2 / asymp_g2 < 1.20, "sum g2 vs asymp")

    ratios_m = []
    for m_even in (2, 6, 30, 210, 2310):
        odd_p = set()
        tmp = m_even
        while tmp > 1:
            p = spf[tmp]
            if p >= 3:
                odd_p.add(p)
            while tmp % p == 0:
                tmp //= p
        fac = 1.0
        for p in odd_p:
            fac *= (p - 2) / (p - 1)
        h_arr = [0.0] * (d_lim + 1)
        for d in range(1, d_lim + 1):
            x = d
            h = 1.0
            sqf = True
            while x > 1:
                p = spf[x]
                x //= p
                if x % p == 0:
                    sqf = False
                    break
                nu_v = 1 if (p == 2 or p in odd_p) else 2
                h *= nu_v / (p - nu_v)
            if sqf:
                h_arr[d] = h
        gm = sum(h_arr[1:])
        rhs = fac * sum_g2
        check(gm >= rhs, f"G_{m_even}({d_lim}) < fac*sum_g2")
        ratios_m.append(gm / rhs)

    x1, x2 = 20, 260
    denom = (math.log(x2 / x1)) ** 2
    avg_report = []
    for s in (1, 2, 6, 30, 64, 210, 2310):
        tot = 0.0
        for k in range(x1, x2 + 1):
            for j in range(x1, x2 + 1):
                g = math.gcd(k, j)
                if s % g != 0:
                    continue
                kp, jp, sp = k // g, j // g, s // g
                if math.gcd(kp, sp) != 1 or math.gcd(jp, sp) != 1:
                    continue
                if (kp * jp * sp) % 2 != 0:
                    continue
                sm = s2
                for val in (kp, jp, sp):
                    x = val
                    while x > 1:
                        p = spf[x]
                        if p >= 3:
                            sm *= (p - 1) / (p - 2)
                        while x % p == 0:
                            x //= p
                tot += (g / (k * j)) * sm
        ratio = tot / denom
        check(0.95 < ratio < 1.06, f"shift avg ratio {ratio} out of band for s={s}")
        avg_report.append(f"s={s}:{ratio:.4f}")

    print(
        f"  [EXACT FRACTION] {local_cases} local avg tests; C4 Q_p|s empty@s=1 & exact tail; "
        f"{diag_checks} 2D/3D diag (D={d_exact})"
    )
    print(
        f"  [FLOAT SANITY] D={d_lim} G_M/rhs in [{min(ratios_m):.3f}, {max(ratios_m):.3f}]; "
        + ", ".join(avg_report)
    )
    print("  Suite 1 PASS")


# ============================================================================
# SUITE 2: Part I - Pure-Fraction Certification Past (1 - ln 2)/4 & BT Check
# ============================================================================
def suite_2():
    print("[Suite 2] Part I: Pure-Fraction Dual Certification & Per-Cell BT Proof")

    # 2A. Exact Fraction equivalence of G2 and triangular cross-section formula
    for a, b, c, d, r_val in (
        (Fraction(7, 10), Fraction(8, 10), Fraction(7, 10), Fraction(8, 10), Fraction(1, 20)),
        (Fraction(9, 10), Fraction(1, 1), Fraction(92, 100), Fraction(1, 1), Fraction(6, 100)),
        (Fraction(6, 10), Fraction(65, 100), Fraction(66, 100), Fraction(7, 10), Fraction(4, 100)),
    ):
        exact_g2 = (
            g2_poly(d - a, r_val)
            - g2_poly(d - b, r_val)
            - g2_poly(c - a, r_val)
            + g2_poly(c - b, r_val)
        )
        check(exact_g2 >= 0, "G2 integral negative")
        if b - a == d - c:
            exact_tri = tri_xsec_integral(c - a, b - a, r_val)
            check(exact_g2 == exact_tri, "G2 != triangular cross-section on square cell")

    # 2B. [FLOAT SANITY] Algebraic lower bound h(t,u) >= C_ij(u-t)^2 and K(t,u) <= K(a,c)
    for i in range(1, 20):
        a = 0.5 + i * 0.025
        b = a + 0.025
        for j in range(1, 20):
            c = 0.5 + j * 0.025
            d = c + 0.025
            xmax = max(0.0, d / a - 1.0)
            c_ij = (1.0 - (2.0 / 3.0) * xmax) / (2.0 * b * b)
            k_hi = 8.0 * a * c / ((a + c - 1.0) ** 2)
            for t in (a, 0.5 * (a + b), b):
                for u in (c, 0.5 * (c + d), d):
                    h_val = u / t - 1.0 - math.log(u / t)
                    check(h_val + 1e-15 >= c_ij * (u - t) * (u - t), "C_ij bound failed")
                    k_val = 8.0 * t * u / ((t + u - 1.0) ** 2)
                    check(k_val <= k_hi + 1e-12, "K_hi monotonicity failed")

    # 2C. [FLOAT WITNESS SEARCH] Heuristic alternating coordinate ascent on M=250 bins
    m_bins = 250
    dt = 0.5 / m_bins
    ts = [0.5 + (i + 0.5) * dt for i in range(m_bins)]
    band = 45
    k0 = 15  # zero support on [0.5, 0.53)

    alpha = [0.0] * m_bins
    beta = [0.0] * m_bins
    for i in range(k0, m_bins):
        lo = max(0, i - band)
        hi = min(m_bins, i + band + 1)
        pairs = sorted(
            (
                ts[j] / ts[i] - 1.0 - math.log(ts[j] / ts[i]),
                ts[i] * ts[j] * 8.0 / ((ts[i] + ts[j] - 1.0) ** 2) * dt,
            )
            for j in range(lo, hi)
        )
        cum = 0.0
        for hv, wv in pairs:
            if cum + wv >= 0.5:
                alpha[i] = hv
                break
            cum += wv

    for _ in range(25):
        for j in range(k0, m_bins):
            lo = max(0, j - band)
            hi = min(m_bins, j + band + 1)
            pairs = sorted(
                (
                    ts[j] / ts[ii] - 1.0 - math.log(ts[j] / ts[ii]) - alpha[ii],
                    ts[ii] * ts[j] * 8.0 / ((ts[ii] + ts[j] - 1.0) ** 2) * dt,
                )
                for ii in range(lo, hi)
            )
            cum = 0.0
            for rv, wv in pairs:
                if cum + wv >= 0.5:
                    beta[j] = rv
                    break
                cum += wv
        for i in range(k0, m_bins):
            lo = max(0, i - band)
            hi = min(m_bins, i + band + 1)
            pairs = sorted(
                (
                    ts[jj] / ts[i] - 1.0 - math.log(ts[jj] / ts[i]) - beta[jj],
                    ts[i] * ts[jj] * 8.0 / ((ts[i] + ts[jj] - 1.0) ** 2) * dt,
                )
                for jj in range(lo, hi)
            )
            cum = 0.0
            for rv, wv in pairs:
                if cum + wv >= 0.5:
                    alpha[i] = rv
                    break
                cum += wv

    # Quantize to exact rational step functions; everything below is 100% pure Fraction
    scale_q = 10**6
    shrink = 0.985
    a_frac = [Fraction(round(shrink * v * scale_q), scale_q) for v in alpha]
    b_frac = [Fraction(round(shrink * v * scale_q), scale_q) for v in beta]
    for i in range(k0):
        check(a_frac[i] == 0 and b_frac[i] == 0, "support must vanish on [0.5, 0.53)")

    check(min(a_frac) == Fraction(0) and max(a_frac) == Fraction(1913, 1000000))
    check(min(b_frac) == Fraction(-143, 500000) and max(b_frac) == Fraction(61, 40000))
    max_sum_ab = max(a_frac) + max(b_frac)
    check(max_sum_ab == Fraction(1719, 500000), f"max(alpha+beta) = {max_sum_ab} != 0.003438")

    # 2D. [EXACT FRACTION] Dual certification + exact G2==tri check + per-cell BT inactivity
    dx = Fraction(1, 2 * m_bins)
    xs = [Fraction(1, 2) + i * dx for i in range(m_bins + 1)]
    lin_gain = Fraction(1, 2) * (sum(a_frac, Fraction(0)) + sum(b_frac, Fraction(0))) * dx
    check(lin_gain == Fraction(8456, 125000000), "exact linear term != 0.000067648")

    pen_hi = Fraction(0)
    active_cells = 0
    bt_min_margin = None
    for i in range(m_bins):
        ai = a_frac[i]
        a, b = xs[i], xs[i + 1]
        b2 = b * b
        for j in range(m_bins):
            gam = ai + b_frac[j]
            if gam <= 0:
                continue
            c, d = xs[j], xs[j + 1]
            if d > a:
                xmax = d / a - 1
                c_ij = (1 - Fraction(2, 3) * xmax) / (2 * b2)
            else:
                c_ij = Fraction(1, 2) / b2
            check(c_ij > 0, "C_ij must be strictly positive")
            if d < a:
                md = a - d
            elif c > b:
                md = c - b
            else:
                md = Fraction(0)
            if c_ij * md * md >= gam:
                continue
            active_cells += 1
            q_rad = gam / c_ij
            r_hi = sqrt_hi_frac(q_rad, scale=10**7)
            i_poly = (
                g2_poly(d - a, r_hi)
                - g2_poly(d - b, r_hi)
                - g2_poly(c - a, r_hi)
                + g2_poly(c - b, r_hi)
            )
            i_tri = tri_xsec_integral(c - a, dx, r_hi)
            check(i_poly == i_tri and i_poly >= 0, "G2 vs triangular integral mismatch")
            denom_k = a + c - 1
            check(denom_k >= Fraction(3, 100), "denom_k too small")
            k_hi = (8 * a * c) / (denom_k * denom_k)
            pen_hi += k_hi * c_ij * i_poly

            m_min = a if a < c else c
            delta_max = abs(a - c) + dx
            if r_hi < delta_max:
                delta_max = r_hi
            check(m_min >= Fraction(1, 2) and delta_max <= Fraction(1), "BT monotonicity domain")
            bt_margin = (2 * m_min - 1) ** 2 - 2 * delta_max + delta_max * delta_max
            check(bt_margin > 0, f"BT inactivity failed on active cell ({i},{j})")
            if bt_min_margin is None or bt_margin < bt_min_margin:
                bt_min_margin = bt_margin

    # Verify strip-only BT counterexample at t=0.52, u=0.51 where W_proved > W_BT
    t_cx, u_cx = Fraction(52, 100), Fraction(51, 100)
    w_proved_cx = Fraction(8) / ((t_cx + u_cx - 1) ** 2)
    w_bt_cx = Fraction(2) / (u_cx * (t_cx - u_cx))
    check(w_proved_cx == Fraction(80000, 9) and w_bt_cx == Fraction(20000, 51))
    check(w_proved_cx > w_bt_cx, "strip-only BT counterexample check failed")

    check(active_cells == 4050, f"active_cells={active_cells} != 4050")
    cert_gain = lin_gain - pen_hi
    ln2_hi = ln_hi_frac(Fraction(2), terms=15)
    base_lo = (1 - ln2_hi) / 4
    cert_tot = base_lo + cert_gain

    check(cert_gain > Fraction(2116, 10**8), "cert_gain <= 2116/10^8")
    check(cert_tot > Fraction(767343, 10**7), "cert_tot <= 767343/10^7")

    print(
        f"  [EXACT FRACTION] M={m_bins}, active={active_cells}/62500, "
        f"max(a+b)={frac_str_lo(max_sum_ab, 6)} (1719/500000)"
    )
    print(
        f"  [EXACT FRACTION] base_lo>={frac_str_lo(base_lo, 12)}, "
        f"gain>={frac_str_lo(cert_gain, 12)}, tot>={frac_str_lo(cert_tot, 12)} (> 767343/10^7)"
    )
    print(
        f"  [EXACT FRACTION] G2==tri_xsec & BT inactive on all {active_cells} cells "
        f"(min margin>={frac_str_lo(bt_min_margin, 8)} > 0)"
    )
    print("  Suite 2 PASS")


# ============================================================================
# SUITE 3: Part II - K=2 Positive Floor, Grouped pi_XOR & 3D Divisor Identity
# ============================================================================
def suite_3():
    print("[Suite 3] Part II: K=2 Positive Floor, Grouped pi_XOR (C7) & 3D Selberg")

    # 3A. [FLOAT/DISCRETE] M3 & C7: pi_XOR exact pairwise independence, genuine grouped
    #     within-bin variance check on all 1,764 positive observation bins (no self-subtraction!),
    #     AND both unconditional contribution & conditional variance on {t1=t2=0}
    grid_l = 60
    p0 = 1.0 - math.log(2.0)

    def fx_inv(v):
        if v < p0:
            return 0.0
        return 0.5 * math.exp(v - p0)

    vals = [fx_inv((i + 0.5) / grid_l) for i in range(grid_l)]
    p12 = defaultdict(float)
    p10 = defaultdict(float)
    p20 = defaultdict(float)
    obs_bins = defaultdict(list)
    w_pt = 1.0 / (grid_l * grid_l)
    for i in range(grid_l):
        for j in range(grid_l):
            k = (i + j) % grid_l
            p12[(i, j)] += w_pt
            p10[(i, k)] += w_pt
            p20[(j, k)] += w_pt
            obs_bins[(vals[i], vals[j])].append(vals[k])
    for i in range(grid_l):
        for j in range(grid_l):
            check(abs(p12[(i, j)] - w_pt) < 1e-15, "pi_XOR (1,2) not independent")
            check(abs(p10[(i, j)] - w_pt) < 1e-15, "pi_XOR (1,0) not independent")
            check(abs(p20[(i, j)] - w_pt) < 1e-15, "pi_XOR (2,0) not independent")

    pos_bins = {obs: us for obs, us in obs_bins.items() if obs[0] > 0.0 and obs[1] > 0.0}
    check(len(pos_bins) == 1764, f"expected 1764 positive observation bins, got {len(pos_bins)}")
    max_pos_bin_var = 0.0
    pos_mse_grouped = 0.0
    for us in pos_bins.values():
        mu_b = sum(us) / len(us)
        var_b = sum((u - mu_b) ** 2 for u in us) / len(us)
        if var_b > max_pos_bin_var:
            max_pos_bin_var = var_b
        pos_mse_grouped += sum((u - mu_b) ** 2 for u in us) * w_pt
        check(len(set(us)) == 1 and var_b == 0.0, "positive observation bin has nonzero variance")
    check(max_pos_bin_var == 0.0 and pos_mse_grouped == 0.0, "grouped pos-bin MSE != 0")

    zero_pair_us = obs_bins[(0.0, 0.0)]
    check(len(zero_pair_us) == 324, f"expected 324 zero-pair cells, got {len(zero_pair_us)}")
    z_mean = sum(zero_pair_us) / len(zero_pair_us)
    zero_pair_cond_var = sum((u - z_mean) ** 2 for u in zero_pair_us) / len(zero_pair_us)
    zero_pair_weight = len(zero_pair_us) * w_pt  # 324 / 3600 = 0.09
    zero_pair_contrib = zero_pair_cond_var * zero_pair_weight
    check(abs(zero_pair_weight - 0.09) < 1e-15, "zero-pair grid weight != 324/3600")
    check(abs(zero_pair_contrib - 0.006812897513207481) < 1e-12, "zero-pair contrib mismatch")
    check(abs(zero_pair_cond_var - 0.0756988612578609) < 1e-12, "zero-pair cond_var mismatch")
    # N1: Exact relation C = (324/3600) * V & pure-Fraction check of 10-decimal rounding discrepancy
    check(abs(zero_pair_contrib - (324.0 / 3600.0) * zero_pair_cond_var) < 1e-16, "N1 exact C=(324/3600)*V")
    check(
        Fraction(756988613, 10**10) - Fraction(68128975, 10**10) / Fraction(324, 3600)
        == Fraction(17, 9 * 10**10),
        "N1 rounded-operand quotient discrepancy != 17/(9*10^10)",
    )

    # Analytic continuous lower bounds on {t1=0, t2=0} (certified in pure Fraction)
    p0_hi_q = 1 - ln_lo_frac(Fraction(2), terms=12)
    lb_pair_q = Fraction(1, 100) ** 2 * Fraction(1, 4) / (p0_hi_q * p0_hi_q)
    lb_box_q = Fraction(1, 800)  # 0.01 * (1/8) = 0.00125 (unconditional contribution LB)
    lb_cond_q = lb_box_q / (p0_hi_q * p0_hi_q)  # conditional variance LB
    check(lb_pair_q > Fraction(2655, 10**7) and lb_box_q > lb_pair_q, "analytic box LB check")
    check(lb_cond_q > Fraction(1327, 10**5), "analytic cond var LB check")
    check(
        zero_pair_cond_var > float(lb_cond_q) > zero_pair_contrib > float(lb_box_q) > float(lb_pair_q) > 0.0,
        "M3/C7 contribution & conditional variance ordering failed",
    )

    # 3B. [EXACT FRACTION] Closed-threshold corner inequality (incl. 1/2) & 16*ln(17/16) < 1
    lam = Fraction(16, 17)
    eps = Fraction(3, 2000)   # 0.0015
    gam = Fraction(1, 125)    # 0.0080
    check(Fraction(1, 2) + Fraction(1, 2) > lam, "open-threshold failure witness at (1/2,1/2)")
    pts_q = [Fraction(0)] + [Fraction(1, 2) + Fraction(i, 80) for i in range(41)]
    for t2 in pts_q:
        for u in pts_q:
            in_lo = 1 if (Fraction(1, 2) <= t2 <= Fraction(1, 2) + eps + gam) else 0
            in_om = 1 if (t2 >= Fraction(1, 2) and u >= Fraction(1, 2) and t2 + u > 1 + eps + gam) else 0
            rhs = (
                lam
                + (t2 - lam if t2 > lam else Fraction(0))
                + (u - lam if u > lam else Fraction(0))
                + (1 + eps + gam - lam) * in_lo
                + (2 - lam) * in_om
            )
            check(t2 + u <= rhs, f"closed corner inequality failed at ({t2}, {u})")

    val_16ln_lo = 16 * ln_lo_frac(Fraction(17, 16), terms=6)
    val_16ln_hi = 16 * ln_hi_frac(Fraction(17, 16), terms=6)
    check(Fraction(9699939, 10**7) < val_16ln_lo < val_16ln_hi < Fraction(9699940, 10**7) < 1)

    # 3C. [EXACT FRACTION] Pure-Fraction certification of c0_lo, S3*_hi, C3'_hi, c_2(2,-2)
    t1_min = 1 - eps
    a_min = t1_min + lam - 1
    lhs_lo = ln_lo_frac(1 / t1_min, terms=6)
    f_max_hi = ln_hi_frac(t1_min / a_min, terms=8) - (1 - lam) / t1_min
    col_lo_hi = eps * 8 * (
        1 / (t1_min - Fraction(1, 2)) - 1 / (t1_min - Fraction(1, 2) + eps + gam)
    )
    c0_lo = (
        (1 - lam) * lhs_lo
        - 16 * eps * f_max_hi
        - (1 + eps + gam - lam) * col_lo_hi
    ) / (2 - lam)
    check(c0_lo > Fraction(13397415651, 10**15) > Fraction(13, 10**6), "c0_lo check failed")

    primes, spf = sieve_primes_and_spf(3000)
    s3_star_hi = Fraction(9, 2)
    for p in primes:
        if p < 5:
            continue
        if p > 200:
            break
        fac = Fraction(p * p * (p - 3), (p - 1) ** 3)
        check(fac < 1, "S3* factor >= 1")
        s3_star_hi *= fac
    check(Fraction(286471, 10**5) < s3_star_hi < Fraction(286472, 10**5) < Fraction(29, 10))

    c3p_prefix = Fraction(1)
    for p in primes:
        if p < 5:
            continue
        if p > 200:
            break
        c3p_prefix *= 1 + Fraction(2, p * (p - 3))
    tail_exact = Fraction(2, 3) * (Fraction(1, 198) + Fraction(1, 199) + Fraction(1, 200))
    check(tail_exact < Fraction(1, 99), "tail_exact < 1/99 failed")
    c3p_hi = c3p_prefix / (1 - Fraction(1, 99))
    check(c3p_hi < Fraction(139784, 10**5) < Fraction(14, 10), "C3'_hi bound failed")

    div_fac = Fraction(3, 2) * Fraction(7, 4) * Fraction(3, 2) * Fraction(3, 2)
    check(div_fac == Fraction(189, 32))
    coeff_eta_hi = (
        (96 * s3_star_hi / (gam * gam * gam))
        * div_fac
        * (c3p_hi**3)
        * eps
        * Fraction(1, 2)
        * 2
    )
    eta_cert = (2 * c0_lo) / (3 * coeff_eta_hi)
    c2_lo = eta_cert * eta_cert * (c0_lo - coeff_eta_hi * eta_cert)
    check(c2_lo > Fraction(2108877, 10**36) > Fraction(2, 10**30), "c2_lo check failed")

    # 3D. [EXACT FRACTION] Exact 3D divisor identity with gcd(d, 6) = 1 for all 1 <= j <= 1000
    def f3_frac(n):
        res = Fraction(1)
        x = n
        while x > 1:
            p = spf[x]
            if p >= 5:
                res *= Fraction(p - 1, p - 3)
            while x % p == 0:
                x //= p
        return res

    def h3_frac_fixed(d):
        if math.gcd(d, 6) != 1:
            return Fraction(0)
        res = Fraction(1)
        x = d
        while x > 1:
            p = spf[x]
            x //= p
            if x % p == 0:
                return Fraction(0)
            res *= Fraction(2, p - 3)
        return res

    def h3_frac_old_buggy(d):
        res = Fraction(1)
        x = d
        while x > 1:
            p = spf[x]
            x //= p
            if x % p == 0:
                return Fraction(0)
            if p >= 5:
                res *= Fraction(2, p - 3)
        return res

    for j_val in range(1, 1001):
        divs = []
        r_lim = math.isqrt(j_val)
        for d in range(1, r_lim + 1):
            if j_val % d == 0:
                divs.append(d)
                if d * d != j_val:
                    divs.append(j_val // d)
        conv_fixed = sum((h3_frac_fixed(d) for d in divs), Fraction(0))
        check(conv_fixed == f3_frac(j_val), f"M4 fixed divisor identity failed at j={j_val}")
        if j_val in (2, 3, 6):
            conv_old = sum((h3_frac_old_buggy(d) for d in divs), Fraction(0))
            expected_bug = 2 if j_val in (2, 3) else 4
            check(f3_frac(j_val) == 1 and conv_old == expected_bug, f"M4 old bug witness at {j_val}")

    for a_lo, b_hi in (
        (Fraction(1, 4), Fraction(40)),
        (Fraction(1), Fraction(200)),
        (Fraction(173, 10), Fraction(1857, 10)),
        (Fraction(50), Fraction(500)),
    ):
        lo_i = max(1, (a_lo.numerator + a_lo.denominator - 1) // a_lo.denominator)
        hi_i = b_hi.numerator // b_hi.denominator
        s_val = sum((f3_frac(j) / j for j in range(lo_i, hi_i + 1)), Fraction(0))
        ub = c3p_hi * (ln_hi_frac(b_hi / a_lo, terms=10) + 1)
        check(s_val <= ub, f"f3 interval sum > ub on [{a_lo},{b_hi}]")

    # 3E. [EXACT INTEGER] lcm factorization (13,824 triples), [FLOAT SANITY] 3D Selberg D=1200 & thresholds
    for k1 in range(1, 25):
        for k2 in range(1, 25):
            for j in range(1, 25):
                d1 = math.gcd(k1, k2, j)
                k1p, k2p, jp = k1 // d1, k2 // d1, j // d1
                a12 = math.gcd(k1p, k2p)
                a13 = math.gcd(k1p, jp)
                a23 = math.gcd(k2p, jp)
                check(math.gcd(a12, a13) == 1 and math.gcd(a12, a23) == 1 and math.gcd(a13, a23) == 1)
                tk1 = k1p // (a12 * a13)
                tk2 = k2p // (a12 * a23)
                tj = jp // (a13 * a23)
                check(d1 * a12 * a13 * a23 * tk1 * tk2 * tj == math.lcm(k1, k2, j))

    d3 = 1200
    g3_arr = [0.0] * (d3 + 1)
    g3_arr[1] = 1.0
    for n in range(2, d3 + 1):
        p = spf[n]
        g3_arr[n] = g3_arr[n // p] * (0.5 if p == 2 else (2.0 / 3.0 if p == 3 else 3.0 / p))
    sum_g3 = sum(g3_arr[1:])
    for w_val in (6, 30, 210, 2310):
        bad_p = set()
        tmp = w_val
        while tmp > 1:
            p = spf[tmp]
            if p >= 5:
                bad_p.add(p)
            while tmp % p == 0:
                tmp //= p
        fac = 0.5
        for p in bad_p:
            fac *= (p - 3) / (p - 1)
        gw3 = 0.0
        for d in range(1, d3 + 1):
            x = d
            h = 1.0
            sqf = True
            while x > 1:
                p = spf[x]
                x //= p
                if x % p == 0:
                    sqf = False
                    break
                nu_v = 1 if (p <= 3 or p in bad_p) else 3
                h *= nu_v / (p - nu_v)
            if sqf:
                gw3 += h
        check(gw3 >= fac * sum_g3, f"3D Selberg float check failed at W={w_val}")

    d2_max = math.exp(-0.5) - 0.5
    d3_max = math.exp(-2.0 / 3.0) - 0.5
    check(abs(d2_max - 0.1065306597126) < 1e-12)
    check(abs(d3_max - 0.0134171190326) < 1e-12)

    print(
        f"  [FLOAT/DISCRETE C7 pi_XOR] pos_bins={len(pos_bins)} (max_var={max_pos_bin_var:.1f}); "
        f"{{t1=t2=0}} (324/3600): contrib={zero_pair_contrib:.10f}, cond_var={zero_pair_cond_var:.10f}"
    )
    print(
        f"  [EXACT FRACTION] 16ln(17/16) in ({frac_str_lo(val_16ln_lo, 9)}, {frac_str_hi(val_16ln_hi, 9)}); "
        f"c0_lo>={frac_str_lo(c0_lo * 10**5, 11)}e-5"
    )
    print(
        f"  [EXACT FRACTION] S3*_hi<={frac_str_hi(s3_star_hi, 6)} (<2.86472), "
        f"C3'_hi<={frac_str_hi(c3p_hi, 6)} (<1.39784), c_2(2,-2)>={frac_str_lo(c2_lo * 10**30, 10)}e-30"
    )
    print(
        "  [EXACT FRACTION] M4 f_3 divisor identity verified j=1..1000 (bug at 2,3,6); "
        "lcm exact (13,824 triples)"
    )
    print("  Suite 3 PASS")


# ============================================================================
# SUITE 4: Part II - K>=3 CRT Collapse, Closures C1/C2/C3/C5/C8 & PL-all
# ============================================================================
def suite_4():
    print("[Suite 4] Part II: K>=3 CRT Collapse, C1-C3/C5/C8 Closures & PL-all")

    # 4A. [EXACT INTEGER] Universal divisibility K[u] | u (2 <= u <= 20,000), lcm*prod_gcd >= prod,
    #     and C3 window-gap inequality |I| - 1 < N/3 across all residue classes
    u_max = 20000
    y_test = math.isqrt(u_max)
    _, spf = sieve_primes_and_spf(u_max)
    for u in range(2, u_max + 1):
        x = u
        prod_k = 1
        while x > 1:
            p = spf[x]
            pa = 1
            while x % p == 0:
                x //= p
                pa *= p
                if pa < u and pa <= y_test:
                    prod_k *= p
        check(u % prod_k == 0, f"K[{u}] = {prod_k} does not divide {u}")

    for k1 in range(1, 13):
        for k2 in range(1, 13):
            for k3 in range(1, 13):
                lc = math.lcm(k1, k2, k3)
                g_prod = math.gcd(k1, k2) * math.gcd(k1, k3) * math.gcd(k2, k3)
                check(lc * g_prod >= k1 * k2 * k3, "lcm*prod_gcd < prod failed")

    # C3: Verify |I| - 1 < N/3 for all N >= 3, while |I| > N/3 for N = 3a + 2
    for n_chk in range(3, 100):
        i_len_chk = (2 * n_chk - 1) // 3 - (n_chk // 3 + 1) + 1
        check(3 * (i_len_chk - 1) < n_chk, f"C3 |I|-1 < N/3 failed at N={n_chk}")
        if n_chk % 3 == 2:
            check(3 * i_len_chk > n_chk, f"C3 |I| > N/3 witness failed at N={n_chk}")

    # 4B. [EXACT INTEGER] M1 & C5: CRT counterexamples + normalized range scope 1 <= u < N at N=100,000
    n_cx = 100000
    y_cx = math.isqrt(n_cx)
    check(y_cx == 316)
    pmax_cx = [0] * (n_cx + 1)
    clean_cx = [True] * (n_cx + 1)
    key_cx = [1] * (n_cx + 1)
    for p in range(2, n_cx + 1):
        if pmax_cx[p]:
            continue
        for j in range(p, n_cx + 1, p):
            pmax_cx[j] = p
        pp = p
        while pp <= n_cx:
            if pp <= y_cx:
                for j in range(2 * pp, n_cx + 1, pp):
                    key_cx[j] *= p
            elif pp > p:
                for j in range(pp, n_cx + 1, pp):
                    clean_cx[j] = False
            pp *= p

    # C5: Verify normalized coordinate ranges strictly for ALL 1 <= u < N, and confirm u > N counterexamples
    check(
        all(
            1 <= key_cx[u] < n_cx
            and pmax_cx[u] < n_cx
            and (pmax_cx[u] <= y_cx or pmax_cx[u] * pmax_cx[u] > n_cx)
            for u in range(1, n_cx)
        ),
        "C5 normalized range check failed on 1 <= u < N",
    )
    # C5 witness 1: prime u = 100,003 > N has X_N(u) > 1
    u_c5_prime = 100003
    check(
        all(u_c5_prime % d != 0 for d in range(2, math.isqrt(u_c5_prime) + 1))
        and u_c5_prime > n_cx
        and u_c5_prime > y_cx,
        "C5 prime > N witness failed",
    )
    # C5 witness 2: Y-smooth u = 2^8 * 3^5 * 5 = 311,040 > N has K[u] = u > N, Z_*(u) > 1
    u_c5_smooth = (2**8) * (3**5) * 5
    check(u_c5_smooth == 311040 and 2**8 <= y_cx and 3**5 <= y_cx and 5 <= y_cx)
    k_c5 = 1
    for p_f, e_f in ((2, 8), (3, 5), (5, 1)):
        pa = 1
        for _ in range(e_f):
            pa *= p_f
            if pa < u_c5_smooth and pa <= y_cx:
                k_c5 *= p_f
    check(k_c5 == u_c5_smooth > n_cx, "C5 smooth > N witness failed")

    # M1 Counterexample 1: s=(2,-2,4), clean m=33338 & m'=36218 outside strict simplex yet colliding
    m1, m2 = 33338, 36218
    sh1 = (2, -2, 4)
    kvec1 = tuple(key_cx[m1 + s] for s in sh1)
    kvec2 = tuple(key_cx[m2 + s] for s in sh1)
    pvec1 = tuple(pmax_cx[m1 + s] for s in sh1)
    pvec2 = tuple(pmax_cx[m2 + s] for s in sh1)
    check(kvec1 == kvec2 == (20, 72, 6), "M1 witness 1 key mismatch")
    check(math.lcm(*kvec1) == 360 < 33333 and (m2 - m1) % 360 == 0)
    check(pvec1 == (1667, 463, 5557) and pvec2 == (1811, 503, 6037))
    check(math.prod(pvec1) == 4289009297 < n_cx**2 and math.prod(pvec2) == 5499302521 < n_cx**2)
    check(all(clean_cx[m + s] for m in (m1, m2) for s in (0,) + sh1))
    check(key_cx[m1] == 33338 != 36218 == key_cx[m2])

    # M1 Counterexample 2: s=(-320,-292,-252), clean smooth m=33344 collides with exceptional m'=66368
    mc, me = 33344, 66368
    sh2 = (-320, -292, -252)
    check(clean_cx[mc] and clean_cx[mc - 320] and pmax_cx[mc - 320] == 43 <= y_cx)
    check(not clean_cx[me - 320] and (me - 320) == (2**9) * 3 * 43 and 2**9 > y_cx)
    check(tuple(key_cx[mc + s] for s in sh2) == tuple(key_cx[me + s] for s in sh2) == (33024, 4, 4))

    # 4C. [EXACT FRACTION] M2 & C8: Pure-Fraction Cantelli + Mertens Phi_quant(p_K) enclosures
    ln2_lo = ln_lo_frac(Fraction(2), terms=15)
    ln2_hi = ln_hi_frac(Fraction(2), terms=15)
    p3, p4, p5 = Fraction(3, 5), Fraction(1, 3), Fraction(5, 23)
    check(p3 / 4 == Fraction(3, 20) > Fraction(1, 8))
    check(p4 / 4 == Fraction(1, 12) < ln2_lo / 8)
    check(p5 < 1 - ln2_hi and p5 / 4 == Fraction(5, 92) < (1 - ln2_hi) / 4)
    # C8: Exact decimal gap 0.054348 - 5/92 = 1/5750000 and ln(2)/8 enclosure
    check(Fraction(54348, 10**6) - Fraction(5, 92) == Fraction(1, 5750000))
    check(Fraction(5, 92) < Fraction(54348, 10**6))
    check(Fraction(8664339, 10**8) < ln2_lo / 8 < ln2_hi / 8 < Fraction(8664340, 10**8))

    phi_bounds = {}
    for k_idx, pk in ((3, p3), (4, p4)):
        check(pk > 1 - ln2_lo, f"p_{k_idx} must exceed 1 - ln 2")
        elo, ehi = exp_bounds_frac(1 - pk, terms=19)
        t_lo, t_hi = elo / 2, ehi / 2
        check(Fraction(1, 2) <= t_lo <= t_hi <= Fraction(1))
        q_lo = pk / 4 - (1 - t_lo) ** 2 / 2
        q_hi = pk / 4 - (1 - t_hi) ** 2 / 2
        phi_bounds[k_idx] = (q_lo, q_hi)
    phi_bounds[5] = (p5 / 4, p5 / 4)
    check(Fraction(117719732759, 10**12) < phi_bounds[3][0] < phi_bounds[3][1] < Fraction(117719732760, 10**12))
    check(phi_bounds[3][1] < Fraction(11772, 10**5) < Fraction(1, 8))
    check(Fraction(82991867025, 10**12) < phi_bounds[4][0] < phi_bounds[4][1] < Fraction(82991867026, 10**12))
    check(phi_bounds[4][1] < Fraction(82992, 10**6) < ln2_lo / 8)

    # 4D. [EXACT FRACTION] M5: Pure-Fraction HL_disc(K) simplex enclosures (K=1..6, M=38)
    m_deg = 38
    fact = [math.factorial(i) for i in range(6 * m_deg + 7)]
    a_poly = [fact[i] for i in range(m_deg + 1)]
    scale_b = 1 << m_deg
    b_int = [
        fact[i] * sum(math.comb(j, i) * (1 << (m_deg - (j - i))) for j in range(i, m_deg + 1))
        for i in range(m_deg + 1)
    ]

    def poly_mul_int(p1, p2):
        out = [0] * (len(p1) + len(p2) - 1)
        for i, v1 in enumerate(p1):
            for j, v2 in enumerate(p2):
                out[i + j] += v1 * v2
        return out

    hl_enc = {}
    power_poly = [1]
    err_base = Fraction(1) - Fraction(1, 1 << (m_deg + 1))
    for k in range(1, 7):
        off_int = poly_mul_int(power_poly, b_int)
        power_poly = poly_mul_int(power_poly, a_poly)
        lo_sum = Fraction(0)
        for deg, (ac, bc) in enumerate(zip(power_poly, off_int)):
            lo_sum += Fraction(ac, fact[k + deg]) - Fraction(k * bc, scale_b * (1 << (k + deg)) * fact[k + deg])
        lo_k = lo_sum / 8
        hi_k = lo_k / (err_base**k)
        hl_enc[k] = (lo_k, hi_k)
        check(Fraction(0) < lo_k < hi_k <= Fraction(1 << k, 8 * fact[k]), f"HL({k}) upper cap failed")

    check(hl_enc[1][0] < ln2_hi / 8 and ln2_lo / 8 < hl_enc[1][1], "HL(1) != (ln 2)/8")
    check(hl_enc[2][0] < (ln2_hi**2) / 8 and (ln2_lo**2) / 8 < hl_enc[2][1], "HL(2) != (ln 2)^2/8")
    check(Fraction(3046332145308, 10**14) < hl_enc[3][0] < hl_enc[3][1] < Fraction(3046332145326, 10**14))
    naive3_lo = (ln2_lo**3) / 8
    naive3_hi = (ln2_hi**3) / 8
    loss_lo = (1 - hl_enc[3][1] / naive3_lo) * 100
    loss_hi = (1 - hl_enc[3][0] / naive3_hi) * 100
    check(Fraction(268202, 10**4) < loss_lo < loss_hi < Fraction(268203, 10**4))

    # 4E. [EXACT FRACTION] M6: 2-of-3 slice relaxation caps & conditional variance
    a_s, b_s = Fraction(65, 100), Fraction(85, 100)
    mean_each = Fraction(2, 3) * (a_s + b_s) / 2
    check(mean_each == Fraction(1, 2), "2-of-3 slice mean != 1/2")
    check(1 + b_s + b_s == Fraction(27, 10) < 3, "2-of-3 slice enters Omega_4")
    min_cap_2d = Fraction(8) / ((2 * b_s - 1) ** 2)
    dens_2d = Fraction(1, 3) / ((b_s - a_s) ** 2)
    check(min_cap_2d == Fraction(800, 49) and dens_2d == Fraction(25, 3) and dens_2d < min_cap_2d)
    min_cap_1d = Fraction(8) / (b_s * b_s)
    dens_1d = Fraction(2, 3) / (b_s - a_s)
    check(min_cap_1d == Fraction(3200, 289) and dens_1d == Fraction(10, 3) and dens_1d < min_cap_1d)
    cond_var_u = ((b_s - a_s) ** 2) / 12
    check(cond_var_u == Fraction(1, 300), "M6 conditional variance != 1/300")

    # 4F. [EMPIRICAL] m6, C1, C2, C3: Full 4-row finite PL-all audit with BOTH lcm counters
    #     AND explicit literal singleton predictor test (W_0(N-m)=Z_*(m) vs buggy W_0(m)=Z_*(N-m))
    def run_pl_all(n_val, shift_sets, check_rects=False, check_c1_shifts=None):
        max_s = max(abs(s) for ss in shift_sets for s in ss)
        y_val = math.isqrt(n_val + max_s)
        i_lo = n_val // 3 + 1
        i_hi = (2 * n_val - 1) // 3
        i_len = i_hi - i_lo + 1
        hi_u = i_hi + max_s
        pmax = [0] * (hi_u + 1)
        k_key = [1] * (hi_u + 1)
        for p in range(2, hi_u + 1):
            if pmax[p]:
                continue
            for j in range(p, hi_u + 1, p):
                pmax[j] = p
            pp = p
            while pp <= y_val:
                for j in range(2 * pp, hi_u + 1, pp):
                    k_key[j] *= p
                pp *= p
        ln_n = math.log(n_val)
        log_k = [0.0] * (hi_u + 1)
        for m in range(i_lo, i_hi + 1):
            log_k[m] = math.log(k_key[m])
        out = {}
        c1_info = None
        for shifts in shift_sets:
            fibs = defaultdict(list)
            for m in range(i_lo, i_hi + 1):
                fibs[tuple(k_key[m + s] for s in shifts)].append(m)
            sse = 0.0
            ns_sing = 0
            ns_lcm_ge = 0
            full_lcm_ge = 0
            full_lcm_ge_mult = 0
            out_simp = 0
            k_len = len(shifts)
            n_pow = n_val ** (k_len - 1) if k_len >= 3 else 0
            tot_sing = 0
            for key, ms in fibs.items():
                f = len(ms)
                lcm_hit = math.lcm(*key) >= i_len
                if f == 1:
                    tot_sing += 1
                    m0 = ms[0]
                    if lcm_hit:
                        full_lcm_ge += 1
                    if all(pmax[m0 + s] > y_val for s in shifts):
                        ns_sing += 1
                        if lcm_hit:
                            ns_lcm_ge += 1
                else:
                    if lcm_hit:
                        full_lcm_ge_mult += f
                    mean = sum(log_k[m] for m in ms) / f
                    sse += sum((log_k[m] - mean) ** 2 for m in ms)
                    if k_len >= 3:
                        for m in ms:
                            qs = tuple(pmax[m + s] for s in shifts)
                            if min(qs) > y_val and math.prod(qs) <= n_pow:
                                out_simp += 1
            # C2: Confirm ALL full-window lcm >= |I| hits are singletons (0 multi-element hits)
            check(full_lcm_ge_mult == 0, f"multi-element lcm >= |I| hit at N={n_val}, s={shifts}")
            out[shifts] = (
                sse / (i_len * ln_n * ln_n),
                ns_sing,
                ns_lcm_ge,
                full_lcm_ge,
                out_simp,
                len(fibs),
            )
            if check_c1_shifts is not None and shifts == check_c1_shifts:
                # C1: Non-tautological literal evaluation over n in I using W_0(n) := Z_*(N - n)
                def w0_field(n_idx):
                    return log_k[n_val - n_idx] / ln_n

                g_crt_fixed = {}
                g_crt_buggy = {}
                for key, ms in fibs.items():
                    if len(ms) == 1:
                        m0 = ms[0]
                        g_crt_fixed[key] = w0_field(n_val - m0)  # literal W_0(N - m) = Z_*(m)
                        g_crt_buggy[key] = w0_field(m0)          # buggy reflected W_0(m) = Z_*(N - m)
                    else:
                        g_crt_fixed[key] = 0.5
                        g_crt_buggy[key] = 0.5

                fixed_sing_sse = 0.0
                fixed_tot_sse = 0.0
                expected_mult_sse = 0.0
                buggy_wrong_sing = 0
                buggy_extra_sse = 0.0
                eval_sing_cnt = 0
                for n_idx in range(i_lo, i_hi + 1):
                    obs_key = tuple(k_key[n_val + s - n_idx] for s in shifts)
                    target_val = w0_field(n_idx)
                    err_fix = target_val - g_crt_fixed[obs_key]
                    fixed_tot_sse += err_fix * err_fix
                    if len(fibs[obs_key]) == 1:
                        eval_sing_cnt += 1
                        fixed_sing_sse += err_fix * err_fix
                        err_bug = target_val - g_crt_buggy[obs_key]
                        if err_bug != 0.0:
                            buggy_wrong_sing += 1
                        buggy_extra_sse += err_bug * err_bug
                    else:
                        expected_mult_sse += (target_val - 0.5) ** 2

                check(eval_sing_cnt == tot_sing, "C1 evaluated singleton count mismatch")
                check(abs(fixed_tot_sse - expected_mult_sse) < 1e-12, "C1 total g_CRT MSE identity mismatch")
                w_m = 33334
                w_n = n_val - w_m
                w_key = tuple(k_key[n_val + s - w_n] for s in shifts)
                c1_info = (
                    tot_sing,
                    fixed_sing_sse,
                    buggy_wrong_sing,
                    buggy_extra_sse / i_len,
                    w_key,
                    len(fibs[w_key]),
                    k_key[w_m],
                    k_key[w_n],
                    g_crt_fixed[w_key],
                    g_crt_buggy[w_key],
                    w0_field(w_n),
                )
        rect_counts = []
        if check_rects:
            for a_i, b_i, c_i, d_i in ((65, 75, 65, 75), (75, 85, 75, 85), (85, 95, 85, 95), (70, 80, 80, 90)):
                aa, bb, cc, dd = n_val**a_i, n_val**b_i, n_val**c_i, n_val**d_i
                cnt = 0
                for m in range(i_lo, i_hi + 1):
                    p1_100 = pmax[m + 2] ** 100
                    p0_100 = pmax[m] ** 100
                    if aa <= p1_100 <= bb and cc <= p0_100 <= dd:
                        cnt += 1
                emp = cnt / i_len
                cap = 8.0 * math.log(((b_i + c_i - 100) * (a_i + d_i - 100)) / ((a_i + c_i - 100) * (b_i + d_i - 100)))
                check(emp < cap, f"empirical rect {emp} >= cap {cap}")
                rect_counts.append((cnt, emp, cap))
        return i_len, out, rect_counts, c1_info

    ss_all = ((2,), (2, -2), (2, 4), (2, -2, 4))
    len10, r10, _, _ = run_pl_all(10000, ss_all)
    len30, r30, _, _ = run_pl_all(30000, ss_all)
    len100e, r100e, rects, c1_100k = run_pl_all(
        100000, ss_all, check_rects=True, check_c1_shifts=(2, -2, 4)
    )
    len100o, r100o, _, _ = run_pl_all(100001, ss_all)

    # C3: Exact window lengths, |I| > N/3 at 100,001, and |I| - 1 < N/3 everywhere
    check((len10, len30, len100e, len100o) == (3333, 9999, 33333, 33334))
    check(3 * len100o > 100001 and 3 * (len100o - 1) < 100001, "C3 N=100,001 bound check failed")

    # C1: Assert literal singleton predictor W_0(N-m)=Z_*(m) vs buggy reflected W_0(m)=Z_*(N-m)
    (
        tot_sing,
        fixed_sse,
        buggy_wrong,
        buggy_loss,
        w_key,
        w_flen,
        w_km,
        w_kn,
        w_pred_fix,
        w_pred_bug,
        w_true_val,
    ) = c1_100k
    check(tot_sing == 28943, f"C1 total singletons={tot_sing} != 28943")
    check(fixed_sse == 0.0, "C1 literal fixed singleton predictor has nonzero error")
    check(w_key == (72, 52, 33338) and w_flen == 1, "C1 m=33334 singleton key witness mismatch")
    check(w_km == 14 and w_kn == 66666, "C1 m=33334 target/reflected key witness mismatch")
    check(w_pred_fix == w_true_val and w_pred_bug != w_true_val, "C1 m=33334 prediction witness mismatch")
    check(buggy_wrong == 27606, f"C1 buggy wrong singletons={buggy_wrong} != 27606")
    check(abs(buggy_loss - 0.19978504205640915) < 1e-12, f"C1 buggy extra loss={buggy_loss}")

    # m6: Assert all 16 finite PL-all values & tight parity neutrality (< 5e-6)
    check(abs(r10[(2,)][0] - 0.07107727) < 1e-6 and abs(r10[(2, -2)][0] - 0.03132927) < 1e-6)
    check(abs(r10[(2, 4)][0] - 0.02784053) < 1e-6 and abs(r10[(2, -2, 4)][0] - 0.00755082) < 1e-6)
    check(abs(r30[(2,)][0] - 0.07561079) < 1e-6 and abs(r30[(2, -2)][0] - 0.03542570) < 1e-6)
    check(abs(r30[(2, 4)][0] - 0.03413088) < 1e-6 and abs(r30[(2, -2, 4)][0] - 0.00987793) < 1e-6)
    check(abs(r100e[(2,)][0] - 0.07787216) < 1e-6 and abs(r100e[(2, -2)][0] - 0.03831912) < 1e-6)
    check(abs(r100e[(2, 4)][0] - 0.03741409) < 1e-6 and abs(r100e[(2, -2, 4)][0] - 0.01093332) < 1e-6)
    check(abs(r100o[(2,)][0] - 0.07786969) < 1e-6 and abs(r100o[(2, -2)][0] - 0.03831790) < 1e-6)
    check(abs(r100o[(2, 4)][0] - 0.03741291) < 1e-6 and abs(r100o[(2, -2, 4)][0] - 0.01093298) < 1e-6)
    check(abs(r100e[(2,)][0] - r100o[(2,)][0]) < 5e-6)
    check(abs(r100e[(2, -2)][0] - r100o[(2, -2)][0]) < 5e-6)

    # M1 & C2: Assert out-simplex counts, nonsmooth singletons, AND BOTH ns/full lcm >= |I| counts
    check(r10[(2, -2, 4)][4] == 16 and r30[(2, -2, 4)][4] == 32)
    check(r100e[(2, -2, 4)][4] == 133 and r100o[(2, -2, 4)][4] == 133)
    check(r100e[(2, -2)][1] == 1992 and r100e[(2, 4)][1] == 2177 and r100e[(2, -2, 4)][1] == 5491)
    # Nonsmooth-only lcm >= |I| hits
    check(r10[(2,)][2] == 0 and r10[(2, -2)][2] == 0 and r10[(2, 4)][2] == 0 and r10[(2, -2, 4)][2] == 86)
    check(r30[(2,)][2] == 0 and r30[(2, -2)][2] == 0 and r30[(2, 4)][2] == 0 and r30[(2, -2, 4)][2] == 238)
    check(r100e[(2,)][2] == 0 and r100e[(2, -2)][2] == 0 and r100e[(2, 4)][2] == 1 and r100e[(2, -2, 4)][2] == 913)
    check(r100o[(2,)][2] == 0 and r100o[(2, -2)][2] == 0 and r100o[(2, 4)][2] == 1 and r100o[(2, -2, 4)][2] == 913)
    # Full-window lcm >= |I| hits (including smooth inputs; all verified singletons)
    check(r10[(2,)][3] == 938 and r10[(2, -2)][3] == 1714 and r10[(2, 4)][3] == 1745 and r10[(2, -2, 4)][3] == 2388)
    check(r30[(2,)][3] == 3052 and r30[(2, -2)][3] == 5379 and r30[(2, 4)][3] == 5412 and r30[(2, -2, 4)][3] == 7261)
    check(r100e[(2,)][3] == 10220 and r100e[(2, -2)][3] == 17781 and r100e[(2, 4)][3] == 17912 and r100e[(2, -2, 4)][3] == 24045)
    check(r100o[(2,)][3] == 10221 and r100o[(2, -2)][3] == 17782 and r100o[(2, 4)][3] == 17913 and r100o[(2, -2, 4)][3] == 24046)
    # Full-window occupied key counts at N=100,000 (Theta(N) due to smooth keys)
    check(r100e[(2,)][5] == 11124 and r100e[(2, -2)][5] == 22064 and r100e[(2, -2, 4)][5] == 30153)
    # Exact integer-power rectangle counts at N=100,000
    check([c for c, _, _ in rects] == [678, 520, 296, 518])

    # N2: Exact deterministic inclusive-endpoint witnesses where k1*k2 == lcm(k1, k2) == |I| < N/3
    def exact_factor_key_pmax(u_val, y_cut):
        tmp = u_val
        key_val = 1
        p_max = 1
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                p_max = d
                pp = d
                while tmp % d == 0:
                    tmp //= d
                    if pp < u_val and pp <= y_cut:
                        key_val *= d
                    pp *= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            p_max = tmp
            if tmp < u_val and tmp <= y_cut:
                key_val *= tmp
        return key_val, p_max

    for n_w, sh_w, m_w, y_exp, ilen_exp, ks_exp, qs_exp in (
        (92926, (2, 4), 61771, 304, 30975, (177, 175), (349, 353)),
        (112762, (2, -2), 69749, 335, 37587, (187, 201), (373, 347)),
    ):
        y_w = math.isqrt(n_w + max(abs(s) for s in sh_w))
        ilo_w = n_w // 3 + 1
        ihi_w = (2 * n_w - 1) // 3
        ilen_w = ihi_w - ilo_w + 1
        check(y_w == y_exp and ilen_w == ilen_exp and ilo_w <= m_w <= ihi_w, f"N2 window mismatch at N={n_w}")
        check(3 * ilen_w < n_w, f"N2 expects |I| < N/3 at N={n_w}")
        k_got = []
        for s_i, k_e, q_e in zip(sh_w, ks_exp, qs_exp):
            u_i = m_w + s_i
            check(u_i == k_e * q_e and q_e > y_w, f"N2 factorization mismatch at N={n_w}, s={s_i}")
            k_u, pm_u = exact_factor_key_pmax(u_i, y_w)
            check(k_u == k_e and pm_u == q_e, f"N2 clean-nonsmooth key mismatch at N={n_w}, u={u_i}")
            k_got.append(k_u)
        lcm_w = math.lcm(*k_got)
        prod_w = k_got[0] * k_got[1]
        check(lcm_w == prod_w == ilen_w and 3 * prod_w < n_w, f"N2 lcm==k1*k2==|I|<N/3 failed at N={n_w}")
        check(m_w - lcm_w < ilo_w and m_w + lcm_w > ihi_w, f"N2 deterministic singleton check failed at N={n_w}")

    print(
        f"  [EXACT FRACTION] Phi_quant: K=3 in ({frac_str_lo(phi_bounds[3][0], 12)}, {frac_str_hi(phi_bounds[3][1], 12)}), "
        f"K=4 in ({frac_str_lo(phi_bounds[4][0], 12)}, {frac_str_hi(phi_bounds[4][1], 12)}), K=5=5/92<0.054348"
    )
    print(
        f"  [EXACT FRACTION] HL_disc(3) in ({frac_str_lo(hl_enc[3][0], 14)}, {frac_str_hi(hl_enc[3][1], 14)}) "
        f"(loss ({frac_str_lo(loss_lo, 4)}%, {frac_str_hi(loss_hi, 4)}%)); "
        f"K=1..6: " + ", ".join(f"{k}:[{frac_str_lo(hl_enc[k][0], 6)},{frac_str_hi(hl_enc[k][1], 6)}]" for k in range(1, 7))
    )
    print(
        f"  [C1/C2/C3/C5/N2] C1: W_0(N-m)=Z_*(m) 0.0 err on all {tot_sing} singletons "
        f"(buggy W_0(m): {buggy_wrong} wrong, +{buggy_loss:.6f}); "
        f"C2 100k lcm>=|I| NS/full: (2,-2) 0/17781, (2,4) 1/17912; 100001: 0/17782, 1/17913; "
        f"N2 endpoint lcm=|I|<N/3: (92926,61771)->30975, (112762,69749)->37587"
    )
    print(
        f"  [EMPIRICAL PL-all] 10k:{r10[(2,)][0]:.6f}/{r10[(2,-2)][0]:.6f}/{r10[(2,-2,4)][0]:.6f} | "
        f"100k(33333):{r100e[(2,)][0]:.6f}/{r100e[(2,-2)][0]:.6f}/{r100e[(2,-2,4)][0]:.6f} | "
        f"100001(33334):{r100o[(2,)][0]:.6f}/{r100o[(2,-2)][0]:.6f}"
    )
    print("  Suite 4 PASS")


def main():
    t0 = time.perf_counter()
    suite_1()
    suite_2()
    suite_3()
    suite_4()
    dt = time.perf_counter() - t0
    print(f"ALL 4/4 SUITES PASS | dynamic_assertions={ASSERTS} | wall={dt:.3f}s")


if __name__ == "__main__":
    main()
