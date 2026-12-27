"""Wave12-B2 Patched Offline Pure-Stdlib Verification Script (w12_2_v2_pr_ready).

Tests finite algebraic identities, exact rational polygon arithmetic, sampled
parameter grids, and explicit counterexample/repair witnesses covering all
11 W10 catches (CATCH-W10-3-1..11), all 12 Batch-3 catches (M1..M8, N1..N4),
all 11 Batch-6 catches (F1..F3, n1..n8), and all 6 Batch-9 catches (B9-T2-1..6).
Finite checks here supplement (and do NOT substitute for) analytic proofs.

Suites:
  Suite 1 (M1..M4, N1, F1..F3, n1..n3, B9-T2-1, B9-T2-2, B9-T2-6):
    - M1 & n3: Codex (w, d')>1 witness (r=35, C'=+-1, d'=3, w=3*2^10 -> |c_105(+-3072)|=2 > 1),
      signed gcd factor bound (|wC'|, d'br)/(d'br) <= ((|wC'|,d')/d')*((|C'|,r)/r),
      dyadic bound sum_{Y<=d'<=2Y} (A,d')/d' <= 2*tau(A), C'=0 factorization count.
    - Finite algebraic d=b*d' inclusion-exclusion on r=35 (K_b in {35,175,245,1225}):
      Route 1A finite reciprocity & Route 1B finite DFT modular identities for BOTH
      positive and negative phases (C' in {+19, -19}), plus Kloosterman sign-reversal
      S(-a, b; q) = S(a, -b; q) (n3).
    - n2: Nominal top-scale witnesses Q7 (Bessel ratio squared 512/10115 != 1) and
      Q8 (C' = 149 > 2*64 = 128 on dyadic box).
    - M3, F3, n1 & B9-T2-2: non-sqf m-support witness (m1=m2=4 -> r=4); 21 exact rational 3x3
      Gram inverses (p^2 || L_old); exact 48-digit Decimal outward rounding check at p=2
      under Gelbart-Jacquet theta_fin=1/4 (g1 = 0.9569999818... < 0.9570,
      0.00531104748 < det G_2 < 0.00531104749); F3 4x4 local oldform Gram matrix at p^3
      (20 exact rational cases including p^3=27: Sylvester PD, det formula, G*G^{-1}=I_4)
      + Codex A2 witnesses (k=27, r=35 -> 945; N=2^80 box -> 452100501, v_3=3, dim 4);
      Hecke Mobius expansion + short-norm monotonicity + 3-fold Hecke + L=16 mult +
      B9-T2-2 Q43 small-L_tilde harmonic witness (L_tilde=65536/131071 -> log(2*L_tilde)~=7.63e-6 < 1,
      repaired by 1 + log(2*L_tilde) > 1) + CS.
    - M2 & n3: Codex DI k=1 slope -3/2 witness (missing L^infty interpolation from L^2, L^4),
      nonnegative hinge weights for DI k>=2 and KS k>=1, flat plateau -11/100,
      sampled 1A ledger dominance (independent d1, d2).
    - N1: Route 1B G-decay, k=1/2 split, k=3 After-CS split (2/183 -> 10/183),
      and Codex secondary 1B upper-bound witness (2/75 < 4/75).
    - M4, F1, F2, B9-T2-1 & B9-T2-6: c_1(7^2*11)=-log(7) preserved on A2; F1 Codex Type-I witness
      (s=3, n=699063, t=2097189, short conv -2, N=2^40 box) + exhaustive exact identity
      mu^2(sn) = mu^2(s) sum_{j^2|n, (j,s)=1} mu(j) sum_{l|(s,n/j^2)} mu(l) over all
      40,000 pairs (s,n) in [1,200]^2 (verifying (j,l)=1 and (jl)^2 | sn);
      F2 Codex A4 witness (p=7, d0=11, m0=28007, a=2156539, (mu_{>4}*1)(m0)=-1, naive A4=1
      vs repaired final-grouped A4=0) + exhaustive repaired A3, A4 Type-II & A4 Type-I
      finite-box identities; B9-T2-1 Codex Q16 (c_0: e_0=3, d'=1000000007, m'=(683,691),
      K=4247577, v_3(K)=2, exact phase 3515738813682 vs wrong 1751123418836) and Q17
      (A4: p=37, d'=840000017, m'=(23,29), K=222111, v_3(K)=2, exact phase 3350578592984
      vs wrong 1255642756738) + A2 r_fix = k*e_0^2*s_0 <= N^{6*delta} check;
      M4 k>=W reflection witness + B9-T2-6 Q41 Type-II two-short-factor split (0.20 in (0.124, 0.224));
      exhaustive disjointness of {A1,A2,A3,A4}, and ASDA non-sqf witness.
  Suite 2 (M6, M8, N2, n4, n5, n8, B9-T2-3, B9-T2-4):
    - Independent affine-crossover construction of all 5 tier polygons (explicitly
      distinguishing normalized square fractions vs unnormalized raw areas/domes, and
      noting explicit (1/2,3/5) corner insertion for KS and input threshold constants
      plus bounded sampled interpolation grid, n4).
    - M6 & B9-T2-3: Codex SV-89 orientation witness (263/500, 279/500) failing forward (x,y)
      and splicing under flipped (y,x); B9-T2-3 Q31 asymmetric midpoint failure witness at
      (13/25, 59/100) (forward lower fails 6.28>=6; reversed lower holds 5.93<6 while reversed
      upper fails 6.07>=6); forward-only (x,y) check for Tiers 2-5.
    - B9-T2-4: Strict LP slope check m >= 12/47 > 1/4 >= max(theta, h) on x >= 24/47 incl. theta=1/4.
    - N2 & n5: Codex (.519,.521,.043) counterexample, Codex h=0 tie witness at (.4,.6),
      13x11 DI6>DI4 iff grid, and (.54,.54) witness verifying SV-89 fails while BOTH
      SK4 (36/125 = 0.288) and DI4 (7/25 = 0.280) splice past midpoint 0.27 (0.288 > 0.280 > 0.27).
    - M8: Isolated SK4-only interval test at h=1/20, m=5h=1/4 (unmasked by DI4).
    - n8: Eager both-orientations evaluation inside covers_splicing_both_dirs.
  Suite 3 (M5, N4):
    - Exact (11/6)*(1/110-eps)_+^2 area and one-way |x-y|>1/30 implication.
    - N4: Fixed (rho=1e-4, eta_w=0.05) M4:245 cap 1583/7500 < 2/9 (limiting cap),
      Codex x_0=0.215 failure witness, and exact positive margins at x_0=0.2001.
    - M5: Exact cubic-endpoint integral of t^3(1-t)^3 on [0,1] and [0,eps].
    - Sampled off-diag SV-91, KS 55/55 gap points, Ramanujan 11/10 & hard corner.
  Suite 4 (N4 - Separate Upstream SV-91/verify.py:217 Test Audit):
    - Exact 8/50 short-circuit reproduction (k=42..49), (55/100, 55/100) false
      positive, and non-short-circuiting grid replay on 50 + 201 sampled points.
  Suite 5 (M7, N3, n6, n7, B9-T2-5 - Honest Parity Boundary & Regressions):
    - CATCH-W10-3-7 & N3: r=1/4 opposite-Liouville lower bound + elementary
      uniform bound |A^{(w_-)}(N)| <= 2*N*2^{-r} at r=ceil(log N).
    - CATCH-W10-3-8: N=18, z=2 [I,I] ~= 17.588430974164382 vs w_- = 0.
    - M7, n6 & B9-T2-5: Codex prime-pair witness N=18, r=2, (11,7), D1=5, D2=7 (48-digit Decimal
      cross-check ~0.3119544385256058), Q34 N=34 (13,21) individual shift check under BOTH unit
      weight (+-f(13)f(7) ~= +-0.1611002859) and w_- weight (w_-=2 -> +-2*f(13)f(7)), and
      composite-n pairwise annulus conservation across 26 distinct qualifying ordered pairs
      (1, 0, 0, 25 at N = 34, 60, 210, 1000) and 52 pair-and-measure evaluations (2 measures each).
    - N3 & n7: Exact ASDA conservation + Psi_c identities on N in {60, 210, 1000};
      high-precision 48-digit Decimal + float cross-check at N=30030, r=12, theta=0.7
      (D=1362), asserting exact 6-place formatting ("0.011375", "0.005976", "0.026434")
      and exact 10-place formatting ("0.0090826207") for C + mix.
    - CATCH-W10-3-11: V9 [J,R] 5,506 cells x 2 orientations, W24 per-pair cancel,
      and Ramanujan D=floor(1000^{4/7})=51 w_- T_PP=0.

Run strictly with:
  python -E -S -B -X utf8 verify_w12_2_v2_pr_ready.py
"""
from __future__ import annotations

import cmath
from decimal import Decimal, localcontext
from fractions import Fraction
import math
import time

# ---------------------------------------------------------------------------
# Dynamic assertion counter (per-suite transparent accounting)
# ---------------------------------------------------------------------------
ASSERT_COUNT = 0


def check(cond: bool, msg: str = "") -> None:
    global ASSERT_COUNT
    ASSERT_COUNT += 1
    if not cond:
        raise AssertionError(f"Check #{ASSERT_COUNT} failed: {msg}")


# ---------------------------------------------------------------------------
# Basic arithmetic & geometry helpers (pure stdlib)
# ---------------------------------------------------------------------------

def sieve_arith(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [1] * (limit + 1)
    lam = [1] * (limit + 1)
    pmin = [1] * (limit + 1)
    pmax = [1] * (limit + 1)
    rad = [1] * (limit + 1)
    sqf_divs: list[list[tuple[int, int, int]]] = [[] for _ in range(limit + 1)]
    sqf_divs[1] = [(1, 1, 1)]
    mu[0] = lam[0] = 0
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        pmin[n] = p
        pmax[n] = p if m == 1 else max(p, pmax[m])
        if m % p == 0:
            mu[n] = 0
            rad[n] = rad[m]
            sqf_divs[n] = sqf_divs[m]
        else:
            mu[n] = -mu[m]
            rad[n] = rad[m] * p
            base = sqf_divs[m]
            sqf_divs[n] = base + [(d * p, -md, max(pm, p)) for d, md, pm in base]
    is_prime = [n >= 2 and spf[n] == n for n in range(limit + 1)]
    return spf, is_prime, mu, lam, pmin, pmax, rad, sqf_divs


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def divisors_of(n: int) -> list[int]:
    n = abs(n)
    out = []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def tau_3(n: int) -> int:
    """Exact 3-fold divisor function tau_3(n) = sum_{abc=n} 1."""
    divs = divisors_of(n)
    return sum(len(divisors_of(n // d)) for d in divs)


def kloosterman_sum(a: int, b: int, c: int) -> complex:
    tot = 0.0 + 0.0j
    for x in range(1, c + 1):
        if math.gcd(x, c) == 1:
            inv_x = pow(x, -1, c)
            tot += cmath.exp(2j * math.pi * ((a * inv_x + b * x) % c) / c)
    return tot


def ramanujan_sum(a: int, q: int) -> int:
    """Exact integer Ramanujan sum c_q(a) = sum_{(x,q)=1} e(a x / q)."""
    g = math.gcd(abs(a), q)
    r = q // g
    tmp = r
    mu_r = 1
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            tmp //= d
            if tmp % d == 0:
                return 0
            mu_r = -mu_r
        d += 1
    if tmp > 1:
        mu_r = -mu_r

    def phi(n: int) -> int:
        res = n
        t = n
        p = 2
        while p * p <= t:
            if t % p == 0:
                while t % p == 0:
                    t //= p
                res = res // p * (p - 1)
            p += 1
        if t > 1:
            res = res // t * (t - 1)
        return res

    return mu_r * (phi(q) // phi(r))


def exact_det_fraction(mat: list[list[Fraction]]) -> Fraction:
    """Exact rational determinant via fraction-preserving Gaussian elimination."""
    n = len(mat)
    A = [row[:] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for j in range(col, n):
                    A[r][j] -= fac * A[col][j]
    return det


def exact_sym_square_fraction(pts: list[tuple[Fraction, Fraction]], lo: Fraction, hi: Fraction) -> Fraction:
    """Normalized fraction of the square [lo, hi]^2 covered by symmetric polygon pts."""
    tot2 = Fraction(0)
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x1 == x0:
            continue
        a, b = max(x0, lo), min(x1, hi)
        if b <= a:
            continue
        sl = (y1 - y0) / (x1 - x0)
        cuts = [a, b]
        if sl != 0:
            xh = x0 + (hi - y0) / sl
            if a < xh < b:
                cuts.append(xh)
        if sl != 1:
            xd = (y0 - sl * x0) / (1 - sl)
            if a < xd < b:
                cuts.append(xd)
        cuts = sorted(set(cuts))
        for u, v in zip(cuts, cuts[1:]):
            fu = y0 + sl * (u - x0)
            fv = y0 + sl * (v - x0)
            tot2 += (v - u) * (
                max(Fraction(0), min(hi, fu) - u) + max(Fraction(0), min(hi, fv) - v)
            )
    return tot2 / ((hi - lo) ** 2)


def tri_area(
    a: tuple[Fraction, Fraction],
    b: tuple[Fraction, Fraction],
    c: tuple[Fraction, Fraction],
) -> Fraction:
    return abs((b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])) / 2


def merge_intervals(ivs: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    ivs = sorted(ivs)
    if not ivs:
        return []
    merged = [ivs[0]]
    for lo, hi in ivs[1:]:
        pl, ph = merged[-1]
        if lo < ph:
            merged[-1] = (pl, max(ph, hi))
        else:
            merged.append((lo, hi))
    return merged


def interval_sk4_only(u: Fraction, v: Fraction) -> list[tuple[Fraction, Fraction]]:
    """Isolated repaired continuous heuristic I_SK4 interval (no hole at m=5h).

    Excluded from all Tier I polygons; tested in isolation for M8 and N2.
    """
    h = u + v - 1
    if h < Fraction(1, 16):
        hi = min((1 - h) / 3, (1 - 2 * h) / 2)
    else:
        hi = min((2 - 7 * h) / 5, 1 - 7 * h)
    if h < hi:
        return [(h, hi), (u - hi, u - h)]
    return []


def interval_sk4_old_buggy(u: Fraction, v: Fraction) -> list[tuple[Fraction, Fraction]]:
    """Old W10-3 split I_SK4 interval that dropped the boundary point m = 5h."""
    h = u + v - 1
    ivs: list[tuple[Fraction, Fraction]] = []
    # Regime 1: m > 5h
    lo1 = max(h, 5 * h)
    hi1 = min((1 - h) / 3, (1 - 2 * h) / 2)
    if lo1 < hi1:
        ivs.append((lo1, hi1))
        ivs.append((u - hi1, u - lo1))
    # Regime 2: m < 5h
    lo2 = h
    hi2 = min(5 * h, (2 - 7 * h) / 5, 1 - 7 * h)
    if lo2 < hi2:
        ivs.append((lo2, hi2))
        ivs.append((u - hi2, u - lo2))
    return ivs


def intervals_repaired(
    u: Fraction,
    v: Fraction,
    mode: str,
    theta: Fraction = Fraction(7, 64),
) -> list[tuple[Fraction, Fraction]]:
    """Type-II open intervals for m = log_N M in (0, u).

    Modes:
      - 'sv89'    : elementary I_2, I_E, I_A, I_B
      - 'sv91'    : sv89 + I_HDI4' (u <= v, Route 1A)
      - 'zks_di6' : sv89 + Route 1A DI (k=2..6, strictly k>=2) + Route 1B DI (k=2)
      - 'ks_all'  : zks_di6 + KS/Ram (k=1..6 on Route 1A, k=1..2 on Route 1B)
    I_SK4 is excluded from all modes here (tested strictly in isolation).
    """
    h = u + v - 1
    s = u + v
    delta = abs(u - v)
    ivs: list[tuple[Fraction, Fraction]] = []

    def add_sym(lo: Fraction, hi: Fraction) -> None:
        if lo < hi:
            ivs.append((lo, hi))
            ivs.append((u - hi, u - lo))

    add_sym(h, 4 - 5 * u - 2 * v)  # I_2
    if 4 * u + 3 * v < 4:
        add_sym(max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)  # I_E
        add_sym(max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)  # I_A
    if 2 * v < 1 and 2 * u + v < 2:
        add_sym(h, 2 - u - 2 * v)  # I_B

    if mode == "sv89":
        return ivs

    if mode == "sv91":
        if u <= v:
            add_sym(h, min(1 - Fraction(2, 3) * s, Fraction(5, 2) - 2 * s))
        return ivs

    if u <= v or 2 * u + v < 2:
        # DI strictly restricted to k >= 2 (M2)
        max_k_di = 6 if u <= v else 2
        for k in range(2, max_k_di + 1):
            fk = Fraction(k + 2, k)
            b1 = (1 - fk * h) / 3
            b2 = (1 - 2 * fk * h) / 2
            b3 = (1 - fk * h + delta) / (4 - Fraction(2, k))
            b4 = (1 - 2 * fk * h + 2 * delta) / (4 - Fraction(4, k))
            add_sym(h, min(b1, b2, b3, b4))

        if mode == "ks_all":
            # Separate (inf, 2, 2) family for k = 1 using finite-place bound theta
            add_sym(h, (1 - 2 * theta - h) / 3)
            max_k_ks = 6 if u <= v else 2
            for k in range(2, max_k_ks + 1):
                c1 = (1 - h - Fraction(2, k) * theta) / 3
                c2 = (Fraction(k + 1, 2) - k * h - 2 * theta) / (k + 2)
                c3 = (k * (1 - h + delta) - 2 * theta) / (4 * k - 2)
                c4 = (Fraction(k + 1, 2) - k * h - 2 * theta + k * delta) / (2 * k)
                add_sym(h, min(c1, c2, c3, c4))

    return ivs


def covers_splicing_one_dir(
    u: Fraction,
    v: Fraction,
    mode: str,
    theta: Fraction = Fraction(7, 64),
    require_c1: bool = True,
) -> bool:
    """Single-direction splicing test for fixed (u, v)."""
    if u + v < 1:
        return True
    h = u + v - 1
    T = 1 - Fraction(3, 2) * v
    if not (h < T and 3 * h < u and ((not require_c1) or (u - h > Fraction(6, 25)))):
        return False
    merged = merge_intervals(intervals_repaired(u, v, mode, theta))
    return any(lo <= h and hi >= u - h for lo, hi in merged)


def covers_splicing_both_dirs(
    x: Fraction,
    y: Fraction,
    mode: str,
    theta: Fraction = Fraction(7, 64),
    require_c1: bool = True,
) -> bool:
    """Non-short-circuiting splicing test eagerly evaluating both (x, y) and (y, x) (n8)."""
    if x + y < 1:
        return True
    fwd = covers_splicing_one_dir(x, y, mode, theta, require_c1)
    rev = covers_splicing_one_dir(y, x, mode, theta, require_c1)
    return fwd or rev


def build_upper_envelope_polygon(
    x_lo: Fraction,
    x_hi: Fraction,
    lines: list[tuple[Fraction, Fraction]],
    cap_y: Fraction,
) -> list[tuple[Fraction, Fraction]]:
    """Independently compute the upper envelope max_i (m_i*x + c_i), clipped to cap_y
    and the diagonal y >= x, from affine constraint inequalities alone."""
    xs = {x_lo, x_hi}
    n = len(lines)
    for i in range(n):
        mi, ci = lines[i]
        if mi != 0:
            xc = (cap_y - ci) / mi
            if x_lo < xc < x_hi:
                xs.add(xc)
        if mi != 1:
            xd = ci / (1 - mi)
            if x_lo < xd < x_hi:
                xs.add(xd)
        for j in range(i + 1, n):
            mj, cj = lines[j]
            if mi != mj:
                xij = (cj - ci) / (mi - mj)
                if x_lo < xij < x_hi:
                    xs.add(xij)
    sorted_xs = sorted(xs)

    def env_y(x: Fraction) -> Fraction:
        return min(cap_y, max(mi * x + ci for mi, ci in lines))

    pts: list[tuple[Fraction, Fraction]] = []
    for x in sorted_xs:
        y = env_y(x)
        if y < x:
            continue
        if len(pts) >= 2:
            x0, y0 = pts[-2]
            x1, y1 = pts[-1]
            if (y1 - y0) * (x - x1) == (y - y1) * (x1 - x0):
                pts[-1] = (x, y)
                continue
        pts.append((x, y))
    return pts


# ---------------------------------------------------------------------------
# Suite 1: M1..M4, N1, F1..F3, n1..n3 - IE, Gram, Hecke, Ledger & Physical Branches
# ---------------------------------------------------------------------------

def suite1_coprimality_gram_hecke_ledger_branches() -> tuple[int, str]:
    c0 = ASSERT_COUNT
    # Limit 40000 covers [1, 200]^2 products for exhaustive F1 check
    spf, is_prime, mu, lam, pmin, pmax, rad, _ = sieve_arith(40000)

    # --- M1 & n3: Codex (w, d') > 1 witness (signed +-C') & repaired zero-mode bounds ---
    g_w, t1_w, t2_w, j1_w, j2_w = 1, 5, 7, 3, 4
    r_w = g_w * t1_w * t2_w  # 35
    Cp_w = j1_w * t2_w - j2_w * t1_w  # 1
    b_w, dp_w = 1, 3
    w_w = 3 * (2 ** 10)  # 3072
    mod_w = dp_w * b_w * r_w  # 105
    check(r_w == 35 and Cp_w == 1 and mod_w == 105 and math.gcd(w_w, r_w) == 1)
    c105_pos = ramanujan_sum(w_w * Cp_w, mod_w)
    c105_neg = ramanujan_sum(-w_w * Cp_w, mod_w)
    c105_direct = round(kloosterman_sum(w_w * Cp_w, 0, mod_w).real)
    check(c105_pos == 2 and c105_neg == 2 and c105_direct == 2, f"expected c_105(+-3072)=2, got {c105_pos}")
    check(abs(c105_pos) > math.gcd(Cp_w, mod_w), "old (|C'|, d'br) bound fails at witness")
    check(abs(c105_pos) <= math.gcd(w_w * Cp_w, mod_w) == 3, "valid (|wC'|, d'br) bound holds")

    # Verify signed (|wC'|, d'br)/(d'br) <= ((|wC'|, d')/d') * ((|C'|, r)/r) on sampled squarefree r (M1, n3)
    for r_s in (6, 15, 35, 42):
        for b_s in divisors_of(r_s):
            for dp_s in (1, 2, 3, 5, 6, 7):
                for cp_s in (-35, -15, -7, -5, -3, -2, -1, 1, 2, 3, 5, 7, 15, 35):
                    for w_s in (1, 2, 3, 9, 11, 13):
                        if math.gcd(w_s, r_s) != 1:
                            continue
                        lhs_q = Fraction(math.gcd(abs(w_s * cp_s), dp_s * b_s * r_s), dp_s * b_s * r_s)
                        rhs_q = Fraction(math.gcd(abs(w_s * cp_s), dp_s), dp_s) * Fraction(math.gcd(abs(cp_s), r_s), r_s)
                        check(lhs_q <= rhs_q, f"M1 signed factor bound failed at {(r_s, b_s, dp_s, cp_s, w_s)}")

    # Verify M1 exact (|C'|, r)/r = ((|C'|, g)/g)*((j1, t1)/t1)*((j2, t2)/t2) factorization for squarefree r = g*t1*t2
    for g_f, t1_f, t2_f in [(1, 5, 7), (2, 3, 5), (3, 5, 7), (2, 7, 11)]:
        r_f = g_f * t1_f * t2_f
        check(mu[r_f] != 0)
        for j1_f in (1, 2, 3, 5, 6, 7):
            for j2_f in (1, 2, 4, 5, 7, 11):
                cp_f = j1_f * t2_f - j2_f * t1_f
                if cp_f == 0:
                    continue
                lhs_f = Fraction(math.gcd(abs(cp_f), r_f), r_f)
                rhs_f = (
                    Fraction(math.gcd(abs(cp_f), g_f), g_f)
                    * Fraction(math.gcd(j1_f, t1_f), t1_f)
                    * Fraction(math.gcd(j2_f, t2_f), t2_f)
                )
                check(lhs_f == rhs_f)

    # Verify dyadic sum_{Y <= d' < 2Y} (|A|, d')/d' <= 2*tau(|A|) and half-open [X, 4X) harmonic <= 11/6
    for Y_s in (1, 5, 17, 40):
        for A_s in (-3072, -105, -35, 1, 6, 12, 35, 105, 360, 3072):
            dyad_sum = sum(Fraction(math.gcd(abs(A_s), dp), dp) for dp in range(Y_s, 2 * Y_s + 1))
            check(dyad_sum <= 2 * len(divisors_of(abs(A_s))), f"dyadic bound failed at {(Y_s, A_s)}")
    for X_h in (1, 2, 5, 17, 50):
        harm_4 = sum(Fraction(1, k) for k in range(X_h, 4 * X_h))
        check(harm_4 <= Fraction(11, 6))

    # Verify C' = 0 factorization count j1*m2 = j2*m1 <= sum_{j1, m2} tau(j1*m2)
    M_c0, H_c0 = 12, 6
    c0_exact = 0
    for m1 in range(M_c0, 2 * M_c0 + 1):
        for m2 in range(M_c0, 2 * M_c0 + 1):
            for j1 in range(H_c0, 2 * H_c0 + 1):
                if (j1 * m2) % m1 == 0:
                    j2 = (j1 * m2) // m1
                    if H_c0 <= j2 <= 2 * H_c0:
                        c0_exact += 1
    c0_tau_ub = sum(
        len(divisors_of(j1 * m2))
        for j1 in range(H_c0, 2 * H_c0 + 1)
        for m2 in range(M_c0, 2 * M_c0 + 1)
    )
    check(c0_exact == 157 and 0 < c0_exact <= c0_tau_ub)

    # --- Finite algebraic d = b d', b | r inclusion-exclusion on r = 35 with SIGNED C' in {+19, -19} (n3) ---
    r = 35
    check(5 * r == 175 and math.lcm(5, r) == 35 and 5 * r != math.lcm(5, r))
    D_lim = 40
    q_list = [q for q in range(11, 26) if math.gcd(q, r) == 1]
    w = 13
    check(math.gcd(w, r) == 1)

    def W1(d: int) -> float:
        return math.exp(-((d - 20.0) / 8.0) ** 2)

    def W2(q: int) -> float:
        return math.exp(-((q - 18.0) / 5.0) ** 2)

    for C_prime in (19, -19):
        lhs_direct = 0.0 + 0.0j
        for d in range(1, D_lim + 1):
            if math.gcd(d, r) != 1:
                continue
            for q in q_list:
                if math.gcd(q, d) != 1:
                    continue
                inv_dr = pow(d * r, -1, q)
                lhs_direct += W1(d) * W2(q) * cmath.exp(-2j * math.pi * ((w * C_prime * inv_dr) % q) / q)

        # Route 1A finite reciprocity identity (signed C')
        rhs_1a = 0.0 + 0.0j
        level_list = []
        for b in divisors_of(r):
            Kb = b * r
            level_list.append(Kb)
            sub = 0.0 + 0.0j
            for dp in range(1, D_lim // b + 1):
                mod = dp * Kb
                for q in q_list:
                    if math.gcd(q, mod) != 1:
                        continue
                    inv_q = pow(q, -1, mod)
                    phase = ((w * C_prime * inv_q) % mod) / mod - (w * C_prime) / (q * mod)
                    sub += W1(b * dp) * W2(q) * cmath.exp(2j * math.pi * phase)
            rhs_1a += mu[b] * sub
        check(level_list == [35, 175, 245, 1225])
        check(abs(lhs_direct - rhs_1a) < 1e-11)

        # Route 1B finite DFT modular identity mod q (signed C')
        rhs_1b = 0.0 + 0.0j
        for b in divisors_of(r):
            Kb = b * r
            sub = 0.0 + 0.0j
            for q in q_list:
                inv_Kb = pow(Kb, -1, q)
                a_arg = (-w * C_prime * inv_Kb) % q
                inner = 0.0 + 0.0j
                for ell in range(q):
                    w_hat = sum(
                        W1(b * dp) * cmath.exp(-2j * math.pi * ((ell * dp) % q) / q)
                        for dp in range(1, D_lim // b + 1)
                    )
                    inner += w_hat * kloosterman_sum(a_arg, ell, q)
                sub += W2(q) * (inner / q)
            rhs_1b += mu[b] * sub
        check(abs(lhs_direct - rhs_1b) < 1e-11)

    # n3: Exact Kloosterman sign-reversal identity S(-a, b; q) = S(a, -b; q) for negative phases
    for a_k, b_k, q_k in [(19, 5, 17), (13 * 19, -7, 23), (3072, 11, 35), (7, -13, 19)]:
        check(abs(kloosterman_sum(-a_k, b_k, q_k) - kloosterman_sum(a_k, -b_k, q_k)) < 1e-12)

    # Route 1B frequency-zero gcd bound sum_{q ~ V} (|wC'|, q) <= 2 V tau(|wC'|) (n3)
    for V_test, A_test in [(50, -210), (100, 360), (120, -2310)]:
        s_gcd = sum(math.gcd(abs(A_test), q) for q in range(V_test, 2 * V_test))
        check(s_gcd <= 2 * V_test * len(divisors_of(abs(A_test))))

    # --- n2: Codex nominal top-scale witnesses Q7 & Q8 ---
    # Q7: Route 1B Bessel argument ratio squared != 1 pointwise (4*pi is nominal top scale)
    N_q7, U_q7, V_q7, M_q7, D_q7, b_q7, g_q7 = 256, 32, 16, 4, 8, 1, 1
    t1_q7, t2_q7, j1_q7, j2_q7, q_q7, ell_q7 = 5, 7, 2, 3, 17, 2
    r_q7 = g_q7 * t1_q7 * t2_q7  # 35
    Cp_q7 = j1_q7 * t2_q7 - j2_q7 * t1_q7  # -1
    bessel_ratio_sq = Fraction(N_q7 * abs(Cp_q7) * ell_q7, (q_q7 ** 2) * b_q7 * r_q7)
    check(r_q7 == 35 and Cp_q7 == -1 and bessel_ratio_sq == Fraction(512, 10115) < 1)

    # Q8: Route 1A C' witness showing H0*M/G is a nominal scale requiring constant enlargement
    M_q8, H0_q8, G_q8 = 16, 4, 1
    t1_q8, t2_q8, j1_q8, j2_q8 = 17, 31, 7, 4
    Cp_q8 = j1_q8 * t2_q8 - j2_q8 * t1_q8  # 149
    nom_q8 = H0_q8 * M_q8 // G_q8  # 64
    check(Cp_q8 == 149 and Cp_q8 > 2 * nom_q8 and Cp_q8 < 3 * nom_q8)

    # --- M3, n1 & F3: Squarefree m-support, 3x3 & 4x4 local Gram inverses, Decimal outward bound ---
    # Non-squarefree m-support witness: m1 = m2 = 4 => g = 4, t1 = t2 = 1, r = 4 (not sqf!)
    m1_ns, m2_ns = 4, 4
    g_ns = math.gcd(m1_ns, m2_ns)
    r_ns = g_ns * (m1_ns // g_ns) * (m2_ns // g_ns)
    check(r_ns == 4 and mu[r_ns] == 0, "m1=m2=4 produces non-squarefree r=4")

    # Exact rational 3x3 local Gram inverse across 21 exact Fraction cases (p^2 || L_old)
    rat_gram_cases = 0
    for p in (2, 3, 5, 7, 11, 13, 17):
        for lp in (Fraction(0), Fraction(1, 2), Fraction(-3, 4)):
            g1 = lp * Fraction(p, p + 1)
            g2 = Fraction(p + 1, p) * g1 * g1 - Fraction(1, p)
            D = 1 - g1 * g1
            det_formula = Fraction(p * p - 1, p * p) * D * D
            det_direct = (1 - g2) * ((1 + g2) - 2 * g1 * g1)
            check(det_direct == det_formula and det_formula > 0)
            G = [[Fraction(1), g1, g2], [g1, Fraction(1), g1], [g2, g1, Fraction(1)]]
            a11 = Fraction(p * p, p * p - 1) / D
            a22 = (1 + Fraction(p + 1, p - 1) * g1 * g1) / D
            a12 = -Fraction(p, p - 1) * g1 / D
            a13 = Fraction(p, p * p - 1) / D
            Ginv = [[a11, a12, a13], [a12, a22, a12], [a13, a12, a11]]
            for i in range(3):
                for j in range(3):
                    dot = sum(G[i][m] * Ginv[m][j] for m in range(3))
                    check(dot == (Fraction(1) if i == j else Fraction(0)))
            rat_gram_cases += 1
    check(rat_gram_cases == 21)

    # n1: Exact 48-digit Decimal outward rounding check at p=2 under Gelbart-Jacquet theta_fin=1/4
    with localcontext() as ctx:
        ctx.prec = 48
        g1_2_dec = (Decimal(2) ** Decimal("0.75") + Decimal(2) ** Decimal("0.25")) / Decimal(3)
        det_2_dec = Decimal("0.75") * (Decimal(1) - g1_2_dec * g1_2_dec) ** 2
        check(Decimal("0.9569999818") < g1_2_dec < Decimal("0.9569999819") < Decimal("0.9570"))
        check(Decimal("0.00531104748") < det_2_dec < Decimal("0.00531104749"))

    # Float extremal determinant & inverse check across p in {2,3,5,7,11,13} under theta_fin = 1/4
    max_gram_err = 0.0
    for p in (2, 3, 5, 7, 11, 13):
        lp_const = math.sqrt(p) + 1.0 / math.sqrt(p)
        check(abs(math.sqrt(p) * lp_const / (p + 1) - 1.0) < 1e-14)
        check(abs((lp_const * lp_const) / (p + 1) - 1.0 / p - 1.0) < 1e-14)
        for sgn in (1.0, -1.0):
            lp_gj = sgn * (p ** 0.25 + p ** (-0.25))
            g1_f = math.sqrt(p) * lp_gj / (p + 1)
            g2_f = (lp_gj * lp_gj) / (p + 1) - 1.0 / p
            D_f = 1.0 - g1_f * g1_f
            det_f = ((p * p - 1) / (p * p)) * D_f * D_f
            check(abs(g1_f) < 0.9570 and det_f > 0.00531104748)
            if p == 2 and sgn == 1.0:
                check(0.00531104748 < det_f < 0.00531104749)
            G_f = [[1.0, g1_f, g2_f], [g1_f, 1.0, g1_f], [g2_f, g1_f, 1.0]]
            a11_f = (p * p) / ((p * p - 1) * D_f)
            a22_f = (1.0 + ((p + 1) / (p - 1)) * g1_f * g1_f) / D_f
            a12_f = -(p * g1_f) / ((p - 1) * D_f)
            a13_f = p / ((p * p - 1) * D_f)
            Ginv_f = [[a11_f, a12_f, a13_f], [a12_f, a22_f, a12_f], [a13_f, a12_f, a11_f]]
            for i in range(3):
                for j in range(3):
                    dot_f = sum(G_f[i][m] * Ginv_f[m][j] for m in range(3))
                    max_gram_err = max(max_gram_err, abs(dot_f - (1.0 if i == j else 0.0)))
    check(max_gram_err < 1e-12)
    for p in (2, 3, 5, 7):
        check(1.0 - 1.0 / (p * p) >= 0.75)

    # --- F3: Exact 4x4 local oldform Gram matrix at p^3 (incl. p^3 = 27) & Codex A2 box witness ---
    # Codex Q17 local witness: k = 27, r = 35 -> full level 945, v_3 = 3, 4 local indices {1,3,9,27}
    k_f3, r_f3_small = 27, 35
    K_f3_small = k_f3 * r_f3_small
    check(K_f3_small == 945 and K_f3_small % 27 == 0 and K_f3_small % 81 != 0)

    # Codex large admissible A2 box witness: N = 2^80, U = V = 2^42, W = 1024, N^{2delta} = 32
    dp_f3, m1_f3, m2_f3 = 67108879, 4091, 4093
    check(is_prime_trial(dp_f3) and is_prime_trial(m1_f3) and is_prime_trial(m2_f3))
    check(k_f3 <= 32)  # lands in Branch A2!
    a1_f3 = k_f3 * dp_f3 * m1_f3
    a2_f3 = k_f3 * dp_f3 * m2_f3
    check((1 << 42) <= a1_f3 < (1 << 43) and (1 << 42) <= a2_f3 < (1 << 43))
    K_f3_full = k_f3 * m1_f3 * m2_f3
    check(K_f3_full == 452100501 and K_f3_full % 27 == 0 and K_f3_full % 81 != 0)
    local_indices_p3 = [3 ** e for e in range(4)]
    check(local_indices_p3 == [1, 3, 9, 27] and len(local_indices_p3) == 4)

    # Exact rational 4x4 local oldform Gram matrix G_p^{(3)} on {1, p, p^2, p^3} (p nmid R_1)
    # 20 exact cases across p in {2, 3, 5, 7, 11}, verifying Sylvester PD, det formula & G*G^{-1} = I_4
    rat_gram4_cases = 0
    for p in (2, 3, 5, 7, 11):
        for g1 in (Fraction(0), Fraction(1, 3), Fraction(-2, 5), Fraction(4, 7)):
            g0 = Fraction(1)
            g2 = Fraction(p + 1, p) * g1 * g1 - Fraction(1, p)
            g3 = Fraction(p + 1, p) * g1 * g2 - Fraction(1, p) * g1
            gs = (g0, g1, g2, g3)
            G4 = [[gs[abs(i - j)] for j in range(4)] for i in range(4)]
            D = 1 - g1 * g1
            # Sylvester leading principal minors (all strictly positive -> positive definite)
            m1 = G4[0][0]
            m2 = exact_det_fraction([row[:2] for row in G4[:2]])
            m3 = exact_det_fraction([row[:3] for row in G4[:3]])
            m4 = exact_det_fraction(G4)
            det4_formula = (Fraction(p * p - 1, p * p) ** 2) * (D ** 3)
            check(m1 == 1 and m2 == D > 0)
            check(m3 == Fraction(p * p - 1, p * p) * D * D > 0)
            check(m4 == det4_formula and m4 > 0)
            # Closed-form pentadiagonal inverse (G_p^{(3)})^{-1}
            a00 = Fraction(p * p, p * p - 1) / D
            a01 = -Fraction(p, p - 1) * g1 / D
            a02 = Fraction(p, p * p - 1) / D
            a11 = (Fraction(p * p, p * p - 1) + Fraction(p + 1, p - 1) * g1 * g1) / D
            a12 = -Fraction(p + 1, p - 1) * g1 / D
            G4inv = [
                [a00, a01, a02, Fraction(0)],
                [a01, a11, a12, a02],
                [a02, a12, a11, a01],
                [Fraction(0), a02, a01, a00],
            ]
            for i in range(4):
                for j in range(4):
                    dot4 = sum(G4[i][m] * G4inv[m][j] for m in range(4))
                    check(dot4 == (Fraction(1) if i == j else Fraction(0)))
            rat_gram4_cases += 1
    check(rat_gram4_cases == 20)

    # Float + Decimal extremal 4x4 check at p = 3 (p^3 = 27) under Gelbart-Jacquet theta_fin = 1/4
    p3_val = 3
    lp3_gj = p3_val ** 0.25 + p3_val ** (-0.25)
    g1_3 = math.sqrt(p3_val) * lp3_gj / (p3_val + 1)
    g2_3 = ((p3_val + 1) / p3_val) * g1_3 * g1_3 - 1.0 / p3_val
    g3_3 = ((p3_val + 1) / p3_val) * g1_3 * g2_3 - (1.0 / p3_val) * g1_3
    D_3 = 1.0 - g1_3 * g1_3
    det4_3 = (((p3_val * p3_val - 1) / (p3_val * p3_val)) ** 2) * (D_3 ** 3)
    with localcontext() as ctx:
        ctx.prec = 48
        g1_3_dec = (Decimal(3) ** Decimal("0.75") + Decimal(3) ** Decimal("0.25")) / Decimal(4)
        det4_3_dec = (Decimal(8) / Decimal(9)) ** 2 * (Decimal(1) - g1_3_dec * g1_3_dec) ** 3
        check(Decimal("0.8988952674") < g1_3_dec < Decimal("0.8988952675"))
        check(Decimal("0.00559129549") < det4_3_dec < Decimal("0.00559129550"))
    check(0.8988 < g1_3 < 0.8989 and 0.00559129549 < det4_3 < 0.00559129550)
    gs3 = (1.0, g1_3, g2_3, g3_3)
    G4_3 = [[gs3[abs(i - j)] for j in range(4)] for i in range(4)]
    a00_3 = (9.0 / 8.0) / D_3
    a01_3 = -(3.0 / 2.0) * g1_3 / D_3
    a02_3 = (3.0 / 8.0) / D_3
    a11_3 = (9.0 / 8.0 + 2.0 * g1_3 * g1_3) / D_3
    a12_3 = -2.0 * g1_3 / D_3
    G4inv_3 = [
        [a00_3, a01_3, a02_3, 0.0],
        [a01_3, a11_3, a12_3, a02_3],
        [a02_3, a12_3, a11_3, a01_3],
        [0.0, a02_3, a01_3, a00_3],
    ]
    max_gram4_err = max(
        abs(sum(G4_3[i][m] * G4inv_3[m][j] for m in range(4)) - (1.0 if i == j else 0.0))
        for i in range(4) for j in range(4)
    )
    check(max_gram4_err < 1e-12)
    # Constant-function sanity check at p = 3: g1 = g2 = g3 = 1
    g1_3c = math.sqrt(3.0) * (math.sqrt(3.0) + 1.0 / math.sqrt(3.0)) / 4.0
    g2_3c = (4.0 / 3.0) * g1_3c * g1_3c - 1.0 / 3.0
    g3_3c = (4.0 / 3.0) * g1_3c * g2_3c - g1_3c / 3.0
    check(abs(g1_3c - 1.0) < 1e-14 and abs(g2_3c - 1.0) < 1e-14 and abs(g3_3c - 1.0) < 1e-14)

    # Hecke Mobius expansion lambda_f(w c) = sum_{e|(w,c)} mu(e) lambda_f(w/e) lambda_f(c/e)
    # (applied strictly to positive w, c = |C'|/d_1 after sign splitting, n3)
    primes = [p for p in range(2, 100) if is_prime[p]]
    base_lam = {p: math.cos(0.73 * p + 0.1) for p in primes}

    def make_hecke(K: int):
        sq_primes = {p for p in primes if K % (p * p) == 0}

        def hecke(n: int) -> float:
            val = 1.0
            m = n
            for p in primes:
                if p * p > m:
                    break
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    if p in sq_primes:
                        return 0.0
                    lp = base_lam[p]
                    if K % p == 0:
                        val *= lp ** e
                    else:
                        a, b = 1.0, lp
                        for _ in range(e - 1):
                            a, b = b, lp * b - a
                        val *= b
            if m > 1:
                if m in sq_primes:
                    return 0.0
                val *= base_lam[m]
            return val

        return hecke

    # Explicit lambda(p^2) = lambda(p)^2 - 1 != lambda(p)^2 at good prime p = 3, K = 175
    h175 = make_hecke(175)
    check(abs(h175(9) - (h175(3) ** 2 - 1.0)) < 1e-14 and abs(h175(9) - h175(3) ** 2) > 0.5)

    max_mob_err = 0.0
    for K in (1, 12, 35, 175):
        hf = make_hecke(K)
        for w_m in range(1, 25):
            if math.gcd(w_m, K) != 1:
                continue
            for c_m in range(1, 25):
                g_wc = math.gcd(w_m, c_m)
                rhs_m = sum(mu[e] * hf(w_m // e) * hf(c_m // e) for e in divisors_of(g_wc))
                max_mob_err = max(max_mob_err, abs(hf(w_m * c_m) - rhs_m))
    check(max_mob_err < 1e-12, f"Hecke Mobius err={max_mob_err}")

    # Short-norm monotonicity ||a^{(e)}||_2 <= ||a||_2
    a_vec = {c: math.sin(0.31 * c) for c in range(1, 61)}
    norm2_all = sum(v * v for v in a_vec.values())
    for e_s in (1, 2, 3, 5, 6):
        norm2_e = sum(v * v for c, v in a_vec.items() if c % e_s == 0)
        check(norm2_e <= norm2_all + 1e-14)

    max_err3 = 0.0
    for K in (12, 36, 45, 100, 175, 180):
        hf = make_hecke(K)
        for n1 in range(1, 12):
            for n2 in range(1, 12):
                g12 = math.gcd(n1, n2)
                d1s = [d for d in range(1, g12 + 1) if g12 % d == 0 and math.gcd(d, K) == 1]
                for n3 in range(1, 12):
                    lhs = hf(n1) * hf(n2) * hf(n3)
                    rhs = 0.0
                    for d1 in d1s:
                        q12 = (n1 * n2) // (d1 * d1)
                        g3 = math.gcd(q12, n3)
                        for d2 in range(1, g3 + 1):
                            if g3 % d2 == 0 and math.gcd(d2, K) == 1:
                                rhs += hf((q12 * n3) // (d2 * d2))
                    max_err3 = max(max_err3, abs(lhs - rhs))
    check(max_err3 < 1e-11)

    # Finite L = 16 per-(e, f0) multiplicity bound mult(n) <= tau(f0)*tau_3(n) & max_out bound
    L_chk = 16
    ef_pairs_checked = 0
    for e in range(1, 2 * L_chk):
        for f0 in range(1, 2 * L_chk):
            a_lo, a_hi = (L_chk + e - 1) // e, (2 * L_chk - 1) // e
            c_lo, c_hi = (L_chk + f0 - 1) // f0, (2 * L_chk - 1) // f0
            if a_lo > a_hi or c_lo > c_hi:
                continue
            counts: dict[int, int] = {}
            for a in range(a_lo, a_hi + 1):
                for b in range(a_lo, a_hi + 1):
                    if (a * b) % f0 != 0:
                        continue
                    q_ab = (a * b) // f0
                    for c in range(c_lo, c_hi + 1):
                        out_n = q_ab * c
                        counts[out_n] = counts.get(out_n, 0) + 1
            if counts:
                ef_pairs_checked += 1
                tau_f0 = len(divisors_of(f0))
                check(max(counts) < (2 * L_chk) ** 3 // ((e * f0) ** 2) + 1)
                for n_out, mult in counts.items():
                    check(mult <= tau_f0 * tau_3(n_out))
    check(ef_pairs_checked > 50)

    # B9-T2-2 (Codex Q43): Nonempty reduced block 1/2 < L_tilde < 1 where log(2*L_tilde) -> 0
    # while the all-ones divisor tuple costs 1; repaired factor (1 + log(2*L_tilde)) > 1 holds cleanly.
    M_q43, m1_q43, m2_q43 = 65536, 131071, 65537
    check(is_prime_trial(m1_q43) and is_prime_trial(m2_q43))
    L1_q43, d2_q43 = M_q43, m1_q43
    r_q43 = m1_q43 * m2_q43
    Ltilde_q43 = Fraction(L1_q43, d2_q43)
    check(r_q43 == 8590000127 and Fraction(1, 2) < Ltilde_q43 < 1)
    check(Ltilde_q43 <= 1 < 2 * Ltilde_q43)  # reduced index n = 1 lies in [L_tilde, 2*L_tilde)
    log_2Lt_q43 = math.log(2.0 * float(Ltilde_q43))
    check(abs(log_2Lt_q43 - 7.629423635228484e-6) < 1e-12 and log_2Lt_q43 < 1e-5)
    check(1.0 + log_2Lt_q43 > 1.0)

    # Finite sampled gcd-stratum count & multiplicity check at (G=4, M=48, H=12, d1=18)
    G_lo, M_lo, H_lo = 4, 48, 12
    ug, vg, u1, v1, u2, v2 = 2, 1, 3, 3, 1, 1
    d1_emp = ug * vg * u1 * v1 * u2 * v2
    C_max_emp = (2 * H_lo) * (2 * M_lo // G_lo)
    C1_hi = C_max_emp // 2
    mu_max_emp = 1 + (2 * H_lo * (2 * G_lo)) // M_lo
    sum_l2_emp = 0.0
    n_triples = 0
    total_4tuples = 0
    for g_val in range(G_lo, 2 * G_lo + 1):
        if g_val % ug != 0:
            continue
        t_lo, t_hi = M_lo // g_val, (2 * M_lo) // g_val
        for t1 in range(max(1, t_lo), t_hi + 1):
            if t1 % u1 != 0 or math.gcd(g_val, t1) != 1:
                continue
            for t2 in range(max(1, t_lo), t_hi + 1):
                if t2 % u2 != 0 or math.gcd(g_val, t2) != 1 or math.gcd(t1, t2) != 1:
                    continue
                n_triples += 1
                c_mults: dict[int, int] = {}
                for j1 in range(H_lo, 2 * H_lo + 1):
                    for j2 in range(H_lo, 2 * H_lo + 1):
                        c_val = j1 * t2 - j2 * t1
                        if c_val != 0 and abs(c_val) <= C1_hi and c_val % d1_emp == 0:
                            check(j1 % u1 == 0 and j2 % u2 == 0)
                            c_mults[c_val] = c_mults.get(c_val, 0) + 1
                            total_4tuples += 1
                if c_mults:
                    check(max(c_mults.values()) <= mu_max_emp)
                    sum_l2_emp += math.sqrt(sum(m * m for m in c_mults.values()))
    check(n_triples > 0 and total_4tuples > 0)
    check(sum_l2_emp <= math.sqrt(n_triples * mu_max_emp * total_4tuples) + 1e-9)

    # --- M2 & n3: DI k=1 slope -3/2 failure witness & DI k>=2 / KS k>=1 ledger checks ---
    def eval_N_term(
        u: Fraction, v: Fraction, m: Fraction, k: int, mode: str, theta: Fraction,
        g: Fraction, beta: Fraction, l_old: Fraction, d1: Fraction, d2: Fraction
    ) -> Fraction:
        h = u + v - 1
        delta = v - u
        L_exp = m - g - delta
        R1 = 2 * m - g + beta - l_old
        C_max = h + m - g
        if mode == "di":
            return (
                Fraction(1, 2) * max(Fraction(0), Fraction(1, 2) - R1)
                + Fraction(1, 2) * (1 - Fraction(2, k)) * max(Fraction(0), C_max - d1 - R1)
                + Fraction(1, 2 * k) * max(Fraction(0), 2 * (C_max - d1) - R1)
                + Fraction(1, 2 * k) * max(Fraction(0), k * (L_exp - d2) - R1)
            )
        return (
            Fraction(k - 1, 2 * k) * max(Fraction(0), Fraction(1, 2) - R1)
            + theta / k
            + Fraction(1, 2) * max(Fraction(0), C_max - d1 - R1)
            + Fraction(1, 2 * k) * max(Fraction(0), k * (L_exp - d2) - R1)
        )

    def eval_1a_repaired(
        u: Fraction, v: Fraction, m: Fraction, k: int, mode: str, theta: Fraction,
        g: Fraction, beta: Fraction, l_old: Fraction, u_sum: Fraction, d1: Fraction, d2: Fraction
    ) -> Fraction:
        if mode == "di":
            check(k >= 2, "DI strictly requires k >= 2 (M2)")
        h = u + v - 1
        mu_c = max(Fraction(0), h + g - m)
        base = Fraction(3, 2) * m + Fraction(1, 2) * h - Fraction(1, 2) - Fraction(3, 2) * g + mu_c / 2 - u_sum - l_old
        return base + eval_N_term(u, v, m, k, mode, theta, g, beta, l_old, d1, d2)

    z0 = Fraction(0)
    # Codex M2 witness: DI k=1 fails L^infty interpolation from L^2, L^4 with slope -3/2!
    u_m2, v_m2, m_m2 = Fraction(13, 25), Fraction(13, 25), Fraction(1, 5)
    d1_m2 = Fraction(2, 25)
    l1_m2, l2_m2 = Fraction(21, 100), Fraction(22, 100)
    R1_a, R1_b = 2 * m_m2 - l1_m2, 2 * m_m2 - l2_m2
    N_a = eval_N_term(u_m2, v_m2, m_m2, 1, "di", Fraction(1, 4), z0, z0, l1_m2, d1_m2, z0)
    N_b = eval_N_term(u_m2, v_m2, m_m2, 1, "di", Fraction(1, 4), z0, z0, l2_m2, d1_m2, z0)
    slope_m2 = (N_b - N_a) / (R1_b - R1_a)
    check(R1_a == Fraction(19, 100) and R1_b == Fraction(9, 50))
    check(N_a == Fraction(9, 40) and N_b == Fraction(6, 25) and slope_m2 == Fraction(-3, 2))
    check((-l2_m2 + N_b) - (-l1_m2 + N_a) == Fraction(1, 200) > 0, "DI k=1 violates -l_old+N monotonicity")

    # Verify nonnegative hinge weights summing to 1 for DI k>=2 and KS k>=1
    for k_w in range(2, 10):
        w_di = (Fraction(1, 2), Fraction(1, 2) * (1 - Fraction(2, k_w)), Fraction(1, 2 * k_w), Fraction(1, 2 * k_w))
        check(all(wi >= 0 for wi in w_di) and sum(w_di) == 1)
    for k_w in range(1, 10):
        w_ks = (Fraction(k_w - 1, 2 * k_w), Fraction(1, 2), Fraction(1, 2 * k_w))
        check(all(wi >= 0 for wi in w_ks) and sum(w_ks) == 1)

    # Codex CATCH-W10-3-3 flat-plateau witness (k=2, u=v=13/25, m=1/5 -> -11/100)
    val_l0 = eval_1a_repaired(u_m2, v_m2, m_m2, 2, "di", Fraction(1, 4), z0, z0, z0, z0, z0, z0)
    val_l20 = eval_1a_repaired(u_m2, v_m2, m_m2, 2, "di", Fraction(1, 4), z0, z0, Fraction(1, 20), z0, z0, z0)
    check(val_l0 == Fraction(-11, 100) and val_l20 == Fraction(-11, 100))

    # Sampled 1A ledger dominance with independent d1, d2 (DI strictly k>=2, KS k>=1)
    for (u_t, v_t, m_t, k_t, mode_t, th_t) in [
        (Fraction(32, 61), Fraction(36, 61), Fraction(16, 61), 3, "di", Fraction(1, 4)),
        (Fraction(185, 352), Fraction(519, 880), Fraction(185, 704), 3, "ks", Fraction(7, 64)),
        (Fraction(13, 25), Fraction(13, 25), Fraction(1, 5), 2, "di", Fraction(1, 4)),
        (Fraction(4, 7), Fraction(4, 7), Fraction(2, 7), 1, "ks", Fraction(0)),
    ]:
        base0 = eval_1a_repaired(u_t, v_t, m_t, k_t, mode_t, th_t, z0, z0, z0, z0, z0, z0)
        for gi in range(3):
            g = m_t * Fraction(gi, 2)
            L_e = m_t - g - (v_t - u_t)
            if L_e < 0:
                continue
            b_hi = min(u_t - m_t, 2 * m_t - g)
            for bi in range(3):
                beta = b_hi * Fraction(bi, 2)
                Kb_e = 2 * m_t - g + beta
                for li in range(3):
                    l_old = Kb_e * Fraction(li, 2)
                    d1_max = min(l_old, u_t + v_t - 1 + m_t - g)
                    d2_max = min(l_old, L_e)
                    for di1 in (z0, d1_max / 2, d1_max):
                        for di2 in (z0, d2_max):
                            val = eval_1a_repaired(u_t, v_t, m_t, k_t, mode_t, th_t, g, beta, l_old, di1 / 2, di1, di2)
                            check(val <= base0)

    # --- N1: Route 1B G-decay, k=1,2 split, k=3 split, and secondary 1B upper-bound witness ---
    for k in range(2, 10):
        g_slope_1b_zks = Fraction(-1, 2) - 1 + Fraction(1, 2) + Fraction(1, 2) + Fraction(1, 2 * k)
        g_slope_1b_ks = Fraction(-1, 2) - 1 + Fraction(1, 2) + Fraction(k - 1, 2 * k) + Fraction(1, 2 * k)
        check(g_slope_1b_zks == -Fraction(k - 1, 2 * k) <= Fraction(-1, 4))
        check(g_slope_1b_ks == Fraction(-1, 2))
    u1b, v1b, m1b = Fraction(36, 61), Fraction(32, 61), Fraction(16, 61)
    delta1b = u1b - v1b
    b_split_k2 = 2 * delta1b
    check(z0 <= b_split_k2 <= min(u1b - m1b, 2 * m1b), "k=2 balancing point in feasible b range")
    check(b_split_k2 + 2 * (m1b - delta1b) - 2 * m1b == 0)
    check(2 * (m1b + delta1b) - (2 * m1b + b_split_k2) == 0)
    ex_b1 = max(z0, 3 * (m1b - delta1b) - 2 * m1b) / 6
    ex_split = max(z0, 2 * b_split_k2 + 3 * (m1b - delta1b) - 2 * m1b) / 6
    check(ex_b1 == Fraction(2, 183) and ex_split == Fraction(10, 183))

    # Codex N1 witness: k=3, u=.60, v=.48, m=.20, g=0, h=.08 -> increase 2/75 < 4/75
    k_n1 = 3
    u_n1, v_n1, m_n1, g_n1 = Fraction(3, 5), Fraction(12, 25), Fraction(1, 5), Fraction(0)
    h_n1 = u_n1 + v_n1 - 1
    A_n1 = (k_n1 - 2) * m_n1 + g_n1 - k_n1 * (u_n1 - v_n1)
    inc_exact_n1 = (max(z0, A_n1 + 2 * h_n1 * (k_n1 - 1)) - max(z0, A_n1)) / (2 * k_n1)
    inc_ub_n1 = Fraction(k_n1 - 1, k_n1) * h_n1
    check(A_n1 == Fraction(-4, 25) and inc_exact_n1 == Fraction(2, 75) and inc_ub_n1 == Fraction(4, 75))
    check(inc_exact_n1 < inc_ub_n1)

    # --- M4, F1, F2: Physical decomposition, Type-I coupled coprimality & A3/A4 large-prime coupling ---
    def lam_vm(k: int) -> float:
        if k < 2:
            return 0.0
        p = spf[k]
        tmp = k
        while tmp % p == 0:
            tmp //= p
        return math.log(p) if tmp == 1 else 0.0

    # c_1(7^2 * 11) = -log(7) preserved by mu^2(t) on A2, erased by mu^2(a)
    z_c1, N_c1, n_test = 10, 10000, 7 * 7 * 11
    c1_val = c1_mu2_on_t = 0.0
    for k in divisors_of(n_test):
        t = n_test // k
        if k <= z_c1 and z_c1 < t < N_c1 // z_c1:
            term = -mu[t] * lam_vm(k)
            c1_val += term
            c1_mu2_on_t += (mu[t] * mu[t]) * term
    check(abs(c1_val - (-math.log(7))) < 1e-13 and mu[n_test] == 0)
    check(abs(c1_mu2_on_t - (-math.log(7))) < 1e-13)

    # Scalar mu^2(n) == sum_{j^2 | n} mu(j) for 1 <= n <= 500
    for n_ti in range(1, 501):
        rhs_ti = sum(mu[j] for j in range(1, math.isqrt(n_ti) + 1) if n_ti % (j * j) == 0)
        check(mu[n_ti] * mu[n_ti] == rhs_ti)

    # F1 Codex concrete Type-I witness: s = 3, n = 699063 = 3*233021, t = 2097189
    # Box: N = 2^40, U = V = 2^21, W = 16, N^{2delta} = 4
    u_f1, v_f1 = Fraction(21, 40), Fraction(21, 40)
    h_f1, w0_f1, T_f1 = u_f1 + v_f1 - 1, Fraction(4, 40), 1 - Fraction(3, 2) * v_f1
    check(h_f1 == Fraction(1, 20) and w0_f1 == Fraction(1, 10) and T_f1 == Fraction(17, 80))
    check(h_f1 < w0_f1 < T_f1 and 3 * w0_f1 < u_f1 and u_f1 - w0_f1 > Fraction(6, 25))
    s_f1, p_f1 = 3, 233021
    n_f1 = 3 * p_f1
    t_f1 = s_f1 * n_f1
    check(is_prime_trial(p_f1) and n_f1 == 699063 and t_f1 == 2097189)
    check((1 << 21) <= t_f1 < (1 << 22))
    # Naive split mu^2(s)*mu^2(n) = 1 != 0 = mu^2(t)
    mu2_n_f1 = 1  # 3 and 233021 are distinct primes
    check(mu[s_f1] ** 2 == 1 and mu2_n_f1 == 1 and t_f1 % 9 == 0)
    # Short convolution (mu_{<=16} * mu_{<=16})(3) == -2
    short_conv_3 = sum(mu[d] * mu[s_f1 // d] for d in divisors_of(s_f1) if d <= 16 and s_f1 // d <= 16)
    check(short_conv_3 == -2)
    # Repaired F1 identity at (s=3, n=699063): j=1 only (since (j,3)=1 and n=3*233021 is sqf),
    # l | gcd(3, 699063) = 3 -> mu(1) + mu(3) = 0 == mu^2(t)!
    g_f1 = math.gcd(s_f1, n_f1)
    check(g_f1 == 3 and sum(mu[l_v] for l_v in divisors_of(g_f1)) == 0)

    # F1 Exhaustive exact verification over ALL 40,000 pairs (s, n) in [1, 200]^2:
    # mu^2(s*n) == mu^2(s) * sum_{j^2 | n, (j, s)=1} mu(j) * sum_{l | (s, n/j^2)} mu(l)
    # plus verifying (j, l) = 1 and (j*l)^2 | s*n for every active term!
    f1_lim = 200
    divs_200: list[list[int]] = [[] for _ in range(f1_lim + 1)]
    for d_v in range(1, f1_lim + 1):
        for mult_v in range(d_v, f1_lim + 1, d_v):
            divs_200[mult_v].append(d_v)
    sq_divs_200: list[list[int]] = [[] for _ in range(f1_lim + 1)]
    for j_v in range(1, math.isqrt(f1_lim) + 1):
        j2_v = j_v * j_v
        for mult_v in range(j2_v, f1_lim + 1, j2_v):
            sq_divs_200[mult_v].append(j_v)
    f1_pairs_ok = 0
    for s_v in range(1, f1_lim + 1):
        ms2 = mu[s_v] * mu[s_v]
        row_ok = 0
        for n_v in range(1, f1_lim + 1):
            sn_v = s_v * n_v
            lhs_f1 = mu[sn_v] * mu[sn_v]
            if ms2 == 0:
                rhs_f1 = 0
            else:
                tot_f1 = 0
                for j_v in sq_divs_200[n_v]:
                    if math.gcd(j_v, s_v) != 1:
                        continue
                    np_v = n_v // (j_v * j_v)
                    g_snp = math.gcd(s_v, np_v)
                    inner_l = 0
                    for l_v in divs_200[g_snp]:
                        # Square-tail divisibility: (j, l) = 1 and (j*l)^2 | s*n
                        if math.gcd(j_v, l_v) != 1 or sn_v % ((j_v * l_v) ** 2) != 0:
                            raise AssertionError(f"F1 square-tail divisibility failed at s={s_v}, n={n_v}, j={j_v}, l={l_v}")
                        inner_l += mu[l_v]
                    tot_f1 += mu[j_v] * inner_l
                rhs_f1 = tot_f1
            if lhs_f1 == rhs_f1:
                row_ok += 1
        check(row_ok == f1_lim, f"F1 identity failed in row s={s_v}")
        f1_pairs_ok += row_ok
    check(f1_pairs_ok == 40000)

    # F2 Codex concrete A4 witness (Q16): p = 7, d0 = 11, m0 = 7*4001 = 28007, a = 2156539
    p_f2, d0_f2, q_f2 = 7, 11, 4001
    m0_f2 = p_f2 * q_f2
    a_f2 = p_f2 * d0_f2 * m0_f2
    check(is_prime[p_f2] and is_prime[d0_f2] and is_prime[q_f2])
    check(m0_f2 == 28007 and a_f2 == 2156539 and (1 << 21) <= a_f2 < (1 << 22))
    check(math.gcd(d0_f2, m0_f2) == 1)
    check(mu[p_f2 * d0_f2] ** 2 == 1 and mu[m0_f2] ** 2 == 1)
    check(math.gcd(p_f2 * d0_f2, m0_f2) == 7 and a_f2 % (p_f2 * p_f2) == 0)
    # (mu_{>4} * 1)(28007) == -1 (and d*7 > 32 gives the same divisors {7, 4001, 28007})
    conv_m0 = sum(mu[d] for d in divisors_of(m0_f2) if d > 4)
    conv_m0_blk = sum(mu[d] for d in divisors_of(m0_f2) if d * p_f2 > 32)
    check(conv_m0 == -1 and conv_m0_blk == -1)
    # Naive unrestricted A4 expansion (only e0 | (d0, m0)) WRONGLY admits a = 2156539 (= 1):
    naive_a4 = (mu[p_f2 * d0_f2] ** 2) * (mu[m0_f2] ** 2) * sum(mu[e0] for e0 in divisors_of(math.gcd(d0_f2, m0_f2)))
    # Repaired final-grouped A4 expansion (e0 | (p*d0, m0)) EXACTLY excludes it (= 0):
    repaired_a4 = (mu[p_f2 * d0_f2] ** 2) * (mu[m0_f2] ** 2) * sum(mu[e0] for e0 in divisors_of(math.gcd(p_f2 * d0_f2, m0_f2)))
    check(naive_a4 == 1 and repaired_a4 == 0)
    # Omitted overlap term at truncation N^delta = 2 < 7 is e0 = 7 with 7^2 | a_f2
    tail_a4 = sum(mu[e0] for e0 in divisors_of(math.gcd(p_f2 * d0_f2, m0_f2)) if e0 > 2)
    check(tail_a4 == -1 and a_f2 % (7 * 7) == 0)

    # F2 Finite-box exhaustive verification of repaired A3, A4 Type-II (both groupings) & A4 Type-I
    a3_ok = 0
    for p_b in (2, 3, 5, 7, 11, 13):
        for t_b in range(1, 151):
            lhs_a3 = (mu[t_b] ** 2) * (1 if t_b % p_b != 0 else 0)
            mid_a3 = mu[p_b * t_b] ** 2
            rhs_a3 = (mu[p_b] ** 2) * (mu[t_b] ** 2) * sum(mu[e0] for e0 in divisors_of(math.gcd(p_b, t_b)))
            if lhs_a3 == mid_a3 == rhs_a3:
                a3_ok += 1
    check(a3_ok == 900)

    a4_ii_ok = 0
    for p_b in (3, 5, 7):
        for d0_b in range(1, 41):
            for m0_b in range(1, 41):
                t_b = d0_b * m0_b
                lhs_a4 = (mu[t_b] ** 2) * (1 if t_b % p_b != 0 else 0)
                mid_a4 = mu[p_b * t_b] ** 2
                # Grouping 1: (p*d0, m0)
                grp1 = (mu[p_b * d0_b] ** 2) * (mu[m0_b] ** 2) * sum(mu[e0] for e0 in divisors_of(math.gcd(p_b * d0_b, m0_b)))
                # Grouping 2: (d0, p*m0)
                grp2 = (mu[d0_b] ** 2) * (mu[p_b * m0_b] ** 2) * sum(mu[e0] for e0 in divisors_of(math.gcd(d0_b, p_b * m0_b)))
                if lhs_a4 == mid_a4 == grp1 == grp2:
                    a4_ii_ok += 1
    check(a4_ii_ok == 3 * 40 * 40)

    # A4 Type-I combined F1+F2 identity on (s_p = p*s, n)
    a4_i_ok = 0
    for p_b in (5, 7):
        for s_b in range(1, 31):
            sp_b = p_b * s_b
            msp2 = mu[sp_b] ** 2
            for n_b in range(1, 31):
                lhs_a4i = mu[sp_b * n_b] ** 2
                if msp2 == 0:
                    rhs_a4i = 0
                else:
                    rhs_a4i = 0
                    for j_v in sq_divs_200[n_b]:
                        if math.gcd(j_v, sp_b) == 1:
                            g_l = math.gcd(sp_b, n_b // (j_v * j_v))
                            rhs_a4i += mu[j_v] * sum(mu[l_v] for l_v in divisors_of(g_l))
                if lhs_a4i == rhs_a4i:
                    a4_i_ok += 1
    check(a4_i_ok == 2 * 30 * 30)

    # --- B9-T2-1 (Codex Q16 & Q17): Exact e_0^2 fixed multiplier r_fix in modular phase ---
    # Q16 (c_0): N = w = 2^80, U = V = 2^42, W = 1024, N^delta = 4, e_0 = 3, j_1 = j_2 = 16,
    # d' = 1000000007, (m'_1, m'_2) = (683, 691), r = 471953, C' = 128, q = 4398046511105.
    w_q16 = 1 << 80
    U_q16 = 1 << 42
    W_q16 = 1024
    e0_q16 = 3
    dp_q16, m1p_q16, m2p_q16 = 1000000007, 683, 691
    check(is_prime_trial(dp_q16) and is_prime_trial(m1p_q16) and is_prime_trial(m2p_q16))
    d0_q16 = e0_q16 * dp_q16
    m01_q16, m02_q16 = e0_q16 * m1p_q16, e0_q16 * m2p_q16
    a1_q16, a2_q16 = d0_q16 * m01_q16, d0_q16 * m02_q16
    check(a1_q16 == 6147000043029 and a2_q16 == 6219000043533)
    check(U_q16 <= a1_q16 < 2 * U_q16 and U_q16 <= a2_q16 < 2 * U_q16)
    check(d0_q16 > W_q16 and m01_q16 > W_q16 and m02_q16 > W_q16)
    check(sum(mu[d] for d in divisors_of(m01_q16) if d > W_q16) == 1)
    check(sum(mu[d] for d in divisors_of(m02_q16) if d > W_q16) == 1)
    r_q16 = m1p_q16 * m2p_q16
    Cp_q16 = 16 * (m2p_q16 - m1p_q16)
    q_q16 = 4398046511105
    check(r_q16 == 471953 and Cp_q16 == 128 and math.gcd(q_q16, a1_q16 * a2_q16) == 1)
    phase_actual_q16 = (16 * w_q16 * (pow(a1_q16, -1, q_q16) - pow(a2_q16, -1, q_q16))) % q_q16
    phase_wrong_q16 = (w_q16 * Cp_q16 * pow(dp_q16 * e0_q16 * r_q16, -1, q_q16)) % q_q16
    phase_fixed_q16 = (w_q16 * Cp_q16 * pow(dp_q16 * (e0_q16 ** 2) * r_q16, -1, q_q16)) % q_q16
    check(phase_actual_q16 == 3515738813682)
    check(phase_wrong_q16 == 1751123418836 and phase_wrong_q16 != phase_actual_q16)
    check(phase_fixed_q16 == 3515738813682 and phase_fixed_q16 == phase_actual_q16)
    K_q16 = (e0_q16 ** 2) * r_q16
    check(K_q16 == 4247577 and K_q16 % 9 == 0 and K_q16 % 27 != 0)

    # Q17 (A4, grouping (d_0, p*m_0)): p = 37 in [32, 64), cutoff W/32 = 32, e_0 = 3,
    # d' = 840000017, (m'_1, m'_2) = (23, 29), r = lcm(37*23, 37*29) = 24679, C' = 96, q = 4398046511107.
    p_q17, H_q17, e0_q17 = 37, 32, 3
    dp_q17, m1p_q17, m2p_q17 = 840000017, 23, 29
    check(is_prime_trial(p_q17) and is_prime_trial(dp_q17) and is_prime_trial(m1p_q17) and is_prime_trial(m2p_q17))
    d0_q17 = e0_q17 * dp_q17
    m01_q17, m02_q17 = e0_q17 * m1p_q17, e0_q17 * m2p_q17
    a1_q17, a2_q17 = d0_q17 * p_q17 * m01_q17, d0_q17 * p_q17 * m02_q17
    check(a1_q17 == 6433560130203 and a2_q17 == 8111880164169)
    check(U_q16 <= a1_q17 < 2 * U_q16 and U_q16 <= a2_q17 < 2 * U_q16)
    check(math.gcd(d0_q17, p_q17 * m01_q17) == 3 and math.gcd(d0_q17, p_q17 * m02_q17) == 3)
    check(sum(mu[d] for d in divisors_of(m01_q17) if d > H_q17) != 0)
    check(sum(mu[d] for d in divisors_of(m02_q17) if d > H_q17) != 0)
    r_q17 = math.lcm(p_q17 * m1p_q17, p_q17 * m2p_q17)
    Cp_q17 = 16 * (m2p_q17 - m1p_q17)
    q_q17 = 4398046511107
    check(r_q17 == 24679 and Cp_q17 == 96 and math.gcd(q_q17, a1_q17 * a2_q17) == 1)
    phase_actual_q17 = (16 * w_q16 * (pow(a1_q17, -1, q_q17) - pow(a2_q17, -1, q_q17))) % q_q17
    phase_wrong_q17 = (w_q16 * Cp_q17 * pow(dp_q17 * e0_q17 * r_q17, -1, q_q17)) % q_q17
    phase_fixed_q17 = (w_q16 * Cp_q17 * pow(dp_q17 * (e0_q17 ** 2) * r_q17, -1, q_q17)) % q_q17
    check(phase_actual_q17 == 3350578592984)
    check(phase_wrong_q17 == 1255642756738 and phase_wrong_q17 != phase_actual_q17)
    check(phase_fixed_q17 == 3350578592984 and phase_fixed_q17 == phase_actual_q17)
    K_q17 = (e0_q17 ** 2) * r_q17
    check(K_q17 == 222111 and K_q17 % 9 == 0 and K_q17 % 27 != 0)

    # A2 fixed-multiplier check: r_fix = k * e_0^2 * s_0 <= N^{6*delta} where s_0 = gcd(m', k * e_0^2)
    Nd_a2, k_a2_chk, e0_a2_chk, dp_a2_chk, mp_a2_chk = 4, 9, 2, 101, 3 * 17
    check(k_a2_chk <= Nd_a2 ** 2 and e0_a2_chk <= Nd_a2 and math.gcd(mp_a2_chk, e0_a2_chk) == 1)
    s0_a2_chk = math.gcd(mp_a2_chk, k_a2_chk * (e0_a2_chk ** 2))
    r_fix_a2_chk = k_a2_chk * (e0_a2_chk ** 2) * s0_a2_chk
    check(s0_a2_chk == 3 and math.gcd(mp_a2_chk // s0_a2_chk, r_fix_a2_chk) == 1)
    check(r_fix_a2_chk == 108 and r_fix_a2_chk <= Nd_a2 ** 6)
    check(k_a2_chk * (e0_a2_chk * dp_a2_chk) * (e0_a2_chk * mp_a2_chk) == r_fix_a2_chk * dp_a2_chk * (mp_a2_chk // s0_a2_chk))

    # Codex M4 k >= W reflection witness: u=.525, v=.584, w0=.112, kappa=.23
    u_m4, v_m4 = Fraction(21, 40), Fraction(73, 125)
    w0_m4, kap_m4 = Fraction(14, 125), Fraction(23, 100)
    h_m4 = u_m4 + v_m4 - 1
    T_m4 = 1 - Fraction(3, 2) * v_m4
    t_exp_m4 = u_m4 - kap_m4
    hi_i2_m4 = 4 - 5 * u_m4 - 2 * v_m4
    d_m4 = v_m4 - u_m4
    hi_di6_m4 = min(
        (3 - 5 * h_m4) / 9, (3 - 10 * h_m4) / 6,
        (3 - 5 * h_m4 + 3 * d_m4) / 10, (3 - 10 * h_m4 + 6 * d_m4) / 8,
    )
    check(h_m4 < w0_m4 < T_m4 and 3 * w0_m4 < u_m4 and u_m4 - w0_m4 > Fraction(6, 25))
    check(t_exp_m4 == Fraction(59, 200) and hi_di6_m4 == Fraction(329, 1250) and hi_i2_m4 == Fraction(207, 1000))
    check(t_exp_m4 > hi_di6_m4 > hi_i2_m4)

    # B9-T2-6 (Codex Q41): Two-short-factor product of exponent 1/5 = 0.20 fits 2*w0 = 0.224
    # yet exceeds Type-I limit T = 31/250 = 0.124 -> belongs to Type II with cofactor u - 1/5 = 13/40 = 0.325.
    s_exp_q41 = Fraction(1, 5)
    check(T_m4 == Fraction(31, 250) and 2 * w0_m4 == Fraction(28, 125))
    check(T_m4 < s_exp_q41 < 2 * w0_m4 and u_m4 - s_exp_q41 == Fraction(13, 40))

    # Exhaustive disjointness check of repaired physical branches {A1, A2, A3, A4}
    cut_2d, cut_W, cut_z = 10, 15, 25

    def classify_repaired_c1(k: int, t: int) -> list[str]:
        p = spf[k]
        is_higher_pp = (k != p)
        hits = []
        if k > cut_2d and (is_higher_pp or (t % p == 0)):
            hits.append("A1_discard_non_sqf")
        if k <= cut_2d:
            hits.append("A2_tiny_rfix")
        if k > cut_2d and (not is_higher_pp) and (t % p != 0) and k >= cut_W:
            hits.append("A3_large_prime_unexpanded")
        if k > cut_2d and (not is_higher_pp) and (t % p != 0) and k < cut_W:
            hits.append("A4_mid_prime_vaughan")
        return hits

    check(classify_repaired_c1(7, 11) == ["A2_tiny_rfix"])
    check(classify_repaired_c1(7, 77) == ["A2_tiny_rfix"])
    branch_counts = {"A1_discard_non_sqf": 0, "A2_tiny_rfix": 0, "A3_large_prime_unexpanded": 0, "A4_mid_prime_vaughan": 0}
    for k_b in range(2, cut_z + 1):
        if lam_vm(k_b) == 0.0:
            continue
        for t_b in range(11, 201):
            if mu[t_b] == 0:
                continue
            cls = classify_repaired_c1(k_b, t_b)
            check(len(cls) == 1, f"branches not disjoint at {(k_b, t_b)}: {cls}")
            branch_counts[cls[0]] += 1
    check(
        branch_counts["A1_discard_non_sqf"] == 272
        and branch_counts["A2_tiny_rfix"] == 805
        and branch_counts["A3_large_prime_unexpanded"] == 324
        and branch_counts["A4_mid_prime_vaughan"] == 209
    )

    # ASDA removal witness: (mu_{<=1} * log)(p^2) = 2*log(p) != 0 at p^2
    for p_asda in (3, 5, 7):
        val_p2 = mu[1] * math.log(p_asda * p_asda)
        check(abs(val_p2 - 2.0 * math.log(p_asda)) < 1e-14 and val_p2 > 0.0)

    n_chk = ASSERT_COUNT - c0
    summary = (
        f"[Suite 1 | {n_chk} checks] M1/n3 signed c_105(+-3072)=2, r=35 +-19 1A/1B & Kloosterman rev OK; "
        f"n2 Q7=512/10115 & Q8 C'=149>128 OK; n1 det_2>0.00531104748; F3 4x4 p^3=27 Gram (20 rat) & 452100501 OK; "
        f"B9-T2-2 Q43 1+log(2Lt)>1; M2/N1 OK; F1 2097189 & 40000 pairs; F2 2156539; B9-T2-1 Q16/Q17 e0^2 & B9-T2-6 Q41 OK."
    )
    return n_chk, summary


# ---------------------------------------------------------------------------
# Suite 2: M6, M8, N2, n4, n5, n8 - Affine-Crossover Polygons, Orientation & SK4
# ---------------------------------------------------------------------------

def suite2_polygons_orientation_and_endpoints() -> tuple[int, str]:
    c0 = ASSERT_COUNT
    lo_f, hi_f = Fraction(6, 25), Fraction(19, 25)
    lo_c, hi_c = Fraction(1, 2), Fraction(37, 50)

    # Region A (x in [6/25, 1/2]): y <= min(19/25, (4 - 4x)/3) -> vertices computed from line
    pts_A = build_upper_envelope_polygon(
        lo_f, Fraction(1, 2), [(Fraction(-4, 3), Fraction(4, 3))], hi_f
    )
    check(pts_A == [(Fraction(6, 25), Fraction(19, 25)), (Fraction(43, 100), Fraction(19, 25)), (Fraction(1, 2), Fraction(2, 3))])

    # Region B (x >= 1/2): independently build each tier from its affine inequalities,
    # clipped above by Type-I ceiling T(x) = (4 - 2x)/5.
    def clip_at_T(lines: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
        T_m, T_c = Fraction(-2, 5), Fraction(4, 5)
        all_lines = lines + [(T_m, T_c)]
        xs = {Fraction(1, 2)}
        for i in range(len(all_lines)):
            mi, ci = all_lines[i]
            if mi != 1:
                xd = ci / (1 - mi)
                if xd >= Fraction(1, 2):
                    xs.add(xd)
            for j in range(i + 1, len(all_lines)):
                mj, cj = all_lines[j]
                if mi != mj:
                    xij = (cj - ci) / (mi - mj)
                    if xij >= Fraction(1, 2):
                        xs.add(xij)
        pts_B: list[tuple[Fraction, Fraction]] = []
        for x in sorted(xs):
            y = min(T_m * x + T_c, max(mi * x + ci for mi, ci in lines))
            if y < x:
                continue
            if len(pts_B) >= 2:
                x0, y0 = pts_B[-2]
                x1, y1 = pts_B[-1]
                if (y1 - y0) * (x - x1) == (y - y1) * (x1 - x0):
                    pts_B[-1] = (x, y)
                    continue
            pts_B.append((x, y))
        return pts_B

    L_sv89 = [(Fraction(-11, 4), Fraction(2)), (Fraction(-8, 5), Fraction(7, 5))]
    L_sv91 = L_sv89 + [(Fraction(-7, 4), Fraction(3, 2))]
    L_di6 = L_sv91 + [(Fraction(-13, 2), Fraction(4))]

    pts_sv89 = pts_A + clip_at_T(L_sv89)
    pts_sv91 = pts_A + clip_at_T(L_sv91)
    pts_di6 = pts_A + clip_at_T(L_di6)
    # Tier 4 (KS 7/64): explicitly insert left Type-I corner (1/2, 3/5) up to vertical KS6 wall
    # x = (6-2*theta)/11 (q1, q2), then continue along sloped envelope {D4, D6, KS4} for x > x_ks (n4).
    th_ks = Fraction(7, 64)
    x_ks = (6 - 2 * th_ks) / 11
    L_ks_sloped = L_di6 + [(Fraction(-5, 2), (4 - 2 * th_ks) / 2)]
    pts_ks_right = [(x, y) for (x, y) in clip_at_T(L_ks_sloped) if x >= x_ks]
    y_ks_top = (4 - 2 * x_ks) / 5
    y_ks_bot = min(y_ks_top, max(mi * x_ks + ci for mi, ci in L_ks_sloped))
    q1 = (x_ks, y_ks_top)
    q2 = (x_ks, y_ks_bot)
    pts_ks = pts_A + [(Fraction(1, 2), Fraction(3, 5)), q1, q2] + [pt for pt in pts_ks_right if pt[0] > x_ks]
    p3 = pts_ks[-2]
    # Tier 5 (Ramanujan 0): Type-I ceiling saturates to diagonal (4/7, 4/7)
    pts_ram = pts_A + clip_at_T([(Fraction(-2, 5), Fraction(4, 5))])

    check(pts_sv89[3:] == [(Fraction(1, 2), Fraction(3, 5)), (Fraction(24, 47), Fraction(28, 47)),
                           (Fraction(12, 23), Fraction(13, 23)), (Fraction(7, 13), Fraction(7, 13))])
    check(pts_sv91[3:] == [(Fraction(1, 2), Fraction(3, 5)), (Fraction(14, 27), Fraction(16, 27)),
                           (Fraction(6, 11), Fraction(6, 11))])
    check(pts_di6[3:] == [(Fraction(1, 2), Fraction(3, 5)), (Fraction(32, 61), Fraction(36, 61)),
                          (Fraction(10, 19), Fraction(11, 19)), (Fraction(6, 11), Fraction(6, 11))])
    check(pts_ks[3:] == [(Fraction(1, 2), Fraction(3, 5)), (Fraction(185, 352), Fraction(519, 880)),
                         (Fraction(185, 352), Fraction(411, 704)), (Fraction(10, 19), Fraction(11, 19)),
                         (Fraction(6, 11), Fraction(6, 11))])
    check(pts_ram[3:] == [(Fraction(1, 2), Fraction(3, 5)), (Fraction(4, 7), Fraction(4, 7))])

    # Normalized square fractions (divided by (13/25)^2 and (6/25)^2 respectively, n4)
    f_sv89, c_sv89 = exact_sym_square_fraction(pts_sv89, lo_f, hi_f), exact_sym_square_fraction(pts_sv89, lo_c, hi_c)
    f_sv91, c_sv91 = exact_sym_square_fraction(pts_sv91, lo_f, hi_f), exact_sym_square_fraction(pts_sv91, lo_c, hi_c)
    f_di6, c_di6 = exact_sym_square_fraction(pts_di6, lo_f, hi_f), exact_sym_square_fraction(pts_di6, lo_c, hi_c)
    f_ks, c_ks = exact_sym_square_fraction(pts_ks, lo_f, hi_f), exact_sym_square_fraction(pts_ks, lo_c, hi_c)
    f_ram, c_ram = exact_sym_square_fraction(pts_ram, lo_f, hi_f), exact_sym_square_fraction(pts_ram, lo_c, hi_c)

    check(f_sv89 == Fraction(21120641, 28499484) and c_sv89 == Fraction(144875, 2023632))
    check(f_sv91 == Fraction(149603, 200772) and c_sv91 == Fraction(3875, 42768))
    check(f_di6 == Fraction(19271653, 25854972) and c_di6 == Fraction(56125, 611952))
    check(f_ks == Fraction(1779362161, 2387134464) and c_ks == Fraction(5187625, 56500224))
    check(f_ram == Fraction(10679, 14196) and c_ram == Fraction(125, 1008))

    # Unnormalized raw super-11/10 dome areas & unnormalized raw area gains (n4)
    a_pt = (Fraction(1, 2), Fraction(3, 5))
    c_sv89_pt = (Fraction(24, 47), Fraction(28, 47))
    e_sv89_pt = (Fraction(36, 70), Fraction(41, 70))
    p1 = (Fraction(14, 27), Fraction(16, 27))
    p2 = (Fraction(32, 61), Fraction(36, 61))
    c_pt = (Fraction(8, 15), Fraction(17, 30))

    dome_sv89_raw = 2 * tri_area(a_pt, c_sv89_pt, e_sv89_pt)
    dome_sv91_raw = 2 * tri_area(a_pt, p1, c_pt)
    di6_gain_raw = 2 * tri_area(p1, p2, p3)
    dome_di6_raw = dome_sv91_raw + di6_gain_raw
    ks_gain_raw = 2 * tri_area(p2, q1, q2)
    dome_ks_raw = dome_di6_raw + ks_gain_raw
    dome_ram_raw = 2 * tri_area(a_pt, (Fraction(4, 7), Fraction(4, 7)), (Fraction(11, 20), Fraction(11, 20)))

    check(dome_sv89_raw == Fraction(3, 32900) and dome_sv91_raw == Fraction(1, 2700))
    check(di6_gain_raw == Fraction(2, 31293) and dome_di6_raw == Fraction(151, 347700))
    check(ks_gain_raw == Fraction(441, 75581440) and dome_ks_raw == Fraction(155417, 353126400))
    check(dome_ram_raw == Fraction(3, 1400))
    check((f_di6 - f_sv91) * ((hi_f - lo_f) ** 2) == di6_gain_raw)
    check((f_ks - f_di6) * ((hi_f - lo_f) ** 2) == ks_gain_raw)

    # --- M6: Codex SV-89 orientation witness (263/500, 279/500) ---
    xm6, ym6 = Fraction(263, 500), Fraction(279, 500)
    ivs_fwd = intervals_repaired(xm6, ym6, "sv89")
    ivs_rev = intervals_repaired(ym6, xm6, "sv89")
    check(not covers_splicing_one_dir(xm6, ym6, "sv89"), "SV-89 forward (x,y) must fail at (263/500, 279/500)")
    check(covers_splicing_one_dir(ym6, xm6, "sv89"), "SV-89 flipped (y,x) must splice at (263/500, 279/500)")
    check(ivs_fwd[:1] == [(Fraction(21, 250), Fraction(127, 500))] and len(ivs_fwd) == 2)
    check(
        [ivs_rev[0], ivs_rev[2], ivs_rev[4]]
        == [(Fraction(21, 250), Fraction(79, 500)), (Fraction(17, 125), Fraction(111, 500)), (Fraction(11, 50), Fraction(153, 500))]
    )

    for x_o, y_o in [(Fraction(10, 19), Fraction(11, 19)), (Fraction(6, 11), Fraction(6, 11)), (Fraction(185, 352), Fraction(411, 704))]:
        check(7 * x_o + 4 * y_o >= 6)
        check(3 * x_o + 8 * y_o - 6 == (7 * x_o + 4 * y_o - 6) + 4 * (y_o - x_o) >= 0)
        check(6 * x_o + 5 * y_o - 6 == (7 * x_o + 4 * y_o - 6) + (y_o - x_o) >= 0)

    # B9-T2-3 (Codex Q31): At (13/25, 59/100) on 7x+4y=6, lower fails forward (3x+8y=6.28>=6),
    # whereas in reverse lower holds (3y+8x=5.93<6) and upper fails (5y+6x=6.07>=6).
    xq31, yq31 = Fraction(13, 25), Fraction(59, 100)
    check(7 * xq31 + 4 * yq31 == 6)
    check(3 * xq31 + 8 * yq31 == Fraction(628, 100) >= 6)
    check(3 * yq31 + 8 * xq31 == Fraction(593, 100) < 6)
    check(5 * yq31 + 6 * xq31 == Fraction(607, 100) >= 6)

    eps = Fraction(1, 100000)
    check(covers_splicing_one_dir(Fraction(14, 27) - eps, Fraction(16, 27) - eps, "sv91"))
    check(covers_splicing_one_dir(Fraction(32, 61) - eps, Fraction(36, 61) - eps, "zks_di6"))
    check(not covers_splicing_one_dir(Fraction(32, 61) - eps, Fraction(36, 61) - eps, "sv91"))
    check(covers_splicing_one_dir(Fraction(185, 352) - eps, Fraction(519, 880) - eps, "ks_all", th_ks))
    check(not covers_splicing_one_dir(Fraction(185, 352) - eps, Fraction(519, 880) - eps, "zks_di6"))
    check(not covers_splicing_both_dirs(Fraction(185, 352) + eps, (q1[1] + q2[1]) / 2, "ks_all", th_ks, require_c1=False))
    check(covers_splicing_one_dir(Fraction(6, 11) - eps, Fraction(6, 11) - eps, "ks_all", th_ks))
    check(not covers_splicing_both_dirs(Fraction(6, 11), Fraction(6, 11), "ks_all", th_ks, require_c1=False))
    check(covers_splicing_one_dir(Fraction(4, 7) - eps, Fraction(4, 7) - eps, "ks_all", Fraction(0)))
    check(not covers_splicing_both_dirs(Fraction(4, 7), Fraction(4, 7), "ks_all", Fraction(0), require_c1=False))

    # Input 6-phase threshold constants checked for ordering, two deficits, selected intersection
    # identities, and a bounded k=1..9 sampled interpolation grid (n4; analytic proof in REPORT.md)
    th1, th2, th3, th4, th5 = (
        Fraction(7, 61), Fraction(2, 19), Fraction(1, 11), Fraction(3, 34), Fraction(3, 40)
    )
    check(Fraction(0) < th5 < th4 < th3 < th2 < th_ks < th1 < Fraction(1, 4))
    check(th_ks - th3 == Fraction(13, 704) and th_ks - th5 == Fraction(11, 320))
    check((6 - 2 * th2) / 11 == p3[0] and 13 * p3[0] + 2 * p3[1] == 8)
    check(7 * p3[0] + 4 * p3[1] == 6 and 5 * p3[0] + 2 * p3[1] == 4 - 2 * th2)
    check(q2[0] + q2[1] - 1 == th_ks and 7 * c_sv89_pt[0] == 6 * c_sv89_pt[1])

    def lp_min_exp_sampled(u: Fraction, v: Fraction, m: Fraction, theta: Fraction) -> Fraction:
        h = u + v - 1
        delta = abs(u - v)
        L_e = m - delta
        if L_e < 0:
            return Fraction(-1)
        base = Fraction(3, 2) * m + Fraction(1, 2) * h - Fraction(1, 2) + Fraction(1, 2) * max(Fraction(0), Fraction(1, 2) - 2 * m)
        c1 = theta - Fraction(1, 2) * max(Fraction(0), Fraction(1, 2) - 2 * m)
        c2h = h
        knots = [(1 - Fraction(1, k), Fraction(1, 2 * k) * max(Fraction(0), k * L_e - 2 * m)) for k in range(1, 10)]
        best = Fraction(100)
        for e3, bcost in knots:
            rem = 1 - e3
            for e2h in (max(Fraction(0), rem - 1), min(Fraction(1, 2), rem)):
                e1 = rem - e2h
                val = base + c1 * e1 + c2h * e2h + bcost
                if val < best:
                    best = val
        return best

    # B9-T2-4 (Codex Q31): On x >= 24/47, slope m = x/2 >= 12/47 > 1/4 >= max(theta, h), incl. theta = 1/4.
    check(Fraction(24, 47) / 2 == Fraction(12, 47) > Fraction(1, 4))
    for th in (Fraction(1, 4), th1, th_ks, th2, th3, th4, th5, Fraction(0)):
        a_diag = max(Fraction(6, 11), (4 - 2 * th) / 7)
        check(a_diag / 2 >= Fraction(12, 47) > Fraction(1, 4) >= th)
        check(lp_min_exp_sampled(a_diag, a_diag, a_diag / 2, th) == 0)
    for ex, ey in [
        (x_ks + eps, (q1[1] + q2[1]) / 2),
        ((q2[0] + p3[0]) / 2, (q2[1] + p3[1]) / 2 + eps),
        ((p3[0] + Fraction(6, 11)) / 2, (p3[1] + Fraction(6, 11)) / 2 + eps),
        (Fraction(6, 11) + eps, Fraction(6, 11) + eps),
    ]:
        check(lp_min_exp_sampled(ex, ey, ex / 2, th_ks) > 0 and lp_min_exp_sampled(ey, ex, ey / 2, th_ks) > 0)

    # --- N2 & n5: Codex (.519,.521,.043) counterexample, h=0 tie witness, and (.54,.54) SK4 vs DI4 ---
    def hi_di4(h: Fraction) -> Fraction:
        return min((1 - 2 * h) / 3, (1 - 4 * h) / 2)

    def hi_di6(h: Fraction, delta: Fraction) -> Fraction:
        return min(
            (3 - 5 * h) / 9, (3 - 10 * h) / 6,
            (3 - 5 * h + 3 * delta) / 10, (3 - 10 * h + 6 * delta) / 8,
        )

    uc, vc, mc = Fraction(519, 1000), Fraction(521, 1000), Fraction(43, 1000)
    hc, dc = uc + vc - 1, abs(uc - vc)
    check(mc < hc + 3 * dc and hi_di4(hc) == Fraction(23, 75) and hi_di6(hc, dc) == Fraction(2806, 10000))
    check(hi_di6(hc, dc) < hi_di4(hc) and 5 * hc + 9 * dc == Fraction(218, 1000) < 1)

    u_t0, v_t0 = Fraction(2, 5), Fraction(3, 5)
    h_t0, d_t0 = u_t0 + v_t0 - 1, abs(u_t0 - v_t0)
    check(h_t0 == 0 and d_t0 == Fraction(1, 5) and 5 * h_t0 + 9 * d_t0 == Fraction(9, 5) > 1)
    check(hi_di4(h_t0) == Fraction(1, 3) and hi_di6(h_t0, d_t0) == Fraction(1, 3))
    for hi_i in range(0, 13):
        hs = Fraction(hi_i, 96)
        for di_i in range(0, 11):
            ds = Fraction(di_i, 40)
            lhs_strict = hi_di6(hs, ds) > hi_di4(hs)
            rhs_strict = (hs > 0) and (5 * hs + 9 * ds > 1)
            check(lhs_strict == rhs_strict, f"DI6 vs DI4 iff mismatch at h={hs}, d={ds}")

    # --- M8 & N2: Isolated SK4-only tests (UNMASKED by DI4!) ---
    u_sk, v_sk = Fraction(21, 40), Fraction(21, 40)
    m_sk = Fraction(1, 4)
    old_sk_lower = [interval_sk4_old_buggy(u_sk, v_sk)[0], interval_sk4_old_buggy(u_sk, v_sk)[2]]
    new_sk_ivs = interval_sk4_only(u_sk, v_sk)
    check(not any(lo < m_sk < hi for lo, hi in old_sk_lower), "old unreflected SK4 splits drop m=5h=1/4")
    check(new_sk_ivs[0] == (Fraction(1, 20), Fraction(19, 60)) and new_sk_ivs[0][0] < m_sk < new_sk_ivs[0][1])

    u_sk2, v_sk2 = Fraction(1, 2), Fraction(11, 20)
    old_merged = merge_intervals(interval_sk4_old_buggy(u_sk2, v_sk2))
    new_merged = merge_intervals(interval_sk4_only(u_sk2, v_sk2))
    check(old_merged == [(Fraction(1, 20), Fraction(1, 4)), (Fraction(1, 4), Fraction(9, 20))])
    check(not any(lo < m_sk < hi for lo, hi in old_merged))
    check(new_merged == [(Fraction(1, 20), Fraction(9, 20))] and new_merged[0][0] < m_sk < new_merged[0][1])

    # n5: At x = y = 54/100 (h = 2/25 = 0.08, midpoint 27/100 = 0.27):
    # SV-89 fails; BOTH SK4 (36/125 = 0.288) and DI4 (7/25 = 0.280) splice past 0.27 (0.288 > 0.280 > 0.27)!
    x54 = Fraction(27, 50)
    check(not covers_splicing_both_dirs(x54, x54, "sv89"))
    sv89_54 = intervals_repaired(x54, x54, "sv89")
    check(
        [sv89_54[0], sv89_54[2], sv89_54[4]]
        == [(Fraction(2, 25), Fraction(11, 50)), (Fraction(4, 25), Fraction(11, 50)), (Fraction(6, 25), Fraction(3, 10))]
    )
    sk4_54 = interval_sk4_only(x54, x54)
    sk4_end_54 = sk4_54[0][1]
    di4_end_54 = hi_di4(2 * x54 - 1)
    check(sk4_54[0] == (Fraction(2, 25), Fraction(36, 125)) and di4_end_54 == Fraction(7, 25))
    check(sk4_end_54 > di4_end_54 > x54 / 2, "0.288 > 0.280 > 0.27")
    check(covers_splicing_one_dir(x54, x54, "sv91"))

    n_chk = ASSERT_COUNT - c0
    summary = (
        f"[Suite 2 | {n_chk} checks] 5 affine polygons exact (norm full DI6={f_di6}, KS7/64={f_ks}, Ram0={f_ram}; "
        f"raw SV-89 dome={dome_sv89_raw}); M6 (263/500,279/500) rev-only OK; "
        f"N2/n5 (.4,.6) tie=1/3 & (.54,.54) SV-89 fails, both SK4(0.288) & DI4(0.280) splice > 0.27; M8 SK4 fix OK."
    )
    return n_chk, summary


# ---------------------------------------------------------------------------
# Suite 3: M5, N4 - Weight-8 s=11/10 Geometry, Fixed vs Limiting Cap & Cubic Tail
# ---------------------------------------------------------------------------

def suite3_weight8_m4_cap_and_cubic_endpoint() -> tuple[int, str]:
    c0 = ASSERT_COUNT
    for eps in (Fraction(0), Fraction(1, 1000), Fraction(1, 500), Fraction(1, 200), Fraction(1, 110)):
        s_top = Fraction(11, 10) - eps
        x_meet = (6 - 4 * s_top) / 3
        y_meet = s_top - x_meet
        area_tri = 2 * tri_area((x_meet, y_meet), (s_top / 2, s_top / 2), (Fraction(6, 11), Fraction(6, 11)))
        check(area_tri == Fraction(11, 6) * (max(Fraction(0), Fraction(1, 110) - eps) ** 2))
    check(Fraction(11, 6) * (Fraction(1, 110) ** 2) == Fraction(1, 6600))

    cx, cy = Fraction(13, 25), Fraction(13, 25)
    check(cx + cy < Fraction(11, 10) and min(cx, cy) < Fraction(8, 15) and abs(cx - cy) == 0)

    rho = Fraction(1, 10000)
    eta_w = Fraction(1, 20)
    fixed_cap = (2 - 4 * rho - 2 * eta_w) / 9
    check(fixed_cap == Fraction(1583, 7500) < Fraction(2, 9) < Fraction(11, 45))

    def m4_245_margin(x0_val: Fraction) -> Fraction:
        y_m = 1 - 2 * rho - x0_val
        return Fraction(2, 5) * (y_m - x0_val - eta_w) - x0_val

    x_fail = Fraction(215, 1000)
    check(
        x_fail < Fraction(2, 9)
        and x_fail - fixed_cap == Fraction(59, 15000) > 0
        and m4_245_margin(x_fail) == Fraction(-177, 25000) < 0
    )

    x0 = Fraction(2001, 10000)
    y_min = 1 - 2 * rho - x0
    m4_marg = m4_245_margin(x0)
    m4_lw = (y_min - x0) / 2 - x0
    check(y_min == Fraction(7997, 10000) < Fraction(4, 5))
    check(y_min - Fraction(1, 5) == Fraction(5997, 10000) > Fraction(1, 2))
    check(m4_marg == Fraction(987, 50000) > 0 and m4_lw == Fraction(997, 10000) > 0)
    check(x0 - Fraction(1, 5) == Fraction(1, 10000) > 0)

    def int_cubic_weight(e: Fraction) -> Fraction:
        return e ** 4 / 4 - Fraction(3, 5) * e ** 5 + e ** 6 / 2 - e ** 7 / 7

    check(int_cubic_weight(Fraction(1)) == Fraction(1, 140))
    for e_s in (Fraction(1, 10), Fraction(1, 100)):
        check(e_s ** 3 * (1 - e_s) ** 3 < e_s ** 3)
        val_strip = int_cubic_weight(e_s)
        check(0 < val_strip < e_s ** 4 / 4)

    eps_h = Fraction(1, 10000)
    x_right = Fraction(8, 15) - eps_h
    for idx in range(101):
        x = x0 + (x_right - x0) * Fraction(idx, 100)
        y = Fraction(11, 10) - x - eps_h
        check(covers_splicing_both_dirs(x, y, "sv91", require_c1=False))

    v1, v2, v3 = (Fraction(8, 15), Fraction(17, 30)), (Fraction(11, 20), Fraction(11, 20)), (Fraction(6, 11), Fraction(6, 11))
    th_ks = Fraction(7, 64)
    n_pts = 0
    for i in range(1, 11):
        for j in range(1, 12 - i):
            k = 12 - i - j
            if k <= 0:
                continue
            px = (i * v1[0] + j * v2[0] + k * v3[0]) / 12
            py = (i * v1[1] + j * v2[1] + k * v3[1]) / 12
            check(px + py - 1 < Fraction(1, 10) < th_ks)
            check(not covers_splicing_both_dirs(px, py, "ks_all", th_ks, require_c1=False))
            check(covers_splicing_one_dir(px, py, "ks_all", Fraction(0), require_c1=False))
            n_pts += 1
    check(n_pts == 55)

    for idx in range(101):
        x = x0 + (Fraction(11, 20) - x0) * Fraction(idx, 100)
        y = Fraction(11, 10) - x - eps_h
        check(covers_splicing_both_dirs(x, y, "ks_all", Fraction(0), require_c1=False))
        check(covers_splicing_both_dirs(x, y, "ks_all", Fraction(3, 40) - Fraction(1, 1000), require_c1=False))

    bx, by = Fraction(501, 1000), Fraction(601, 1000)
    check(2 * bx + 5 * by > 4 and not covers_splicing_both_dirs(bx, by, "ks_all", Fraction(0), require_c1=False))

    n_chk = ASSERT_COUNT - c0
    summary = (
        f"[Suite 3 | {n_chk} checks] s=11/10 gap=(11/6)(1/110-eps)_+^2; N4 fixed cap 1583/7500 < lim 2/9 "
        f"(0.215 fails by -177/25000; 0.2001 margins 987/50000 & 997/10000); M5 cubic int=1/140; "
        f"sampled SV-91 101/101, KS 55/55 open, Ram0 101/101 & hard corner OK."
    )
    return n_chk, summary


# ---------------------------------------------------------------------------
# Suite 4: N4 - Separate Upstream SV-91/verify.py:217 Test Audit & Grid Replay
# ---------------------------------------------------------------------------

def suite4_sv91_line217_audit() -> tuple[int, str]:
    c0 = ASSERT_COUNT
    x_new = Fraction(2, 11) + Fraction(1, 10000)
    short_circuited_ks = []
    for k in range(50):
        x = x_new + (Fraction(6, 11) - x_new) * Fraction(k, 50)
        y = Fraction(12, 11) - x - Fraction(1, 10000)
        if 2 * x + 5 * y < 4:
            short_circuited_ks.append(k)
        check(covers_splicing_both_dirs(x, y, "sv91", require_c1=False))

    check(short_circuited_ks == [42, 43, 44, 45, 46, 47, 48, 49] and len(short_circuited_ks) == 8)

    fx, fy = Fraction(55, 100), Fraction(55, 100)
    check(2 * fx + 5 * fy == Fraction(77, 20) < 4)
    check(not covers_splicing_both_dirs(fx, fy, "sv91", require_c1=False))

    bypass_201 = 0
    for k in range(201):
        x = x_new + (Fraction(6, 11) - x_new) * Fraction(k, 200)
        y = Fraction(12, 11) - x - Fraction(1, 10000)
        if 2 * x + 5 * y < 4:
            bypass_201 += 1
        check(covers_splicing_both_dirs(x, y, "sv91", require_c1=False))
    check(bypass_201 == 34)

    n_chk = ASSERT_COUNT - c0
    summary = (
        f"[Suite 4 | {n_chk} checks] Separate upstream SV-91/verify.py:217 audit: 8/50 bypass (k=42..49) "
        f"& (55/100,55/100) false positive reproduced; direct eager grid replay 50/50 + 201/201 OK."
    )
    return n_chk, summary


# ---------------------------------------------------------------------------
# Suite 5: M7, N3, n6, n7 - Honest Parity Boundary, Decimal N=30030 & Annulus Conservation
# ---------------------------------------------------------------------------

def suite5_honest_parity_and_regressions() -> tuple[int, str]:
    c0 = ASSERT_COUNT
    spf, is_prime, mu, lam, pmin, pmax, rad, sqf_divs = sieve_arith(30030)

    # 1. CATCH-W10-3-7 & N3: r=1/4 opposite-Liouville counterexample + elementary r=ceil(log N) bound
    for X in (40, 80, 160):
        pos_odds = [n for n in range(X, 6 * X + 1) if n % 2 == 1 and lam[n] == 1]
        neg_odds = [n for n in range(X, 6 * X + 1) if n % 2 == 1 and lam[n] == -1]
        check(len(pos_odds) >= X // 2 - 1 and len(neg_odds) >= X // 2 - 1)
        L_top = math.log(12 * X)
        mass_r14 = 0.0
        for m in pos_odds:
            xm = (math.log(pmin[m]) / L_top) ** 0.25 if m > 1 else 0.0
            for n in neg_odds:
                xn = (math.log(pmin[n]) / L_top) ** 0.25 if n > 1 else 0.0
                mass_r14 += 2.0 * xm * xn
        lb = 2.0 * len(pos_odds) * len(neg_odds) * ((math.log(3.0) / L_top) ** 0.5)
        check(mass_r14 >= lb - 1e-9 and mass_r14 > (X * X) / (2.0 * math.sqrt(L_top)))

    for N_el in (60, 210, 1000):
        r_el = math.ceil(math.log(N_el))
        L_el = math.log(N_el)
        a_wm_el = 0.0
        for m in range(1, N_el, 2):
            n = N_el - m
            nu = 1 - lam[m] * lam[n]
            if nu == 0:
                continue
            xm = (math.log(pmin[m]) / L_el) ** r_el if m > 1 else 0.0
            xn = (math.log(pmin[n]) / L_el) ** r_el if n > 1 else 0.0
            a_wm_el += nu * xm * xn
        check(a_wm_el <= 2.0 * N_el * (2.0 ** (-r_el)) + 1e-12)

    # 2. CATCH-W10-3-8: N=18, z=2 [I, I] ~= 17.588430974164382 > 0 vs w_- = 0
    N18, z18 = 18, 2

    def lam_vm18(k: int) -> float:
        if k < 2:
            return 0.0
        p = spf[k]
        t = k
        while t % p == 0:
            t //= p
        return math.log(p) if t == 1 else 0.0

    I18 = [0.0] * N18
    for n in range(1, N18):
        if math.gcd(n, N18) != 1:
            continue
        term1 = lam_vm18(n) if n <= z18 else 0.0
        term2 = sum(mu[d] * math.log(n // d) for d in divisors_of(n) if d <= z18)
        term3 = 0.0
        for d in divisors_of(n):
            if d <= z18:
                for k in divisors_of(n // d):
                    if k <= z18:
                        term3 += mu[d] * lam_vm18(k)
        I18[n] = term1 + term2 - term3
    ii_true = sum(I18[m] * I18[N18 - m] for m in range(1, N18))
    ii_wm = sum((1 - lam[m] * lam[N18 - m]) * I18[m] * I18[N18 - m] for m in range(1, N18))
    expected_ii = 2.0 * (math.log(5.0) * math.log(13.0) + math.log(7.0) * math.log(11.0))
    check(abs(ii_true - expected_ii) < 1e-12 and ii_wm == 0.0)

    # --- M7 & n6: Prime-pair counterexample (with Decimal check) & 26 distinct composite-n pairs / 52 evals ---
    def pair_components(N: int, r_pow: int, D: int, m: int, n: int, nu: float) -> tuple[float, float, float, float, float]:
        L = math.log(N)

        def fr_p(p: int) -> float:
            return ((math.log(p) / L) ** r_pow) if is_prime[p] else 0.0

        wm = sum(-md * fr_p(pm) for d, md, pm in sqf_divs[m] if 1 < d <= D)
        tm = sum(-md * fr_p(pm) for d, md, pm in sqf_divs[m] if d > D)
        wn = sum(-md * fr_p(pm) for d, md, pm in sqf_divs[n] if 1 < d <= D)
        tn = sum(-md * fr_p(pm) for d, md, pm in sqf_divs[n] if d > D)
        W_p = nu * wm * wn
        C_p = nu * (wm * tn + tm * wn)
        tt = nu * tm * tn
        pm_hi, pn_hi = pmax[m] > D, pmax[n] > D
        PP_p = tt if (pm_hi and pn_hi) else 0.0
        mix_p = tt if (pm_hi != pn_hi) else 0.0
        SS_p = tt if ((not pm_hi) and (not pn_hi)) else 0.0
        return W_p, C_p, PP_p, mix_p, SS_p

    # Codex M7 witness: N=18, r=2, Phi=1, nu=1, (p, n)=(11, 7), D1=5, D2=7 -> PP moves to C!
    comp_d5 = pair_components(18, 2, 5, 11, 7, 1.0)
    comp_d7 = pair_components(18, 2, 7, 11, 7, 1.0)
    expected_m7 = ((math.log(11.0) / math.log(18.0)) ** 2) * ((math.log(7.0) / math.log(18.0)) ** 2)
    with localcontext() as ctx:
        ctx.prec = 48
        expected_m7_dec = ((Decimal(11).ln() / Decimal(18).ln()) ** 2) * ((Decimal(7).ln() / Decimal(18).ln()) ** 2)
        check(f"{expected_m7_dec:.10f}" == "0.3119544385")
        check(abs(expected_m7 - float(expected_m7_dec)) < 1e-14)
    check(abs(comp_d5[2] - expected_m7) < 1e-14 and comp_d5[1] == 0.0 and comp_d5[3] == 0.0)
    check(abs(comp_d7[1] - expected_m7) < 1e-14 and comp_d7[2] == 0.0 and comp_d7[3] == 0.0)
    check(abs((comp_d7[1] + comp_d7[3]) - (comp_d5[1] + comp_d5[3]) - expected_m7) < 1e-14)

    # B9-T2-5 (Codex Q34): N=34, r=2, (p, n)=(13, 21), D1=6, D2=7 -> nontrivial C <-> mix transfer, zero net change!
    # Under unit weight (Phi=1, nu=1), C and mix shift individually by +-f(13)*f(7) ~= +-0.1611002859;
    # under w_- (lam(13)=-1, lam(21)=+1 => w_-=2), individual shifts are twice as large (+-2*f(13)*f(7)).
    c34_d6 = pair_components(34, 2, 6, 13, 21, 1.0)
    c34_d7 = pair_components(34, 2, 7, 13, 21, 1.0)
    shift_unit_34 = ((math.log(13.0) / math.log(34.0)) ** 2) * ((math.log(7.0) / math.log(34.0)) ** 2)
    target_34 = ((math.log(13.0) / math.log(34.0)) ** 2) * ((math.log(3.0) / math.log(34.0)) ** 2)
    check(abs(shift_unit_34 - 0.1611002858778472) < 1e-12)
    check(abs((c34_d7[1] - c34_d6[1]) - shift_unit_34) < 1e-14)
    check(abs((c34_d7[3] - c34_d6[3]) + shift_unit_34) < 1e-14)
    check(abs((c34_d6[1] + c34_d6[3]) - target_34) < 1e-14 and abs((c34_d7[1] + c34_d7[3]) - target_34) < 1e-14)
    wm_34_13_21 = 1 - lam[13] * lam[21]
    check(lam[13] == -1 and lam[21] == 1 and wm_34_13_21 == 2)
    c34_wm_d6 = pair_components(34, 2, 6, 13, 21, float(wm_34_13_21))
    c34_wm_d7 = pair_components(34, 2, 7, 13, 21, float(wm_34_13_21))
    check(abs((c34_wm_d7[1] - c34_wm_d6[1]) - 2.0 * shift_unit_34) < 1e-14)
    check(abs((c34_wm_d7[3] - c34_wm_d6[3]) + 2.0 * shift_unit_34) < 1e-14)
    check(abs((c34_wm_d6[1] + c34_wm_d6[3]) - 2.0 * target_34) < 1e-14)
    check(abs((c34_wm_d7[1] + c34_wm_d7[3]) - 2.0 * target_34) < 1e-14)

    # n6: Track distinct qualifying ordered pairs per N (1, 0, 0, 25 -> 26 distinct) and 52 pair-measure evals!
    distinct_pairs_by_N: dict[int, int] = {}
    pair_measure_evals = 0
    for N_a, D1_a, D2_a in [(34, 6, 7), (60, 8, 13), (210, 15, 31), (1000, 32, 80)]:
        check(D1_a >= math.isqrt(N_a) and D2_a > D1_a)
        L_a = math.log(N_a)
        n_distinct = 0
        for p in range(D2_a + 1, N_a):
            if not is_prime[p]:
                continue
            n = N_a - p
            if n < 2 or is_prime[n]:
                continue  # composite n hypothesis!
            if not (D1_a < pmax[n] <= D2_a):
                continue
            n_distinct += 1
            for nu in (1.0, float(1 - lam[p] * lam[n])):
                a1 = pair_components(N_a, 2, D1_a, p, n, nu)
                a2 = pair_components(N_a, 2, D2_a, p, n, nu)
                exact_fx = nu * ((math.log(p) / L_a) ** 2) * ((math.log(pmin[n]) / L_a) ** 2)
                check(abs((a1[1] + a1[3]) - exact_fx) < 1e-12)
                check(abs((a2[1] + a2[3]) - exact_fx) < 1e-12)
                pair_measure_evals += 1
        distinct_pairs_by_N[N_a] = n_distinct
    total_distinct_pairs = sum(distinct_pairs_by_N.values())
    check(distinct_pairs_by_N == {34: 1, 60: 0, 210: 0, 1000: 25})
    check(total_distinct_pairs == 26 and pair_measure_evals == 52)

    # 3. ASDA global zero-sum conservation + Psi_c identities on N in {60, 210, 1000} (r=2)
    thetas = (0.5, 0.6, 0.7, 0.8)
    cs = (1.0, -2.0, 1.5, -0.5)
    for N in (60, 210, 1000):
        L = math.log(N)
        fr = [((math.log(p) / L) ** 2) if is_prime[p] else 0.0 for p in range(N + 1)]
        Ds = [math.isqrt(N) if th == 0.5 else int(N ** th) for th in thetas]

        def psi_c(x: int) -> float:
            return sum(c for c, D in zip(cs, Ds) if D < x)

        stats = []
        for D in Ds:
            w = [0.0] * N
            t = [0.0] * N
            for n in range(1, N, 2):
                wn = tn = 0.0
                for d, md, pm in sqf_divs[n]:
                    if d == 1:
                        continue
                    val = -md * fr[pm]
                    if d <= D:
                        wn += val
                    else:
                        tn += val
                w[n], t[n] = wn, tn
            st = {}
            for mode in ("true", "w_minus"):
                A = W = C = T = TPP = Tmix = TSS = 0.0
                for m in range(1, N, 2):
                    n = N - m
                    nu = 1.0 if mode == "true" else float(1 - lam[m] * lam[n])
                    if nu == 0.0:
                        continue
                    A += nu * (w[m] + t[m]) * (w[n] + t[n])
                    W += nu * w[m] * w[n]
                    C += nu * (w[m] * t[n] + t[m] * w[n])
                    tt = nu * t[m] * t[n]
                    T += tt
                    pm_hi, pn_hi = pmax[m] > D, pmax[n] > D
                    if pm_hi and pn_hi:
                        TPP += tt
                    elif pm_hi or pn_hi:
                        Tmix += tt
                    else:
                        TSS += tt
                check(abs(A - (W + C + T)) < 1e-9 and abs(T - (TPP + Tmix + TSS)) < 1e-9)
                if mode == "w_minus":
                    check(abs(TPP) < 1e-12)
                st[mode] = (A, W, C, T, TPP, Tmix, TSS)
            stats.append(st)

        for mode in ("true", "w_minus"):
            lc_W = sum(c * stats[j][mode][1] for j, c in enumerate(cs))
            lc_C = sum(c * stats[j][mode][2] for j, c in enumerate(cs))
            lc_T = sum(c * stats[j][mode][3] for j, c in enumerate(cs))
            lc_PP = sum(c * stats[j][mode][4] for j, c in enumerate(cs))
            lc_mix = sum(c * stats[j][mode][5] for j, c in enumerate(cs))
            lc_SS = sum(c * stats[j][mode][6] for j, c in enumerate(cs))
            check(abs(lc_W + lc_C + lc_T) < 1e-9)
            alg_PP = alg_mix = alg_SS = 0.0
            for m in range(1, N, 2):
                n = N - m
                nu = 1.0 if mode == "true" else float(1 - lam[m] * lam[n])
                if nu == 0.0:
                    continue
                if is_prime[m] and is_prime[n]:
                    alg_PP += nu * psi_c(min(m, n)) * fr[m] * fr[n]
                elif is_prime[m] and not is_prime[n]:
                    pt = pmax[n]
                    if m > pt:
                        alg_mix += nu * fr[m] * sum(
                            -md * fr[dp] * (psi_c(min(m, d)) - psi_c(pt))
                            for d, md, dp in sqf_divs[n] if d > pt
                        )
                elif not is_prime[m] and is_prime[n]:
                    pt = pmax[m]
                    if n > pt:
                        alg_mix += nu * fr[n] * sum(
                            -md * fr[dp] * (psi_c(min(n, d)) - psi_c(pt))
                            for d, md, dp in sqf_divs[m] if d > pt
                        )
                else:
                    lt = max(pmax[m], pmax[n])
                    if rad[m] > lt and rad[n] > lt:
                        inner = 0.0
                        for d1, m1, p1 in sqf_divs[m]:
                            if d1 <= lt:
                                continue
                            for d2, m2, p2 in sqf_divs[n]:
                                if d2 <= lt:
                                    continue
                                wt = psi_c(min(d1, d2)) - psi_c(lt)
                                if wt != 0.0:
                                    inner += m1 * m2 * fr[p1] * fr[p2] * wt
                        alg_SS += nu * inner
            check(abs(alg_PP - lc_PP) < 1e-10 and abs(alg_mix - lc_mix) < 1e-10 and abs(alg_SS - lc_SS) < 1e-10)

    # --- N3 & n7: High-precision 48-digit Decimal + float cross-check at N = 30030, r = 12, D = 1362 ---
    N3, r3 = 30030, 12
    D3 = int(N3 ** 0.7)
    check(D3 == 1362)
    L3 = math.log(N3)
    fr3 = [((math.log(p) / L3) ** r3) if is_prime[p] else 0.0 for p in range(N3 + 1)]
    w3 = [0.0] * N3
    t3 = [0.0] * N3
    for n in range(1, N3, 2):
        wn = tn = 0.0
        for d, md, pm in sqf_divs[n]:
            if d == 1:
                continue
            val = -md * fr3[pm]
            if d <= D3:
                wn += val
            else:
                tn += val
        w3[n], t3[n] = wn, tn
    A3 = W3 = C3 = TPP3 = Tmix3 = TSS3 = 0.0
    for m in range(1, N3, 2):
        n = N3 - m
        nu = 1 - lam[m] * lam[n]
        if nu == 0:
            continue
        A3 += nu * (w3[m] + t3[m]) * (w3[n] + t3[n])
        W3 += nu * w3[m] * w3[n]
        C3 += nu * (w3[m] * t3[n] + t3[m] * w3[n])
        tt = nu * t3[m] * t3[n]
        if pmax[m] > D3 and pmax[n] > D3:
            TPP3 += tt
        elif pmax[m] > D3 or pmax[n] > D3:
            Tmix3 += tt
        else:
            TSS3 += tt
    c_plus_mix = C3 + Tmix3

    # High-precision 48-digit Decimal cross-check & explicit 10-place formatting check (n7)
    with localcontext() as ctx:
        ctx.prec = 48
        D0 = Decimal(0)
        L3_dec = Decimal(N3).ln()
        fr3_dec = [((Decimal(p).ln() / L3_dec) ** r3) if is_prime[p] else D0 for p in range(N3 + 1)]
        w3_dec = [D0] * N3
        t3_dec = [D0] * N3
        for n in range(1, N3, 2):
            wn_d = tn_d = D0
            for d, md, pm in sqf_divs[n]:
                if d == 1:
                    continue
                val_d = -md * fr3_dec[pm]
                if d <= D3:
                    wn_d += val_d
                else:
                    tn_d += val_d
            w3_dec[n], t3_dec[n] = wn_d, tn_d
        A3_d = W3_d = C3_d = TPP3_d = Tmix3_d = TSS3_d = D0
        for m in range(1, N3, 2):
            n = N3 - m
            if lam[m] == lam[n]:
                continue
            A3_d += 2 * (w3_dec[m] + t3_dec[m]) * (w3_dec[n] + t3_dec[n])
            W3_d += 2 * w3_dec[m] * w3_dec[n]
            C3_d += 2 * (w3_dec[m] * t3_dec[n] + t3_dec[m] * w3_dec[n])
            tt_d = 2 * t3_dec[m] * t3_dec[n]
            if pmax[m] > D3 and pmax[n] > D3:
                TPP3_d += tt_d
            elif pmax[m] > D3 or pmax[n] > D3:
                Tmix3_d += tt_d
            else:
                TSS3_d += tt_d
        cm_d = C3_d + Tmix3_d
        check(TPP3_d == D0 and abs(A3_d - (W3_d + C3_d + TPP3_d + Tmix3_d + TSS3_d)) < Decimal("1e-34"))
        check(f"{W3_d:.6f}" == "0.011375" and f"{TSS3_d:.6f}" == "0.005976" and f"{A3_d:.6f}" == "0.026434")
        check(f"{cm_d:.10f}" == "0.0090826207")
        check(abs(C3_d - Decimal("2.8540078446108523")) < Decimal("1e-15"))
        check(abs(Tmix3_d - Decimal("-2.8449252238988145")) < Decimal("1e-15"))
        check(abs(W3 - float(W3_d)) < 1e-12 and abs(C3 - float(C3_d)) < 1e-10)
        check(abs(Tmix3 - float(Tmix3_d)) < 1e-10 and abs(A3 - float(A3_d)) < 1e-12)
    check(f"{W3:.6f}" == "0.011375" and f"{TSS3:.6f}" == "0.005976" and f"{A3:.6f}" == "0.026434")
    check(f"{c_plus_mix:.10f}" == "0.0090826207" and TPP3 == 0.0)
    check(abs(A3 - (W3 + C3 + TPP3 + Tmix3 + TSS3)) < 1e-9)

    # 4. CATCH-W10-3-11: V9 [J, R] invariance (5,506 cells x 2 orientations, 288 GP pairs),
    #    W24 [I, xi] per-unordered-pair cancellation & Ramanujan D=floor(1000^{4/7})=51 w_- T_PP=0
    total_cells = 0
    total_gp = 0
    for N in (210, 1000, 2310, 10000):
        z = int(N ** (6 / 25))
        Lam = [0.0] * N
        for n in range(2, N):
            if math.gcd(n, N) != 1:
                continue
            p = spf[n]
            tmp = n
            while tmp % p == 0:
                tmp //= p
            if tmp == 1:
                Lam[n] = math.log(p)
        beta = [0.0] * N
        for d in range(z + 1, N):
            if Lam[d] > 0.0:
                for mult in range(d, N, d):
                    beta[mult] += Lam[d]
        J = [0.0] * N
        for a in range(z + 1, N):
            if mu[a] != 0 and math.gcd(a, N) == 1:
                ma = mu[a]
                for mult in range(a, N, a):
                    if math.gcd(mult, N) == 1:
                        J[mult] += ma * beta[mult // a]
        I_vec = [Lam[n] - J[n] for n in range(N)]

        gp_list = [
            (p, N - p) for p in range(2, N // 2)
            if is_prime[p] and is_prime[N - p] and math.gcd(p, N) == 1
        ]
        total_gp += len(gp_list)
        xi24_both = []
        xi25_both = []
        for orient in (0, 1):
            xi24 = [0.0] * N
            xi25 = [0.0] * N
            for p, q in gp_list:
                lp, lq = math.log(p), math.log(q)
                if orient == 0:
                    xi24[p], xi24[q] = +lp, -lq
                    xi25[p], xi25[q] = +lq, -lq
                else:
                    xi24[p], xi24[q] = -lp, +lq
                    xi25[p], xi25[q] = -lp, +lp
                t_pq = I_vec[p] * xi24[q]
                t_qp = I_vec[q] * xi24[p]
                check(abs(t_pq) > 0.0 and abs(t_pq + t_qp) < 1e-12)
            check(sum(abs(J[n] * xi24[N - n]) for n in range(1, N)) == 0.0)
            check(sum(abs(J[n] * xi25[N - n]) for n in range(1, N)) == 0.0)
            check(abs(sum(I_vec[n] * xi24[N - n] for n in range(1, N))) < 1e-11)
            xi24_both.append(xi24)
            xi25_both.append(xi25)

        for a in range(z + 1, N // (z + 1) + 1):
            if mu[a] == 0 or math.gcd(a, N) != 1:
                continue
            for b in range(z + 1, (N - 1) // a + 1):
                if beta[b] == 0.0 or math.gcd(b, N) != 1:
                    continue
                m = N - a * b
                for orient in (0, 1):
                    check(xi24_both[orient][m] == 0.0 and xi25_both[orient][m] == 0.0)
                total_cells += 1
    check(total_cells == 5506 and total_gp == 288)

    N_r = 1000
    D_r = int(N_r ** (4 / 7))
    check(D_r == 51)
    L_r = math.log(N_r)
    fr_r = [((math.log(p) / L_r) ** 2) if is_prime[p] else 0.0 for p in range(N_r + 1)]
    t_r = [0.0] * N_r
    for n in range(1, N_r, 2):
        t_r[n] = sum(-md * fr_r[pm] for d, md, pm in sqf_divs[n] if d > D_r)
    tpp_wm_r = sum(
        (1 - lam[m] * lam[N_r - m]) * t_r[m] * t_r[N_r - m]
        for m in range(1, N_r, 2)
        if pmax[m] > D_r and pmax[N_r - m] > D_r
    )
    check(tpp_wm_r == 0.0)

    n_chk = ASSERT_COUNT - c0
    summary = (
        f"[Suite 5 | {n_chk} checks (incl. 11012 V9 cell checks)] M7/n6 (11,7) delta~={expected_m7:.10f}, "
        f"{total_distinct_pairs} distinct composite-n pairs (1,0,0,25) / {pair_measure_evals} pair-measure evals exact; "
        f"N3/n7 Decimal+float N=30030 W~={W3:.6f}, SS~={TSS3:.6f}, A~={A3:.6f}, C+mix(10dp)={c_plus_mix:.10f}; "
        f"N=18 [I,I]~={ii_true:.4f} vs 0; V9 5506 cells OK."
    )
    return n_chk, summary


def main() -> None:
    t0 = time.perf_counter()
    counts = []
    for fn in (
        suite1_coprimality_gram_hecke_ledger_branches,
        suite2_polygons_orientation_and_endpoints,
        suite3_weight8_m4_cap_and_cubic_endpoint,
        suite4_sv91_line217_audit,
        suite5_honest_parity_and_regressions,
    ):
        n_chk, line = fn()
        counts.append(n_chk)
        print(line, flush=True)
    dt = time.perf_counter() - t0
    print(
        f"PASS: all 5 finite/rational verification suites completed "
        f"({ASSERT_COUNT} dynamic assertions: per-suite {counts} in {dt:.3f} s).",
        flush=True,
    )


if __name__ == "__main__":
    main()
