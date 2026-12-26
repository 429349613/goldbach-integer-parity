"""SV-88. Finite checks, conditional Chen arithmetic and numerical diagnostics.

The L6 distribution models, WZS/Lichtman transfers, K, L, J, and switching
gains are inputs. Testing a finite grid does not prove the corresponding
distribution theorem, a global optimum, or a binary Goldbach lower bound.
"""
from __future__ import annotations

from array import array
from fractions import Fraction as Q
import math
import sys
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

CERT = Path(__file__).resolve().parents[2] / "certificates" / "finite" / "chen"
GIBBS = run_path(str(CERT / "gibbs_repair.py"))
SV70_TWO_K = GIBBS["SV70_TWO_K"]

SCALE = 10 ** 14
L_GRID = 10 ** 9
SLACK_L = 500
GAMMA_E = 0.57721566490153286060651209008240243
E_GAMMA = math.exp(GAMMA_E)
THETA_KS = Q(7, 32)

# 8-point Gauss-Legendre nodes/weights on [-1, 1]
GL8_X = (
    -0.96028985649753623, -0.79666647741362674,
    -0.52553240991632899, -0.18343464249564980,
    0.18343464249564980, 0.52553240991632899,
    0.79666647741362674, 0.96028985649753623,
)
GL8_W = (
    0.10122853629037626, 0.22238103445337447,
    0.31370664587788729, 0.36268378337836198,
    0.36268378337836198, 0.31370664587788729,
    0.22238103445337447, 0.10122853629037626,
)


def cdiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def fmt_ub(q: Q, d: int = 7) -> str:
    p10 = 10 ** d
    val = cdiv(q.numerator * p10, q.denominator)
    assert Q(val, p10) >= q
    return f"{val // p10}.{val % p10:0{d}d}"


def fmt_lb(q: Q, d: int = 7) -> str:
    p10 = 10 ** d
    val = (q.numerator * p10) // q.denominator
    assert Q(val, p10) <= q
    return f"{val // p10}.{val % p10:0{d}d}"


_LOG2_CACHE: dict[int, tuple[Q, Q]] = {}


def log_bounds_q(val: Q, terms: int = 24) -> tuple[Q, Q]:
    """Exact rational enclosure for ln(val) (val > 0) via atanh series."""
    assert val > 0
    if val == 1:
        return Q(0), Q(0)
    if val < 1:
        lo, hi = log_bounds_q(Q(1) / val, terms)
        return -hi, -lo
    if val > 2:
        k = 0
        v = val
        while v > 2:
            v /= 2
            k += 1
        if terms not in _LOG2_CACHE:
            _LOG2_CACHE[terms] = log_bounds_q(Q(2), terms)
        l2_lo, l2_hi = _LOG2_CACHE[terms]
        r_lo, r_hi = log_bounds_q(v, terms)
        return k * l2_lo + r_lo, k * l2_hi + r_hi
    y = (val - 1) / (val + 1)
    y2 = y * y
    s = Q(0)
    yp = y
    for m in range(terms):
        s += yp / (2 * m + 1)
        yp *= y2
    rem = yp / ((2 * terms + 1) * (1 - y2))
    return 2 * s, 2 * (s + rem)


def exp_bounds_q(x: Q, terms: int = 24) -> tuple[Q, Q]:
    """Exact rational enclosure for exp(x) (x >= 0) via Taylor series."""
    assert x >= 0
    s = Q(1)
    term = Q(1)
    for k in range(1, terms + 1):
        term = term * x / k
        s += term
    # Remainder <= term * (x/(terms+1)) / (1 - x/(terms+2))
    nxt = term * x / (terms + 1)
    assert x < terms + 2
    rem = nxt / (1 - x / (terms + 2))
    return s, s + rem


def gl8_1d(fn, a: float, b: float, n: int = 1) -> float:
    h = (b - a) / n
    tot = 0.0
    for i in range(n):
        x0 = a + i * h
        mid = x0 + 0.5 * h
        half = 0.5 * h
        for gx, gw in zip(GL8_X, GL8_W):
            tot += gw * fn(mid + half * gx)
    return 0.5 * h * tot


def simp(fn, a: float, b: float, n: int = 200) -> float:
    assert n % 2 == 0 and n >= 2
    h = (b - a) / n
    s = fn(a) + fn(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * fn(a + i * h)
    return s * h / 3.0


def sieve_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize(n: int, spf: list[int]) -> list[tuple[int, int]]:
    res: list[tuple[int, int]] = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res.append((p, e))
    return res


def liouville(n: int, spf: list[int]) -> int:
    par = 0
    while n > 1:
        p = spf[n]
        while n % p == 0:
            n //= p
            par ^= 1
    return -1 if par else 1


# =============================================================================
# SUITE 1: L6 exponent model, elementary packing and parameter witnesses
# =============================================================================
def f_I2_L6(B: Q, mode: str) -> Q:
    if mode == "gen":
        return Q(7, 96) + Q(2, 3) * min(Q(7, 32), max(Q(0), Q(1, 2) - 2 * B))
    if mode == "sm":
        return Q(7, 32) * max(Q(0), Q(1) - Q(8, 3) * B)
    assert mode == "aa"
    return Q(7, 96)


def check_prop52_L6(u: Q, A: Q, B: Q, C: Q, mode: str) -> bool:
    if A < 0 or B < 0 or C < 0 or not (0 < u < Q(1, 2)):
        return False
    if B >= Q(1, 3):
        return False
    if not (A < u):
        return False
    if not (2 * u + B + 2 * C < 1):
        return False
    if not (u + A + 5 * B + 2 * C + f_I2_L6(B, mode) < 2):
        return False
    if not (3 * u + A + 5 * B + 4 * C < 3):
        return False
    if not (Q(3, 2) * u + B + C < 1):
        return False
    return True


def v_L6_ext(t: Q, mode: str) -> Q:
    if mode == "gen":
        flat = Q(329, 624) if t <= Q(295, 1248) else Q(0)
        cur = min((1 + t) / 2, Q(51, 64) - Q(5, 6) * t, Q(185, 192) - Q(3, 2) * t, Q(185, 96) - 5 * t)
        return max(Q(1, 2), flat, cur)
    if mode == "sm":
        flat = Q(287, 540) if t <= Q(253, 1080) else Q(0)
        cur = min((1 + t) / 2, Q(57, 64) - Q(29, 24) * t, Q(57, 32) - Q(53, 12) * t)
        return max(Q(1, 2), flat, cur)
    assert mode == "aa"
    flat = Q(329, 624) if t <= Q(295, 1248) else Q(0)
    cur = min((1 + t) / 2, Q(185, 192) - Q(3, 2) * t, Q(185, 96) - 5 * t)
    return max(Q(1, 2), flat, cur)


def suite1_prop61_l6_and_transfer() -> None:
    print("[Suite 1] L6 exponent curves and finite support checks")
    # Input model. Its peaks exceed the T<3/5 cap in WZS v1, Section 3.3.
    peaks = {
        "gen": (Q(313, 512), Q(57, 256)),
        "sm": (Q(403, 656), Q(75, 328)),
        "aa": (Q(473, 768), Q(89, 384)),
    }
    for mode, (pk, t_pk) in peaks.items():
        assert v_L6_ext(t_pk, mode) == pk > Q(3, 5)
        # Check four u-values and retain the strict inequalities.
        eps = Q(1, 100000)
        v = pk - 2 * eps
        for u in (Q(1, 12), Q(1, 6), Q(1, 4), Q(1, 3)):
            A = min(u - eps, v - t_pk)
            C = v - t_pk - A
            assert check_prop52_L6(u, A, t_pk, C, mode)

    # 1B. Exact Prop 6.1-L6-ext domain cutoffs, t=1/4, v=2t kinks, & unmarked 2wf
    assert v_L6_ext(Q(137, 480), "gen") == Q(1, 2) and v_L6_ext(Q(137, 480) - Q(1, 10000), "gen") > Q(1, 2)
    assert v_L6_ext(Q(123, 424), "sm") == Q(1, 2) and Q(123, 424) > Q(29, 100)
    assert v_L6_ext(Q(137, 480), "aa") == Q(1, 2)
    assert v_L6_ext(Q(1, 4), "gen") == Q(113, 192)
    assert v_L6_ext(Q(1, 4), "sm") == Q(113, 192)
    assert v_L6_ext(Q(1, 4), "aa") == Q(113, 192)
    assert v_L6_ext(Q(185, 672), "gen") == Q(185, 336)  # v = 2t kink
    assert v_L6_ext(Q(171, 616), "sm") == Q(171, 308)   # v = 2t kink

    # Unmarked 2wf peaks & exact KS excess ratio: KS 2wf = 105/208, excess = 1/208
    v2_gen = v_L6_ext(Q(0), "gen")
    v2_sm = v_L6_ext(Q(0), "sm")
    assert v2_gen == Q(329, 624) and v2_sm == Q(287, 540) > Q(53, 100)
    assert (v2_gen - Q(1, 2)) / (Q(105, 208) - Q(1, 2)) == Q(17, 3)
    assert (v2_gen - Q(1, 2)) / (Q(7, 13) - Q(1, 2)) == Q(17, 24)
    assert (v2_sm - Q(1, 2)) / (Q(7, 13) - Q(1, 2)) == Q(221, 270)

    # 1C. Pointwise parameter tests. These do not prove analytic admissibility.
    eps = Q(1, 100000)
    assert not check_prop52_L6(Q(22, 100), Q(22, 100) - eps, Q(329, 624) - Q(22, 100), Q(0), "gen")
    assert check_prop52_L6(Q(295, 1248) + eps, Q(295, 1248), Q(329, 624) - Q(295, 1248) - eps, Q(0), "gen")
    assert check_prop52_L6(Q(253, 1080) + eps, Q(253, 1080), Q(287, 540) - Q(253, 1080) - eps, Q(0), "sm")

    # Dynamic divisor selection on (0.12, 0.44, 0.44) at t = 0.02, v = 329/624
    # Static u = 0.12 fails both Slot 1 and Slot 2; dynamic n = p_2 (u = 0.44) succeeds in Slot 1!
    t_test = Q(2, 100)
    v_test = Q(329, 624) - eps
    assert not check_prop52_L6(Q(12, 100), Q(12, 100) - eps, v_test - Q(12, 100) + eps, Q(0), "gen")
    assert not check_prop52_L6(Q(12, 100), Q(12, 100) - eps, t_test, v_test - t_test - Q(12, 100) + eps, "gen")
    assert check_prop52_L6(Q(44, 100), Q(44, 100) - eps, v_test - Q(44, 100) + eps, Q(0), "gen")

    # Rank k=2 Double HB K=13 (Gen/Sm) & K=14 (AA) threshold checks: 1/K < 1 - 3/2 * peak
    assert Q(1, 13) < 1 - Q(3, 2) * Q(313, 512) == Q(85, 1024)
    assert Q(1, 13) < 1 - Q(3, 2) * Q(403, 656) == Q(103, 1312)
    assert Q(1, 14) < 1 - Q(3, 2) * Q(473, 768) == Q(39, 512)
    assert not (Q(1, 12) < Q(85, 1024))  # K=12 fails at 313/512!

    # 1D. Sharpened mixed-smooth cutoff p^e >= N^{1/M^2} (Defect A-1 / CATCH-NEW-1)
    # Exact exponent model. No claim about a particular integer factorization.
    def greedy_pack_overshoot(atoms: list[Q], M: int, R: Q) -> Q:
        m2 = int((2 * R - 1) * M)
        bins = [Q(0)] * M
        for w in sorted(atoms, reverse=True):
            idx = min(range(M), key=bins.__getitem__)
            bins[idx] += w
        bins.sort(reverse=True)
        total = sum(atoms)
        top_m2 = sum(bins[:m2])
        # Effective exponent 2*sum(top m2) + sum(rest) = total + top_m2 vs target 2*R*total
        return (total + top_m2) - 2 * R * total

    # Old cutoff N^{1/M} (M=10, R=3/4): 15 equal atoms of 1/15 (< 1/10, so none in N_big)
    # pack as 5 bins of 2/15 + 5 bins of 1/15 -> top m2=5 bins give 10/15 = 2/3,
    # total + top_m2 = 5/3 vs target 3/2 => CONSTANT +1/6 overshoot!
    old_atoms = [Q(1, 15)] * 15
    assert greedy_pack_overshoot(old_atoms, 10, Q(3, 4)) == Q(1, 6)
    # Sharpened cutoff N^{1/M^2}: 200 small atoms (< 1/M^2 = 1/144) with M = 12, R = 3/4
    M_s = 12
    small_atoms = [Q("0.0049")] * 100 + [Q("0.0051")] * 100
    ov = greedy_pack_overshoot(small_atoms, M_s, Q(3, 4))
    assert ov <= Q(1, 4 * M_s)  # range <= 1/M^2, top-half excess <= 1/(4M)

    # Separate two modeled regimes inside B<1/3. The old 55/128 comparison
    # evaluated f only, outside the domain of the four-variable predicate.
    assert not check_prop52_L6(Q(1, 4), Q(0), Q(55, 128), Q(0), "sm")
    u, A, B, C = Q(23, 100), Q(43, 200), Q(3, 10), Q(0)
    assert f_I2_L6(B, "sm") == Q(7, 160) < Q(7, 96) == f_I2_L6(B, "aa")
    assert check_prop52_L6(u, A, B, C, "sm")
    assert not check_prop52_L6(u, A, B, C, "aa")
    print("  Exponent checks: 2wf=329/624 and 287/540; B=3/10 distinguishes the two predicates.")


# =============================================================================
# SUITE 2: Directed-Rounding Sieve Grids, RHO=1/5 tail_q, WZS 15,503 Vectors,
#          and arithmetic using supplied K, L and J values
# =============================================================================
def build_sieve_grids(DEN: int = 400, MAX_S: int = 14):
    DH = 2 * DEN
    N_g = MAX_S * DH
    bF_lo = array("q", [SCALE]) * (N_g + 1)
    bF_hi = array("q", [SCALE]) * (N_g + 1)
    bf_lo = array("q", [0]) * (N_g + 1)
    bf_hi = array("q", [0]) * (N_g + 1)
    F_lo = array("q", [SCALE]) * (N_g + 1)
    F_hi = array("q", [SCALE]) * (N_g + 1)
    f_lo = array("q", [0]) * (N_g + 1)
    f_hi = array("q", [0]) * (N_g + 1)

    for k in range(DH + 1, 3 * DH + 1):
        F_lo[k] = (SCALE * DH) // k
        F_hi[k] = cdiv(SCALE * DH, k)
    for k in range(2 * DH + 1, 4 * DH + 1):
        lo, hi = log_bounds_q(Q(k - DH, DH), terms=16)
        bf_lo[k] = (lo.numerator * SCALE) // lo.denominator
        bf_hi[k] = cdiv(hi.numerator * SCALE, hi.denominator)
        f_lo[k] = (bf_lo[k] * DH) // k
        f_hi[k] = cdiv(bf_hi[k] * DH, k)

    # Exact 64-subinterval seed repair for bF[3*DH+1] & bf[4*DH+1] (Bug #2-1 closed!)
    Mseed = 64
    HM = DH * Mseed
    s0_lo = s0_hi = 0
    bF_sub_lo = []
    bF_sub_hi = []
    for m in range(Mseed):
        bF_sub_lo.append(SCALE + s0_lo)
        qa, qb, qm = Q(2 * HM + m, HM), Q(2 * HM + m + 1, HM), Q(4 * HM + 2 * m + 1, 2 * HM)
        la, _ = log_bounds_q(qa - 1, terms=14)
        lb, _ = log_bounds_q(qb - 1, terms=14)
        _, hm = log_bounds_q(qm - 1, terms=14)
        fl0 = (la / qa + lb / qb) / (2 * HM)
        fh0 = (hm / qm) / HM
        s0_lo += (fl0.numerator * SCALE) // fl0.denominator
        s0_hi += cdiv(fh0.numerator * SCALE, fh0.denominator)
        bF_sub_hi.append(SCALE + s0_hi)
    bF_lo[3 * DH + 1] = SCALE + s0_lo
    bF_hi[3 * DH + 1] = SCALE + s0_hi
    F_lo[3 * DH + 1] = (bF_lo[3 * DH + 1] * DH) // (3 * DH + 1)
    F_hi[3 * DH + 1] = cdiv(bF_hi[3 * DH + 1] * DH, 3 * DH + 1)

    s1_lo = s1_hi = 0
    for m in range(Mseed):
        qa1, qb1, qm1 = Q(3 * HM + m, HM), Q(3 * HM + m + 1, HM), Q(6 * HM + 2 * m + 1, 2 * HM)
        fl1 = Q(bF_sub_lo[m], SCALE) * (Q(1) / qm1) / HM
        fh1 = Q(bF_sub_hi[m], SCALE) * (Q(1) / qa1 + Q(1) / qb1) / (2 * HM)
        s1_lo += (fl1.numerator * SCALE) // fl1.denominator
        s1_hi += cdiv(fh1.numerator * SCALE, fh1.denominator)
    bf_lo[4 * DH + 1] = bf_lo[4 * DH] + s1_lo
    bf_hi[4 * DH + 1] = bf_hi[4 * DH] + s1_hi
    f_lo[4 * DH + 1] = (bf_lo[4 * DH + 1] * DH) // (4 * DH + 1)
    f_hi[4 * DH + 1] = cdiv(bf_hi[4 * DH + 1] * DH, 4 * DH + 1)

    for i in range(3 * DH + 2, N_g + 1):
        ja, jm, jb = i - 2 - DH, i - 1 - DH, i - DH
        bF_lo[i] = bF_lo[i - 2] + (f_lo[ja] + f_lo[jb]) // (2 * DEN)
        bF_hi[i] = bF_hi[i - 2] + cdiv(f_hi[jm], DEN)
        F_lo[i] = (bF_lo[i] * DH) // i
        F_hi[i] = cdiv(bF_hi[i] * DH, i)
        if i >= 4 * DH + 2:
            bf_lo[i] = bf_lo[i - 2] + F_lo[jm] // DEN
            bf_hi[i] = bf_hi[i - 2] + cdiv(F_hi[ja] + F_hi[jb], 2 * DEN)
            f_lo[i] = (bf_lo[i] * DH) // i
            f_hi[i] = cdiv(bf_hi[i] * DH, i)

    return DH, N_g, bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi


def eulerian_table(nmax: int = 12) -> list[list[int]]:
    E = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    E[0][0] = 1
    for n in range(1, nmax + 1):
        E[n][0] = 1
        for k in range(1, n):
            E[n][k] = (n - k) * E[n - 1][k - 1] + (k + 1) * E[n - 1][k]
    return E


def suite2_grids_tailq_wzs_and_chen() -> tuple:
    print("[Suite 2] Sieve grid, tail estimates, finite WZS vectors and given Chen inputs")
    grids = build_sieve_grids(DEN=1000, MAX_S=14)
    DH, N_g, bF_lo, bF_hi, bf_lo, bf_hi, F_lo, F_hi, f_lo, f_hi = grids

    # 2A. Grid checks, seed width and sampled s^2*D(s) monotonicity.
    lim_norm = int(round(SCALE / (2.0 * E_GAMMA)))
    assert f_lo[N_g] < lim_norm < F_hi[N_g]
    for i in range(DH, N_g + 1):
        assert F_lo[i] <= F_hi[i] and f_lo[i] <= f_hi[i]
    # Numerical GL8 cross-check of the rational 64-cell seed.
    # Exact bf(4 + 1/DH) = ln(3) + int_3^{3+1/DH} bF(u)/u du, where bF(u) = 1 + int_2^{u-1} ln(t-1)/t dt
    h_step = 1.0 / DH
    def bF_sample(u: float) -> float:
        return 1.0 + gl8_1d(lambda t: math.log(t - 1.0) / t, 2.0, u - 1.0, n=4)
    bf_sample = math.log(3.0) + gl8_1d(lambda u: bF_sample(u) / u, 3.0, 3.0 + h_step, n=4)
    assert bf_lo[4 * DH + 1] / SCALE < bf_sample < bf_hi[4 * DH + 1] / SCALE
    seed_w = (bf_hi[4 * DH + 1] - bf_lo[4 * DH + 1]) / SCALE
    assert Q(bf_hi[4 * DH + 1] - bf_lo[4 * DH + 1], SCALE) < Q(1, 10**12)
    # Independent control of the part missed by integrating only 1/u.
    # bf(4+h) - ln(3+h) = integral_0^h integral_0^t
    # ln(1+y)/((2+y)(3+t)) dy dt. Use y/(1+h) <= ln(1+y) <= y.
    h = Q(1, DH)
    lbase, hbase = log_bounds_q(3 + h)
    excess_lo = h**3 / (6 * (1+h) * (2+h) * (3+h))
    excess_hi = h**3 / 36
    seed_lo, seed_hi = (Q(arr[4 * DH + 1], SCALE) for arr in (bf_lo, bf_hi))
    assert hbase < seed_lo < lbase + excess_lo <= hbase + excess_hi < seed_hi
    print(f"  bf seed endpoints in units 1/{SCALE}: {seed_lo*SCALE}, {seed_hi*SCALE}")

    # Check D(s)<D(s-1) at 36 sampled tenths from 4 through 7.5.
    for s10 in range(40, 76):
        idx = (s10 * DH) // 10
        assert (F_hi[idx] - f_lo[idx]) < (F_lo[idx - DH] - f_hi[idx - DH])

    # Reject every query past the final node. Flooring the index alone
    # would silently accept s just above the grid maximum.
    def F_hi_r(num: int, den: int) -> int:
        if num <= 0 or den <= 0 or num * DH > N_g * den:
            raise ValueError("sieve parameter outside the table")
        if num <= 3 * den:
            return cdiv(SCALE * den, num)
        return F_hi[(num * DH) // den]

    assert F_hi_r(1, 2) == 2 * SCALE
    assert F_hi_r(3, 1) == cdiv(SCALE, 3)
    for j in range(DH, N_g + 1):
        assert F_hi_r(j, DH) == F_hi[j]
    for num, den in [(0, 1), (1, 0), (2 * N_g + 1, 2 * DH), (15, 1)]:
        try:
            F_hi_r(num, den)
        except ValueError:
            continue
        raise AssertionError("out-of-range query was not rejected")

    # 2B. RHO = 1/5 tail_q soundness (#64 exact 2-region split & #70 sharp corner BV mass)
    H1_Q = Q(1, 100)
    RHO = Q(1, 5)
    SL_Q = Q(SLACK_L, L_GRID)
    c0_A = Q(1, 2) - Q(3, 10) - H1_Q - SL_Q
    c0_B = Q(1, 2) - 2 * RHO - H1_Q - SL_Q
    assert c0_A / H1_Q > 10 and c0_B / H1_Q > Q(89, 10)
    D10_hi = Q(F_hi[10 * DH] - f_lo[10 * DH], SCALE)
    D89_hi = Q(F_hi[(89 * DH) // 10] - f_lo[(89 * DH) // 10], SCALE)
    _, l20_hi = log_bounds_q(Q(20))
    _, l43_hi = log_bounds_q(Q(4, 3))
    _, l2_hi = log_bounds_q(Q(2))
    I_A = (200 * D10_hi * H1_Q / (c0_A * c0_A)) * (l20_hi * l20_hi + 2 * l20_hi + 2)
    I_B = 4 * (Q(89, 10) ** 2 * D89_hi * H1_Q / (c0_B * c0_B)) * l43_hi * l2_hi
    tail_q_2reg = I_A + I_B
    assert I_A < Q("7.5835e-6") and I_B < Q("1.0078e-6")
    assert tail_q_2reg < Q("8.5912e-6")

    # #70 sharp corner T_B = {x + 4y > 1 - 2*SL, y <= x <= 1/5}:
    # Exact triangle vertices (1/5, 1/5), (1/5, 1/5 - SL/2), (1/5 - 2*SL/5, 1/5 - 2*SL/5)
    # => exact Euclidean area = (1/2)*(SL/2)*(2*SL/5) = SL^2 / 10, x,y >= 0.19999975!
    tri_log_area = SL_Q**2 / (10 * (RHO - SL_Q / 2)**2)
    assert RHO - SL_Q / 2 == Q("0.19999975")
    corner_bv_ub = 4 * D89_hi * Q(89, 10)**2 * H1_Q * tri_log_area / c0_B**2
    assert corner_bv_ub < Q("1.32e-17")

    # Exact cdiv(..., 3) vs // 3 check
    assert cdiv(10, 3) == 4 and 10 // 3 == 3

    # 2C. Exhaustive WZS Lemma 5.1 identity check across ALL 15,503 occupancy vectors (1 <= Omega <= 15)
    # WZS v1, (5.2) and Lemma 5.1. Evaluate the stated weight and its
    # algebraic expansion for every vector, including boxes with no large factor.
    def wzs_weight(v: tuple[int, int, int, int, int]) -> int:
        v1, v2, v3, v4, _ = v
        r, d, s, t = v1, v1 + v2, v1 + v2 + v3, v1 + v2 + v3 + v4
        return 6 + (1 if r == 0 else 0) - 2 * t - d - s + r * (d + s - r - 1) + (d - r) * (d - r - 1) // 2

    # Enumerate ALL 5-tuples with 1 <= sum(v) <= 15 (C(15+5, 5) - 1 = 15,503 vectors!)
    vec_count = 0
    for om in range(1, 16):
        for v1 in range(om + 1):
            for v2 in range(om - v1 + 1):
                for v3 in range(om - v1 - v2 + 1):
                    for v4 in range(om - v1 - v2 - v3 + 1):
                        v5 = om - v1 - v2 - v3 - v4
                        vec_count += 1
                        w = wzs_weight((v1, v2, v3, v4, v5))
                        expanded = (6 + int(v1 == 0) - 4 * (v1 + v2) - 3 * v3 - 2 * v4
                                    + v1 * (v1 - 1) + 2 * v1 * v2 + v1 * v3 + math.comb(v2, 2))
                        assert w == expanded
                        if om == 1 and v5 == 1:
                            assert w == 7
                        elif om == 2 and v5 == 1:
                            expected = 7 - (5 * v1 + 4 * v2 + 3 * v3 + 2 * v4)
                            assert w == expected
                        elif om == 2 and v5 == 2:
                            assert w == 7
                        # For any Omega >= 3, W - max(W, 0)*1_{Omega>=3} <= 0 identically (exact Chen identity)
                        err_term = max(w, 0) if om >= 3 else 0
                        assert w - err_term <= 7 * int(om <= 2)
    assert vec_count == 15503

    # 2D. Conditional arithmetic only. The upstream K, L, J grids are absent.
    print("  WZS units: H_N=C_0 D_N N/log^2(N), U_full=2H_N, U_I=2|I|H_N/N.")
    l53_lo, l53_hi = log_bounds_q(Q(53, 47))
    # Six-mark inputs give a box coefficient below 0.800, in units of H_N.
    twoK_70_gen = Q(66408203, 10 ** 7)
    twoK_70_sm = Q(66294367, 10 ** 7)
    twoK_70_aa = Q(66190132, 10 ** 7)
    assert fmt_ub(twoK_70_gen * l53_hi, 6) == "0.797857" and twoK_70_gen * l53_hi < Q(4, 5)
    assert fmt_ub(twoK_70_sm * l53_hi, 6) == "0.796490"
    assert fmt_ub(twoK_70_aa * l53_hi, 6) == "0.795237"

    # Evaluate the three supplied peak expressions and their box coefficients.
    sel_gen = Q(2048, 313)
    sel_sm = Q(2624, 403)
    sel_aa = Q(3072, 473)
    assert fmt_lb(sel_gen, 6) == "6.543130"
    assert fmt_lb(sel_gen * l53_lo, 6) == "0.786119"
    assert sel_gen * l53_lo > Q(697, 1000)
    assert fmt_lb(sel_sm * l53_lo, 6) == "0.782279"
    assert fmt_lb(sel_aa * l53_lo, 6) == "0.780303"

    # Opt-D12 uses four-mark K inputs, not the six-mark K above.
    J_64 = Q(4354104149, 10 ** 10)
    D64_gen = Q(522014902, 10 ** 8) - Q(66470713, 10 ** 7) * J_64
    D64_sm = Q(524150358, 10 ** 8) - Q(66387854, 10 ** 7) * J_64
    D64_aa = Q(523007188, 10 ** 8) - Q(66289107, 10 ** 7) * J_64
    assert fmt_lb(D64_gen, 6) == "2.325944"
    assert fmt_lb(D64_sm, 6) == "2.350907"
    assert fmt_lb(D64_aa, 6) == "2.343775"
    for value, K2, c, box in [
        (D64_gen, Q("6.6470713"), Q("0.704745"), "0.798608"),
        (D64_sm, Q("6.6387854"), Q("0.701793"), "0.797613"),
        (D64_aa, Q("6.6289107"), Q("0.702178"), "0.796426"),
    ]:
        _, log_hi = log_bounds_q(1 / c)
        assert value > K2 * log_hi
        assert fmt_ub(K2 * l53_hi, 6) == box
    # The High-L entry treats L=5.62746704 as a supplied lower bound.
    D64_hiL = Q(562746704, 10 ** 8) - Q(66470713, 10 ** 7) * Q(5097055941, 10 ** 10)
    assert fmt_lb(D64_hiL, 6) == "2.239417"

    # Geometric cutoff only. This does not generate an L6-Opt integral.
    assert 11 * Q(9, 100) < 1 < 12 * Q(9, 100)
    print(f"  Grid width={seed_w:.2e}, tail<8.5912e-6, corner<{1.32e-17:.2e}, "
          "15503 weight vectors. Conditional Opt-D12 coefficient floors in units of H_N: "
          f"{fmt_lb(D64_gen, 6)}/{fmt_lb(D64_sm, 6)}/{fmt_lb(D64_aa, 6)}.")
    return grids


# =============================================================================
# SUITE 3: 153/256 Disjoint Inner-Box Zero-Switching, Track S, & SV-62 (#56)
# =============================================================================
def suite3_zero_switch_and_sv62() -> None:
    print("[Suite 3] One-dimensional grid, conditional Track S and SV-62 arithmetic")
    # 3A. Verify M = 192 disjoint inner-box geometry [ehi[i], elo[i+1]] has 0 overlaps & 0 crossings
    M = 192
    # Exact lower/upper integer endpoints of each geometric node:
    # x_i^M = (1/100)^(M-i) * (1/6)^i. Check the rational enclosure
    # by integral powers rather than trusting floating logarithms.
    base = L_GRID**M
    elo, ehi = [], []
    for i in range(M + 1):
        denom = 100**(M-i) * 6**i
        lo, hi = 0, L_GRID
        while hi > lo + 1:
            mid = (lo + hi) // 2
            if mid**M * denom <= base:
                lo = mid
            else:
                hi = mid
        elo.append(lo)
        ehi.append(lo if lo**M * denom == base else hi)
        assert elo[i]**M * denom <= base <= ehi[i]**M * denom
    inner_boxes = 0
    for i in range(M):
        il, ih = ehi[i], elo[i + 1]
        assert il < ih  # non-degenerate inner interval
        if i > 0:
            assert elo[i] <= ehi[i] and ehi[i - 1] < elo[i] <= il  # strictly disjoint!
        inner_boxes += 1
    assert inner_boxes == M

    # 3B. Three sample checks of the primitive and convexity in A.
    def Iz_plus_primitive(A: float, z0: float, z1: float) -> float:
        # int_{z0}^{z1} max(0, 2/(A-z) - 1/z) dz/z; positive iff z > A/3
        zs = A / 3.0
        lo = max(z0, zs)
        if lo >= z1:
            return 0.0
        # Exact antiderivative of (2/(A-z) - 1/z)/z = (2/A)*(1/z + 1/(A-z)) - 1/z^2:
        # F(z) = (2/A)*ln(z/(A-z)) + 1/z
        def anti(z: float) -> float:
            return (2.0 / A) * math.log(z / (A - z)) + 1.0 / z
        return anti(z1) - anti(lo)

    for Ac in (0.37, 0.41, 0.43):  # non-div-by-3 values
        z0, z1 = 0.08, 0.165
        val_an = Iz_plus_primitive(Ac, z0, z1)
        val_gl = gl8_1d(lambda z: max(0.0, 2.0 / (Ac - z) - 1.0 / z) / z, max(z0, Ac / 3.0), z1, n=4)
        assert abs(val_an - val_gl) < 1e-12
        # Verify convexity in A: I(A-h) + I(A+h) >= 2*I(A)
        h = 0.005
        assert Iz_plus_primitive(Ac - h, z0, z1) + Iz_plus_primitive(Ac + h, z0, z1) >= 2.0 * val_an - 1e-14

    # 3C. The starting upper bound and improvements are supplied inputs.
    twoK_4C = SV70_TWO_K - Q(74230, 10 ** 7)
    twoK_all = SV70_TWO_K - Q(35655, 10 ** 7)
    twoK_s42 = twoK_all - Q(2838, 10 ** 7)
    twoK_s47 = twoK_all - Q(6503, 10 ** 7)
    assert twoK_4C == Q("6.74991742") and fmt_ub(twoK_4C, 7) == "6.7499175"
    assert twoK_all == Q("6.75377492") and fmt_ub(twoK_all, 7) == "6.7537750"
    assert fmt_ub(twoK_4C / 2, 7) == "3.3749588"
    assert fmt_ub(twoK_all / 2, 7) == "3.3768875"
    assert twoK_s42 == Q("6.75349112") and fmt_ub(twoK_s42, 7) == "6.7534912"
    assert twoK_s47 == Q("6.75312462") and fmt_ub(twoK_s47, 7) == "6.7531247"
    l53_lo, l53_hi = log_bounds_q(Q(53, 47))
    assert fmt_ub(twoK_s47 * l53_hi, 7) == "0.8113496"
    assert fmt_ub(twoK_s47 * l53_hi, 6) == "0.811350"
    assert twoK_s47 * l53_lo > Q("0.8113495")

    # Exact piecewise b_0^* <= 0.3963403 (K_all on [b_0^*, 0.42], K_42 on [0.42, 0.50])
    K_all_q = twoK_all / 2
    K_42_q = twoK_s42 / 2
    _, l2921_hi = log_bounds_q(Q(29, 21))
    l2921_hi_c = Q(cdiv(l2921_hi.numerator * 10 ** 12, l2921_hi.denominator), 10 ** 12)
    exp_arg_raw = (1 - (K_42_q - 1) * l2921_hi_c) / (K_all_q - 1)
    exp_arg_lo = Q((exp_arg_raw.numerator * 10 ** 12) // exp_arg_raw.denominator, 10 ** 12)
    e_lo_pw, _ = exp_bounds_q(exp_arg_lo)
    b0_pw_hi_q = Q(1) / (1 + Q(29, 21) * e_lo_pw)
    assert fmt_ub(b0_pw_hi_q, 7) == "0.3963403"

    # Chen 1+2 under SV-70 (L_cert, J_cert) & WZS (L, J) with ZERO switching
    L_sv70 = GIBBS["SV70_L"]
    J_sv70 = GIBBS["SV70_J"]
    assert GIBBS["SV70_D"] == L_sv70 - SV70_TWO_K * J_sv70
    D_zsw_sv70 = L_sv70 - twoK_all * J_sv70
    assert fmt_lb(D_zsw_sv70, 6) == "2.008024"
    L_wzs = Q(520025515, 10 ** 8)
    J_wzs = Q(396966088350619, 838252800000000)
    D_zsw_wzs = L_wzs - twoK_all * J_wzs
    assert fmt_lb(D_zsw_wzs, 6) == "2.001912"
    for value, cutoff in ((D_zsw_sv70, Q("0.742808")), (D_zsw_wzs, Q("0.743480"))):
        assert value > twoK_all * log_bounds_q(1 / cutoff)[1]

    # 3D. Exact Fraction SV-62 Dual Certificates (V8 & W3) with ALL-j sign proofs!
    X4 = (Q(1), Q(6, 5), Q(8, 5), Q(2))
    exp_X4 = [exp_bounds_q(x) for x in X4]
    V8 = (29048832, -34551950, 9078825, -1056306)
    W3 = (2368, -2580, 455, 0)

    MV8 = [sum(V8[i] * (X4[i] ** j) for i in range(4)) for j in range(16)]
    assert MV8[0] == 2519401
    P8 = sum(MV8[j] / math.factorial(j) for j in range(1, 16) if MV8[j] > 0)
    assert P8 == Q(2563094608, 46875)
    # Prove M[j] <= 0 for ALL j >= 10 via direct check + geometric dominance
    assert all(MV8[j] <= 0 for j in range(10, 16))
    assert V8[0] + V8[1] < 0 and (-V8[3]) * (Q(5, 4) ** 10) > V8[2]

    MW3 = [sum(W3[i] * (X4[i] ** j) for i in range(4)) for j in range(16)]
    assert MW3[1] == 0 and MW3[2] < 0 and MW3[3] < 0 and MW3[4] == 0
    assert all(MW3[j] > 0 for j in range(5, 16))
    assert W3[2] * (Q(4, 3) ** 7) > (-W3[1])

    def eval_V8_abs(C_q: Q) -> Q:
        sum_lo = sum(V8[i] * (exp_X4[i][0] if V8[i] >= 0 else exp_X4[i][1]) for i in range(4))
        denom = sum(abs(V8[i]) for i in range(4))
        return (sum_lo - P8 * C_q) / denom

    def eval_W3_rel(C_q: Q) -> Q:
        sum_hi = sum(W3[i] * (exp_X4[i][1] if W3[i] >= 0 else exp_X4[i][0]) for i in range(4))
        denom_hi = sum(abs(W3[i]) * exp_X4[i][1] for i in range(4))
        neg_core = MW3[0] + MW3[2] / 2 + MW3[3] / 6
        return (C_q * neg_core - (C_q - 1) * sum_hi) / denom_hi

    K_16 = Q(33769058, 10 ** 7)
    K_56 = Q(fmt_ub(twoK_4C / 2, 7))
    eps_16 = eval_V8_abs(K_16)
    eps_56 = eval_V8_abs(K_56)
    rel_56 = eval_W3_rel(K_56)
    assert fmt_lb(eps_56, 12) == "0.016606127936"
    assert fmt_lb(rel_56, 12) == "0.005152528666"
    assert eps_56 > eps_16
    print(f"  192 disjoint intervals. Given improvements: 2K(1+1)<=6.7499175, "
          f"2K_all<=6.7537750, S42<=6.7534912, S47<=6.7531247, "
          f"box coefficient<=0.8113496, b0<=0.3963403, eps*>={fmt_lb(eps_56,12)}.")
    print(f"  Conditional all-rank H_N coefficients: SV-70 inputs D>={fmt_lb(D_zsw_sv70,6)}, "
          f"WZS inputs D>={fmt_lb(D_zsw_wzs,6)}.")


# =============================================================================
# SUITE 4: FIXED-ALPHA GIBBS ARITHMETIC, BOUNDARY CORRECTION AND RG SAMPLES
# =============================================================================
def W_scale(s: float, alpha: float, rmax: int = 80) -> tuple[float, float]:
    g = math.gamma(alpha)
    wp = wm = 0.0
    gp = 1.0
    rf = 1.0
    for r in range(1, rmax + 1):
        gp *= g
        rf *= r
        term = (gp / (rf * math.gamma(r * alpha))) * (s ** (r * alpha - 1.0))
        wp += term
        wm += (-term if (r & 1) else term)
        if abs(term) < 1e-16 and r > 5:
            break
    return wp, wm


def suite4_gibbs_sv73_crossing() -> None:
    print("[Suite 4] Finite RG boundary, 4367 weight vectors and conditional Gibbs bounds")
    spf = sieve_spf(2400)

    # 4A. Numerical checks of the n>=1 leakage identity and the n>=2 correction.
    alpha = 1.0
    for N in (6, 128, 105, 210, 2310, 1001):
        logN = math.log(N)
        h = [1.0] * (N + 1)
        LN = [0.0] * (N + 1)
        for m in range(2, N + 1):
            p = spf[m]
            h[m] = h[m // p] * ((math.log(p) / logN) ** alpha)
            LN[m] = LN[m // p] + math.log(logN / math.log(p))
        lhs = sum(h[m] * h[N - m] * (LN[m] + LN[N - m]) for m in range(2, N - 1))
        rhs_n1 = 0.0
        rhs_n2 = 0.0
        for p in range(2, N):
            if spf[p] != p:
                continue
            hp = (math.log(p) / logN) ** alpha
            w_p = math.log(logN / math.log(p))
            pk = p
            k = 1
            while pk < N:
                hpk = hp ** k
                s1 = s2 = 0.0
                for u in range(1, (N - 1) // pk + 1):
                    n = N - pk * u
                    if n >= 1:
                        s1 += h[u] * h[n]
                    if n >= 2:
                        s2 += h[u] * h[n]
                rhs_n1 += 2.0 * w_p * hpk * s1
                rhs_n2 += 2.0 * w_p * hpk * s2
                pk *= p
                k += 1
        leak = rhs_n1 - lhs
        expected_leak = 2.0 * h[N - 1] * LN[N - 1]
        assert expected_leak > 0.0 and abs(leak - expected_leak) < 1e-11
        assert abs(rhs_n2 - lhs) < 1e-11

    # Exact Fraction Parseval series E(c) = sum_{n>=2} (-1)^n (2^n - 2) / (n+1)! * c^n
    coeffs = [Q(((-1) ** n) * ((1 << n) - 2), math.factorial(n + 1)) for n in range(2, 7)]
    assert coeffs == [Q(1, 3), Q(-1, 4), Q(7, 60), Q(-1, 24), Q(31, 2520)]

    # 4B. Exhaustive 4,367-tuple verification of W_bal^(12) (1 <= Omega <= 11, 48 bal_only)
    def W_bal12(v: tuple[int, int, int, int, int]) -> int:
        v1, v2, v3, v4, v5 = v
        return (
            12 - 12 * (v1 + v2 + v3)
            + 8 * (v1 * (v1 - 1) // 2) + 8 * v1 * v2 + 7 * v1 * v3
            + 8 * (v2 * (v2 - 1) // 2)
        )

    def W_wzs(v: tuple[int, int, int, int, int]) -> int:
        v1, v2, v3, v4, _ = v
        r, d, s, t = v1, v1 + v2, v1 + v2 + v3, v1 + v2 + v3 + v4
        return 6 + (1 if r == 0 else 0) - 2 * t - d - s + r * (d + s - r - 1) + (d - r) * (d - r - 1) // 2

    WZS_LO = (Q(9, 100), Q(155, 1000), Q(25, 128), Q(232, 1000), Q(29, 100))
    tot_4367 = 0
    bal_only = 0
    for om in range(1, 12):
        for v1 in range(om + 1):
            for v2 in range(om - v1 + 1):
                for v3 in range(om - v1 - v2 + 1):
                    for v4 in range(om - v1 - v2 - v3 + 1):
                        v5 = om - v1 - v2 - v3 - v4
                        vec = (v1, v2, v3, v4, v5)
                        tot_4367 += 1
                        wb = W_bal12(vec)
                        ww = W_wzs(vec)
                        if om == 1 and v5 == 1:
                            assert wb == 12
                        elif om == 2 and v5 == 1:
                            # Balanced (v4==1) -> 12, unbalanced (v1+v2+v3==1) -> 0
                            assert wb == (12 if v4 == 1 else 0)
                        elif om == 2 and v5 == 2:
                            assert wb == 12
                        if om >= 3 and sum(vec[c] * WZS_LO[c] for c in range(5)) < 1 and wb > 0 and ww <= 0:
                            bal_only += 1
    assert tot_4367 == 4367 and bal_only == 48
    # The displayed inputs alone do not imply the rounded-up 0.26378 threshold.
    def odds(x: Q) -> Q:
        return x / (1 - x)
    B_mass = Q("1.153036")  # Input lower bound for the rough Chen count divided by H_N.
    budget_2K = SV70_TWO_K
    cost_lo, _ = log_bounds_q(odds(Q("0.26378")) / odds(Q("0.232")))
    _, cost_hi = log_bounds_q(odds(Q("0.26377")) / odds(Q("0.232")))
    assert B_mass - budget_2K * cost_hi > Q("0.00031952")
    assert B_mass - budget_2K * cost_lo < -Q("0.00002843")

    # 4C. Diagnostic quadratures, followed by an independent directed LP bound.
    def I_log(a: float, b: float, n: int = 200) -> float:
        return simp(lambda t: math.log(t - 1.0) / t, a, b, n)
    def F1_an(s: float) -> float:
        return (2.0 * E_GAMMA / s) * (1.0 if s <= 3.0 else (1.0 + I_log(2.0, s - 1.0, 120)))
    f1_5 = (2.0 * E_GAMMA / 5.0) * (math.log(4.0) + simp(lambda u: I_log(2.0, u - 1.0, 100) / u, 3.0, 4.0, 100))
    t1 = 20.0 * math.exp(-GAMMA_E) * f1_5
    t2 = 10.0 * math.exp(-GAMMA_E) * (simp(lambda t: F1_an(5.0 - 10.0 * t) / t, 0.10, 0.20, 100)
                                      + simp(lambda t: F1_an(5.0 - 10.0 * t) / t, 0.20, 1.0 / 3.0, 100))
    t3 = 4.0 * simp(lambda t1: math.log(2.0 - 3.0 * t1) / (t1 * (1.0 - t1)), 0.10, 1.0 / 3.0, 400)
    D_hr_sample = t1 - t2 - t3
    assert 0.689517 < D_hr_sample < 0.6895175

    # The directed certificate uses exactly this rounded test point.
    alpha_star = 1.116615
    def bv_hr_wt(a_val: float, D_hr: float = 0.689517, K_bv: float = 4.0, n: int = 200) -> float:
        cells = []
        for a, b, w in ((0.10, 1.0 / 3.0, 0.5), (1.0 / 3.0, 0.50, 1.0)):
            dt = (b - a) / n
            for k in range(n):
                t0, t1_c = a + k * dt, a + (k + 1) * dt
                dI = math.log((t1_c / (1.0 - t1_c)) / (t0 / (1.0 - t0)))
                cost = w * K_bv * dI
                val = 2.0 * ((t0 * (1.0 - t0)) ** a_val) * K_bv * dI
                cells.append((val / cost, cost, val))
        cells.sort(key=lambda x: x[0])
        budget, used, tot = D_hr / 2.0, 0.0, 0.0
        for ratio, cost, val in cells:
            if ratio >= 1.0:
                tot += (budget - used)
                break
            if used + cost <= budget:
                tot += val
                used += cost
            else:
                tot += ((budget - used) / cost) * val
                break
        return tot

    lb_tier1 = bv_hr_wt(alpha_star)
    assert 0.10069 < lb_tier1 < 0.10070  # Coarse grid only, not a proof of 0.10089.

    # Two-constraint diagnostic. The rigorous certificate uses the first only.
    B_HALF_WZS = (
        (0.090, 0.155, 2.0 / 7.0, 0.0),
        (0.155, 25.0 / 128.0, 3.0 / 7.0, 0.0),
        (25.0 / 128.0, 0.232, 4.0 / 7.0, 0.0),
        (0.232, 0.290, 5.0 / 7.0, 1.0),
        (0.290, 0.500, 1.0, 1.0),
    )
    # Convert both the mass and the upper coefficient to full-interval units.
    B1_full = GIBBS["SV70_D"] / 2
    assert B1_full == Q("1.00316830781912987022")
    B1 = float(B1_full)
    B2 = 1.150690 / 2.0
    K_sv70 = float(SV70_TWO_K / 2)

    def joint_2c_eval(a_val: float, l1: float, l2: float, n: int = 200) -> float:
        pen = 0.0
        for a, b, w1, w2 in B_HALF_WZS:
            dt = (b - a) / n
            wt = l1 * w1 + l2 * w2
            for k in range(n):
                t0, t1_c = a + k * dt, a + (k + 1) * dt
                gap = wt - 2.0 * ((t0 * (1.0 - t0)) ** a_val)
                if gap > 0.0:
                    pen += K_sv70 * gap * math.log((t1_c / (1.0 - t1_c)) / (t0 / (1.0 - t0)))
        return l1 * B1 + l2 * B2 - pen

    # Coarse + fine coordinate search for optimal dual multipliers (l1, l2)
    s0 = min(1.0, 2.0 * (0.25 ** alpha_star))
    best_v, bl1, bl2 = -1e9, 0.0, 0.0
    for i in range(25):
        for j in range(25):
            l1 = (i / 24.0) * min(1.0, 3.0 * s0)
            l2 = (j / 24.0) * min(1.0, 3.0 * s0)
            if l1 + l2 <= 1.0 + 1e-12:
                v = joint_2c_eval(alpha_star, l1, l2, n=40)
                if v > best_v:
                    best_v, bl1, bl2 = v, l1, l2
    for fac in (0.15, 0.04, 0.01, 0.0025, 0.0005, 0.0001):
        step = fac * min(1.0, 3.0 * s0)
        improved = True
        while improved:
            improved = False
            for d1, d2 in ((step, 0), (-step, 0), (0, step), (0, -step), (step, -step), (-step, step), (step, step), (-step, -step)):
                nl1, nl2 = bl1 + d1, bl2 + d2
                if nl1 >= 0.0 and nl2 >= 0.0 and nl1 + nl2 <= 1.0 + 1e-12:
                    v = joint_2c_eval(alpha_star, nl1, nl2, n=80)
                    if v > best_v + 1e-13:
                        best_v, bl1, bl2 = v, nl1, nl2
                        improved = True
    lb_tier2 = joint_2c_eval(alpha_star, bl1, bl2, n=320)
    assert 0.3657 < lb_tier2 < 0.3659
    assert lb_tier2 / 0.04554 > 8.03
    print("  D_hr and D_base are H_N coefficients. B1=D_base/2 and K are in U_full units.")
    GIBBS["main"]()

    # Theorem 3 w_- parity ceiling & feasibility
    wp_s, wm_s = W_scale(1.0, alpha_star)
    phi_wm_star = wp_s * wp_s - wm_s * wm_s
    assert abs(phi_wm_star - 1.6826) < 5e-4
    assert 0.217 < lb_tier2 / phi_wm_star < 0.218  # 21.74% of w_- ceiling
    wzs_wm = sum(4.0 * w1 * math.log((b / (1.0 - b)) / (a / (1.0 - a))) for a, b, w1, _ in B_HALF_WZS)
    bal_wm = 4.0 * math.log((0.50 / 0.50) / (0.232 / 0.768))
    assert abs(wzs_wm - 6.1296314) < 1e-5 and wzs_wm > 2 * B1
    assert abs(bal_wm - 4.7882094) < 1e-5 and bal_wm > 1.153036

    # 4D. Numerical cross-checks of the Beta-digamma identity and Leibniz root.
    for a_chk in (1.0, alpha_star, 2.0):
        _, wm_a = W_scale(1.0, a_chk)
        eps_d = 1e-6
        _, wm_p = W_scale(1.0, a_chk + eps_d)
        _, wm_m = W_scale(1.0, a_chk - eps_d)
        rhs_beta = -2.0 * wm_a * (wm_p - wm_m) / (2.0 * eps_d)
        # Integrate rho_RG^inst(t; a) = -2 * W_-(a) * log(1/t) * t^(a-1) * W_-(1-t; a)
        # Split at t = 0.5 with C^3 endpoint substitutions t = 0.5*x^4 and s = 1-t = 0.5*y^4
        def int_left(x: float) -> float:
            if x <= 0.0:
                return 0.0
            t = 0.5 * (x ** 4)
            _, wm_1mt = W_scale(1.0 - t, a_chk)
            return (-2.0 * wm_a) * (-math.log(t)) * (t ** (a_chk - 1.0)) * wm_1mt * (2.0 * (x ** 3))
        def int_right(y: float) -> float:
            if y <= 0.0:
                return 0.0
            s = 0.5 * (y ** 4)
            t = 1.0 - s
            _, wm_s_val = W_scale(s, a_chk)
            return (-2.0 * wm_a) * (-math.log(t)) * (t ** (a_chk - 1.0)) * wm_s_val * (2.0 * (y ** 3))
        lhs_beta = gl8_1d(int_left, 0.0, 1.0, n=12) + gl8_1d(int_right, 0.0, 1.0, n=12)
        assert abs(lhs_beta - rhs_beta) < 1e-8

    def R1_of_1(a_val: float) -> float:
        return (math.gamma(a_val) ** 2) / (2.0 * math.gamma(2.0 * a_val))

    lo_a, hi_a = 0.65, 0.70
    for _ in range(50):
        mid_a = 0.5 * (lo_a + hi_a)
        if R1_of_1(mid_a) > 1.0:
            lo_a = mid_a
        else:
            hi_a = mid_a
    alpha_leib = 0.5 * (lo_a + hi_a)
    assert abs(alpha_leib - 0.67781663) < 1e-6 and alpha_leib < 0.677817
    assert abs(R1_of_1(alpha_star) - 0.3978) < 2e-4
    print(f"  Numerical diagnostics: HR~{D_hr_sample:.9f}, BV grid~{lb_tier1:.8f}, "
          f"Joint_2C grid~{lb_tier2:.8f}, alpha_Leib~{alpha_leib:.6f}.")


# =============================================================================
# SUITE 5: FINITE BETA-SIEVE CHECKS, NUMERICAL GRID AND A CENTRAL T3 WITNESS
# =============================================================================
def solve_beta_sieve_numeric(kappa: float, beta: float, s_max: float = 18.0, spu: int = 120, iters: int = 75):
    """Continuous-endpoint precomputed solver for kappa-dimensional beta-sieve DDE."""
    h = 1.0 / spu
    M = int(round((s_max - beta) * spu))
    Df = [0.0] * (M + 1)
    DF = [0.0] * (M + 1)
    two_spu = min(M, 2 * spu)
    wA = [0.0] * two_spu
    w1 = [0.0] * two_spu
    for i in range(two_spu):
        s0 = beta + i * h
        s1 = s0 + h
        w1[i] = (s1 ** kappa) - (s0 ** kappa)
        Msub = 16 if (s0 - 1.0 < 0.25) else 4
        dt = h / Msub
        acc = 0.0
        for m in range(Msub):
            t = s0 + (m + 0.5) * dt
            acc += kappa * (t ** (kappa - 1.0)) * ((t - 1.0) ** (-kappa)) * dt
        wA[i] = acc
    fac_Df = [
        kappa * ((beta + (i + 0.5) * h) ** (kappa - 1.0)) * ((beta + (i + 0.5) * h - 1.0) ** (-kappa)) * h
        if i >= two_spu else 0.0
        for i in range(M)
    ]
    fac_DF = [
        kappa * ((beta + 1.0 + (j + 0.5) * h) ** (kappa - 1.0)) * ((beta + 1.0 + (j + 0.5) * h - 1.0) ** (-kappa)) * h
        for j in range(M)
    ]
    for _ in range(iters):
        A = ((beta + 1.0) ** kappa) + DF[0]
        new_Df = [0.0] * (M + 1)
        for i in range(M - 1, -1, -1):
            if i < two_spu:
                inc = A * wA[i] - w1[i]
            else:
                j = i - 2 * spu
                inc = fac_Df[i] * (0.5 * (DF[j] + DF[j + 1]))
            new_Df[i] = new_Df[i + 1] + inc
        new_DF = [0.0] * (M + 1)
        for j in range(M - 1, -1, -1):
            new_DF[j] = new_DF[j + 1] + fac_DF[j] * (0.5 * (new_Df[j] + new_Df[j + 1]))
        Df, DF = new_Df, new_DF
    A = ((beta + 1.0) ** kappa) + DF[0]
    fb = 1.0 - Df[0] / (beta ** kappa)

    def F_val(s: float) -> float:
        if s <= beta + 1.0:
            return A / (s ** kappa)
        if s >= beta + 1.0 + M * h:
            return 1.0
        idx = (s - (beta + 1.0)) * spu
        j0 = int(idx)
        fr = idx - j0
        return 1.0 + ((1.0 - fr) * DF[j0] + fr * DF[j0 + 1]) / (s ** kappa)

    def f_val(s: float) -> float:
        if s < beta:
            return 0.0
        if s >= beta + M * h:
            return 1.0
        idx = (s - beta) * spu
        i0 = int(idx)
        fr = idx - i0
        return max(0.0, 1.0 - ((1.0 - fr) * Df[i0] + fr * Df[i0 + 1]) / (s ** kappa))

    return A, fb, F_val, f_val


def solve_optimal_beta_numeric(kappa: float, spu: int = 120):
    lo, hi = 1.0, 2.02
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        _, fb, _, _ = solve_beta_sieve_numeric(kappa, mid, s_max=16.0, spu=60, iters=55)
        if fb < 0.0:
            lo = mid
        else:
            hi = mid
    beta = 0.5 * (lo + hi)
    A, fb, F_fn, f_fn = solve_beta_sieve_numeric(kappa, beta, s_max=18.0, spu=spu, iters=75)
    return beta, A, F_fn, f_fn


def suite5_gn_fixed_alpha_and_t3() -> None:
    print("[Suite 5] Beta-sieve examples, W2 grid diagnostics, 129/232 and central T3")
    # 5A. Exact Fraction Lemma 1.1 pointwise dichotomy & sharpness counterexample at D=Z=7, m=7
    def check_lemma11(m: int, D: int, Z: int, beta: int, z_q: Q) -> tuple[Q, Q, Q]:
        primes = [p for p in range(2, Z + 1) if all(p % d != 0 for d in range(2, math.isqrt(p) + 1)) and m % p == 0]
        # Enumerate squarefree divisors d | prod(primes)
        s_up = Q(0)
        s_lo = Q(0)
        om = len(primes)
        for mask in range(1 << om):
            ps = sorted([primes[i] for i in range(om) if (mask >> i) & 1], reverse=True)
            r = len(ps)
            # Check D^+(D, beta) and D^-(D, beta)
            ok_up = True
            prod = 1
            for idx, p in enumerate(ps):
                if (idx + 1) % 2 == 1 and prod * (p ** (beta + 1)) >= D:
                    ok_up = False
                    break
                prod *= p
            ok_lo = (r == 0 or ps[0] < D)
            if ok_lo:
                prod = 1
                for idx, p in enumerate(ps):
                    if (idx + 1) % 2 == 0 and prod * (p ** (beta + 1)) >= D:
                        ok_lo = False
                        break
                    prod *= p
            term = ((-1) ** r) * ((1 - z_q) ** r)
            if ok_up:
                s_up += term
            if ok_lo:
                s_lo += term
        return s_lo, z_q ** om, s_up

    # Sharpness counterexample: D = Z = 7, m = 7, beta = 1, z = 1/2 -> lower fails (1 > 1/2), upper holds (1 >= 1/2)
    slo, true_v, sup = check_lemma11(7, 7, 7, 1, Q(1, 2))
    assert slo == Q(1) > true_v == Q(1, 2) and sup >= true_v
    # Valid Z < D two-sided check across diverse composite m
    for m in (6, 30, 42, 210, 462, 2310):
        for D, Z in ((100, 11), (50, 7), (30, 5)):
            for z_q in (Q(1, 4), Q(1, 2), Q(3, 4)):
                slo, true_v, sup = check_lemma11(m, D, Z, 1, z_q)
                assert slo <= true_v <= sup
    # Exact local Euler identity (1 - 1/q)(1 - 1/(q-1))(1 + z/(q-2)) == (1 - 1/q)(1 - (1-z)/(q-1))
    for q in (3, 5, 7, 11, 101):
        for z_q in (Q(1, 3), Q(1, 2), Q(2, 3)):
            lhs = (1 - Q(1, q)) * (1 - Q(1, q - 1)) * (1 + z_q / (q - 2))
            rhs = (1 - Q(1, q)) * (1 - (1 - z_q) / (q - 1))
            assert lhs == rhs

    # 5B. Sample the closed form at log 2 on u in (2,6].
    A_half = 2.0 * math.sqrt(E_GAMMA / math.pi)
    assert abs((math.gamma(0.5) / math.sqrt(E_GAMMA)) * A_half - 2.0) < 1e-14
    for u in (2.5, 3.0, 4.0, 5.0, 6.0):
        s = u / 2.0
        r = math.sqrt((s - 1.0) / s)
        f_half_s = (A_half / math.sqrt(s)) * math.atanh(r)
        # Direct zero-cancellation W2 integral: int_0^{1/2 - 1/u} F_{1/2}(u y) * y / (1/2 - y) dy
        span = 0.5 - 1.0 / u
        w2_int = gl8_1d(
            lambda x: (A_half / math.sqrt(u)) * (2.0 * (span ** 1.5) * x * x) / (0.5 - span * x * x),
            0.0, 1.0, n=8,
        )
        c_minus = 0.25 * (math.gamma(0.5) / math.sqrt(E_GAMMA)) * math.sqrt(u) * (f_half_s - w2_int)
        assert abs(c_minus - math.sqrt(0.5 - 1.0 / u)) < 1e-13
    assert abs(math.sqrt(0.5 - 1.0 / 6.0) - 1.0 / math.sqrt(3.0)) < 1e-15

    # Four sample checks of the W_1 formula on (1,3].
    for s in (1.5, 2.0, 2.5, 3.0):
        f_s = (A_half / math.sqrt(s)) * math.atanh(math.sqrt((s - 1.0) / s))
        # W_1 integral: 0.5 * int_0^{s-1} (A_half / sqrt(y)) / (s - y) dy (subst y = t^2)
        i_w1 = gl8_1d(lambda t: A_half / (s - t * t), 0.0, math.sqrt(s - 1.0), n=12)
        assert abs(f_s - i_w1) < 1e-13

    # 5C. Twenty u-values only. The DDE and GL8 errors are not certified.
    def W2_grid_max(alpha_v: float) -> float:
        z_v = math.exp(-alpha_v)
        kap = 1.0 - z_v
        bt, _, F_fn, f_fn = solve_optimal_beta_numeric(kap, spu=120)
        best = -1e9
        for u10 in range(75, 115, 2):
            u = u10 / 10.0
            s = 0.5 * u
            if s <= bt:
                continue
            # Direct zero-cancellation integral: int_0^{1/2-1/u} F_k(u y) * y / (0.5 - y) dy
            # Substitute y = span * x^4 to remove weak y^(z) derivative singularity cleanly
            span = 0.5 - 1.0 / u
            Iw = gl8_1d(
                lambda x: F_fn(u * span * (x ** 4)) * (span * (x ** 4)) / (0.5 - span * (x ** 4)) * (4.0 * span * (x ** 3)),
                0.0, 1.0, n=8,
            )
            val = f_fn(s) - 2.0 * kap * Iw
            if val > best:
                best = val
        return best

    v_lo = W2_grid_max(2.5740)
    v_hi = W2_grid_max(2.5750)
    v_rt = W2_grid_max(2.591127)
    assert v_lo > 0.0 and v_hi < 0.0 and v_rt < -0.0025
    print(f"  W2 grid diagnostics at 2.5740, 2.5750, 2.591127: {v_lo:.8g}, {v_hi:.8g}, {v_rt:.8g}")

    # One positive value. It says nothing about every temperature.
    assert abs(8.0 * math.log(2.0) - 4.0 * math.log(3.0) - 4.0 * math.log(4.0 / 3.0)) < 1e-14
    assert 4.0 * math.log(4.0 / 3.0) > 1.1507

    # 5D. Three rational counterexamples for attempted 129/232 extensions.
    varpi = Q(129, 232)
    assert Q(43, 64) - Q(5, 24) * varpi == varpi

    def prop52_min_gap(u: Q, A: Q, B: Q, C: Q) -> Q:
        return min(
            u - A,
            Q(1) - (2 * u + B + 2 * C),
            Q(2) - (THETA_KS + u + A + 5 * B + 2 * C),
            Q(2) - (2 * THETA_KS * (u + C - B) + u + A + 5 * B + 2 * C),
        )

    def max_3bucket_gap(block: list[Q], u: Q) -> Q:
        best = Q(-100)
        for code in range(3 ** len(block)):
            bk = [Q(0), Q(0), Q(0)]
            tmp = code
            for x in block:
                bk[tmp % 3] += x
                tmp //= 3
            mg = prop52_min_gap(u, bk[0], bk[1], bk[2])
            if mg > best:
                best = mg
        return best

    g1a = max_3bucket_gap([Q(27, 100), Q(95, 1000), Q(95, 1000), Q(31, 1000), Q(31, 1000), Q(11, 1000), Q(11, 1000), Q(3, 1000)], Q(26, 100))
    g1b = max_3bucket_gap([Q(25, 100), Q(101, 1000), Q(101, 1000), Q(34, 1000), Q(34, 1000), Q(11, 1000), Q(11, 1000), Q(4, 1000)], Q(24, 100))
    g1c = -(varpi - Q(1, 2))
    assert g1a == Q(-1, 100) and g1b == Q(-1, 100) and g1c == Q(-13, 232)

    # 5E. Continuum quadrature diagnostic and finite full-window identity.
    def t3_continuum(z_v: float, theta: float) -> tuple[float, float, float]:
        eta = theta / 2.0
        tmax = 1.0 - 3.0 * eta
        Nt = 120
        tot = 0.0
        for it in range(Nt):
            x = (it + 0.5) / Nt
            t = tmax * (x * x)
            dt = 2.0 * tmax * x / Nt
            tau = 1.0 - t
            b_lo, b_hi = eta, tau - 2.0 * eta
            m3 = 0.0
            if b_hi > b_lo:
                m3 = gl8_1d(lambda b: math.log((tau - b - eta) / eta) / (b * (tau - b)), b_lo, b_hi, n=6) / 3.0
            tot += (t ** (z_v - 1.0)) * m3 * dt
        m3_max = gl8_1d(lambda b: math.log((1.0 - b - eta) / eta) / (b * (1.0 - b)), eta, 1.0 - 2.0 * eta, n=8) / 3.0
        c_pos = 1.0 / math.log((1.0 - 2.0 * eta) / eta)
        fac = z_v * (1.0 - z_v) * (2.0 - z_v)
        return fac * tot, c_pos * fac * tot, 2.0 * m3_max

    n_bv, p_bv, m2_bv = t3_continuum(0.5, 0.5)
    assert abs(n_bv - 0.03290) < 3e-5 and abs(p_bv - 0.04746) < 3e-5 and abs(m2_bv - 0.29444) < 3e-5

    # Full support to N, four filters. Also test why restricting to the
    # central window destroys the exact divisibility constraints.
    N_ex = 10000
    spf = sieve_spf(N_ex)
    Z_ex = 10
    sqN = 100
    for N_cop in (1, 10002, 210, 10003):
        is_odd = (N_cop % 2 == 1 and N_cop > 1)
        T3_a: dict[int, list[tuple[int, list[int]]]] = {}
        T2_ap: dict[tuple[int, int], list[int]] = {}
        T1_a: dict[int, list[int]] = {}
        om_arr = [0] * (N_ex + 1)
        for m in range(2, N_ex + 1):
            if is_odd:
                if m % 2 != 0 or math.gcd(m, N_cop) != 1:
                    continue
            elif math.gcd(m, N_cop) != 1:
                continue
            fac = factorize(m, spf)
            om_arr[m] = len(fac)
            a = 1
            rps = []
            sqf_r = True
            for p, e in fac:
                if p <= Z_ex:
                    a *= p ** e
                else:
                    if e > 1:
                        sqf_r = False
                    rps.append(p)
            if a > Z_ex or not sqf_r:
                continue
            if len(rps) == 3:
                T3_a.setdefault(a, []).append((m, rps))
            elif len(rps) == 2 and rps[0] < sqN < rps[1]:
                T2_ap.setdefault((a, rps[0]), []).append(m)
            elif len(rps) == 1 and rps[0] > sqN:
                T1_a.setdefault(a, []).append(m)
        delta_q = [Q(0)] * (N_ex + 1)
        c_val = Q(1, 2)
        for a, items3 in T3_a.items():
            # Keep only a with valid T1_a and all T2_ap nonempty
            if not T1_a.get(a):
                continue
            cnt_q: dict[int, int] = {}
            valid = True
            for m, rps in items3:
                for q_r in rps:
                    if not T2_ap.get((a, q_r)):
                        valid = False
                        break
                    cnt_q[q_r] = cnt_q.get(q_r, 0) + 1
                if not valid:
                    break
            if not valid:
                continue
            for m, _ in items3:
                delta_q[m] += c_val
            for q_r, cnt in cnt_q.items():
                ms2 = T2_ap[(a, q_r)]
                w2 = -c_val * Q(cnt, len(ms2))
                for m in ms2:
                    delta_q[m] += w2
            ms1 = T1_a[a]
            w1 = 2 * c_val * Q(len(items3), len(ms1))
            for m in ms1:
                delta_q[m] += w1
        assert min(delta_q) >= -1
        for d in range(1, sqN + 1):
            assert sum(delta_q[m] for m in range(d, N_ex + 1, d)) == Q(0)
        shift_num = sum(delta_q[m] * (Q(1, 2) ** om_arr[m]) for m in range(2, N_ex + 1) if delta_q[m] != 0)
        assert shift_num != Q(0)
        assert sum(delta_q[3334:6667]) != 0  # d=1 on the central window
    run_path(str(CERT / "check.py"))["central_window"]()
    print("  Full-window identities passed for four filters; central witness verified separately.")


# =============================================================================
# SUITE 6: CentralChen (W12_sel/W12_ext, Lemma 2/3) & HYB3 (4D Polytope,
#          Multilinear Hypercube, Lemma 5, 2-Mark Intact-B, & N=10^12+4) (#46/#41)
# =============================================================================
def solve_4x4_q(A_mat, b_vec):
    M = [[A_mat[i][j] for j in range(4)] + [b_vec[i]] for i in range(4)]
    for col in range(4):
        piv = None
        for r in range(col, 4):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, 5):
            M[col][j] /= pv
        for r in range(4):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, 5):
                    M[r][j] -= fac * M[col][j]
    return tuple(M[i][4] for i in range(4))


def prop52_all8_hyb3(u: Q, A: Q, B: Q, C: Q) -> tuple[tuple[Q, ...], tuple[Q, ...]]:
    e4 = (
        u - A,
        Q(1) - (2 * u + B + 2 * C),
        Q(2) - (THETA_KS + u + A + 5 * B + 2 * C),
        Q(2) - (2 * THETA_KS * (u + C - B) + u + A + 5 * B + 2 * C),
    )
    i4 = (
        Q(1) - (Q(3, 2) * u + B + C),
        Q(1) - (A + B + C),
        Q(2, 3) - (A + B + C),
        Q(2) - (u + A + 2 * B + 2 * C),
    )
    return e4, i4


def suite6_central_chen_and_hyb3() -> None:
    print("[Suite 6] Strict cell enumeration, HYB3 rational polytope and finite divisor count")
    # 6A. CentralChen (#46): exhaustive feasible 5-bin check for W12_sel & W12_ext
    lo_b = (Q(11, 100), Q(7, 50), Q(1, 6), Q(1, 5), Q(7, 30))
    hi_b = (Q(7, 50), Q(1, 6), Q(1, 5), Q(7, 30), Q(1))

    def W12_sel(r1: int, r2: int, vA: int, vB: int, vC: int) -> Q:
        r = r1 + r2
        w = Q(1) - r - Q(1, 2) * vA + Q(2, 3) * (r * (r - 1) // 2) + Q(5, 12) * r * vA
        if r == 0:
            w -= Q(1, 2) * vB
        return w

    def W12_ext(r1: int, r2: int, vA: int, vB: int, vC: int) -> Q:
        r = r1 + r2
        v = vA + vB
        return Q(1) - r - Q(1, 2) * v + Q(2, 3) * (r * (r - 1) // 2) + Q(5, 12) * r * vA + Q(1, 4) * r1 * vB

    assert W12_sel(0, 0, 0, 0, 1) == 1 and W12_ext(0, 0, 0, 0, 1) == 1
    feas_cnt = 0
    positive_high = []
    for om in range(1, 13):
        for r1 in range(om + 1):
            for r2 in range(om - r1 + 1):
                for vA in range(om - r1 - r2 + 1):
                    for vB in range(om - r1 - r2 - vA + 1):
                        vC = om - r1 - r2 - vA - vB
                        vec = (r1, r2, vA, vB, vC)
                        min_s = sum(vec[i] * lo_b[i] for i in range(5))
                        max_s = sum(vec[i] * hi_b[i] for i in range(5))
                        if not (min_s < 1 < max_s):
                            continue
                        feas_cnt += 1
                        ws = W12_sel(*vec)
                        we = W12_ext(*vec)
                        r = r1 + r2
                        if om == 2 and r == 0:
                            assert ws == we == 1 - Q(1, 2) * (vA + vB) <= 1
                        elif r == 0 and om >= 5:
                            assert ws <= 0 and we <= 0  # bad5 === 0 identically!
                        elif r >= 1 and om <= 4:
                            assert ws <= 0 and we <= 0
                        if r >= 1 and om >= 3 and max(ws, we) > 0:
                            positive_high.append(om)
    assert feas_cnt == 247 and min(positive_high) == 5 and positive_high.count(5) == 13

    # Exact Lemma 2 pure 2-factorability margins for all 3 positive double-mark blocks
    def v_lich_q(t: Q) -> Q:
        return min((1 + t) / 2, Q(57, 64) - Q(3, 2) * t)

    assert v_lich_q(Q(1, 6)) - Q(1, 6) - 2 * Q(1, 6) == Q(1, 12) > 0
    assert v_lich_q(Q(1, 5)) - Q(1, 5) - 2 * Q(1, 6) == Q(11, 192) > 0
    assert v_lich_q(Q(7, 30)) - Q(7, 30) - 2 * Q(7, 50) == Q(131, 4800) > 0

    # Lemma 3 AM-LM inequality: barycenter theta_bar = ((b-a)/ln(b/a) - a)/(b-a) in (0, 1/2)
    for a, b in ((0.11, 0.14), (0.14, 1.0 / 6.0), (1.0 / 6.0, 0.20), (0.20, 7.0 / 30.0)):
        lm = (b - a) / math.log(b / a)
        th_bar = (lm - a) / (b - a)
        assert 0.0 < th_bar < 0.5
    # Only a formatting check. Neither of these supplied values is
    # regenerated from the full marked sieve, and the second needs transfer.
    assert fmt_lb(Q(84161115, 10 ** 8), 7) == "0.8416111"
    assert fmt_lb(Q(890157693, 10 ** 9), 7) == "0.8901576"

    # 6B. HYB3 (#41): 4-line Multilinear Hypercube Inequality on all vertices {0, 1/2}^r (r <= 10)
    for k in range(11):
        val = Q(4 * math.comb(k, 3), 8) - (Q(k, 2) - 1)
        assert val == Q((k - 2) * (k - 3) * (k + 2), 12) >= 0
        assert max(0, Q(k, 2)-1) <= Q(4 * math.comb(k, 3), 8)

    # Exact 4D Fraction polytope vertex check for HYB3 (D_C, D_A): 133 exact & 150 overlap vertices
    ETA_25 = Q(25, 128)
    A_B = Q(153, 512)
    CAP_103 = Q(103, 256)
    U_MAX = Q(515, 1536)
    cones = [
        ("b1", (2, 3, 1), [((Q(-1), Q(0), Q(1), Q(0)), Q(0)), ((Q(0), Q(1), Q(0), Q(-1)), Q(0))]),
        ("b1", (2, 1, 3), [((Q(-1), Q(0), Q(1), Q(0)), Q(0)), ((Q(0), Q(1), Q(-1), Q(0)), Q(0)), ((Q(0), Q(-1), Q(0), Q(1)), Q(0))]),
        ("b1", (1, 2, 3), [((Q(-1), Q(0), Q(1), Q(0)), Q(0)), ((Q(0), Q(-1), Q(1), Q(0)), Q(0))]),
        ("c1", (0, 1, 3), [((Q(1), Q(0), Q(-1), Q(0)), Q(0)), ((Q(0), Q(-1), Q(0), Q(1)), Q(0))]),
        ("c1", (0, 3, 1), [((Q(1), Q(0), Q(-1), Q(0)), Q(0)), ((Q(-1), Q(0), Q(0), Q(1)), Q(0)), ((Q(0), Q(1), Q(0), Q(-1)), Q(0))]),
        ("c1", (3, 0, 1), [((Q(1), Q(0), Q(-1), Q(0)), Q(0)), ((Q(1), Q(0), Q(0), Q(-1)), Q(0))]),
    ]

    def run_4d(eps_ov: Q):
        base = [
            ((Q(-1), Q(1), Q(0), Q(0)), Q(0)),
            ((Q(1), Q(0), Q(0), Q(0)), ETA_25),
            ((Q(0), Q(-1), Q(0), Q(0)), Q(0)),
            ((Q(1), Q(3), Q(0), Q(0)), CAP_103),
            ((Q(-1), Q(-1), Q(0), Q(0)), -(ETA_25 - eps_ov)),
            ((Q(0), Q(0), Q(-1), Q(1)), Q(0)),
            ((Q(0), Q(0), Q(1), Q(0)), ETA_25),
            ((Q(0), Q(0), Q(0), Q(-1)), Q(0)),
            ((Q(0), Q(0), Q(0), Q(1)), Q(1, 8)),
            ((Q(0), Q(0), Q(1), Q(1)), Q(1, 4)),
        ]
        tot_v = 0
        worst = [Q(-10)] * 4
        for B_var, (i1, i2, i3), extra in cones:
            yd = [Q(0)] * 4
            yd[i1], yd[i2], yd[i3] = Q(1), Q(-1), Q(-1)
            for is_le, sub in ((True, (tuple(yd), Q(0))), (False, (tuple(-x for x in yd), Q(0)))):
                ineqs = base + extra + [sub]
                m_in = len(ineqs)
                verts = set()
                for a in range(m_in):
                    for b in range(a + 1, m_in):
                        for c in range(b + 1, m_in):
                            for d in range(c + 1, m_in):
                                sol = solve_4x4_q(
                                    (ineqs[a][0], ineqs[b][0], ineqs[c][0], ineqs[d][0]),
                                    (ineqs[a][1], ineqs[b][1], ineqs[c][1], ineqs[d][1]),
                                )
                                if sol is not None and all(sum(r[k] * sol[k] for k in range(4)) <= rhs for r, rhs in ineqs):
                                    verts.add(sol)
                for v in verts:
                    tot_v += 1
                    b1, b2, c1, c2 = v
                    B = b1 if B_var == "b1" else c1
                    S = (1 - B) / 2
                    y1, y2, y3 = v[i1], v[i2], v[i3]
                    g0 = (y1 + y2 + 2 * y3) - S
                    g1 = (y1 + 2 * y2) - S
                    g2 = (y1 + y3 + min(y1, y2 + y3)) - S
                    g3 = (2 * (y2 + y3) - S) if is_le else Q(-1)
                    assert g0 < 0 and g1 < 0 and g2 < 0 and g3 < 0
                    for idx, gv in enumerate((g0, g1, g2, g3)):
                        if gv > worst[idx]:
                            worst[idx] = gv
                    assert (S - (y1 + y2 + y3)) - ((A_B - b1 - b2) + (Q(1, 4) - c1 - c2)) == (B - Q(25, 256)) / 2
        return tot_v, worst

    v0, w0 = run_4d(Q(0))
    v1, w1 = run_4d(Q(1, 2048))
    assert v0 == 133 and v1 == 150 and w0 == w1 == [Q(-1, 384), Q(-7, 256), Q(-33, 3584), Q(-1, 384)]

    # Six boundary parameter checks. Strict application still needs slack.
    min_i4 = Q(10)
    min_C = Q(10)
    for s in (Q(25, 224), ETA_25, Q(11, 50)):
        for u in (Q(0), U_MAX):
            C = (1 - s) / 2 - u if s <= ETA_25 else Q(57, 64) - u - Q(5, 2) * s
            e4, i4 = prop52_all8_hyb3(u, u, s, C)
            assert min(e4) == 0 and min(i4) > 0 and C > 0
            min_i4 = min(min_i4, min(i4))
            min_C = min(min_C, C)
    assert min_i4 == Q(53, 768) and min_C == Q(205, 38400)
    e4_bad, _ = prop52_all8_hyb3(Q(1, 3), Q(249, 448) - Q(25, 112), Q(25, 112), Q(0))
    assert min(e4_bad) == Q(-1, 1344) < 0

    # Exact K5 5-equal-prime wall: p5 = (153/512)/(4 + c) > 53/1024 <=> c < 94/53
    assert (A_B / (4 + Q(94, 53))) == Q(53, 1024)
    p5_175 = A_B / (4 + Q(7, 4))
    assert int(Q(53, 512) / p5_175) + int(ETA_25 / p5_175) + int((Q(103, 256) - Q(53, 512)) / p5_175) == 9 < 10

    # K values are model inputs. The following arithmetic certifies only K -> M.
    K_hyb3 = Q(3830103, 10 ** 6)
    K_2m = Q(34325042, 10 ** 7)
    assert fmt_lb(K_hyb3 / (K_hyb3 - 1), 6) == "1.353344"
    assert fmt_lb(K_hyb3 / (K_hyb3 - Q(1, 2)), 7) == "1.1501455"
    assert fmt_lb(K_2m / (K_2m - 1), 7) == "1.4110989"
    assert fmt_lb(K_2m / (K_2m - Q(1, 2)), 7) == "1.1705027"

    # Finite test with exact floors of the rational powers (epsilon=0).
    N12 = 10**12 + 4

    def floor_power(exponent: Q) -> int:
        lo, hi = 0, 1
        target = N12**exponent.numerator
        while hi**exponent.denominator <= target:
            lo, hi = hi, 2 * hi
        while hi > lo + 1:
            m = (lo + hi) // 2
            if m**exponent.denominator <= target:
                lo = m
            else:
                hi = m
        return lo

    Da12, Db12, Pcap12, Cap103_12 = map(floor_power, (Q(1, 4), A_B, ETA_25, CAP_103))
    assert (Da12, Db12, Pcap12, Cap103_12) == (1000, 3854, 220, 67317)
    lim12 = Db12 + 1
    spf12 = sieve_spf(lim12)
    dc_minus_hyb2 = []
    for d in range(1, lim12):
        if math.gcd(d, N12) > 1:
            continue
        ps = []
        x = d
        sqf = True
        while x > 1:
            p = spf12[x]
            x //= p
            if x % p == 0:
                sqf = False
                break
            ps.append(p)
        if not sqf:
            continue
        ps.reverse()
        if ps and ps[0] > Pcap12:
            continue
        in2 = (d <= Da12)
        if not in2:
            prod = ps[0] if ps else 1
            in2 = True
            for k in range(1, len(ps)):
                if prod * ps[k] * ps[k] > Db12:
                    in2 = False
                    break
                prod *= ps[k]
        if in2:
            continue
        n_p = len(ps)
        in3 = False
        for m1 in range(1 << n_p):
            b1 = 1
            rem_idx = []
            for idx in range(n_p):
                if (m1 >> idx) & 1:
                    b1 *= ps[idx]
                else:
                    rem_idx.append(idx)
            if b1 > Pcap12:
                continue
            nr = len(rem_idx)
            for m2 in range(1 << nr):
                b2 = 1
                wf = []
                for j in range(nr):
                    p = ps[rem_idx[j]]
                    if (m2 >> j) & 1:
                        b2 *= p
                    else:
                        wf.append(p)
                if b2 > b1 or b1 * (b2 ** 3) > Cap103_12:
                    continue
                lim_wf = Db12 // (b1 * b2)
                pr = 1
                ok_wf = True
                for q_w in wf:
                    if pr * q_w * q_w > lim_wf:
                        ok_wf = False
                        break
                    pr *= q_w
                if ok_wf:
                    in3 = True
                    break
            if in3:
                break
        if in3:
            dc_minus_hyb2.append(d)
    assert dc_minus_hyb2 == [1001, 1015, 1045, 1055, 1057, 1085, 1099, 1131, 1141,
                             1169, 1211, 1221, 1253, 1267, 1295, 1337, 1351, 1365]
    print("  247 strict vectors, 133/150 vertices by region, 6 boundary samples, "
          f"N=10^12+4 extra divisors={len(dc_minus_hyb2)}.")


# =============================================================================
# SUITE 7: FINITE ADVERSARY TESTS WITH DIFFERENT SUPPORTS
# =============================================================================
def suite7_mandatory_adversary_battery() -> None:
    print("[Suite 7] Basic parity weights, two flips and an independent Taylor check")
    MAX_N = 30030
    spf = sieve_spf(MAX_N)
    is_p = [False] * (MAX_N + 1)
    lam = [0] * (MAX_N + 1)
    lam[1] = 1
    for m in range(2, MAX_N + 1):
        is_p[m] = (spf[m] == m)
        lam[m] = liouville(m, spf)

    def is_P2(m: int) -> bool:
        if m < 2:
            return False
        if is_p[m]:
            return True
        p = spf[m]
        q = m // p
        return q >= 2 and is_p[q]

    # Eleven integers including three odd controls.
    test_Ns = [128, 210, 1000, 1002, 2310, 10000, 20014, 30030, 105, 1001, 10003]
    for N in test_Ns:
        p1p1_true = p1p1_wm = p1p1_wp = p1p1_wevil = 0
        p1p2_true = p1p2_wm = p1p2_wp = 0
        comp_diff = 0
        one_sided_diff = 0
        for m in range(2, N - 1):
            n = N - m
            wm = 1 - lam[m] * lam[n]
            wp = 1 + lam[m] * lam[n]
            wevil = (1 + (1 if is_p[m] else 0) * lam[n]) * (1 + lam[m] * (1 if is_p[n] else 0))
            if is_p[m] and is_p[n]:
                p1p1_true += 1
                p1p1_wm += wm
                p1p1_wp += wp
                p1p1_wevil += wevil
            if is_p[m] and is_P2(n) and not is_p[n]:
                p1p2_true += 1
                p1p2_wm += wm
                p1p2_wp += wp
            if (not is_p[m]) and (not is_p[n]):
                if wevil != 1:
                    comp_diff += 1
            if is_p[m] and wevil != wm * (0 if is_p[n] else 1):
                one_sided_diff += 1
        assert p1p1_wm == 0 and p1p1_wevil == 0 and p1p1_wp == 2 * p1p1_true
        assert p1p2_wm == 2 * p1p2_true and p1p2_wp == 0
        assert comp_diff == 0 and one_sided_diff == 0
        if N % 2 == 1:
            assert p1p1_true <= 2  # odd N has at most {2, N-2}
        else:
            assert p1p1_true > 0

    # Explicit 100%-prime-supported f_flip^rand in {0, 1, 2} at N = 210, 1002
    for N in (210, 1002):
        primes_N = [p for p in range(2, N) if is_p[p]]
        f_val = {p: 1 for p in primes_N}
        for p in primes_N:
            q = N - p
            if q > p and is_p[q]:
                f_val[p] = 2
                f_val[q] = 0
            elif q == p:
                f_val[p] = 0
        # Add back 1 to a non-Goldbach prime if N/2 was prime so sum f == pi(N)
        diff_sum = len(primes_N) - sum(f_val.values())
        for p in primes_N:
            if diff_sum == 0:
                break
            if not is_p[N - p] and f_val[p] == 1:
                f_val[p] = 2
                diff_sum -= 1
        assert diff_sum == 0 and all(v in (0, 1, 2) for v in f_val.values())
        assert sum(f_val[p] * f_val.get(N - p, 0) for p in primes_N) == 0

    # Floating 2*sinh(x) odd-power Taylor comparison, independent of N.
    for x in (0.5, 1.0, 1.5, 2.0):
        ser = sum(2.0 * (x ** (2 * k + 1)) / math.factorial(2 * k + 1) for k in range(20))
        assert abs(ser - 2.0 * math.sinh(x)) < 1e-14
    print(f"  {len(test_Ns)} parity samples; flips at 210 and 1002; 4 Taylor evaluations.")


def main() -> int:
    print("SV-88: finite checks, conditional arithmetic and numerical diagnostics.")
    suite1_prop61_l6_and_transfer()
    suite2_grids_tailq_wzs_and_chen()
    suite3_zero_switch_and_sv62()
    suite4_gibbs_sv73_crossing()
    suite5_gn_fixed_alpha_and_t3()
    suite6_central_chen_and_hyb3()
    suite7_mandatory_adversary_battery()
    print("PASS: seven suites. No proof of an analytic L6 extension, continuous optimum or 1+1.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
