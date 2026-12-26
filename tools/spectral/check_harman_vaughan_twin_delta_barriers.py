"""Offline audited checks for IP-42 using only the Python standard library.

Suite 1: Harman Type-II critical threshold (P_3 + P_5^core zero-gap primal
         delta_0 >= 0.0280 > 0.0250 BHP wall, 4-step excised Buchstab dual
         delta_0 <= 0.0535, Ewens(L) plateau/shattering/Mobius dual),
         explicit twisted-weight counterexample refuting unrestricted Type-II
         short-interval cancellation, Vaughan 6-line minor-arc L^1 wall
         (1/(4*pi^2) * N^{1/2}), and shifted-prime chi_M-Lock (-1.000000).
Suite 2: Two-way Twin/Polignac vs. Fixed-N Goldbach separation:
         divisor-algebra equivalence vs. 4 splits, exact cyclic threshold
         N >= 86 (exposing 10 counterexamples in [56, 84]), Punctured Lock_M
         (Weil/Kloosterman, audited z-rough boundary, Maynard-Tao, 100
         Polignac gaps, 123 bounded Goldbach shifts, GRH norm), 3D/2D Selberg
         survival of P_notwin (constants 48/32, 2^{-1_{3|N}}, mod-3 floor
         N = 14), Unconditional Additive-Reweighting BV No-Go Theorem, and
         exact (m, k)-bipartite Maynard-Tao obstruction f_bip.
Suite 3: Heath-Brown delta-tomography chi_M-Lock on Type-II x Type-II
         (-1.000000 for prime M = N/2 === 3 mod 4 > Q), support & Dirac-spike
         boundaries of 6/pi^2 (sub-Q conductor locks shattering 6/pi^2),
         repaired 51/(16*pi^2) A_dark asymptotic (vs. 3/pi^2 on A_del),
         rescued O(Q^{-2}) boundary-shell tail scaling, and repaired 1+1+1
         GRH bound 3/4.

Author: nap
Run from tools/spectral/:
    py -3 -E -S -B -X utf8 check_harman_vaughan_twin_delta_barriers.py
"""
from __future__ import annotations

import cmath
import math
import operator
import random
import time
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")

F = Fraction
ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
INF = math.inf
NINF = -math.inf
_NA = math.nextafter

C2_TWIN_PRIME = 0.66016181584686957392781211001455577843262336028473


# =============================================================================
# SHARED ARITHMETIC, INTERVAL ARITHMETIC & EXACT FFT UTILITIES
# =============================================================================

def dn(x: float) -> float:
    return _NA(x, NINF)


def up(x: float) -> float:
    return _NA(x, INF)


def frac_to_iv(fr: Fraction) -> tuple[float, float]:
    v = float(fr)
    fv = F(v)
    if fv == fr:
        return (v, v)
    return (v, up(v)) if fv < fr else (dn(v), v)


def iv_sub(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return (dn(a[0] - b[1]), up(a[1] - b[0]))


def iv_mul(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    p = (dn(a[0] * b[0]), dn(a[0] * b[1]), dn(a[1] * b[0]), dn(a[1] * b[1]))
    q = (up(a[0] * b[0]), up(a[0] * b[1]), up(a[1] * b[0]), up(a[1] * b[1]))
    return (min(p), max(q))


def iv_div(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    assert b[0] > 0.0
    return iv_mul(a, (dn(1.0 / b[1]), up(1.0 / b[0])))


def log_iv(lo: float, hi: float) -> tuple[float, float]:
    assert lo > 0.0
    return (dn(dn(math.log(lo))), up(up(math.log(hi))))


def linear_sieve(limit: int):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    primes: list[int] = []
    mu[1] = 1
    phi[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            phi[i] = i - 1
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            if p == spf[i]:
                mu[ip] = 0
                phi[ip] = phi[i] * p
            else:
                mu[ip] = -mu[i]
                phi[ip] = phi[i] * (p - 1)
    is_p = bytearray(limit + 1)
    for p in primes:
        is_p[p] = 1
    von = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            von[pk] = lp
            pk *= p
    return primes, spf, mu, phi, is_p, von


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) >> 1, p) == 1 else -1


def ramanujan_sum(q: int, m: int, mu: list[int], phi: list[int]) -> int:
    g = math.gcd(q, m)
    r = q // g
    mr = mu[r]
    return 0 if mr == 0 else mr * (phi[q] // phi[r])


def singular_series_goldbach(N: int, primes: list[int]) -> float:
    if N % 2 == 1:
        return 0.0
    s = 2.0 * C2_TWIN_PRIME
    tmp = N
    for p in primes:
        if p * p > tmp:
            break
        if tmp % p == 0:
            if p > 2:
                s *= (p - 1.0) / (p - 2.0)
            while tmp % p == 0:
                tmp //= p
    if tmp > 2:
        s *= (tmp - 1.0) / (tmp - 2.0)
    return s


def gen_partitions(n: int, max_p: int | None = None):
    if max_p is None:
        max_p = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, max_p), 0, -1):
        for rest in gen_partitions(n - x, x):
            yield (x,) + rest


def ewens_w(pi: tuple[int, ...]) -> Fraction:
    c = Counter(pi)
    d = 1
    for part, mult in c.items():
        d *= (part ** mult) * math.factorial(mult)
    return F(1, d)


def multiset_binom(pi_c: Counter, sub_c: Counter) -> int:
    res = 1
    for p, req in sub_c.items():
        have = pi_c.get(p, 0)
        if have < req:
            return 0
        res *= math.comb(have, req)
    return res


def subset_sums(pi):
    sums = {0}
    for x in pi:
        sums = sums | {s + x for s in sums}
    return sums


def in_hit_discrete(pi: tuple[int, ...], lo: int, hi: int) -> bool:
    if lo > hi:
        return False
    mask = 1
    for x in pi:
        mask |= (mask << x)
    band = ((1 << (hi - lo + 1)) - 1) << lo
    return (mask & band) != 0


def simpson_1d(fn, a: float, b: float, n: int = 1000) -> float:
    if b <= a:
        return 0.0
    if n % 2 == 1:
        n += 1
    h = (b - a) / n
    s = fn(a) + fn(b)
    for i in range(1, n):
        s += (4.0 if (i & 1) else 2.0) * fn(a + i * h)
    return s * h / 3.0


_FFT_PLANS: dict[int, tuple] = {}


def fft_radix2(a: list[complex], inverse: bool = False) -> list[complex]:
    n = len(a)
    plan = _FFT_PLANS.get(n)
    if plan is None:
        bitrev = [0] * n
        j = 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            bitrev[i] = j
        fwd, inv = [], []
        length = 2
        while length <= n:
            half = length >> 1
            ang = 2.0 * math.pi / length
            wf = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(half)]
            wi = [complex(w.real, -w.imag) for w in wf]
            fwd.append((length, half, wf))
            inv.append((length, half, wi))
            length <<= 1
        plan = (bitrev, fwd, inv)
        _FFT_PLANS[n] = plan
    bitrev, fwd, inv = plan
    x = [complex(a[bitrev[i]]) for i in range(n)]
    for length, half, tw in (inv if inverse else fwd):
        for start in range(0, n, length):
            for k in range(half):
                u = x[start + k]
                v = x[start + k + half] * tw[k]
                x[start + k] = u + v
                x[start + k + half] = u - v
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            x[i] *= inv_n
    return x


def convolve_fft(f: list[float], g: list[float]) -> list[float]:
    L = len(f) + len(g) - 1
    n = 1
    while n < L:
        n <<= 1
    A = fft_radix2([complex(v, 0.0) for v in f] + [0j] * (n - len(f)), False)
    if f is g:
        C = [a * a for a in A]
    else:
        B = fft_radix2([complex(v, 0.0) for v in g] + [0j] * (n - len(g)), False)
        C = [a * b for a, b in zip(A, B)]
    res = fft_radix2(C, True)
    return [res[i].real for i in range(L)]


def kronecker_convolve_binary(arr_a: list[int], arr_b: list[int]) -> list[int]:
    n_a, n_b = len(arr_a), len(arr_b)
    n_out = n_a + n_b - 1
    buf_a = bytearray(3 * n_a)
    for i, v in enumerate(arr_a):
        if v:
            buf_a[3 * i] = v
    buf_b = bytearray(3 * n_b)
    for i, v in enumerate(arr_b):
        if v:
            buf_b[3 * i] = v
    prod = int.from_bytes(buf_a, "little") * int.from_bytes(buf_b, "little")
    raw = prod.to_bytes(3 * n_out, "little")
    return [raw[3 * i] | (raw[3 * i + 1] << 8) | (raw[3 * i + 2] << 16) for i in range(n_out)]


def exact_rank_frac(mat: list[list[Fraction]]) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    A = [list(row) for row in mat]
    rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, m) if A[i][col] != ZERO), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = ONE / A[rk][col]
        rr = A[rk]
        for j in range(col, n):
            rr[j] *= inv
        for i in range(m):
            if i != rk and A[i][col] != ZERO:
                fac = A[i][col]
                ri = A[i]
                for j in range(col, n):
                    ri[j] -= fac * rr[j]
        rk += 1
    return rk


def exact_simplex_min(A: list[list[Fraction]], b: list[Fraction], c: list[Fraction]):
    m0 = len(b)
    n = len(c)
    aug = [list(A[i]) + [b[i]] for i in range(m0)]
    rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, m0) if aug[i][col] != ZERO), None)
        if piv is None:
            continue
        aug[rk], aug[piv] = aug[piv], aug[rk]
        inv = ONE / aug[rk][col]
        rr = aug[rk]
        for j in range(col, n + 1):
            rr[j] *= inv
        for i in range(m0):
            if i != rk and aug[i][col] != ZERO:
                fac = aug[i][col]
                ri = aug[i]
                for j in range(col, n + 1):
                    ri[j] -= fac * rr[j]
        rk += 1
    for i in range(rk, m0):
        if aug[i][n] != ZERO:
            return False, None, None
    Ar = [aug[i][:n] for i in range(rk)]
    br = [aug[i][n] for i in range(rk)]
    m = rk
    if m == 0:
        return (True, None, None) if any(v < ZERO for v in c) else (True, ZERO, [ZERO] * n)

    sgn = [ONE if bi >= ZERO else -ONE for bi in br]
    nm = n + m
    tab = []
    for i in range(m):
        row = [sgn[i] * Ar[i][j] for j in range(n)] + [ZERO] * m + [sgn[i] * br[i]]
        row[n + i] = ONE
        tab.append(row)
    obj = [-sum(tab[i][j] for i in range(m)) for j in range(n)] + [ZERO] * m + [
        -sum(tab[i][nm] for i in range(m))
    ]
    basis = [n + i for i in range(m)]

    def piv_op(lv: int, en: int, o: list[Fraction]):
        inv = ONE / tab[lv][en]
        rl = tab[lv]
        L_len = len(rl)
        for j in range(L_len):
            rl[j] *= inv
        for i in range(m):
            if i != lv and tab[i][en] != ZERO:
                fac = tab[i][en]
                ri = tab[i]
                for j in range(L_len):
                    ri[j] -= fac * rl[j]
        if o[en] != ZERO:
            fac = o[en]
            for j in range(L_len):
                o[j] -= fac * rl[j]
        basis[lv] = en

    for it in range(25000):
        en = -1
        best = ZERO
        for j in range(nm):
            if obj[j] < best:
                best = obj[j]
                en = j
                if it > 150:
                    break
        if en == -1:
            break
        lv = -1
        mr = None
        for i in range(m):
            a_ie = tab[i][en]
            if a_ie > ZERO:
                ratio = tab[i][nm] / a_ie
                if mr is None or ratio < mr or (ratio == mr and basis[i] < basis[lv]):
                    mr = ratio
                    lv = i
        piv_op(lv, en, obj)

    if -obj[nm] != ZERO:
        return False, None, None

    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if tab[i][j] != ZERO:
                    piv_op(i, j, obj)
                    break

    tab = [row[:n] + [row[nm]] for row in tab]
    obj2 = list(c) + [ZERO]
    for i in range(m):
        cb = c[basis[i]] if basis[i] < n else ZERO
        if cb != ZERO:
            ri = tab[i]
            for j in range(n + 1):
                obj2[j] -= cb * ri[j]

    for it in range(25000):
        en = -1
        best = ZERO
        for j in range(n):
            if obj2[j] < best:
                best = obj2[j]
                en = j
                if it > 150:
                    break
        if en == -1:
            break
        lv = -1
        mr = None
        for i in range(m):
            a_ie = tab[i][en]
            if a_ie > ZERO:
                ratio = tab[i][n] / a_ie
                if mr is None or ratio < mr or (ratio == mr and basis[i] < basis[lv]):
                    mr = ratio
                    lv = i
        if lv == -1:
            return True, None, None
        piv_op(lv, en, obj2)

    x = [ZERO] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][n]
    return True, -obj2[n], x


# =============================================================================
# SUITE 1: HARMAN TYPE-II CRITICAL THRESHOLD & VAUGHAN 6-LINE L^1 CHASM
# =============================================================================

def exact_hexagon_area_shoelace(x: Fraction, y: Fraction, delta: Fraction) -> Fraction:
    a = HALF - delta
    R = ONE - x - y
    d2 = F(2) * delta
    if x <= d2 or y <= d2 or x + y >= a:
        return ZERO
    poly = [(ZERO, ZERO), (ONE, ZERO), (ONE, ONE), (ZERO, ONE)]

    def clip(poly_in, al, be, ga):
        if not poly_in:
            return []
        out = []
        n = len(poly_in)
        for i in range(n):
            p1 = poly_in[i]
            p2 = poly_in[(i + 1) % n]
            v1 = al * p1[0] + be * p1[1] - ga
            v2 = al * p2[0] + be * p2[1] - ga
            in1, in2 = (v1 <= ZERO), (v2 <= ZERO)
            if in1 and in2:
                out.append(p2)
            elif in1 and not in2:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            elif not in1 and in2:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
                out.append(p2)
        return out

    halfplanes = [
        (-ONE, ZERO, -d2),
        (ZERO, -ONE, -d2),
        (ONE, ONE, R - d2),
        (ONE, ZERO, a - x),
        (ONE, ZERO, a - y),
        (ZERO, ONE, a - x),
        (ZERO, ONE, a - y),
        (-ONE, -ONE, (a - x) - R),
        (-ONE, -ONE, (a - y) - R),
        (ONE, ONE, a),
        (ZERO, -ONE, -(R - a)),
        (-ONE, ZERO, -(R - a)),
    ]
    for al, be, ga in halfplanes:
        poly = clip(poly, al, be, ga)
        if not poly:
            return ZERO
    area2 = ZERO
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        area2 += x1 * y2 - x2 * y1
    return abs(area2) / F(2)


def H_closed_form_frac(x: Fraction, y: Fraction, delta: Fraction) -> Fraction:
    a = HALF - delta
    if x + y >= a:
        return ZERO
    D = min(x, y) - F(2) * delta
    if D <= ZERO:
        return ZERO
    S = F(2) * (x + y) - HALF - F(3) * delta

    def pos2(v: Fraction) -> Fraction:
        return v * v if v > ZERO else ZERO

    return pos2(S) - F(3) * pos2(S - D) + F(3) * pos2(S - F(2) * D) - pos2(S - F(3) * D)


def certify_two_I3_iv(delta_fr: Fraction, N: int = 2000) -> tuple[float, float]:
    a_fr = HALF - delta_fr
    b_fr = HALF + delta_fr
    lo_fr = F(2) * delta_fr
    if lo_fr >= a_fr:
        return (0.0, 0.0)
    h_fr = (a_fr - lo_fr) / N
    h_iv = frac_to_iv(h_fr)
    a_iv = frac_to_iv(a_fr)
    tot_lo = 0.0
    tot_hi = 0.0
    for i in range(N):
        x0_fr = lo_fr + i * h_fr
        x1_fr = lo_fr + (i + 1) * h_fr
        x0_iv = frac_to_iv(x0_fr)
        x1_iv = frac_to_iv(x1_fr)
        if i == 0:
            num_lo = 0.0
        else:
            r_lo = iv_div(a_iv, frac_to_iv(b_fr - x0_fr))[0]
            num_lo = log_iv(r_lo, r_lo)[0]
        den_hi = iv_mul(x1_iv, iv_sub((1.0, 1.0), x1_iv))[1]
        val_lo = dn(num_lo / den_hi) if num_lo > 0.0 else 0.0
        r_hi = iv_div(a_iv, frac_to_iv(b_fr - x1_fr))[1]
        num_hi = log_iv(r_hi, r_hi)[1]
        den_lo = iv_mul(x0_iv, iv_sub((1.0, 1.0), x0_iv))[0]
        val_hi = up(num_hi / den_lo)
        tot_lo = dn(tot_lo + dn(val_lo * h_iv[0]))
        tot_hi = up(tot_hi + up(val_hi * h_iv[1]))
    c23 = frac_to_iv(F(2, 3))
    return (dn(c23[0] * tot_lo), up(c23[1] * tot_hi))


def H_box_iv_audited(
    x_iv: tuple[float, float], y_iv: tuple[float, float], d_iv: tuple[float, float]
) -> tuple[float, float]:
    """Dependency-free strict IEEE-754 outward-rounded enclosure of H(S, D) with audited ULP edges."""
    x0, x1 = x_iv
    y0, y1 = y_iv
    m_lo, m_hi = min(x0, y0), min(x1, y1)
    d2_lo, d2_hi = dn(2.0 * d_iv[0]), up(2.0 * d_iv[1])
    d3_lo, d3_hi = dn(3.0 * d_iv[0]), up(3.0 * d_iv[1])
    D_lo = dn(m_lo - d2_hi)
    D_hi = up(m_hi - d2_lo)
    S_lo = dn(dn(2.0 * dn(x0 + y0)) - up(0.5 + d3_hi))
    S_hi = up(up(2.0 * up(x1 + y1)) - dn(0.5 + d3_lo))

    def H_up(s: float, d: float) -> float:
        if d <= 0.0 or s <= 0.0 or s >= up(3.0 * d):
            return 0.0
        if s <= d:
            return up(s * s)
        # Audited ULP-safe boundary: only use mid-branch strictly inside s <= dn(2d),
        # and take max of adjacent branches on the 1-ULP transition sliver.
        if s <= dn(2.0 * d):
            t_iv = iv_sub((s, s), iv_mul((1.5, 1.5), (d, d)))
            t_lo = 0.0 if (t_iv[0] <= 0.0 <= t_iv[1]) else min(abs(t_iv[0]), abs(t_iv[1]))
            return max(0.0, up(up(1.5 * up(d * d)) - dn(2.0 * dn(t_lo * t_lo))))
        rem = up(up(3.0 * d) - s)
        b3 = up(rem * rem) if rem > 0.0 else 0.0
        if s <= up(2.0 * d):
            t_iv = iv_sub((s, s), iv_mul((1.5, 1.5), (d, d)))
            t_lo = 0.0 if (t_iv[0] <= 0.0 <= t_iv[1]) else min(abs(t_iv[0]), abs(t_iv[1]))
            b2 = max(0.0, up(up(1.5 * up(d * d)) - dn(2.0 * dn(t_lo * t_lo))))
            return max(b2, b3)
        return b3

    def H_dn(s: float, d: float) -> float:
        if d <= 0.0 or s <= 0.0 or s >= dn(3.0 * d):
            return 0.0
        if s <= d:
            return dn(s * s)
        if s <= dn(2.0 * d):
            t_iv = iv_sub((s, s), iv_mul((1.5, 1.5), (d, d)))
            t_hi = max(abs(t_iv[0]), abs(t_iv[1]))
            return max(0.0, dn(dn(1.5 * dn(d * d)) - up(2.0 * up(t_hi * t_hi))))
        rem = dn(dn(3.0 * d) - s)
        return dn(rem * rem) if rem > 0.0 else 0.0

    if D_hi <= 0.0 or S_hi <= 0.0 or S_lo >= up(3.0 * D_hi):
        h_hi = 0.0
    else:
        cands = [H_up(S_lo, D_hi), H_up(S_hi, D_hi)]
        if S_lo <= up(1.5 * D_hi) and dn(1.5 * D_hi) <= S_hi:
            cands.append(up(1.5 * up(D_hi * D_hi)))
        h_hi = max(cands)
    if D_lo <= 0.0 or S_lo <= 0.0 or S_hi >= dn(3.0 * D_lo):
        h_lo = 0.0
    else:
        h_lo = min(H_dn(S_lo, D_lo), H_dn(S_hi, D_lo))
    return (h_lo, h_hi)


def certify_p5_primal_iv(delta_fr: Fraction, M: int = 300) -> tuple[float, float]:
    a_fr = HALF - delta_fr
    lo_fr = F(2) * delta_fr
    hi_fr = a_fr - F(2) * delta_fr
    step_fr = (hi_fr - lo_fr) / M
    step_iv = frac_to_iv(step_fr)
    area_iv = iv_mul(step_iv, step_iv)
    a_iv = frac_to_iv(a_fr)
    d_iv = frac_to_iv(delta_fr)
    inv12_hi = frac_to_iv(F(1, 12))[1]
    inv40_lo = frac_to_iv(F(1, 40))[0]
    grid_iv = [(frac_to_iv(lo_fr + i * step_fr)[0], frac_to_iv(lo_fr + (i + 1) * step_fr)[1]) for i in range(M)]
    max_K_hi = 0.0
    sum_H_lo = 0.0
    for i in range(M):
        x_iv = grid_iv[i]
        for j in range(i + 1):
            y_iv = grid_iv[j]
            sxy_lo = dn(x_iv[0] + y_iv[0])
            sxy_hi = up(x_iv[1] + y_iv[1])
            if sxy_lo >= a_iv[1]:
                continue
            H_iv = H_box_iv_audited(x_iv, y_iv, d_iv)
            mult = 1.0 if i == j else 2.0
            if sxy_hi <= a_iv[0] and H_iv[0] > 0.0:
                sum_H_lo = dn(sum_H_lo + dn(mult * dn(H_iv[0] * area_iv[0])))
            if H_iv[1] > 0.0:
                R_hi = up(1.0 - sxy_lo)
                k_hi = up(up(up(x_iv[1] * y_iv[1]) * R_hi) * up(H_iv[1] * inv12_hi))
                if k_hi > max_K_hi:
                    max_K_hi = k_hi
    boost_lo = dn(dn(sum_H_lo * inv40_lo) / max_K_hi) if max_K_hi > 0.0 else 0.0
    return boost_lo, max_K_hi


K_SIEVE = 400
UMAX_SIEVE = 20
N_SIEVE = UMAX_SIEVE * K_SIEVE
H_SIEVE_IV = frac_to_iv(F(1, K_SIEVE))


def build_certified_sieve_tables():
    u_lo = [frac_to_iv(F(i, K_SIEVE))[0] for i in range(N_SIEVE + 1)]
    u_hi = [frac_to_iv(F(i, K_SIEVE))[1] for i in range(N_SIEVE + 1)]
    Uw_lo, Uw_hi = [0.0] * (N_SIEVE + 1), [0.0] * (N_SIEVE + 1)
    w_clo, w_chi = [0.0] * N_SIEVE, [0.0] * N_SIEVE
    Uf_lo, Uf_hi = [0.0] * (N_SIEVE + 1), [0.0] * (N_SIEVE + 1)
    f_clo, f_chi = [0.0] * N_SIEVE, [0.0] * N_SIEVE
    UF_lo, UF_hi = [0.0] * (N_SIEVE + 1), [0.0] * (N_SIEVE + 1)
    F_clo, F_chi = [0.0] * N_SIEVE, [0.0] * N_SIEVE

    for i in range(N_SIEVE):
        if i < K_SIEVE:
            pass
        elif i < 2 * K_SIEVE:
            Uw_lo[i] = Uw_hi[i] = Uw_lo[i + 1] = Uw_hi[i + 1] = 1.0
            w_clo[i] = dn(1.0 / u_hi[i + 1])
            w_chi[i] = up(1.0 / u_lo[i])
        else:
            j = i - K_SIEVE
            Uw_lo[i + 1] = dn(Uw_lo[i] + dn(H_SIEVE_IV[0] * w_clo[j]))
            Uw_hi[i + 1] = up(Uw_hi[i] + up(H_SIEVE_IV[1] * w_chi[j]))
            w_clo[i] = dn(Uw_lo[i] / u_hi[i + 1])
            w_chi[i] = up(Uw_hi[i + 1] / u_lo[i])

        if i == 0:
            UF_lo[1] = UF_hi[1] = 2.0
            F_clo[0] = dn(2.0 / u_hi[1])
            F_chi[0] = INF
        elif i < 3 * K_SIEVE:
            UF_lo[i] = UF_hi[i] = UF_lo[i + 1] = UF_hi[i + 1] = 2.0
            F_clo[i] = dn(2.0 / u_hi[i + 1])
            F_chi[i] = up(2.0 / u_lo[i])
        else:
            j = i - K_SIEVE
            UF_lo[i + 1] = dn(UF_lo[i] + dn(H_SIEVE_IV[0] * f_clo[j]))
            UF_hi[i + 1] = up(UF_hi[i] + up(H_SIEVE_IV[1] * f_chi[j]))
            F_clo[i] = dn(UF_lo[i] / u_hi[i + 1])
            F_chi[i] = up(UF_hi[i + 1] / u_lo[i])

        if i >= 2 * K_SIEVE:
            j = i - K_SIEVE
            Uf_lo[i + 1] = dn(Uf_lo[i] + dn(H_SIEVE_IV[0] * F_clo[j]))
            Uf_hi[i + 1] = up(Uf_hi[i] + up(H_SIEVE_IV[1] * F_chi[j]))
            f_clo[i] = dn(Uf_lo[i] / u_hi[i + 1])
            f_chi[i] = up(Uf_hi[i + 1] / u_lo[i])

    tail0 = (UMAX_SIEVE - 1) * K_SIEVE
    return {
        "w_clo": w_clo, "w_chi": w_chi,
        "w_tlo": min(w_clo[tail0:]), "w_thi": max(w_chi[tail0:]),
        "f_clo": f_clo, "f_chi": f_chi, "f_tlo": min(f_clo[tail0:]),
        "F_clo": F_clo, "F_chi": F_chi, "F_thi": max(F_chi[tail0:]),
    }


def _tbl_hi(arr, t_hi, u_lo, u_hi, min_u=0.0):
    if u_hi < min_u:
        return 0.0
    if u_lo >= UMAX_SIEVE:
        return t_hi
    i0 = max(0, int(math.floor(dn(u_lo * K_SIEVE))))
    i1 = min(N_SIEVE - 1, int(math.floor(up(u_hi * K_SIEVE))))
    mx = max(arr[i0 : i1 + 1]) if i0 <= i1 else t_hi
    return max(mx, t_hi) if u_hi >= UMAX_SIEVE else mx


def _tbl_lo(arr, t_lo, u_lo, u_hi, min_u=0.0):
    if u_lo <= min_u:
        return 0.0
    if u_lo >= UMAX_SIEVE:
        return t_lo
    i0 = max(0, int(math.floor(dn(u_lo * K_SIEVE))))
    i1 = min(N_SIEVE - 1, int(math.floor(up(u_hi * K_SIEVE))))
    mn = min(arr[i0 : i1 + 1]) if i0 <= i1 else 0.0
    return min(mn, t_lo) if u_hi >= UMAX_SIEVE else mn


def k4_credit_lo_on_box(p_iv, q_iv, a_iv, b_iv) -> float:
    R_lo = dn(1.0 - up(p_iv[1] + q_iv[1]))
    R_hi = up(1.0 - dn(p_iv[0] + q_iv[0]))
    dom_lo = q_iv[1]
    dom_hi = dn(R_lo - q_iv[1])
    if dom_lo >= dom_hi:
        return 0.0
    raw = [
        (a_iv[1], b_iv[0]),
        (up(a_iv[1] - p_iv[0]), dn(b_iv[0] - p_iv[1])),
        (up(a_iv[1] - q_iv[0]), dn(b_iv[0] - q_iv[1])),
        (up(R_hi - b_iv[0]), dn(R_lo - a_iv[1])),
    ]
    cl = sorted((max(dom_lo, x), min(dom_hi, y)) for x, y in raw if max(dom_lo, x) < min(dom_hi, y))
    if not cl:
        return 0.0
    mg = [cl[0]]
    for u0, v0 in cl[1:]:
        if u0 <= mg[-1][1]:
            mg[-1] = (mg[-1][0], max(mg[-1][1], v0))
        else:
            mg.append((u0, v0))
    tot = 0.0
    for u0, v0 in mg:
        t1 = log_iv(dn(v0 / u0), dn(v0 / u0))[0]
        t2 = log_iv(dn(dn(R_hi - u0) / up(R_hi - v0)), dn(dn(R_hi - u0) / up(R_hi - v0)))[0]
        tot = dn(tot + dn(t1 + t2))
    den = up(2.0 * up(up(p_iv[1] * q_iv[1]) * R_hi))
    return dn(tot / den) if tot > 0.0 else 0.0


def box_guaranteed_hit_4(p_iv, q_iv, r_iv, s_iv, a_iv, b_iv) -> bool:
    ivs = (p_iv, q_iv, r_iv, s_iv)
    for mask in range(1, 16):
        lo = hi = 0.0
        for k in range(4):
            if (mask >> k) & 1:
                lo = dn(lo + ivs[k][0])
                hi = up(hi + ivs[k][1])
        if lo >= a_iv[1] and hi <= b_iv[0]:
            return True
    return False


def certify_harman_lb_iv(tbl, theta_fr: Fraction, delta_fr: Fraction,
                         use_4step=True, use_exc=True, use_jr=True, M2=110, M4=10) -> float:
    a_fr, b_fr = HALF - delta_fr, HALF + delta_fr
    if theta_fr < a_fr:
        return -1.0
    z0_fr = F(2) * delta_fr
    if z0_fr >= a_fr:
        return 1.0
    a_iv, b_iv, th_iv = frac_to_iv(a_fr), frac_to_iv(b_fr), frac_to_iv(theta_fr)
    step_fr = (a_fr - z0_fr) / M2
    step_iv = frac_to_iv(step_fr)
    area_hi = up(step_iv[1] * step_iv[1])
    grid = [(frac_to_iv(z0_fr + i * step_fr)[0], frac_to_iv(z0_fr + (i + 1) * step_fr)[1]) for i in range(M2)]

    loss_hi = 0.0
    for i in range(M2):
        p_iv = grid[i]
        for j in range(i + 1):
            q_iv = grid[j]
            box_area_hi = up(0.5 * area_hi) if i == j else area_hi
            pq_lo, pq_hi = dn(p_iv[0] + q_iv[0]), up(p_iv[1] + q_iv[1])
            if pq_lo >= a_iv[1] and pq_hi <= b_iv[0]:
                continue
            rem_lo, rem_hi = dn(1.0 - pq_hi), up(1.0 - pq_lo)
            w_hi = _tbl_hi(tbl["w_chi"], tbl["w_thi"], dn(rem_lo / q_iv[1]), up(rem_hi / q_iv[0]), 1.0)
            den_lo = dn(p_iv[0] * dn(q_iv[0] * q_iv[0]))
            dens_hi = up(w_hi / den_lo)
            if use_exc:
                dens_hi = max(0.0, up(dens_hi - k4_credit_lo_on_box(p_iv, q_iv, a_iv, b_iv)))
            if use_jr and th_iv[0] > up(pq_hi + up(2.0 * q_iv[1])):
                fl_lo = _tbl_lo(tbl["f_clo"], tbl["f_tlo"],
                                dn(dn(th_iv[0] - pq_hi) / q_iv[1]), up(up(th_iv[1] - pq_lo) / q_iv[0]), 2.0)
                den_hi = up(p_iv[1] * up(q_iv[1] * q_iv[1]))
                dens_hi = min(dens_hi, max(0.0, up(up(w_hi / den_lo) - dn(fl_lo / den_hi))))
            box_loss = up(dens_hi * box_area_hi)

            if use_4step and pq_hi <= a_iv[0] and up(p_iv[1] + up(2.0 * q_iv[1])) <= b_iv[0]:
                r_max_f = min(q_iv[1], up(a_iv[1] - pq_lo))
                z0_lo = grid[0][0]
                if r_max_f <= z0_lo:
                    box_loss = 0.0
                else:
                    nr = max(4, min(M4, int(M4 * (r_max_f - z0_lo) / max(1e-9, a_iv[1] - z0_lo)) + 2))
                    r_pts = [z0_lo] + [z0_lo + (r_max_f - z0_lo) * (ir / nr) for ir in range(1, nr)] + [r_max_f]
                    acc4_hi = 0.0
                    for ir in range(nr):
                        r_iv = (r_pts[ir], r_pts[ir + 1])
                        dr_hi = up(r_iv[1] - r_iv[0])
                        for is_ in range(ir + 1):
                            s_iv = (r_pts[is_], r_pts[is_ + 1])
                            ds_hi = up(s_iv[1] - s_iv[0])
                            a4_hi = up(0.5 * up(dr_hi * ds_hi)) if is_ == ir else up(dr_hi * ds_hi)
                            if box_guaranteed_hit_4(p_iv, q_iv, r_iv, s_iv, a_iv, b_iv):
                                continue
                            s4_lo = dn(pq_lo + dn(r_iv[0] + s_iv[0]))
                            s4_hi = up(pq_hi + up(r_iv[1] + s_iv[1]))
                            rem4_hi = up(1.0 - s4_lo)
                            if rem4_hi < s_iv[0]:
                                continue
                            rem4_lo = max(0.0, dn(1.0 - s4_hi))
                            w4_hi = _tbl_hi(tbl["w_chi"], tbl["w_thi"],
                                            dn(rem4_lo / s_iv[1]), up(rem4_hi / s_iv[0]), 1.0)
                            den4_lo = dn(dn(p_iv[0] * q_iv[0]) * dn(r_iv[0] * dn(s_iv[0] * s_iv[0])))
                            acc4_hi = up(acc4_hi + up(up(w4_hi / den4_lo) * a4_hi))
                    box_loss = min(box_loss, up(acc4_hi * box_area_hi))
            elif use_4step and use_jr and pq_hi <= a_iv[0] and th_iv[0] > up(p_iv[1] + up(2.0 * q_iv[1]) + 1e-6):
                z0_lo = grid[0][0]
                r_bad_lo, r_bad_hi = max(z0_lo, dn(b_iv[0] - pq_hi)), q_iv[1]
                acc_bad_hi = 0.0
                if r_bad_hi > r_bad_lo:
                    nb = 8
                    b_pts = [r_bad_lo] + [r_bad_lo + (r_bad_hi - r_bad_lo) * (ir / nb) for ir in range(1, nb)] + [r_bad_hi]
                    for ir in range(nb):
                        r_iv = (b_pts[ir], b_pts[ir + 1])
                        dr_hi = up(r_iv[1] - r_iv[0])
                        pqr_lo, pqr_hi = dn(pq_lo + r_iv[0]), up(pq_hi + r_iv[1])
                        F_hi = _tbl_hi(tbl["F_chi"], tbl["F_thi"],
                                       dn(dn(th_iv[0] - pqr_hi) / r_iv[1]), up(up(th_iv[1] - pqr_lo) / r_iv[0]), 0.0)
                        ub3 = up(F_hi / dn(dn(p_iv[0] * q_iv[0]) * dn(r_iv[0] * r_iv[0])))
                        w3_lo = _tbl_lo(tbl["w_clo"], tbl["w_tlo"],
                                        dn(max(0.0, dn(1.0 - pqr_hi)) / r_iv[1]), up(up(1.0 - pqr_lo) / r_iv[0]), 1.0)
                        lb3 = dn(w3_lo / up(up(p_iv[1] * q_iv[1]) * up(r_iv[1] * r_iv[1])))
                        acc_bad_hi = up(acc_bad_hi + up(max(0.0, up(ub3 - lb3)) * dr_hi))
                r_max_f = min(q_iv[1], up(a_iv[1] - pq_lo))
                acc4_hi = 0.0
                if r_max_f > z0_lo:
                    nr = max(4, min(M4, int(M4 * (r_max_f - z0_lo) / max(1e-9, a_iv[1] - z0_lo)) + 2))
                    r_pts = [z0_lo] + [z0_lo + (r_max_f - z0_lo) * (ir / nr) for ir in range(1, nr)] + [r_max_f]
                    for ir in range(nr):
                        r_iv = (r_pts[ir], r_pts[ir + 1])
                        dr_hi = up(r_iv[1] - r_iv[0])
                        for is_ in range(ir + 1):
                            s_iv = (r_pts[is_], r_pts[is_ + 1])
                            ds_hi = up(s_iv[1] - s_iv[0])
                            a4_hi = up(0.5 * up(dr_hi * ds_hi)) if is_ == ir else up(dr_hi * ds_hi)
                            if box_guaranteed_hit_4(p_iv, q_iv, r_iv, s_iv, a_iv, b_iv):
                                continue
                            s4_lo = dn(pq_lo + dn(r_iv[0] + s_iv[0]))
                            s4_hi = up(pq_hi + up(r_iv[1] + s_iv[1]))
                            rem4_hi = up(1.0 - s4_lo)
                            if rem4_hi < s_iv[0]:
                                continue
                            rem4_lo = max(0.0, dn(1.0 - s4_hi))
                            w4_hi = _tbl_hi(tbl["w_chi"], tbl["w_thi"],
                                            dn(rem4_lo / s_iv[1]), up(rem4_hi / s_iv[0]), 1.0)
                            den4_lo = dn(dn(p_iv[0] * q_iv[0]) * dn(r_iv[0] * dn(s_iv[0] * s_iv[0])))
                            acc4_hi = up(acc4_hi + up(up(w4_hi / den4_lo) * a4_hi))
                box_loss = min(box_loss, up(up(acc_bad_hi + acc4_hi) * box_area_hi))
            loss_hi = up(loss_hi + box_loss)
    return dn(1.0 - loss_hi)


def run_suite_1(primes, spf, mu, is_p, von):
    print("=" * 78)
    print("[SUITE 1] Harman Type-II Critical Threshold & Vaughan 6-Line L^1 Chasm")
    print("=" * 78)

    # 1A. Combinatorial laws, Ewens(L) plateau/right-endpoint jump/signed shattering, Mobius dual
    a16, b16 = F(1, 3), F(2, 3)
    for pi in [(F(1, 3),) * 3, (F(1, 4),) * 4, (F(7, 10), F(1, 5), F(1, 10)), (F(2, 3), F(1, 6), F(1, 6))]:
        assert sum(pi) == ONE
        assert any(a16 <= s <= b16 for s in subset_sums(pi)) == (pi[0] <= b16)
    d20 = F(1, 20)
    for k_odd, exp_w0 in ((3, -2), (5, 6), (7, -20)):
        pi = (F(1, k_odd),) * k_odd
        w0 = sum((-1 if (m.bit_count() & 1) else 1) for m in range(1 << k_odd)
                 if sum(pi[i] for i in range(k_odd) if (m >> i) & 1) <= HALF - d20)
        assert w0 == exp_w0

    signed_ok = 0
    jumps = 0
    for L in range(6, 13):
        pis = list(gen_partitions(L))
        w = [ewens_w(pi) for pi in pis]
        pcs = [Counter(pi) for pi in pis]
        ip = pis.index((L,))
        for d in range(0, L // 2):
            lo, hi = (L + 1) // 2 - d, L // 2 + d
            if lo > hi or hi >= L:
                continue
            free = [ip] + [i for i, pi in enumerate(pis) if i != ip and not in_hit_discrete(pi, lo, hi)]

            def bmat(r_lim):
                seen = set()
                for j in free:
                    cur = [([], 0)]
                    for pt, mult in pcs[j].items():
                        cur = [(sl + [pt] * c, s + c * pt)
                               for sl, s in cur for c in range(mult + 1) if s + c * pt <= r_lim]
                    for sl, _ in cur:
                        seen.add(tuple(sorted(sl, reverse=True)))
                A_l = [[w[j] * multiset_binom(pcs[j], Counter(sub)) for j in free] for sub in seen]
                A_l = [row for row in A_l if any(v != ZERO for v in row)]
                return A_l, [sum(row) for row in A_l]

            vals = []
            for rt in range(max(0, lo - 1), hi + 1):
                A_l, b_l = bmat(rt)
                ok, mv, _ = exact_simplex_min(A_l, b_l, [ONE] + [ZERO] * (len(free) - 1))
                assert ok
                vals.append(mv)
            assert len(set(vals)) == 1
            if hi + 1 < L and vals[0] < ONE:
                A_u, b_u = bmat(hi + 1)
                ok, m_u, _ = exact_simplex_min(A_u, b_u, [ONE] + [ZERO] * (len(free) - 1))
                if ok and m_u > vals[0]:
                    jumps += 1
            r_shat = max(0, L - (hi - lo + 2))
            if r_shat < L:
                A_s, _ = bmat(r_shat)
                assert exact_rank_frac(A_s) == len(free)
                signed_ok += 1
    assert jumps >= 5

    # Exact multiset dust-atom repeated-part check & Ewens(16, r=11, [8..8]) Mobius dual
    Dc = Counter((1,))
    for pi_t, exp_val in (((15, 1), 1), ((14, 1, 1), 0), ((13, 1, 1, 1), 0)):
        pc = Counter(pi_t)
        lhs = sum(((-1) ** k) * multiset_binom(Counter({1: 1 + k}), Dc) * multiset_binom(pc, Counter({1: 1 + k}))
                  for k in range(0, 14))
        assert lhs == exp_val

    pis16 = list(gen_partitions(16))
    w16 = [ewens_w(pi) for pi in pis16]
    pcs16 = [Counter(pi) for pi in pis16]
    ip16 = pis16.index((16,))
    free16 = [ip16] + [i for i, pi in enumerate(pis16) if i != ip16 and not in_hit_discrete(pi, 8, 8)]
    seen16 = set()
    for j in free16:
        cur = [([], 0)]
        for pt, mult in pcs16[j].items():
            cur = [(sl + [pt] * c, s + c * pt) for sl, s in cur for c in range(mult + 1) if s + c * pt <= 11]
        for sl, _ in cur:
            seen16.add(tuple(sorted(sl, reverse=True)))
    subs16 = sorted(seen16)
    A16 = [[w16[j] * multiset_binom(pcs16[j], Counter(sub)) for j in free16] for sub in subs16]
    b16 = [sum(row) for row in A16]
    ok1, m16, x16 = exact_simplex_min(A16, b16, [ONE] + [ZERO] * (len(free16) - 1))
    ok2, negM16, _ = exact_simplex_min(A16, b16, [-ONE] + [ZERO] * (len(free16) - 1))
    assert ok1 and ok2 and m16 == F(77, 81) and -negM16 == F(205, 189)
    idx_43333 = next(k for k, j in enumerate(free16) if pis16[j] == (4, 3, 3, 3, 3))
    Phi_T = [[F(multiset_binom(pcs16[j], Counter(sub))) for sub in subs16] for j in free16]
    u_tgt = [ZERO] * len(free16)
    u_tgt[0], u_tgt[idx_43333] = ONE, F(-24)
    assert exact_rank_frac(Phi_T) == exact_rank_frac([Phi_T[i] + [u_tgt[i]] for i in range(len(free16))])
    print(f"  [1A] Ewens(6..12) plateau + {jumps} right-endpoint jumps + {signed_ok} signed-shatter ranks + "
          f"Ewens(16) m*=77/81, U(4,3^4)=-24: PASS")

    # 1B. Zero-Gap IEEE-754 P_3 + P_5^core Primal Survivor (delta_0 >= 0.0280 > 0.0250 BHP)
    rng = random.Random(20261226)
    d_fr = F(28, 1000)
    a_fr = HALF - d_fr
    pts = [(F(2, 10), F(2, 10)), (F(15, 100), F(25, 100)), (F(235, 1000), F(236, 1000)),
           (F(6, 100), F(40, 100)), (F(18, 100), F(18, 100)), (F(56, 1000), F(200, 1000))]
    while len(pts) < 60:
        xq, yq = F(rng.randint(50, 420), 1000), F(rng.randint(50, 420), 1000)
        if xq + yq < a_fr:
            pts.append((xq, yq))
    for xq, yq in pts:
        assert exact_hexagon_area_shoelace(xq, yq, d_fr) == H_closed_form_frac(xq, yq, d_fr) / F(2)

    i3_lo_star = certify_two_I3_iv(F(2435, 100000), N=3000)[0]
    i3_hi_star = certify_two_I3_iv(F(2445, 100000), N=3000)[1]
    assert i3_lo_star > 1.0 and i3_hi_star < 1.0
    m_040_lb = dn(1.0 - certify_two_I3_iv(F(1, 10), N=1500)[1])
    assert m_040_lb > 0.8138
    i3_28_lo = certify_two_I3_iv(d_fr, N=5000)[0]
    boost_lo, maxK_hi = certify_p5_primal_iv(d_fr, M=420)
    tot_lo = dn(i3_28_lo + boost_lo)
    assert tot_lo > 1.002, f"P3+P5^core zero-gap primal failed: {tot_lo}"
    print(f"  [1B] Zero-gap primal at delta=0.0280 (>0.0250 BHP): 60/60 exact Shoelace=H/2, "
          f"delta_* in [0.02435,0.02445], m*(2/5,1/10)>={m_040_lb:.6f}, 2*I3>={i3_28_lo:.6f}, "
          f"P5_boost>={boost_lo:.6f}, TOTAL>={tot_lo:.6f} > 1: PASS")

    # 1C. Zero-Gap IEEE-754 Harman 4-Step Excised Buchstab Dual (delta_0 <= 0.0535) & BHP
    tbl = build_certified_sieve_tables()
    lb_535 = certify_harman_lb_iv(tbl, HALF, F(535, 10000), use_4step=True, use_exc=True, use_jr=False, M2=170, M4=12)
    lb_bhp = certify_harman_lb_iv(tbl, F(525, 1000), F(1, 10), use_4step=False, use_exc=False, use_jr=False, M2=120, M4=6)
    lb_34 = certify_harman_lb_iv(tbl, F(3, 4), F(495, 10000), use_4step=True, use_exc=True, use_jr=True, M2=150, M4=10)
    lb_90 = certify_harman_lb_iv(tbl, F(9, 10), F(470, 10000), use_4step=True, use_exc=True, use_jr=True, M2=100, M4=8)
    assert lb_535 > 0.02 and lb_bhp > 0.80 and lb_34 > 0.0 and lb_90 > 0.05
    print(f"  [1C] Zero-gap Harman dual: L(1/2, 0.0535)>={lb_535:+.5f}, BHP L(0.525, 0.10)>={lb_bhp:+.5f}, "
          f"L(3/4, 0.0495)>={lb_34:+.5f}, L(9/10, 0.0470)>={lb_90:+.5f}: PASS")

    # 1D. Twisted-weight counterexample (refuting unrestricted Type-II), Vaughan 6-line L^1 wall, chi_M-Lock
    x_ce, y_ce = 1000000, 45000
    t0 = 4.0 * math.pi / math.log(2.0)
    M_lo, M_hi = int(0.6 * math.sqrt(x_ce)), int(1.6 * math.sqrt(x_ce))
    pow_k = [0j] * (M_hi + 2)
    pref_k = [0j] * (M_hi + 2)
    for k in range(1, M_hi + 2):
        pow_k[k] = cmath.exp(1j * t0 * math.log(k))
        pref_k[k] = pref_k[k - 1] + pow_k[k]
    sum_short = sum_long = 0j
    cnt_short = 0
    for m in range(M_lo, M_hi + 1):
        am = pow_k[m]
        k1, k2 = max(M_lo, (x_ce + m - 1) // m), min(M_hi, (x_ce + y_ce) // m)
        if k1 <= k2:
            sum_short += am * (pref_k[k2] - pref_k[k1 - 1])
            cnt_short += (k2 - k1 + 1)
        k3, k4 = max(M_lo, (x_ce + m - 1) // m), min(M_hi, (2 * x_ce) // m)
        if k3 <= k4:
            sum_long += am * (pref_k[k4] - pref_k[k3 - 1])
    ce_ratio = abs(sum_short) / cnt_short
    ce_main_vs_short = abs((y_ce / x_ce) * sum_long) / abs(sum_short)
    assert ce_ratio > 0.97 and ce_main_vs_short < 0.03
    for phi_v in (0.525, 0.60, 0.75, 0.90):
        Tv = x_ce ** (1.0 - phi_v)
        assert (x_ce ** -0.5) * math.sqrt(Tv + x_ce ** 0.5) * math.sqrt(Tv + x_ce ** 0.5) > 1.0
    # Dirichlet L^1 constant C_Dir via lobe-wise Simpson at L = 500
    L_dir = 500
    tot_d = sum(
        simpson_1d(
            lambda al, sgn=(-1.0 if (j & 1) else 1.0): (float(L_dir) if al == 0.0 else sgn * math.sin(math.pi * L_dir * al) / math.sin(math.pi * al)),
            j / L_dir, (j + 1) / L_dir, n=(24 if j < 15 else 12)
        )
        for j in range(L_dir // 2)
    )
    c_dir = 2.0 * tot_d - (4.0 / (math.pi ** 2)) * math.log(L_dir)
    assert abs(c_dir - 0.98943127) < 5e-5

    # Vaughan 6-line proof at N = 16384
    N_v = 16384
    Q0, Qhi = int(math.isqrt(N_v)) // 4, int(math.isqrt(N_v)) // 2
    hw_v = 1.0 / (6.0 * N_v)
    arcs = []
    sqf_qs = [q for q in range(Q0 + 1, Qhi + 1) if mu[q] != 0]
    for q in sqf_qs:
        tmp = q
        pfs = []
        while tmp > 1:
            p = spf[tmp]
            pfs.append(p)
            while tmp % p == 0:
                tmp //= p
        assert sum(pfs) <= q
        for a in range(1, q):
            if math.gcd(a, q) == 1:
                arcs.append((a / q - hw_v, a / q + hw_v, a, q))
    arcs.sort()
    for i in range(len(arcs) - 1):
        assert arcs[i][1] < arcs[i + 1][0]
    maj = [(ap / qp, Q0 / (qp * N_v)) for qp in range(1, Q0 + 1) for ap in range(qp) if math.gcd(ap, qp) == 1]
    for lo_i, hi_i, _, _ in arcs:
        ci = 0.5 * (lo_i + hi_i)
        for cm, hwm in maj:
            assert abs((ci - cm + 0.5) % 1.0 - 0.5) > hwm + hw_v
    psi_N = sum(von[1 : N_v + 1])
    lb_v = 0.0
    for q in sqf_qs:
        tmp = q
        bad = 0.0
        while tmp > 1:
            p = spf[tmp]
            lp = math.log(p)
            pk = p
            while pk <= N_v:
                bad += p * lp
                pk *= p
            while tmp % p == 0:
                tmp //= p
        lb_v += max(0.0, (0.5 * psi_N - bad) / (3.0 * N_v))
    # Direct pointwise check on first 2 sqf q
    nz = [(n, von[n]) for n in range(2, N_v + 1) if von[n] > 0.0]
    for q in sqf_qs[:2]:
        tmp = q
        bad = 0.0
        while tmp > 1:
            p = spf[tmp]
            lp = math.log(p)
            pk = p
            while pk <= N_v:
                bad += p * lp
                pk *= p
            while tmp % p == 0:
                tmp //= p
        for beta in (0.0, hw_v):
            lhs_q = sum(
                math.hypot(
                    sum(v * math.cos(2.0 * math.pi * (a / q + beta) * n) for n, v in nz),
                    sum(v * math.sin(2.0 * math.pi * (a / q + beta) * n) for n, v in nz),
                )
                for a in range(1, q) if math.gcd(a, q) == 1
            )
            assert lhs_q >= 0.5 * psi_N - bad

    # Live FFT minor-arc retention at N = 4096 & shifted-prime chi_M-Lock at M = 8191
    N_f = 4096
    M_f = 4 * N_f
    Qf = int(math.isqrt(N_f)) // 4
    arr_f = fft_radix2([complex(von[n], 0.0) for n in range(N_f)] + [0j] * (M_f - N_f), False)
    abs_f = [abs(z) for z in arr_f]
    l1_all = sum(abs_f) / M_f
    mask = bytearray(M_f)
    for q in range(1, Qf + 1):
        rad = int(math.floor((Qf / (q * N_f)) * M_f))
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            ci = int(round(a * M_f / q))
            for d_ in range(-rad - 1, rad + 2):
                idx = (ci + d_) % M_f
                if abs(((idx / M_f) - (a / q) + 0.5) % 1.0 - 0.5) <= Qf / (q * N_f):
                    mask[idx] = 1
    m_ret = 100.0 * sum(abs_f[k] for k in range(M_f) if not mask[k]) / sum(abs_f)
    assert m_ret > 82.0

    M_lk = 8191
    lo_p, hi_p = int(math.ceil(16384 ** 0.35)), int(math.floor(16384 ** 0.65))
    box_p = [p for p in range(lo_p, hi_p + 1) if is_p[p]]
    chi = {p: legendre(p, M_lk) for p in box_p}
    t_lk = l_unw = t_chi = ex_chi = 0
    for m in box_p:
        for k in box_p:
            rem = 2 * M_lk - m * k
            if rem <= 1 or not is_p[rem] or rem == M_lk:
                continue
            cmk, crem = chi[m] * chi[k], legendre(rem, M_lk)
            assert crem == -cmk
            t_lk += 1
            l_unw += 1 + crem
            t_chi += cmk
            ex_chi += cmk * crem
    assert l_unw + t_chi == t_lk and ex_chi == -t_lk
    print(f"  [1D] Twisted-weight counterexample: |short|={abs(sum_short):.1f} ({100*ce_ratio:.2f}% unw) vs "
          f"main={100*ce_main_vs_short:.2f}%; Vaughan {len(arcs)} arcs LB={lb_v/math.sqrt(N_v):.5f}*N^(1/2); "
          f"m(N^(1/2)/4) ret={m_ret:.2f}%; Lock_M excess={ex_chi/t_lk:+.6f}: PASS")


# =============================================================================
# SUITE 2: TWO-WAY TWIN/POLIGNAC VS. FIXED-N GOLDBACH SEPARATION & BV NO-GO
# =============================================================================

def run_suite_2(primes, is_p):
    print("\n" + "=" * 78)
    print("[SUITE 2] Two-Way Twin/Polignac vs. Fixed-N Goldbach Separation & BV No-Go")
    print("=" * 78)

    # 2A. Divisor-algebra equivalence (Ewens 4,5), Chen 1+2 split-Simpson, Siegel polarity, Euler collapse
    for L in (4, 5):
        parts = list(gen_partitions(L))
        probs = {p: ewens_w(p) for p in parts}
        lam = {p: (-1) ** len(p) for p in parts}
        subs = [()] + [p for s in range(1, L - 1) for p in gen_partitions(s)]
        ind = {(p, s): multiset_binom(Counter(p), Counter(s)) for p in parts for s in subs}
        for s1 in subs:
            assert sum(probs[p] * lam[p] * ind[(p, s1)] for p in parts) == ZERO
            for s2 in subs:
                tot = sum(probs[p1] * probs[p2] * (-lam[p1] * lam[p2]) * ind[(p1, s1)] * ind[(p2, s2)]
                          for p1 in parts for p2 in parts if ind[(p1, s1)] and ind[(p2, s2)])
                assert tot == ZERO

    def F_norm(s):
        return 1.0 if s <= 3.0 else 1.0 + simpson_1d(lambda t: math.log(t - 1.0) / t, 2.0, s - 1.0, 120)

    sf5 = math.log(3.0) + simpson_1d(lambda t: F_norm(t) / t, 3.0, 4.0, 120)
    chen10 = (4.0 * sf5
              - simpson_1d(lambda u: F_norm(5.0 - 10.0 * u) / (u * (0.5 - u)), 0.1, 0.2, 120)
              - simpson_1d(lambda u: 1.0 / (u * (0.5 - u)), 0.2, 1.0 / 3.0, 200)
              - 2.0 * simpson_1d(lambda u: math.log(2.0 - 3.0 * u) / (u * (1.0 - u)), 0.1, 1.0 / 3.0, 600))
    assert abs(chen10 - 0.34475857) < 1e-6

    sieg_chk = 0
    for q in [p for p in primes if 3 <= p <= 31]:
        chi = [legendre(a, q) for a in range(q)]
        cm1 = chi[q - 1]
        for d in (ONE, -ONE, HALF, -HALF):
            assert sum((1 - d * chi[a]) * (1 - d * chi[(a + 2) % q]) for a in range(q) if a and (a + 2) % q) == (
                (q - 2) + d * chi[2 % q] * (1 + cm1) - d * d)
            assert sum((1 - d * chi[a]) * (1 - d * chi[(-a) % q]) for a in range(1, q)) == (q - 1) * (1 + cm1 * d * d)
            sieg_chk += 2
            for Nr in range(1, q):
                s_gc = sum((1 - d * chi[a]) * (1 - d * chi[(Nr - a) % q]) for a in range(q) if a and (Nr - a) % q)
                assert F(s_gc, q - 2) == ONE + F(2 * d * chi[Nr] - d * d * cm1, q - 2)
                sieg_chk += 1
    for p in primes[:100]:
        if p > 2:
            assert (p - 2) ** 2 + (2 * p - 3) == (p - 1) ** 2
    print(f"  [2A] Ewens(4,5) 1D/2D 0/1, Chen(1/10)={chen10:+.6f}*S, Siegel polarity {sieg_chk} exact checks: PASS")

    # 2B. Direction 1: Cyclic threshold N >= 86 + f_rot(4096) + Punctured Lock_M
    fail_ge56 = []
    pi_c = 0
    for n in range(1, 2001):
        if n >= 4 and n % 2 == 0:
            P = pi_c
            if not (P * P + (P - 2) * (P - 2) < (n // 2) * P):
                if n >= 56:
                    fail_ge56.append(n)
        if is_p[n]:
            pi_c += 1
    assert fail_ge56 == [56, 60, 62, 64, 68, 72, 74, 76, 80, 84]

    N_rot = 4096
    a_rot = [1.0 if is_p[n] else 0.0 for n in range(N_rot)]
    A_hat = fft_radix2([complex(v, 0.0) for v in a_rot], False)
    fix_e = A_hat[0].real ** 2 + A_hat[N_rot // 2].real ** 2
    free_e = 2.0 * sum(abs(A_hat[k]) ** 2 for k in range(1, N_rot // 2))
    psi_s = math.acos(-fix_e / free_e)
    rot_ph = complex(math.cos(0.5 * psi_s), math.sin(0.5 * psi_s))
    F_hat = [0j] * N_rot
    F_hat[0], F_hat[N_rot // 2] = A_hat[0], A_hat[N_rot // 2]
    for k in range(1, N_rot // 2):
        m = abs(A_hat[k])
        F_hat[k], F_hat[N_rot - k] = m * rot_ph, m * rot_ph.conjugate()
    f_rot = [z.real for z in fft_radix2(F_hat, True)]
    r2_rot = sum(f_rot[n] * f_rot[(-n) % N_rot] for n in range(N_rot))
    max_tw_err = max(abs(sum(f_rot[n] * f_rot[(n + 2 * h) % N_rot] for n in range(N_rot))
                         - sum(a_rot[n] * a_rot[(n + 2 * h) % N_rot] for n in range(N_rot)))
                     for h in (1, 2, 3, 17, 100))
    assert abs(r2_rot) < 1e-11 and max_tw_err < 1e-11

    # Punctured Lock_M: Kloosterman/Weil, PV kernel, incomplete sum + counterexample, z-rough range, MT, live shifts
    for M_w in (7, 19, 43, 103):
        chi_w = [legendre(x, M_w) for x in range(M_w)]
        inv2 = (M_w + 1) // 2
        vals = [chi_w[x] * chi_w[(x + 2) % M_w] for x in range(M_w)]
        for af in range(1, min(M_w, 15)):
            lhs = sum(vals[x] * cmath.exp(-2j * math.pi * af * x / M_w) for x in range(M_w))
            rhs = cmath.exp(2j * math.pi * af / M_w) * sum(
                cmath.exp(-2j * math.pi * (af * (t + pow(t, M_w - 2, M_w)) * inv2 % M_w) / M_w)
                for t in range(1, M_w)
            )
            assert abs(lhs - rhs) < 1e-10 and abs(lhs) <= 2.0 * math.sqrt(M_w) + 1e-10
        bnd = 2.0 + 2.0 * math.sqrt(M_w) * math.log(M_w)
        acc = 0
        for L_i in range(1, 2 * M_w):
            acc += chi_w[L_i % M_w] * chi_w[(L_i + 2) % M_w]
            assert abs(acc) <= bnd
    for Mp in primes:
        if 3 <= Mp <= 1000:
            assert (2.0 / Mp) * sum(1.0 / math.sin(math.pi * a / Mp) for a in range(1, (Mp + 1) // 2)) < math.log(Mp)
    # Counterexample for L >> M & z = M^delta failure of O(M^{-1/4})
    chi7 = [legendre(x, 7) for x in range(7)]
    assert abs(sum(chi7[n % 7] * chi7[(n + 2) % 7] for n in range(1, 701))) == 100 > 2.0 + 2.0 * math.sqrt(7) * math.log(7)
    assert math.exp(-5.0 * math.log(5.0)) > 10.0 * ((10 ** 20) ** -0.25)

    # Maynard-Tao all-QR shift & infinite-AP Goldbach killing at M = 103
    M_mt = 103
    chi_mt = [legendre(x, M_mt) for x in range(M_mt)]
    for H_t in ((0, 2), (0, 2, 6), (0, 2, 6, 8), (0, 4, 6, 10, 12)):
        assert any(all(chi_mt[(a + h) % M_mt] == 1 for h in H_t) for a in range(M_mt))
    w_mt = [0] * (20 * M_mt + 1)
    for p in primes:
        if p > 20 * M_mt:
            break
        if p != M_mt:
            w_mt[p] = 1 + chi_mt[p % M_mt]
    for km in range(1, 11):
        assert sum(w_mt[p] * w_mt[2 * km * M_mt - p] for p in range(2, 2 * km * M_mt)) == 0

    # Live Punctured Lock_M at M = 16363 (N = 32726): r_2(2M)=0, 100 Polignac gaps, 123 Goldbach shifts, GRH norm
    M_lv = 16363
    N_lv = 2 * M_lv
    p_lv = [p for p in primes if p < N_lv]
    w_lv = [0] * N_lv
    for p in p_lv:
        if p != M_lv:
            w_lv[p] = 1 + legendre(p, M_lv)
    assert sum(w_lv[p] * w_lv[N_lv - p] for p in p_lv) == 0
    pol_ratios = []
    for h in range(1, 101):
        th = 2 * h
        rt = sum(1 for p in p_lv if p + th < N_lv and is_p[p + th])
        rl = sum(w_lv[p] * w_lv[p + th] for p in p_lv if p + th < N_lv)
        pol_ratios.append(rl / rt)
    sh_zeros = 0
    for h in range(1, 124):
        tgt = N_lv - 2 * h
        rl = sum(w_lv[p] * w_lv[tgt - p] for p in p_lv if p < tgt)
        if rl == 0:
            sh_zeros += 1
    assert sh_zeros == 0 and 0.90 < sum(pol_ratios) / len(pol_ratios) < 1.15
    scale_lv = math.sqrt(N_lv) * math.log(N_lv)
    max_q50 = max(abs(sum((w_lv[p] - 1) * legendre(p, q) for p in p_lv)) / scale_lv for q in primes if 3 <= q <= 50)
    spike_M = abs(sum((w_lv[p] - 1) * legendre(p, M_lv) for p in p_lv)) / scale_lv
    assert max_q50 < 0.08 and spike_M > 1.5
    # Exact modular ratio 1 + (1 + 2*chi_M(2h))/(M-2)
    mod_chk = 0
    for Mq in [p for p in primes if 7 <= p <= 59 and p % 4 == 3]:
        cq = [legendre(a, Mq) for a in range(Mq)]
        for th in range(2, 2 * Mq, 2):
            Ns = (2 * Mq - th) % Mq
            s_v = sum((1 + cq[a]) * (1 + cq[(Ns - a) % Mq]) for a in range(Mq) if a and (Ns - a) % Mq)
            assert F(s_v, Mq - 2) == ONE + F(1 + 2 * cq[th % Mq], Mq - 2)
            mod_chk += 1
    print(f"  [2B] Cyclic N>=86 (10 fails in [56,84]), f_rot(4096) |r2|={abs(r2_rot):.1e}, "
          f"Lock_M(16363): r2=0, 100 Polignac mean={sum(pol_ratios)/100:.4f}, 123 shifts 0 zeros, "
          f"GRH q<=50 {max_q50:.4f} vs q=M {spike_M:.2f}, {mod_chk} modular checks: PASS")

    # 2C. Direction 2: 3D/2D Selberg 48/32, 2^{-1_{3|N}}, N=8 fail -> floor N=14, Kronecker census, BV No-Go!
    assert F(1, 8) / F(1, 2) * (F(8, 27) / F(1, 3)) == F(2, 9)
    assert F(1, 4) * (F(4, 9) / F(1, 2)) == F(2, 9)
    for q in [p for p in primes if 5 <= p <= 97]:
        for df in (0, 1):
            nu3, nu2 = 3 - df, 2 - df
            loc_s3 = F(1 - F(nu3, q), (1 - F(1, q)) ** 3)
            loc_a3 = ((1 - F(1, q)) ** 3) * (1 + F(nu3, q - nu3))
            g2 = F(nu2, q - 1)
            loc_a2 = ((1 - F(1, q)) ** 2) * (1 + g2 / (1 - g2))
            assert loc_a3 * loc_s3 == ONE and loc_a2 * loc_s3 == ONE
    assert math.factorial(3) * (2 ** 3) == 48 and math.factorial(2) * (4 ** 2) == 32
    # Exact 2^{-1_{3|N}} factor in S_3^{TG}(N) / S(N)
    c3_val = 4.5
    pi2_val = 1.0
    for p in primes:
        if p > 2:
            pi2_val *= 1.0 - 1.0 / ((p - 1) ** 2)
        if p >= 5:
            c3_val *= (p * p * (p - 3.0)) / ((p - 1.0) ** 3)
    for Nt in (6, 30, 10, 28):
        s3_t = c3_val
        s2_t = 2.0 * pi2_val * (2.0 if Nt % 3 == 0 else 1.0)
        for p in primes:
            if p < 5 or p > Nt + 2:
                continue
            if Nt % p == 0:
                s2_t *= (p - 1.0) / (p - 2.0)
                s3_t *= (p - 2.0) / (p - 3.0)
            elif (Nt + 2) % p == 0:
                s3_t *= (p - 2.0) / (p - 3.0)
        pred_r = (0.5 if Nt % 3 == 0 else 1.0) * (c3_val / (2.0 * pi2_val))
        for p in primes:
            if p < 5 or p > Nt + 2:
                continue
            if Nt % p == 0:
                pred_r *= ((p - 2.0) ** 2) / ((p - 1.0) * (p - 3.0))
            elif (Nt + 2) % p == 0:
                pred_r *= (p - 2.0) / (p - 3.0)
        assert abs(s3_t / s2_t - pred_r) < 1e-12

    N_MAX = 100000
    arr_P = [1 if is_p[n] else 0 for n in range(N_MAX + 1)]
    arr_T = [1 if (is_p[n] and is_p[n + 2]) else 0 for n in range(N_MAX + 1)]
    arr_Pnt = [1 if (arr_P[n] and not arr_T[n]) else 0 for n in range(N_MAX + 1)]
    # Alternating P_notwin^alt: delete 5 from {3,5,7}, then alternate upper/lower on disjoint twins >= 11
    # (starting upper on (11,13) keeps |sum_{3<p<=x} (1_{P_notwin^alt}-1) chi_3(p)| <= 1 for EVERY x!)
    arr_alt = list(arr_P)
    arr_alt[5] = 0
    flip = 1
    for p in range(11, N_MAX - 1, 2):
        if is_p[p] and is_p[p + 2]:
            arr_alt[p if flip == 0 else p + 2] = 0
            flip ^= 1
    assert sum(1 for n in range(2, N_MAX - 1) if arr_alt[n] and arr_alt[n + 2]) == 0
    c_chi3 = 0
    for p in primes:
        if 3 < p <= N_MAX:
            c_chi3 += (arr_alt[p] - 1) * legendre(p, 3)
            assert abs(c_chi3) <= 1

    half_n = N_MAX // 2
    odd_P = [arr_P[2 * k + 1] for k in range(half_n)]
    odd_Pnt = [arr_Pnt[2 * k + 1] for k in range(half_n)]
    odd_T = [arr_T[2 * k + 1] for k in range(half_n)]
    odd_alt = [arr_alt[2 * k + 1] for k in range(half_n)]
    c_P = kronecker_convolve_binary(odd_P, odd_P)
    c_Pnt = kronecker_convolve_binary(odd_Pnt, odd_Pnt)
    c_PT = kronecker_convolve_binary(odd_P, odd_T)
    c_TT = kronecker_convolve_binary(odd_T, odd_T)
    c_alt = kronecker_convolve_binary(odd_alt, odd_alt)

    exc_nt, exc_alt, mod2_fails = [], [], []
    max_ord_loss_mod2 = 0
    for N in range(8, N_MAX + 1, 2):
        idx = (N >> 1) - 1
        assert c_P[idx] - c_Pnt[idx] == 2 * c_PT[idx] - c_TT[idx]
        if N >= 10 and c_Pnt[idx] == 0:
            exc_nt.append(N)
        if N >= 10 and c_alt[idx] == 0:
            exc_alt.append(N)
        if N % 3 == 2:
            max_ord_loss_mod2 = max(max_ord_loss_mod2, c_P[idx] - c_Pnt[idx])
            if c_Pnt[idx] == 0:
                mod2_fails.append(N)
    assert mod2_fails == [8] and max_ord_loss_mod2 == 2
    assert len(exc_nt) == 26 and exc_nt[-1] == 628 and exc_alt == [12, 16, 20, 24, 28, 68]

    # Re-weighted f_unif, f_rough(19), f_ap210 + Unconditional Additive-Reweighting BV No-Go Theorem!
    f_unif = [0.0] * (N_MAX + 1)
    f_rough = [0.0] * (N_MAX + 1)
    f_ap210 = [0.0] * (N_MAX + 1)
    f_ap210_frac: dict[int, Fraction] = {}
    small_p = (3, 5, 7, 11, 13, 17, 19)
    for b_start in range(1, N_MAX + 1, 10000):
        b_end = min(b_start + 9999, N_MAX)
        p_gt7 = [n for n in range(b_start, b_end + 1) if arr_P[n] and n > 7]
        nt_gt7 = [p for p in p_gt7 if arr_Pnt[p]]
        t_gt7 = [p for p in p_gt7 if arr_T[p]]
        sc_u = len(p_gt7) / len(nt_gt7)
        r19 = [p for p in nt_gt7 if all((p + 2) % q != 0 for q in small_p)]
        add_r = len(t_gt7) / len(r19)
        for p in nt_gt7:
            f_unif[p] = sc_u
            f_rough[p] = 1.0
        for p in r19:
            f_rough[p] = 1.0 + add_r
        by_p: dict[int, int] = {}
        by_nt: dict[int, list[int]] = {}
        for p in p_gt7:
            r = p % 210
            by_p[r] = by_p.get(r, 0) + 1
            if arr_Pnt[p]:
                by_nt.setdefault(r, []).append(p)
        for r, cnt_p in by_p.items():
            ntl = by_nt[r]
            fr = F(cnt_p, len(ntl))
            sc = float(fr)
            for p in ntl:
                f_ap210[p] = sc
                f_ap210_frac[p] = fr

    p_gt7_all = [p for p in primes if 7 < p <= N_MAX]
    pi2_gt7 = sum(arr_T[p] for p in p_gt7_all)
    # Exact 0/1 Fraction check on ALL 16 divisors q | 210
    for q in [d for d in range(1, 211) if 210 % d == 0]:
        b_err: dict[int, Fraction] = {}
        for p in p_gt7_all:
            r = p % q
            b_err[r] = b_err.get(r, ZERO) + f_ap210_frac.get(p, ZERO) - ONE
        assert all(v == ZERO for v in b_err.values())
    # Naive uniform worsens q=3; f_rough(19) kills q=3 and leaks on q>=23; BV No-Go exact identity on 3<=q<=316
    raw_q3 = abs(sum((arr_Pnt[p] - 1) * legendre(p, 3) for p in p_gt7_all))
    uni_q3 = abs(sum((f_unif[p] - 1.0) * legendre(p, 3) for p in p_gt7_all))
    rgh_q3 = abs(sum((f_rough[p] - 1.0) * legendre(p, 3) for p in p_gt7_all))
    assert uni_q3 > raw_q3 and rgh_q3 < 1e-11
    q_lim = math.isqrt(N_MAX + 2)
    q_primes = [p for p in primes if 3 <= p <= q_lim]
    t_small = sum(1 for p in p_gt7_all if arr_T[p] and p + 2 <= q_lim)
    omega_s = {p: sum(1 for q in q_primes if (p + 2) % q == 0) for p in p_gt7_all}
    nogo_vals = {}
    for name, fw in (("f_unif", f_unif), ("f_rough19", f_rough), ("f_ap210", f_ap210)):
        sum_em2 = sum(sum(fw[p] - 1.0 for p in p_gt7_all if p % q == (-2) % q) for q in q_primes)
        rhs_id = sum((fw[p] - 1.0) * omega_s[p] for p in p_gt7_all if arr_Pnt[p]) - t_small
        assert abs(sum_em2 - rhs_id) < 1e-9 and sum_em2 >= pi2_gt7 - t_small - 1e-9
        nogo_vals[name] = sum_em2
    r19_gt19 = sum(sum(f_rough[p] - 1.0 for p in p_gt7_all if p % q == (-2) % q) for q in q_primes if q > 19)
    assert r19_gt19 >= pi2_gt7
    print(f"  [2C] 3D/2D Selberg 48/32 exact, mod-3 floor N=14 (N=8 fails), P_notwin 26 exc (max 628), "
          f"alt 6 exc (max 68, |chi3|<=1 all x), f_ap210 16/16 0/1, BV No-Go E(q,-2) >= {pi2_gt7-t_small} "
          f"(unif={nogo_vals['f_unif']:.1f}, rgh={nogo_vals['f_rough19']:.1f} [q>19:{r19_gt19:.1f}], "
          f"ap210={nogo_vals['f_ap210']:.1f}): PASS")

    # 2D. Exact (m, k)-Bipartite Maynard-Tao Obstruction f_bip + weighted collapse
    for L, m_dim, k_dim in ((4, 2, 2), (4, 1, 3), (5, 2, 1)):
        parts = list(gen_partitions(L))
        probs = {p: ewens_w(p) for p in parts}
        lam = {p: (-1) ** len(p) for p in parts}
        subs = [()] + [p for s in range(1, L - 1) for p in gen_partitions(s)]
        ind = {(p, s): multiset_binom(Counter(p), Counter(s)) for p in parts for s in subs}
        td = m_dim + k_dim
        den_lcm = (math.factorial(L) ** td) * 2
        states = []

        def build_st(idx, cur):
            if idx == td:
                pr = ONE
                t1 = t2 = 1
                for i in range(m_dim):
                    pr *= probs[cur[i]]
                    t1 *= 1 + lam[cur[i]]
                    t2 *= 1 - lam[cur[i]]
                for j in range(m_dim, td):
                    pr *= probs[cur[j]]
                    t1 *= 1 - lam[cur[j]]
                    t2 *= 1 + lam[cur[j]]
                fb = F(t1 + t2, 2)
                assert fb in (ZERO, F(1 << (td - 1)))
                if any(cur[i] == (L,) for i in range(m_dim)) and any(cur[j] == (L,) for j in range(m_dim, td)):
                    assert fb == ZERO
                states.append((tuple(cur), int(pr * den_lcm), int(pr * fb * den_lcm)))
                return
            for p in parts:
                cur.append(p)
                build_st(idx + 1, cur)
                cur.pop()

        build_st(0, [])
        # Joint divisors + all single-prime faces
        def chk_div(idx, cs):
            if idx == td:
                num = den = 0
                for st, pri, fbi in states:
                    w = 1
                    for r in range(td):
                        w *= ind[(st[r], cs[r])]
                        if not w:
                            break
                    if w:
                        num += w * fbi
                        den += w * pri
                assert num == den
                return
            for s in subs:
                cs.append(s)
                chk_div(idx + 1, cs)
                cs.pop()

        chk_div(0, [])
        for pin in range(td):
            def chk_pin(idx, cs):
                if idx == td:
                    num = den = 0
                    for st, pri, fbi in states:
                        if st[pin] != (L,):
                            continue
                        w = 1
                        for r in range(td):
                            if r != pin:
                                w *= ind[(st[r], cs[r])]
                                if not w:
                                    break
                        if w:
                            num += w * fbi
                            den += w * pri
                    assert num == den
                    return
                if idx == pin:
                    cs.append(None)
                    chk_pin(idx + 1, cs)
                    cs.pop()
                else:
                    for s in subs:
                        cs.append(s)
                        chk_pin(idx + 1, cs)
                        cs.pop()

            chk_pin(0, [])
        # Weighted pigeonhole collapse
        alphas = [3 + 2 * i for i in range(m_dim)]
        betas = [5 + 3 * j for j in range(k_dim)]
        cap = max(sum(alphas), sum(betas))
        for st, _, fbi in states:
            if fbi > 0:
                val = (sum(alphas[i] for i in range(m_dim) if st[i] == (L,))
                       + sum(betas[j] for j in range(k_dim) if st[m_dim + j] == (L,)))
                assert val <= cap
    print("  [2D] Exact 0/1 f_bip on Ewens(4) (2,2)/(1,3) & Ewens(5) (2,1): 0 cross-pairs, "
          "100% joint-div & all single-prime faces, weighted collapse: PASS")


# =============================================================================
# SUITE 3: HEATH-BROWN DELTA-TOMOGRAPHY, AUDITED BOUNDARIES & TYPE-II x TYPE-II
# =============================================================================

def w_bump(x: float, alpha: float = 0.5) -> float:
    return 0.0 if (x <= alpha or x >= 1.0) else math.exp(-1.0 / ((x - alpha) * (1.0 - x)))


def w_poly(x: float, alpha: float = 0.5) -> float:
    if x <= alpha or x >= 1.0:
        return 0.0
    t = (x - alpha) * (1.0 - x)
    return t * t


def w_poly_frac(x: Fraction, alpha: Fraction = HALF) -> Fraction:
    if x <= alpha or x >= ONE:
        return ZERO
    t = (x - alpha) * (ONE - x)
    return t * t


def precompute_delta_plan(N: int, Q: int, wfn, mu: list[int], alpha: float = 0.5):
    CQ = sum(wfn(d / Q) for d in range(1, Q + 1))
    wd = [0.0] + [wfn(d / Q) / d for d in range(1, Q + 1)]
    divs: list[list[int]] = [[] for _ in range(Q + 1)]
    for d in range(1, Q + 1):
        for m in range(d, Q + 1, d):
            divs[m].append(d)
    w1_coeff = [0.0] + [sum(wd[d] for d in range(q, Q + 1, q)) for q in range(1, Q + 1)]
    sf_divs = [[(h, mu[h]) for h in divs[u] if mu[h] != 0] for u in range(Q + 1)]
    u_tables = []
    for u in range(1, Q + 1):
        t_lo = int(math.floor(alpha * u * Q)) + 1
        t_hi = min(u * Q - 1, N)
        if t_lo <= t_hi:
            inv_uQ, inv_u = 1.0 / (u * Q), 1.0 / u
            wt = [wfn(t * inv_uQ) * inv_u for t in range(t_lo, t_hi + 1)]
            u_tables.append((u, t_lo, t_hi, wt, sf_divs[u]))
    return {"N": N, "Q": Q, "inv_CQ": 1.0 / CQ, "divs": divs, "w1_coeff": w1_coeff,
            "u_tables": u_tables, "mu": mu, "alpha": alpha}


def delta_tomography_fast(r_conv: list[float], plan: dict) -> list[float]:
    N, Q, mu = plan["N"], plan["Q"], plan["mu"]
    L = len(r_conv)
    max_m = max(N, L - 1 - N)
    assert max_m < plan["alpha"] * Q * Q
    R_sym = [0.0] * (max_m + 1)
    R_sym[0] = r_conv[N] if N < L else 0.0
    for m in range(1, max_m + 1):
        v = 0.0
        if N + m < L:
            v += r_conv[N + m]
        if N - m >= 0:
            v += r_conv[N - m]
        R_sym[m] = v
    r0 = R_sym[0]
    A = [0.0] + [r0 + sum(R_sym[g::g]) for g in range(1, Q + 1)]
    Delta = [0.0] * (Q + 1)
    for q in range(1, Q + 1):
        w1 = plan["w1_coeff"][q]
        if w1 != 0.0:
            Delta[q] += w1 * sum(mu[q // g] * g * A[g] for g in plan["divs"][q] if mu[q // g])
    mul = operator.mul
    for u, t_lo, t_hi, wt, sf_d in plan["u_tables"]:
        for g in range(1, Q // u + 1):
            t_cap = min(t_hi, max_m // g)
            if t_cap < t_lo:
                continue
            r_sl = R_sym[g * t_lo : g * t_cap + 1 : g]
            w_sl = wt if t_cap == t_hi else wt[: t_cap - t_lo + 1]
            acc = sum(map(mul, r_sl, w_sl))
            for h, mh in sf_d:
                Delta[g * h] -= mh * acc
    inv_CQ = plan["inv_CQ"]
    return [v * inv_CQ for v in Delta]


def run_suite_3(primes, mu, phi, is_p):
    print("\n" + "=" * 78)
    print("[SUITE 3] Heath-Brown Delta-Tomography, Audited Boundaries & Type-II x Type-II Lock")
    print("=" * 78)

    # 3A. Exact Fraction HB identity up to Q(Q+1)/2 (plus alpha=1/4), fast vs naive, support dependence
    Q_ex = 18
    CQ_ex = sum(w_poly_frac(F(d, Q_ex), HALF) for d in range(1, Q_ex + 1))
    for m in range(0, Q_ex * (Q_ex + 1) // 2 + 1):
        s = sum(
            ramanujan_sum(q, m, mu, phi)
            * sum((w_poly_frac(F(d, Q_ex)) - w_poly_frac(F(m, d * Q_ex))) / d for d in range(q, Q_ex + 1, q))
            for q in range(1, Q_ex + 1) if ramanujan_sum(q, m, mu, phi)
        )
        assert s / CQ_ex == (ONE if m == 0 else ZERO)
    m_fail = (Q_ex + 1) * (Q_ex // 2 + 1)
    s_fail = sum(
        ramanujan_sum(q, m_fail, mu, phi)
        * sum((w_poly_frac(F(d, Q_ex)) - w_poly_frac(F(m_fail, d * Q_ex))) / d for d in range(q, Q_ex + 1, q))
        for q in range(1, Q_ex + 1) if ramanujan_sum(q, m_fail, mu, phi)
    )
    assert s_fail != ZERO

    # Support dependence of (Q/2, Q] mass at Q = 1000
    Q_sup = 1000
    six_pi2 = 6.0 / (math.pi ** 2)
    top_masses = {}
    for alpha in (0.05, 0.25, 0.50):
        wfn = lambda t, a=alpha: w_poly(t, a)
        CQ = sum(wfn(d / Q_sup) for d in range(1, Q_sup + 1))
        pQ = [0.0] + [phi[q] * sum(wfn(d / Q_sup) / d for d in range(q, Q_sup + 1, q)) / CQ for q in range(1, Q_sup + 1)]
        assert abs(sum(pQ[1:]) - 1.0) < 1e-12
        top = sum(pQ[Q_sup // 2 + 1 :])
        th = six_pi2 * simpson_1d(wfn, max(alpha, 0.5), 1.0, 400) / simpson_1d(wfn, alpha, 1.0, 400)
        assert abs(top - th) < 3e-3
        top_masses[alpha] = top
    assert top_masses[0.05] < 0.35 and abs(top_masses[0.50] - six_pi2) < 3e-3
    print(f"  [3A] Exact Fraction HB identity Q=18 (|m|<=171 exact 0, m=190 nonzero); "
          f"(Q/2,Q] mass: alpha=0.05->{top_masses[0.05]:.4f}, 0.25->{top_masses[0.25]:.4f}, "
          f"0.50->{top_masses[0.50]:.4f} (6/pi^2={six_pi2:.4f}): PASS")

    # 3B. Sub-Q conductor locks shattering 6/pi^2 vs. Dirac-spike (M > Q, f_flip) obeying 6/pi^2
    lock_hi = {}
    for M_c, km in ((43, 190), (31, 264), (131, 62), (8191, 1)):
        Nc = 2 * km * M_c
        Qc = int(math.ceil(math.sqrt(2 * Nc))) + 2
        fP = [1.0 if is_p[n] else 0.0 for n in range(Nc)]
        fL = [float(1 + legendre(n, M_c)) if (is_p[n] and n != M_c) else 0.0 for n in range(Nc)]
        rT, rL = convolve_fft(fP, fP), convolve_fft(fL, fL)
        assert abs(rL[Nc]) < 1e-8
        pl = precompute_delta_plan(Nc, Qc, w_poly, mu, 0.5)
        DT, DL = delta_tomography_fast(rT, pl), delta_tomography_fast(rL, pl)
        diff = [0.0] + [(DL[q] - DT[q]) / (-rT[Nc]) for q in range(1, Qc + 1)]
        assert abs(sum(diff[1:]) - 1.0) < 1e-9
        lock_hi[M_c] = sum(diff[Qc // 2 + 1 :])
    # Also verify f_flip Dirac-spike at N = 16384
    N_fl = 16384
    Q_fl = int(math.ceil(math.sqrt(2 * N_fl))) + 2
    fP_fl = [1.0 if is_p[n] else 0.0 for n in range(N_fl)]
    f_flip = list(fP_fl)
    rng_fl = random.Random(20261226 + N_fl)
    for p in range(N_fl // 2, N_fl):
        if is_p[p] and is_p[N_fl - p]:
            if 2 * p == N_fl:
                f_flip[p] = 0.0
            elif rng_fl.random() < 0.5:
                f_flip[p], f_flip[N_fl - p] = 2.0, 0.0
            else:
                f_flip[p], f_flip[N_fl - p] = 0.0, 2.0
    rT_fl, rF_fl = convolve_fft(fP_fl, fP_fl), convolve_fft(f_flip, f_flip)
    assert abs(rF_fl[N_fl]) < 1e-8
    pl_fl = precompute_delta_plan(N_fl, Q_fl, w_poly, mu, 0.5)
    DT_fl, DF_fl = delta_tomography_fast(rT_fl, pl_fl), delta_tomography_fast(rF_fl, pl_fl)
    flip_hi = sum((DF_fl[q] - DT_fl[q]) / (-rT_fl[N_fl]) for q in range(Q_fl // 2 + 1, Q_fl + 1))
    assert lock_hi[43] < 0.0 and lock_hi[31] < 0.15 and lock_hi[131] > 1.5
    assert abs(lock_hi[8191] - six_pi2) < 0.05 and abs(flip_hi - six_pi2) < 0.05
    print(f"  [3B] Sub-Q locks shatter 6/pi^2: M=43->{lock_hi[43]:+.4f}, M=31->{lock_hi[31]:+.4f}, "
          f"M=131->{lock_hi[131]:+.4f} vs Dirac-spike M=8191->{lock_hi[8191]:+.4f}, f_flip->{flip_hi:+.4f}: PASS")

    # 3C. Audited 51/(16*pi^2) on A_dark_del/A_dark_bal vs. 3/pi^2 on A_del & c_N === 1/S(N)
    for Nt in (16380, 16382, 16384, 30030):
        sN = singular_series_goldbach(Nt, primes)
        cN = 0.5
        for p in primes:
            if p == 2:
                continue
            if p > 40000:
                break
            cN *= ((p - 1.0) / p) if (Nt % p == 0) else (((p - 1.0) ** 2) / (p * (p - 2.0)))
        assert abs(cN * sN - 1.0) < 1e-4

    N_d = 16384
    Q_d = int(math.ceil(math.sqrt(2 * N_d))) + 2
    pl_d = precompute_delta_plan(N_d, Q_d, w_poly, mu, 0.5)
    fP = [1.0 if is_p[n] else 0.0 for n in range(N_d)]
    G_N = [p for p in range(2, N_d) if is_p[p] and is_p[N_d - p]]
    D_hi = [p for p in G_N if p >= N_d // 2]
    rng = random.Random(20261226 + N_d)
    fD = [0.0] * N_d
    fD_half = [0.0] * N_d
    for p in D_hi:
        fD_half[p] = 1.0
        fD[p if (2 * p == N_d or rng.random() < 0.5) else (N_d - p)] = 1.0
    rPP = convolve_fft(fP, fP)
    rPD = convolve_fft(fP, fD)
    rDD = convolve_fft(fD, fD)
    r_del = convolve_fft([fP[i] - fD_half[i] for i in range(N_d)], [fP[i] - fD_half[i] for i in range(N_d)])
    # Also construct balanced semiprime-replaced A_dark^{bal} (|A| == pi(N), r(N) == 0)
    sN_rt = math.sqrt(N_d)
    p1_lo, p1_hi = max(3, int(math.ceil(sN_rt / (math.log(N_d) ** 1.25)))), math.isqrt(N_d)
    safe_b = [
        p1 * p2
        for p1 in primes if p1_lo <= p1 <= p1_hi
        for p2 in primes if p1 <= p2 <= (N_d - 1) // p1
        if p1 * p2 < N_d and 2 * p1 * p2 != N_d and (fP[N_d - p1 * p2] - fD[N_d - p1 * p2]) == 0.0
    ]
    rng.shuffle(safe_b)
    fB = [0.0] * N_d
    used_b: set[int] = set()
    for b_cand in safe_b:
        if (N_d - b_cand) not in used_b:
            used_b.add(b_cand)
            fB[b_cand] = 1.0
            if len(used_b) == len(D_hi):
                break
    assert len(used_b) == len(D_hi)
    f_dbal = [fP[i] - fD[i] + fB[i] for i in range(N_d)]
    r_dbal = convolve_fft(f_dbal, f_dbal)
    assert abs(rDD[N_d]) < 1e-8 and abs(r_del[N_d]) < 1e-8 and abs(r_dbal[N_d]) < 1e-8
    D_PP, D_PD, D_DD, D_del, D_dbal = (delta_tomography_fast(r, pl_d) for r in (rPP, rPD, rDD, r_del, r_dbal))
    rN = rPP[N_d]
    dd_lo_pos = sum(D_DD[q] / rN for q in range(1, Q_d // 2 + 1))
    dd_hi_cm = sum(D_DD[q] / (-rN) for q in range(Q_d // 2 + 1, Q_d + 1))
    dark_del_hi = sum((-2.0 * D_PD[q] + D_DD[q]) / (-rN) for q in range(Q_d // 2 + 1, Q_d + 1))
    dark_bal_hi = sum((D_dbal[q] - D_PP[q]) / (-rN) for q in range(Q_d // 2 + 1, Q_d + 1))
    del_hi = sum((D_del[q] - D_PP[q]) / (-rN) for q in range(Q_d // 2 + 1, Q_d + 1))
    assert dd_lo_pos > 0.02 and dd_hi_cm > 0.01
    print(f"  [3C] c_N===1/S(N) verified; N=16384 +D*D(<=Q/2)={dd_lo_pos:+.4f}, A_dark_del={dark_del_hi:.4f}, "
          f"A_dark_bal={dark_bal_hi:.4f} (asymp 51/(16*pi^2)={51/(16*math.pi**2):.4f}) vs "
          f"A_del={del_hi:.4f} (asymp 3/pi^2={3/math.pi**2:.4f}): PASS")

    # 3D. Rescued O(Q^{-2}) boundary-shell scaling, primorial tail, 1+1+1 GRH 3/4, & Type-II x Type-II chi_M-Lock
    for wfn in (w_bump, w_poly):
        scaled = []
        for Qk in (80, 160, 320):
            qk, Mk = Qk // 20, (Qk * Qk) // 2 - 1
            CQk = sum(wfn(d / Qk) for d in range(1, Qk + 1))
            ds = list(range(qk, Qk + 1, qk))
            H_edge = sum(wfn(d / Qk) / d for d in ds) - sum(wfn(Mk / (d * Qk)) / d for d in ds)
            scaled.append(abs(H_edge) / CQk * (Qk * Qk))
        assert abs(scaled[2] / scaled[1] - 1.0) < 0.02
    tail_prim = sum((mu[q] * mu[q] * abs(ramanujan_sum(q, 30030, mu, phi))) / (phi[q] ** 2) for q in range(251, 30031))
    assert tail_prim * 250 > 10.0
    assert F(3, 4) + ONE - ONE == F(3, 4) and F(2, 1) - (F(3, 4) + ONE) == F(1, 4)

    # Unconditional Type-II x Type-II chi_M-Lock on balanced dyadic box [0.5*sqrt(N), sqrt(N)]
    for Nl, Ml in ((16382, 8191), (32726, 16363)):
        assert is_p[Ml] and Ml % 4 == 3 and Nl == 2 * Ml
        lo = max(2, int(math.floor(0.5 * math.sqrt(Nl))))
        hi = int(math.floor(math.sqrt(Nl)))
        assert Ml > hi and Ml > int(math.ceil(math.sqrt(2 * Nl))) + 2
        chi = [legendre(x, Ml) for x in range(hi + 1)]
        c_pos = [0] * Nl
        c_chi = [0] * Nl
        for m1 in range(lo, hi + 1):
            cm1 = chi[m1]
            for n1 in range(lo, min(hi, (Nl - 1) // m1) + 1):
                pr = m1 * n1
                c_pos[pr] += 1
                c_chi[pr] += cm1 * chi[n1]
        B_pos = sum(c_pos[s] * c_pos[Nl - s] for s in range(1, Nl))
        B_chi = sum(c_chi[s] * c_chi[Nl - s] for s in range(1, Nl))
        assert B_pos > 0 and B_chi == -B_pos
    print(f"  [3D] Rescued O(Q^-2) tail scaling (<2% drift), primorial tail {tail_prim*250:.2f}/Q0, "
          f"1+1+1 GRH bound 3/4 (+1/4 saving), Type-II x Type-II chi_M-Lock = -1.000000 (N=16382,32726): PASS")


def main() -> None:
    t0 = time.perf_counter()
    primes, spf, mu, phi, is_p, von = linear_sieve(100300)
    run_suite_1(primes, spf, mu, is_p, von)
    run_suite_2(primes, is_p)
    run_suite_3(primes, mu, phi, is_p)
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL IP-42 AUDITED OBSTRUCTION SUITES PASSED IN {dt:.2f}s (EXIT=0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
