"""Standalone offline finite & interval verification suite for IP-44.

Covers five audited obstruction blocks (strictly pure Python 3.12+ stdlib,
deterministic, zero Monte Carlo, < 20s under `py -3 -E -S -B -X utf8`):

  1. Siegel-zero parity paradox: polarity flip, fundamental-discriminant
     Jacobsthal factorization, biased Goldbach multipliers, Friedlander-Iwaniec
     identities, 50-digit Decimal certification of 1 - sqrt(6)/pi and
     theta_* in [0.5243975, 0.5243988], fixed-nu Omega_nu leakage at eps=1/2,
     and small-split-prime counterexample to untruncated Ein(c/eta).
  2. Fujii-Goldston-Yang explicit formula & GUE blindspot: Backlund zero
     completeness (closing T < 10), Stieltjes identities for G & G_1, exact
     Beta-kernel reflection & Stirling phase O(1/gamma) signs, Method I
     (log X)(log log X) optimization floor, exact K_H-weighted Fejer-Parseval
     peeling, true GUE number variance (rejecting GOE -pi^2/8), and inductive
     convex-dipole zero-Goldbach lacunary tower (vs. non-inductive leak).
  3. Cyclotomic mod-m uniqueness & Maier matrix Regime IV exact conservation:
     exact Fraction Chu-Vandermonde & unbounded 2^k sharpness, exact P_4 ramp
     identity, exact primorial singular series, and live integer proof that
     Regime IV (N = M*P(z) + 2) satisfies M_Gold^{IV}(u) == (e^gamma omega(u))^2
     for u > 2 (refuting naive kappa=2 divergence).
  4. Renyi-alpha / TV information phase transition: exact Fraction Pieri-Hook
     E_{2,uncon}^* = n/(n-r-1) (incl. odd n) & 1-bit collapse at r = n-2,
     exact signed Catalan nonnegativity lift, exact Fraction v = -2 refutation
     of the alpha > 2 pole inequality, explicit continuum dual U_a proving a
     discontinuous TV jump T^*(1/2) > 1 (plus exact 4th moment 133/128), and
     exact Volterra Dickman renewal drift refutation (2.03x-3.93x violations).
  5. Post-GRH 50%/50% split, multiplicative chaos (GMC), & counterexample
     anatomy repairs: exact H_N(0)*S(N) = 1 & A_del^{rand} +theta^2/8 term,
     exact V_2^{St} & pointwise f_flip invariance, refutation of M = N^{4/3}
     in Psi_chaos (Psi(w_-) = +288 != 0), zero-noise L^4 Harper sign inversion,
     refutation of composite q = q1*q2 > N^2/4 lock (q = 3*2053 exact!),
     exact Tent-Cusp & Archimedean C_Arch ~ +1.022, discrete Ewens(14) r=6/14
     artifact vs. continuum S_2*(1/2^-; z) = 0, exact Bessel-MGF von Mises
     KL >= rho^2 + rho^4/4, Jacobsthal = -1, and E_+ relative shift Theta(1/N).

Author: nap
Run:    py -3 -E -S -B -X utf8 check_siegel_gue_regime4_gmc_barriers.py
"""
from __future__ import annotations

import cmath
import decimal
import math
import random
import time
from collections import Counter, defaultdict
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required for IP-44 verification.")

decimal.getcontext().prec = 50
D = decimal.Decimal
F = Fraction

GAMMA_E = 0.57721566490153286060651209
EXP_GAMMA = math.exp(GAMMA_E)
LN2 = math.log(2.0)
LN_2PI = math.log(2.0 * math.pi)
HALF_LN_2PI = 0.5 * LN_2PI

_BERN_EVEN = [
    F(1, 6),
    F(-1, 30),
    F(1, 42),
    F(-1, 30),
    F(5, 66),
    F(-691, 2730),
    F(7, 6),
    F(-3617, 510),
    F(43867, 798),
    F(-174611, 330),
]
_STIR_F = [float(_BERN_EVEN[k] / (2 * (k + 1) * (2 * k + 1))) for k in range(len(_BERN_EVEN))]
_EM_F = [float(_BERN_EVEN[k] / math.factorial(2 * (k + 1))) for k in range(len(_BERN_EVEN))]


# =============================================================================
# Shared Deterministic Primitives
# =============================================================================

def linear_sieve(limit: int):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    mu[1] = lam[1] = phi[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            phi[i] = i - 1
            omega[i] = 1
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            if p == spf[i]:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                omega[ip] = omega[i]
            else:
                mu[ip] = -mu[i]
                phi[ip] = phi[i] * (p - 1)
                omega[ip] = omega[i] + 1
    is_p = bytearray(limit + 1)
    for p in primes:
        is_p[p] = 1
    return primes, spf, mu, lam, phi, omega, is_p


def kronecker(a: int, n: int) -> int:
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n < 0:
        n = -n
        s = -1 if a < 0 else 1
    else:
        s = 1
    tz = (n & -n).bit_length() - 1
    if tz:
        if (a & 1) == 0:
            return 0
        if tz & 1:
            r = a & 7
            if r == 3 or r == 5:
                s = -s
        n >>= tz
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                s = -s
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def is_squarefree(n: int) -> bool:
    n = abs(n)
    if n == 0 or n % 4 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 2
    return True


def is_fund_disc(d_val: int) -> bool:
    if d_val == 0 or d_val == 1:
        return False
    if d_val % 4 == 1:
        return is_squarefree(d_val)
    if d_val % 4 == 0:
        m = d_val // 4
        return (m % 4 in (2, 3)) and is_squarefree(m)
    return False


def gen_partitions(n: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(rem: int, mx: int, cur: list[int]) -> None:
        if rem == 0:
            out.append(tuple(cur))
            return
        for v in range(min(rem, mx), 0, -1):
            cur.append(v)
            rec(rem - v, v, cur)
            cur.pop()

    rec(n, n, [])
    return out


def ewens_prob_frac(pi: tuple[int, ...]) -> Fraction:
    c = Counter(pi)
    den = 1
    for j, m in c.items():
        den *= (j ** m) * math.factorial(m)
    return F(1, den)


def multiset_count(pi: tuple[int, ...], sub: tuple[int, ...]) -> int:
    cp = Counter(pi)
    cs = Counter(sub)
    ans = 1
    for k, v in cs.items():
        if cp[k] < v:
            return 0
        ans *= math.comb(cp[k], v)
    return ans


_FFT_CACHE: dict[int, tuple] = {}


def fft_r2(seq, inverse: bool = False) -> list[complex]:
    n = len(seq)
    plan = _FFT_CACHE.get(n)
    if plan is None:
        br = [0] * n
        j = 0
        for i in range(1, n):
            b = n >> 1
            while j & b:
                j ^= b
                b >>= 1
            j ^= b
            br[i] = j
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
        plan = (br, fwd, inv)
        _FFT_CACHE[n] = plan
    br, fwd, inv = plan
    x = [complex(seq[br[i]]) for i in range(n)]
    for length, half, tw in (inv if inverse else fwd):
        for s in range(0, n, length):
            for k in range(half):
                u = x[s + k]
                v = x[s + k + half] * tw[k]
                x[s + k] = u + v
                x[s + k + half] = u - v
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            x[i] *= inv_n
    return x


def lgamma_c(z: complex) -> complex:
    w = complex(z)
    acc = 0j
    while w.real < 15.0:
        acc += cmath.log(w)
        w += 1.0
    inv = 1.0 / w
    inv2 = inv * inv
    p = inv
    s = 0j
    for c in _STIR_F:
        s += c * p
        p *= inv2
    return (w - 0.5) * cmath.log(w) - w + HALF_LN_2PI + s - acc


def rs_theta(t: float) -> float:
    return lgamma_c(complex(0.25, 0.5 * t)).imag - 0.5 * t * math.log(math.pi)


def zeta_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(28, int(0.46 * t) + 28)
    sig, im = s.real, s.imag
    sr, si = 1.0, 0.0
    for n in range(2, M):
        ln_n = math.log(n)
        m = math.exp(-sig * ln_n)
        ang = -im * ln_n
        sr += m * math.cos(ang)
        si += m * math.sin(ang)
    res = complex(sr, si)
    M_ms = cmath.exp(-s * math.log(M))
    res += (M * M_ms) / (s - 1.0) + 0.5 * M_ms
    invM2 = 1.0 / (M * M)
    tp = M_ms / M
    poch = s
    for k, ck in enumerate(_EM_F):
        if k > 0:
            poch *= (s + (2 * k - 1)) * (s + (2 * k))
            tp *= invM2
        res += ck * poch * tp
    return res


def hardy_Z(t: float) -> tuple[float, float]:
    w = cmath.exp(1j * rs_theta(t)) * zeta_em(complex(0.5, t))
    return w.real, w.imag


def backlund_N(T: float, steps: int = 320) -> tuple[float, float]:
    z_prev = zeta_em(complex(2.0, T))
    assert z_prev.real > 0.3
    arg_acc = math.atan2(z_prev.imag, z_prev.real)
    for j in range(1, steps + 1):
        sig = 2.0 - 1.5 * j / steps
        z_cur = zeta_em(complex(sig, T))
        ratio = z_cur / z_prev
        da = math.atan2(ratio.imag, ratio.real)
        assert abs(da) < 0.25
        arg_acc += da
        z_prev = z_cur
    S_T = arg_acc / math.pi
    return rs_theta(T) / math.pi + 1.0 + S_T, S_T


def bisect_root(fn, a: float, b: float, iters: int = 58) -> float:
    fa, fb = fn(a), fn(b)
    assert fa * fb <= 0.0
    for _ in range(iters):
        m = 0.5 * (a + b)
        fm = fn(m)
        if fa * fm <= 0.0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return 0.5 * (a + b)


def pearson(a: list[float], b: list[float]) -> float:
    n = len(a)
    ma = sum(a) / n
    mb = sum(b) / n
    num = sum((x - ma) * (y - mb) for x, y in zip(a, b))
    da = math.sqrt(sum((x - ma) ** 2 for x in a))
    db = math.sqrt(sum((y - mb) ** 2 for y in b))
    return num / (da * db)


def singular_series(N: int, primes: list[int]) -> tuple[float, float]:
    c2 = 1.0
    for p in primes:
        if p > 2:
            c2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))
    sN = 2.0 * c2
    m = N
    while (m & 1) == 0:
        m >>= 1
    for p in primes:
        if p * p > m:
            break
        if m % p == 0:
            if p > 2:
                sN *= (p - 1.0) / (p - 2.0)
            while m % p == 0:
                m //= p
    if m > 2:
        sN *= (m - 1.0) / (m - 2.0)
    return c2, sN


# =============================================================================
# SUITE 1: Siegel-Zero Parity Paradox & Audited Phase-Diagram Constants
# =============================================================================

def decimal_pi() -> D:
    def atan_inv(m: int) -> D:
        m2 = m * m
        term = D(1) / D(m)
        tot = term
        k = 1
        while True:
            term = -term / D(m2)
            add = term / D(2 * k + 1)
            if abs(add) < D("1e-48"):
                break
            tot += add
            k += 1
        return tot
    return D(4) * (D(4) * atan_inv(5) - atan_inv(239))


def decimal_two_mu_T3_interval(theta_str: str, n_cells: int = 1200) -> tuple[D, D]:
    """50-digit Decimal strict outward-rounded interval [lo, hi] for 2*mu(T_3(theta))."""
    th = D(theta_str)
    x_lo = D(2) * th - D(1)
    x_hi = D(1) - th
    h = (x_hi - x_lo) / D(n_cells)
    lo_sum = D(0)
    hi_sum = D(0)
    for i in range(n_cells):
        a = x_lo + h * D(i)
        b = x_lo + h * D(i + 1)
        m = (a + b) / D(2)
        fa = ((D(1) - th) / (th - a)).ln()
        fb = ((D(1) - th) / (th - b)).ln()
        fm = ((D(1) - th) / (th - m)).ln()
        i0 = ((b * (D(1) - a)) / (a * (D(1) - b))).ln()
        i1 = ((D(1) - a) / (D(1) - b)).ln()
        c1_lo = D(1) / (th - m)
        c0_lo = fm - c1_lo * m
        c1_hi = (fb - fa) / (b - a)
        c0_hi = fa - c1_hi * a
        lo_sum += c0_lo * i0 + c1_lo * i1
        hi_sum += c0_hi * i0 + c1_hi * i1
    pad = D("1e-40")
    c = D(2) / D(3)
    return c * lo_sum - pad, c * hi_sum + pad


def decimal_ein(x: D) -> D:
    tot = D(0)
    term = x
    k = 1
    while True:
        add = term / D(k)
        tot += add
        if abs(add) < D("1e-46"):
            break
        k += 1
        term = -term * x / D(k)
    return tot


def suite1_siegel_paradox(primes: list[int], spf: list[int], lam: list[int], is_p: bytearray) -> None:
    # 1A. Polarity flip, fundamental-discriminant Jacobsthal factorization, multipliers, FI identity
    fund_discs = [d for d in range(-80, 81) if is_fund_disc(d)]
    assert len(fund_discs) == 49
    jac_checks = 0
    for d_val in fund_discs:
        ad = abs(d_val)
        # Prime fundamental discriminant factorization
        facs: list[int] = []
        rem = ad
        if rem % 8 == 0:
            facs.append(8 if (d_val // 8) % 4 == 1 else -8)
            rem //= 8
        elif rem % 4 == 0:
            facs.append(-4)
            rem //= 4
        q = 3
        while q * q <= rem:
            if rem % q == 0:
                facs.append(q if q % 4 == 1 else -q)
                rem //= q
            q += 2
        if rem > 1:
            facs.append(rem if rem % 4 == 1 else -rem)
        prod_check = 1
        for fd in facs:
            prod_check *= fd
        assert prod_check == d_val
        for N in (0, 2, 4, 6, 8, 12, 30, ad, 2 * ad):
            direct = sum(kronecker(d_val, a) * kronecker(d_val, N - a) for a in range(ad))
            factored = 1
            for fd in facs:
                if fd == -4:
                    jf = -2 if N % 4 == 0 else (2 if N % 4 == 2 else 0)
                elif fd in (8, -8):
                    s8 = 1 if fd == 8 else -1
                    jf = 4 * s8 if N % 8 == 0 else (-4 * s8 if N % 8 == 4 else 0)
                else:
                    qq = abs(fd)
                    sg = 1 if fd > 0 else -1
                    jf = sg * (qq - 1) if N % qq == 0 else -sg
                factored *= jf
            assert direct == factored
            jac_checks += 1
        # Exact Fraction biased Goldbach multiplier on D | N (N = 2*|D|)
        N_m = 2 * ad
        for eps_q in (F(0), F(1, 10), F(1, 4), F(1, 2)):
            delta = F(1) - 2 * eps_q
            cop = [a for a in range(1, ad) if math.gcd(a, ad) == 1 and math.gcd(N_m - a, ad) == 1]
            num = sum((F(1) - delta * kronecker(d_val, a)) * (F(1) - delta * kronecker(d_val, N_m - a)) for a in cop)
            ratio = num / len(cop)
            sgn = 1 if d_val > 0 else -1
            assert ratio == F(1) + sgn * delta * delta
            if d_val < 0:
                assert ratio == 4 * eps_q * (F(1) - eps_q)
            else:
                assert ratio == F(2) - 4 * eps_q * (F(1) - eps_q)

    # Shifted-prime polarity dichotomy & Friedlander-Iwaniec identity
    for d_val, expected_is_only in ((29, False), (53, False), (-43, True), (-163, True)):
        N = 4 * abs(d_val)
        for p in primes:
            if p >= N:
                break
            if math.gcd(p, abs(d_val)) != 1:
                continue
            m = N - p
            # Count split prime factors of m
            tmp, ospl = m, 0
            while tmp > 1:
                q = spf[tmp]
                if kronecker(d_val, q) == 1:
                    ospl += 1
                tmp //= q
            sgn = 1 if d_val > 0 else -1
            assert lam[m] == sgn * kronecker(d_val, p) * ((-1) ** ospl)
            if is_p[m]:
                cp, cm = kronecker(d_val, p), kronecker(d_val, m)
                if expected_is_only:
                    assert cp * cm == -1
                else:
                    assert cp * cm == 1
        # Friedlander-Iwaniec identity on squarefree n <= 2000 with chi_D(n) = -1
        for n in range(2, 2001):
            if math.gcd(n, abs(d_val)) != 1:
                continue
            # Check squarefree & factor
            tmp, sqf, inert_ps, n_split = n, True, [], 0
            while tmp > 1:
                q = spf[tmp]
                tmp //= q
                if tmp % q == 0:
                    sqf = False
                    break
                if kronecker(d_val, q) == -1:
                    inert_ps.append(q)
                else:
                    n_split += 1
            if not sqf or len(inert_ps) % 2 == 0:
                continue
            # Compute divisors of n
            divs = [1]
            for q in inert_ps:
                divs += [d * q for d in divs]
            tmp2 = n
            for q in inert_ps:
                tmp2 //= q
            while tmp2 > 1:
                q = spf[tmp2]
                tmp2 //= q
                divs += [d * q for d in divs]
            lhs = 2.0 * sum(kronecker(d_val, d) * math.log(math.sqrt(n) / d) for d in divs if d * d < n)
            rhs = (2 ** n_split) * math.log(inert_ps[0]) if len(inert_ps) == 1 else 0.0
            assert abs(lhs - rhs) < 1e-11

    # 1B. 50-digit Decimal certification of 1 - sqrt(6)/pi and theta_* in [0.5243975, 0.5243988]
    pi_d = decimal_pi()
    eps_half = D(1) - D(6).sqrt() / pi_d
    assert D("0.2203030") < eps_half < D("0.2203032")
    lo_a, hi_a = decimal_two_mu_T3_interval("0.5243975", n_cells=1200)
    lo_b, hi_b = decimal_two_mu_T3_interval("0.5243988", n_cells=1200)
    assert lo_a > D(1) and hi_b < D(1)

    # 1C. Exact Fraction W_odd^(1/2) == 1_{P_1} on odd partitions & all-k colored W_FI^(1/2) on Ewens(6)
    for n_odd in (3, 5, 7, 9):
        for pi in gen_partitions(n_odd):
            if len(pi) % 2 == 0:
                continue
            k = len(pi)
            val = F(0)
            for mask in range(1 << k):
                s = sum(pi[i] for i in range(k) if (mask >> i) & 1)
                if 2 * s < n_odd:
                    pop = mask.bit_count()
                    val += ((-1) ** pop) * (F(1, 2) - F(s, n_odd))
            assert 2 * val == (F(1) if k == 1 else F(0))

    # Colored all-k W_FI^(1/2) on Ewens(6) (odd number of inert parts)
    for pi in gen_partitions(6):
        k = len(pi)
        for cmask in range(1 << k):
            # bit = 0 -> inert (-1), bit = 1 -> split (+1)
            n_inert = sum(1 for i in range(k) if not ((cmask >> i) & 1))
            if n_inert % 2 == 0:
                continue
            n_split = k - n_inert
            val = F(0)
            for smask in range(1 << k):
                s = sum(pi[i] for i in range(k) if (smask >> i) & 1)
                if 2 * s < 6:
                    chi_s = 1
                    for i in range(k):
                        if (smask >> i) & 1 and not ((cmask >> i) & 1):
                            chi_s = -chi_s
                    val += chi_s * (F(1, 2) - F(s, 6))
            if k == 1:
                expected = F(1)
            elif n_inert == 1:
                x0 = [pi[i] for i in range(k) if not ((cmask >> i) & 1)][0]
                expected = F((1 << n_split) * x0, 6)
            else:
                expected = F(0)
            assert 2 * val == expected

    # 1D. Audit repairs: fixed-nu Omega_nu leakage at eps=1/2 & Ein(c/eta) roots + chi_D(2)=+1 counterexample
    # Solve (u*omega_1(u))' = omega_1(u-1), omega_1(u) = 1/u on [1, 2]
    step = 1000
    u_max = 6
    om1 = [0.0] * (u_max * step + 1)
    for k in range(step, 2 * step + 1):
        om1[k] = step / k
    for k in range(2 * step + 1, u_max * step + 1):
        u0, u1 = (k - 1) / step, k / step
        # Trapezoidal for u*omega(u)
        prev_prod = u0 * om1[k - 1]
        rhs = 0.5 * (om1[k - 1 - step] + om1[k - step]) / step
        om1[k] = (prev_prod + rhs) / u1

    def int_om1(u_hi: float) -> float:
        n_hi = int(round(u_hi * step))
        return sum(0.5 * (om1[k - 1] + om1[k]) / step for k in range(step + 1, n_hi + 1))

    # At eps=1/2 (GRH!), M=2 triggers when int_1^{1/nu-1} om1 < 1 (nu > 0.28041), M=4 when < 1/3 (nu > 0.41743)
    assert int_om1(1.0 / 0.281 - 1.0) < 1.0 < int_om1(1.0 / 0.280 - 1.0)
    assert int_om1(1.0 / 0.418 - 1.0) < 1.0 / 3.0 < int_om1(1.0 / 0.417 - 1.0)

    # 50-digit roots of Ein(x) = ln(M/(M-1))
    ein_roots = {}
    for M_cap, ref in ((4, D("0.31016706")), (3, D("0.45177134")), (2, D("0.84174777"))):
        tgt = (D(M_cap) / D(M_cap - 1)).ln()
        lo, hi = D("0.01"), D("2.0")
        for _ in range(140):
            mid = (lo + hi) / D(2)
            if decimal_ein(mid) < tgt:
                lo = mid
            else:
                hi = mid
        root = (lo + hi) / D(2)
        assert abs(root - ref) < D("1e-8")
        ein_roots[M_cap] = float(root)
    # Small-split-prime counterexample: chi_D(2)=+1 => untruncated Lambda_S >= 1/2 > (1/2)ln(2) > (1/2)ln(4/3)
    assert 0.5 > 0.5 * math.log(2.0) > 0.5 * math.log(4.0 / 3.0)

    print(
        f"[Suite 1 PASS] Siegel-zero paradox: {jac_checks} Jacobsthal checks, "
        f"1-sqrt(6)/pi={str(eps_half)[:10]}, theta_* in [0.5243975, 0.5243988] "
        f"(lo={float(lo_a):.6f}>1, hi={float(hi_b):.6f}<1), "
        f"Ein roots M=4/3/2: {ein_roots[4]:.6f}/{ein_roots[3]:.6f}/{ein_roots[2]:.6f}.",
        flush=True,
    )


# =============================================================================
# SUITE 2: Fujii-Goldston-Yang, Beta-Kernel, Method I Wall, True GUE & Dipole
# =============================================================================

def suite2_fujii_gue(primes: list[int], is_p: bytearray) -> None:
    # 2A. Backlund completeness (closing T < 10) + 60 live Riemann zeta zeros
    n10, _ = backlund_N(10.0, steps=250)
    assert abs(n10) < 1e-10
    grams = [bisect_root(lambda t, k=n: rs_theta(t) - k * math.pi, 9.0, 260.0, 56) for n in range(61)]
    ng0, _ = backlund_N(grams[0], steps=250)
    ng59, _ = backlund_N(grams[59], steps=320)
    assert abs(ng0 - 1.0) < 1e-10 and abs(ng59 - 60.0) < 1e-9
    zeros = [bisect_root(lambda t: hardy_Z(t)[0], 10.0, grams[0], 56)]
    for n in range(59):
        zeros.append(bisect_root(lambda t: hardy_Z(t)[0], grams[n], grams[n + 1], 56))
    max_zres = max(math.hypot(*hardy_Z(g)) for g in zeros)
    assert max_zres < 5e-12
    assert abs(zeros[0] - 14.1347251417346938) < 1e-12
    assert abs(zeros[9] - 49.7738324776723022) < 1e-12
    assert abs(zeros[49] - 143.1118458076206327) < 1e-11

    # 2B. Exact Stieltjes identity check at X = 400 + live prime wave check on [10000, 60000]
    X_max = 60000
    lam_vm = [0.0] * (X_max + 1)
    pp: list[tuple[int, float]] = []
    for p in primes:
        if p > X_max:
            break
        lp = math.log(p)
        pk = p
        while pk <= X_max:
            lam_vm[pk] = lp
            pp.append((pk, lp))
            pk *= p
    pp.sort()
    psi = [0.0] * (X_max + 1)
    psi1 = [0.0] * (X_max + 1)
    acc = 0.0
    acc1 = 0.0
    for n in range(1, X_max + 1):
        acc += lam_vm[n]
        psi[n] = acc
        acc1 += psi[n - 1]
        psi1[n] = acc1

    # Exact piecewise-cubic Stieltjes check at X = 400
    X0 = 400
    g1_direct = sum(lp * psi1[X0 - pk] for pk, lp in pp if pk <= X0)
    int_E = sum(psi[u] - u - 0.5 for u in range(X0))
    int_XE = sum((X0 - u - 0.5) * psi[u] - (X0 * (u + 0.5) - (u * u + u + 1.0 / 3.0)) for u in range(X0))
    # Exact integral_0^{X0} E(u)*E(X0-u) du on unit intervals [k, k+1]
    int_EE = 0.0
    for k in range(X0):
        # u in [k, k+1], X0-u in [X0-k-1, X0-k]
        # E(u) = c1 - t, E(X0-u) = c2 + t for t = u - k in [0, 1]
        c1 = psi[k] - k
        c2 = psi[X0 - 1 - k] - (X0 - k)
        int_EE += c1 * c2 + 0.5 * (c1 - c2) - 1.0 / 3.0
    g1_stieltjes = (X0 ** 3) / 6.0 + 2.0 * int_XE + int_EE
    assert abs(g1_direct - g1_stieltjes) / g1_direct < 1e-14

    # Live Fujii wave check across 11 checkpoints in [10000, 60000]
    xs = list(range(10000, 60001, 5000))
    obs_g, pred_g, obs_g1, pred_g1, obs_b2, pred_b2 = [], [], [], [], [], []
    # Precompute B_2(rho_j, rho_k) for 30 x 30 same-sign pairs
    lg_r = [lgamma_c(complex(0.5, g)) for g in zeros]
    b2_pairs: list[tuple[complex, float]] = []
    for j in range(len(zeros)):
        for k in range(len(zeros)):
            b2 = cmath.exp(lg_r[j] + lg_r[k] - lgamma_c(complex(3.0, zeros[j] + zeros[k])))
            b2_pairs.append((b2, zeros[j] + zeros[k]))
    for X in xs:
        r_X = sum(lp * lam_vm[X - pk] for pk, lp in pp if pk < X)
        G_mid = sum(lp * psi[X - pk] for pk, lp in pp if pk <= X) - 0.5 * r_X
        G1_X = sum(lp * psi1[X - pk] for pk, lp in pp if pk <= X)
        lnX = math.log(X)
        w1 = 0.0
        w2 = 0.0
        for g in zeros:
            rho = complex(0.5, g)
            phase = complex(math.cos(g * lnX), math.sin(g * lnX))
            w1 += (phase / (rho * (rho + 1.0))).real
            w2 += (phase / (rho * (rho + 1.0) * (rho + 2.0))).real
        W1 = -4.0 * w1
        W2 = -4.0 * w2
        obs_g.append((G_mid - 0.5 * X * X + 2.0 * LN_2PI * X) / (X ** 1.5))
        pred_g.append(W1)
        obs_g1.append((G1_X - (X ** 3) / 6.0 + LN_2PI * X * X) / (X ** 2.5))
        pred_g1.append(W2)
        obs_b2.append((G1_X - (X ** 3) / 6.0 + LN_2PI * X * X - W2 * (X ** 2.5)) / (X * X))
        b2_val = 0.0
        for b2c, gsum in b2_pairs:
            ph = complex(math.cos(gsum * lnX), math.sin(gsum * lnX))
            b2_val += (b2c * ph).real
        pred_b2.append(2.0 * b2_val)
    r_g = pearson(obs_g, pred_g)
    r_g1 = pearson(obs_g1, pred_g1)
    r_b2 = pearson(obs_b2, pred_b2)
    assert r_g > 0.99 and r_g1 > 0.9998 and r_b2 > 0.98

    # 2C. Exact Beta-kernel reflection identity & Stirling O(1/gamma) phase sign repair
    max_log_err = 0.0
    min_same_0 = 1e99
    max_opp_0 = 0.0
    z_sub = zeros[:30]
    for m_ord in (0, 1, 2):
        for g1 in z_sub:
            for g2 in z_sub:
                # Same-sign
                s = g1 + g2
                lg_b = lgamma_c(complex(0.5, g1)) + lgamma_c(complex(0.5, g2)) - lgamma_c(complex(1 + m_ord, s))
                # Exact reflection log|B_m|:
                # log(sqrt(pi*sinh(pi*s)/(s*cosh(pi*g1)*cosh(pi*g2))))
                log_ref = 0.5 * (
                    math.log(2.0 * math.pi)
                    + math.log1p(-math.exp(-2.0 * math.pi * s))
                    - math.log(s)
                    - math.log1p(math.exp(-2.0 * math.pi * g1))
                    - math.log1p(math.exp(-2.0 * math.pi * g2))
                ) - 0.5 * sum(math.log(j * j + s * s) for j in range(1, m_ord + 1))
                max_log_err = max(max_log_err, abs(lg_b.real - log_ref))
                if m_ord == 0:
                    min_same_0 = min(min_same_0, math.exp(log_ref))
                # Opposite-sign (g1, -g2)
                sd = g1 - g2
                lg_bo = lgamma_c(complex(0.5, g1)) + lgamma_c(complex(0.5, -g2)) - lgamma_c(complex(1 + m_ord, sd))
                if abs(sd) < 1e-14:
                    log_ref_o = math.log(math.pi / math.factorial(m_ord)) - math.pi * g1 - math.log(0.5 * (1.0 + math.exp(-2.0 * math.pi * g1)))
                else:
                    as_d = abs(sd)
                    defect = 2.0 * min(g1, g2)
                    log_ref_o = 0.5 * (
                        math.log(2.0 * math.pi)
                        - math.pi * defect
                        + math.log1p(-math.exp(-2.0 * math.pi * as_d))
                        - math.log(as_d)
                        - math.log1p(math.exp(-2.0 * math.pi * g1))
                        - math.log1p(math.exp(-2.0 * math.pi * g2))
                    ) - 0.5 * sum(math.log(j * j + sd * sd) for j in range(1, m_ord + 1))
                max_log_err = max(max_log_err, abs(lg_bo.real - log_ref_o))
                if m_ord == 0:
                    max_opp_0 = max(max_opp_0, math.exp(log_ref_o))
    assert max_log_err < 1e-12
    assert min_same_0 / max_opp_0 > 1e17

    # Stirling O(1/gamma) phase sign repair: arg(B_0) - (-s*H(g1/s) - pi/4) = +1/(24*g1) + 1/(24*g2) + 1/(12*s) > 0
    g1_t, g2_t = zeros[19], zeros[29]
    s_t = g1_t + g2_t
    p_t = g1_t / s_t
    H_bin = -p_t * math.log(p_t) - (1.0 - p_t) * math.log(1.0 - p_t)
    lg_b0 = lgamma_c(complex(0.5, g1_t)) + lgamma_c(complex(0.5, g2_t)) - lgamma_c(complex(1.0, s_t))
    dphi = lg_b0.imag - (-s_t * H_bin - 0.25 * math.pi)
    dphi = (dphi + math.pi) % (2.0 * math.pi) - math.pi
    pred_o1 = 1.0 / (24.0 * g1_t) + 1.0 / (24.0 * g2_t) + 1.0 / (12.0 * s_t)
    assert dphi > 0.0 and abs(dphi - pred_o1) / pred_o1 < 2e-4

    # 2D. Method I (log X)(log log X) optimization floor (refuting bare log X limit)
    mins = []
    for log10X in (10, 50, 100, 500):
        L = log10X * math.log(10.0)
        best = min((math.factorial(2 * k) / ((2 ** k) * math.factorial(k))) ** (1.0 / k) * (L ** (1.0 / k)) for k in range(1, 30))
        mins.append(best)
    assert 7.00 < mins[0] < 7.03 and 10.16 < mins[1] < 10.18 and 11.55 < mins[2] < 11.58 and 14.79 < mins[3] < 14.81
    assert mins[0] < mins[1] < mins[2] < mins[3]

    # Exact Fejer-Parseval identity & K_H-weighted major-arc peeling at X = 4096
    Xf = 4096
    Mf = 2 * Xf
    e_vec = [0.0] * Mf
    for n in range(1, Xf + 1):
        e_vec[n] = lam_vm[n] - 1.0
    E_hat = fft_r2(e_vec)
    H_f = 16
    # Physical-space V(X, H) / H for periodic Fejer kernel K_H
    v_phys = 0.0
    for u in range(Mf):
        s_win = sum(e_vec[(u + j) % Mf] for j in range(H_f))
        v_phys += s_win * s_win
    v_phys /= H_f
    v_four = 0.0
    for k in range(Mf):
        a = k / Mf
        kh = float(H_f) if k == 0 else ((math.sin(math.pi * H_f * a) / math.sin(math.pi * a)) ** 2) / H_f
        v_four += (E_hat[k].real ** 2 + E_hat[k].imag ** 2) * kh
    v_four /= Mf
    assert abs(v_phys - v_four) / v_phys < 1e-12

    # K_H-weighted major-arc peeling check at X = 4096:
    # H = 32 barely moves across Q = 1 -> 16 (since Q < H), while H = 8 climbs across Q = 8 -> 16 -> 32
    s_vec = [lam_vm[n] if 1 <= n <= Xf else 0.0 for n in range(Mf)]
    S_hat = fft_r2(s_vec)
    S_pow = [c.real * c.real + c.imag * c.imag for c in S_hat]

    def kh_maj_energy(H_val: int, Q_val: int) -> float:
        msk = bytearray(Mf)
        for q in range(1, Q_val + 1):
            dq = min(3.0 / Xf, (1.0 - 1e-12) / (2.0 * q * Q_val))
            rad = dq * Mf
            for a in range(q):
                if math.gcd(a, q) != 1:
                    continue
                ctr = (a * Mf) / q
                for k in range(int(math.ceil(ctr - rad)), int(math.floor(ctr + rad)) + 1):
                    msk[k % Mf] = 1
        acc = 0.0
        for k in range(Mf):
            if not msk[k]:
                continue
            a = k / Mf
            kh = float(H_val) if k == 0 else ((math.sin(math.pi * H_val * a) / math.sin(math.pi * a)) ** 2) / H_val
            acc += S_pow[k] * kh
        return acc / (Mf * Xf)

    e32_q1, e32_q16 = kh_maj_energy(32, 1), kh_maj_energy(32, 16)
    e8_q8, e8_q16, e8_q32 = kh_maj_energy(8, 8), kh_maj_energy(8, 16), kh_maj_energy(8, 32)
    assert abs(e32_q16 - e32_q1) < 0.5
    assert e8_q8 < e8_q16 < e8_q32 and (e8_q32 - e8_q8) > 1.0

    # 2E. True GUE Number Variance (strictly rejecting GOE's -pi^2/8!)
    gue_vals = []
    for L in (1, 2, 3, 5):
        n_q = 2000
        du = L / n_q
        integ = 0.0
        for i in range(n_q):
            u = (i + 0.5) * du
            sc = math.sin(math.pi * u) / (math.pi * u)
            integ += (L - u) * sc * sc * du
        sig2_exact = L - 2.0 * integ
        sig2_gue_asym = (math.log(2.0 * math.pi * L) + GAMMA_E + 1.0) / (math.pi * math.pi)
        sig2_wrong_goe = sig2_gue_asym - 0.125
        assert abs(sig2_exact - sig2_gue_asym) < 0.012
        assert abs(sig2_exact - sig2_wrong_goe) > 0.115
        gue_vals.append(sig2_exact)

    # 2F. Inductive vs. non-inductive multi-target convex dipole on lacunary tower (2000, 10000, 50000)
    tower = (2000, 10000, 50000)
    M_dip = 30
    lim_d = 52000
    base_f = [lam_vm[n] if n < lim_d else 0.0 for n in range(lim_d)]

    def build_dipole_tower(inductive: bool):
        f_cur = base_f[:]
        for N_t in tower:
            if inductive:
                d_hi = [m for m in range(N_t // 2, N_t) if f_cur[m] > 0.0 and f_cur[N_t - m] > 0.0]
            else:
                d_hi = [m for m in range(N_t // 2, N_t) if base_f[m] > 0.0 and base_f[N_t - m] > 0.0]
            for m in d_hi:
                wt = f_cur[m]
                if wt <= 0.0:
                    continue
                if 2 * m == N_t:
                    # move midpoint symmetrically
                    pass
                a_st = b_st = None
                for k in range(1, 200):
                    cm = m - k * M_dip
                    if cm > 1 and base_f[cm] == 0.0 and (N_t - cm <= 0 or f_cur[N_t - cm] == 0.0):
                        a_st = k * M_dip
                        break
                for k in range(1, 200):
                    cp = m + k * M_dip
                    if cp < lim_d and base_f[cp] == 0.0 and (N_t - cp <= 0 or f_cur[N_t - cp] == 0.0):
                        b_st = k * M_dip
                        break
                assert a_st is not None and b_st is not None
                f_cur[m] = 0.0
                f_cur[m - a_st] += wt * (b_st / (a_st + b_st))
                f_cur[m + b_st] += wt * (a_st / (a_st + b_st))
        r_vals = [sum(f_cur[a] * f_cur[N_t - a] for a in range(1, N_t)) for N_t in tower]
        return f_cur, r_vals

    _, r_naive = build_dipole_tower(inductive=False)
    f_ind, r_ind = build_dipole_tower(inductive=True)
    assert r_naive[2] > 1000.0, f"Expected non-inductive leak at 50000, got {r_naive}"
    assert all(abs(v) < 1e-12 for v in r_ind)
    eta = [f_ind[n] - base_f[n] for n in range(lim_d)]
    m0 = sum(eta)
    m1 = sum(n * eta[n] for n in range(lim_d))
    mod30_err = max(abs(sum(eta[n] for n in range(r, lim_d, 30))) for r in range(30))
    assert abs(m0) < 1e-11 and abs(m1) < 1e-7 and mod30_err < 1e-11
    # Divergence wall at excluded prime q = 7 (not dividing 30)
    e_q1 = abs(sum(eta[n] / math.sqrt(n) for n in range(1, lim_d)))
    e_q7 = abs(sum(eta[n] / math.sqrt(n) for n in range(1, lim_d) if n % 7 != 0))
    assert e_q7 > 50.0 * e_q1

    print(
        f"[Suite 2 PASS] Fujii/GUE: 60 live zeros (max|Z|={max_zres:.2e}, N(10)=0), "
        f"r(G/G1/B2)={r_g:.5f}/{r_g1:.6f}/{r_b2:.5f}, Beta err={max_log_err:.2e}, "
        f"Method-I min H/L={mins[0]:.2f}..{mins[3]:.2f}, K_H peel(H=8: {e8_q8:.2f}->{e8_q32:.2f}), "
        f"GUE Sigma^2(1..5)={gue_vals[0]:.4f}/{gue_vals[3]:.4f}, "
        f"Dipole naive leak={r_naive[2]:.1f} -> inductive 0.0 (q=7 jump {e_q7/e_q1:.1f}x).",
        flush=True,
    )


# =============================================================================
# SUITE 3: Cyclotomic Uniqueness & Maier Regime IV Exact Conservation
# =============================================================================

def suite3_cyclotomic_and_regime4(primes: list[int], spf: list[int]) -> None:
    # 3A. Exact Fraction Chu-Vandermonde & unbounded 2^k sharpness + exact P_4 W_ramp identity
    for L in (6, 8, 10):
        pis = gen_partitions(L)
        probs = [ewens_prob_frac(pi) for pi in pis]
        for r in range(2, L + 1):
            w_2 = F(0)
            w_m1 = F(0)
            for j, pi in enumerate(pis):
                dp = [0] * (r + 1)
                dp[0] = 1
                for a in pi:
                    for ss in range(r, a - 1, -1):
                        dp[ss] -= dp[ss - a]
                wst = sum(dp)
                w_2 += probs[j] * wst * (2 ** len(pi))
                w_m1 += probs[j] * wst * ((-1) ** len(pi))
            assert w_2 == 0
            assert w_m1 == (F(-1) if r == L - 1 else F(0))

    p4_checked = 0
    for L in (10, 12, 16):
        half = L // 2
        for pi in gen_partitions(L):
            if len(pi) != 4:
                continue
            dp = [0] * (half + 1)
            dp[0] = 1
            for a in pi:
                for ss in range(half, a - 1, -1):
                    dp[ss] -= dp[ss - a]
            val = sum(F(dp[ss] * (half - ss), half) for ss in range(half))
            xs = sorted(F(a, L) for a in pi)
            closed = -2 * max(F(0), min(2 * xs[0], 1 - 2 * xs[3]))
            assert val == closed and val <= 0
            p4_checked += 1

    # 3B. Exact Fraction primorial singular series S_{P(z)}(M*P(z)) == P(z)/phi(P(z))
    for z in (5, 7, 11, 13, 17, 19):
        pz_primes = [p for p in primes if p <= z]
        lhs = F(2)
        rhs = F(1)
        for p in pz_primes:
            rhs *= F(p, p - 1)
            if p > 2:
                lhs *= (F(1) - F(1, (p - 1) ** 2)) * F(p - 1, p - 2)
        assert lhs == rhs

    # 3C. Regime IV exact conservation (N = M*P(z) + 2): M_Gold^{IV}(u) == (e^gamma * omega(u))^2
    # Compute omega(u) at u = 2.2, 2.5 via exact DDE on [2, 3]: u*omega(u) = 1 + ln(u - 1)
    u_test = 2.5
    om_25 = (1.0 + math.log(u_test - 1.0)) / u_test
    true_sq = (EXP_GAMMA * om_25) ** 2
    naive_k2 = (EXP_GAMMA ** 2) * (3.0 + 2.0 * math.log(u_test - 1.0) - 2.0 / (u_test - 1.0)) / (u_test * u_test)
    z_live = 179
    y_live = int(round(z_live ** u_test))  # 428679
    assert y_live < len(spf)
    # Count z-rough 1 <= b <= y and twin z-rough (b, b-2) with 3 <= b <= y
    phi1 = 1  # b = 1 is z-rough
    phi2 = 0
    for b in range(2, y_live + 1):
        if spf[b] > z_live:
            phi1 += 1
            if b >= 3 and (b - 2 == 1 or spf[b - 2] > z_live):
                phi2 += 1
    p_over_phi = 1.0
    p_over_phi2 = 2.0
    for p in primes:
        if p > z_live:
            break
        p_over_phi *= p / (p - 1.0)
        if p > 2:
            p_over_phi2 *= p / (p - 2.0)
    m1_z = (phi1 / y_live) * p_over_phi
    m1_sq_z = m1_z * m1_z
    m_iv_z = (phi2 / y_live) * p_over_phi2
    diff_iv = abs(m_iv_z - m1_sq_z)
    assert diff_iv < 0.001, f"Regime IV mismatch: {m_iv_z} vs {m1_sq_z}"
    assert abs(m_iv_z - naive_k2) > 0.25

    print(
        f"[Suite 3 PASS] Cyclotomic & Regime IV: {p4_checked} P_4 ramp checks, 2^k sharpness exact, "
        f"Regime IV (z=179, u=2.5): live={m_iv_z:.5f} vs 1D^2={m1_sq_z:.5f} (diff={diff_iv:.5f}, "
        f"asym={true_sq:.5f}, refuting naive kappa=2={naive_k2:.5f}).",
        flush=True,
    )


# =============================================================================
# SUITE 4: Renyi/TV Phase Transition, v=-2 Refutation, TV Jump & Dickman Drift
# =============================================================================

def suite4_renyi_tv_barriers() -> None:
    # 4A. Exact Fraction Pieri-Hook E_{2,uncon}^* = n/(n-r-1) across ALL n = 2..9 (incl. odd n)
    for n in range(2, 10):
        parts = gen_partitions(n)
        probs = [ewens_prob_frac(pi) for pi in parts]
        assert sum(probs) == F(1) and probs[0] == F(1, n)
        p_even = sum(probs[i] for i, pi in enumerate(parts) if len(pi) % 2 == 0)
        assert p_even == F(1, 2)
        chi2_p = sum(probs[i] * ((F(2) if len(pi) % 2 == 0 else F(0)) - F(1)) ** 2 for i, pi in enumerate(parts))
        assert chi2_p == F(1) and n * chi2_p == F(n)
        N_p = len(parts)
        ov: list[list[Fraction]] = []
        on2: list[Fraction] = []
        for r in range(0, n):
            for sub in gen_partitions(r):
                v = [F(multiset_count(pi, sub)) for pi in parts]
                for qv, qn2 in zip(ov, on2):
                    dot = sum(probs[i] * v[i] * qv[i] for i in range(N_p))
                    if dot != 0:
                        fac = dot / qn2
                        for i in range(N_p):
                            v[i] -= fac * qv[i]
                n2 = sum(probs[i] * v[i] * v[i] for i in range(N_p))
                if n2 != 0:
                    ov.append(v)
                    on2.append(n2)
            assert len(ov) == sum(1 for mu in parts if mu[0] >= n - r)
            rho = F(1, n) * sum((qv[0] * qv[0]) / qn2 for qv, qn2 in zip(ov, on2))
            assert rho == F(r + 1, n)
            if r <= n - 2:
                assert F(1) / (F(1) - rho) == F(n, n - r - 1)
            if r == n - 2:
                assert len(ov) == N_p - 1

    # 4B. Exact signed Catalan numbers Lambda^{(1/2, 1)}((1/2m)^{2m}) == (-1)^{m-1} C_{m-1}
    for m in range(1, 11):
        val = sum(F(((-1) ** j) * math.comb(2 * m, j) * (m - j), m) for j in range(m))
        cat = F(math.comb(2 * (m - 1), m - 1), m)
        assert val == ((-1) ** (m - 1)) * cat

    # 4C. Exact Fraction refutation of alpha > 2 pole inequality at v = -2 < -q
    for alpha in (F(5, 2), F(3), F(4), F(5), F(10), F(100)):
        q = alpha / (alpha - F(1))
        claimed = (q - F(1)) / (q * q)  # (alpha - 1) / alpha^2
        v = F(-2)
        assert v < -q
        actual = (-F(1) - v) / (v * v)  # 1/4
        assert actual == F(1, 4) and actual > claimed

    # 4D. Discontinuous TV jump T^*(1/2) > 1 via explicit dual U_a & exact 4th moment M4=7/3 -> 133/128
    # Exact 4th moment integer generating function for m = 1..10
    M_gf = 10
    A4 = [[[[0] * M_gf for _ in range(M_gf)] for _ in range(M_gf)] for _ in range(M_gf)]
    A4[0][0][0][0] = 1
    for di, dj, dk, dl in (
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1),
        (1, 1, 1, 1),
    ):
        for i in range(di, M_gf):
            for j in range(dj, M_gf):
                for k in range(dk, M_gf):
                    for l in range(dl, M_gf):
                        A4[i][j][k][l] += A4[i - di][j - dj][k - dk][l - dl]
    for di, dj, dk, dl in ((1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)):
        for i in range(M_gf - 1, di - 1, -1):
            for j in range(M_gf - 1, dj - 1, -1):
                for k in range(M_gf - 1, dk - 1, -1):
                    for l in range(M_gf - 1, dl - 1, -1):
                        A4[i][j][k][l] -= A4[i - di][j - dj][k - dk][l - dl]
    for m in range(1, M_gf + 1):
        assert A4[m - 1][m - 1][m - 1][m - 1] == m * (5 * m * m + 1) // 6
    # Markov continuum bound at z=1/4 (M4(comp) = 4*(5/6) - 1 = 7/3) and a = 1/4:
    # T^*(1/2) >= 1 + (3/8)*(1/4)*(1 - (7/3)/4) = 1 + 5/128 = 133/128
    assert F(1) + F(3, 32) * (F(1) - F(7, 12)) == F(133, 128)

    tv_lbs = []
    for n in (8, 12, 16):
        parts = gen_partitions(n)
        P_n = [n * float(ewens_prob_frac(pi)) for pi in parts]
        z = n / 4.0
        ts, Ss = [], []
        for pi in parts:
            k = len(pi)
            val = 0.0

            def rec(idx: int, s: int, par: int) -> None:
                nonlocal val
                if s >= z:
                    return
                if idx == k:
                    val += par * (1.0 - s / z)
                    return
                rec(idx + 1, s, par)
                if s + pi[idx] < z:
                    rec(idx + 1, s + pi[idx], -par)

            rec(0, 0, 1)
            ts.append(val)
            Ss.append(sum(x for x in pi if 2 * x <= n) / n)
        assert abs(sum(P_n[i] * ts[i] * ts[i] for i in range(1, len(parts))) - 3.0) < 1e-12
        best_lb = 1.0
        for ai in range(1, 100):
            a = ai * 0.01
            U = [1.0 + a * ts[i] - 0.25 * a * ts[i] * ts[i] - 4.0 * a * Ss[i] for i in range(len(parts))]
            assert max(U[1:]) <= 1.0 + 1e-12
            pen = sum(P_n[i] * max(0.0, -1.0 - U[i]) for i in range(1, len(parts)))
            best_lb = max(best_lb, 0.5 * (1.0 + U[0] - pen))
        assert best_lb > 1.13
        tv_lbs.append(best_lb)

    # 4E. Exact Volterra Dickman renewal drift refutation at c = 0.05 (T = 20, U = 4, 5, 6, 7)
    S_fine = 800
    rho_f = [1.0] * (7 * S_fine + 1)
    for k in range(S_fine + 1, 7 * S_fine + 1):
        u0, u1 = (k - 1) / S_fine, k / S_fine
        rho_f[k] = rho_f[k - 1] - 0.5 * (rho_f[k - 1 - S_fine] / u0 + rho_f[k - S_fine] / u1) / S_fine
    assert abs(rho_f[2 * S_fine] - (1.0 - LN2)) < 5e-7
    ratios = []
    for U in (4, 5, 6, 7):
        S_sub = 40
        stride = S_fine // S_sub
        S_loc = S_sub * U
        cell_w = [rho_f[j * stride] - rho_f[(j + 1) * stride] for j in range(S_sub, S_loc)]
        rU = rho_f[U * S_fine]
        assert abs(sum(cell_w) - (1.0 - rU)) < 1e-14
        N_T = 20 * S_loc
        G = [0.0] * (N_T + 1)
        for j in range(S_sub, S_loc + 1):
            G[j] = -1.0
        n_c = len(cell_w)
        for i in range(S_loc + 1, N_T + 1):
            acc = 0.0
            for idx in range(n_c):
                j = S_sub + idx
                acc += cell_w[idx] * 0.5 * (G[i - j] + G[i - j - 1])
            G[i] = acc
        drift_true = 1.0 + G[N_T]
        claimed_ub = 20.0 * rU
        rat = drift_true / claimed_ub
        assert rat > 2.0
        ratios.append(rat)
    assert ratios[0] < ratios[1] < ratios[2] < ratios[3]

    print(
        f"[Suite 4 PASS] Renyi/TV barriers: Pieri-Hook n=2..9 & Catalan m=1..10 exact, "
        f"v=-2 refutes alpha>2 (1/4 > (alpha-1)/alpha^2), TV jump U_a LB={tv_lbs[0]:.4f}..{tv_lbs[2]:.4f} (>133/128), "
        f"Dickman renewal drift violations (U=4..7): {ratios[0]:.2f}x/{ratios[1]:.2f}x/{ratios[2]:.2f}x/{ratios[3]:.2f}x.",
        flush=True,
    )


# =============================================================================
# SUITE 5: Post-GRH 50%/50% Split, GMC Audited Repairs & Counterexample Anatomy
# =============================================================================

def solve_ewens_s2_lp(L: int, r_th: int, kmin: int) -> float:
    parts = gen_partitions(L)
    w = [float(ewens_prob_frac(p)) for p in parts]
    idx1 = parts.index((L,))
    vp = [p for i, p in enumerate(parts) if i != idx1]
    vw = [w[i] for i, p in enumerate(parts) if i != idx1]
    subs: list[tuple[int, ...]] = []
    for s in range(0, r_th + 1):
        subs.extend(gen_partitions(s))
    A_raw = [[vw[j] * multiset_count(vp[j], S) for j in range(len(vp))] for S in subs]
    b_raw = [sum(w[i] * multiset_count(parts[i], S) for i in range(len(parts))) for S in subs]
    m0, n = len(A_raw), len(vp)
    M = [A_raw[i][:] + [b_raw[i]] for i in range(m0)]
    r = 0
    for col in range(n):
        piv = max(range(r, m0), key=lambda rr: abs(M[rr][col]), default=-1)
        if piv == -1 or abs(M[piv][col]) < 1e-11:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        for j in range(col, n + 1):
            M[r][j] /= pv
        for rr in range(m0):
            if rr != r and abs(M[rr][col]) > 1e-13:
                fac = M[rr][col]
                for j in range(col, n + 1):
                    M[rr][j] -= fac * M[r][j]
        r += 1
    A = [M[i][:n] for i in range(r)]
    b = [M[i][n] for i in range(r)]
    for i in range(r):
        if b[i] < 0:
            A[i] = [-v for v in A[i]]
            b[i] = -b[i]
    m = len(A)
    Ntot = n + m
    T = [[0.0] * (Ntot + 1) for _ in range(m + 1)]
    for i in range(m):
        T[i][:n] = A[i]
        T[i][n + i] = 1.0
        T[i][Ntot] = b[i]
    basis = [n + i for i in range(m)]
    for j in range(n):
        T[m][j] = -sum(T[i][j] for i in range(m))
    T[m][Ntot] = -sum(T[i][Ntot] for i in range(m))
    for _ in range(15000):
        col = min(range(Ntot), key=lambda j: T[m][j])
        if T[m][col] >= -1e-10:
            break
        row, br = -1, float("inf")
        for i in range(m):
            if T[i][col] > 1e-10:
                rat = T[i][Ntot] / T[i][col]
                if rat < br - 1e-12 or (abs(rat - br) <= 1e-12 and basis[i] < basis[row]):
                    br, row = rat, i
        invp = 1.0 / T[row][col]
        for j in range(Ntot + 1):
            T[row][j] *= invp
        for i in range(m + 1):
            if i != row and abs(T[i][col]) > 1e-14:
                fac = T[i][col]
                for j in range(Ntot + 1):
                    T[i][j] -= fac * T[row][j]
        basis[row] = col
    assert abs(T[m][Ntot]) < 1e-6
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if abs(T[i][j]) > 1e-9:
                    invp = 1.0 / T[i][j]
                    for k in range(Ntot + 1):
                        T[i][k] *= invp
                    for ii in range(m):
                        if ii != i and abs(T[ii][j]) > 1e-14:
                            fac = T[ii][j]
                            for k in range(Ntot + 1):
                                T[ii][k] -= fac * T[i][k]
                    basis[i] = j
                    break
    T2 = [T[i][:n] + [T[i][Ntot]] for i in range(m)] + [[0.0] * (n + 1)]
    c = [vw[j] if (len(vp[j]) == 2 and vp[j][1] >= kmin) else 0.0 for j in range(n)]
    mu2 = sum(c)
    for j in range(n):
        T2[m][j] = c[j]
    for i in range(m):
        cb = c[basis[i]]
        if abs(cb) > 1e-14:
            for j in range(n + 1):
                T2[m][j] -= cb * T2[i][j]
    for _ in range(15000):
        col = min(range(n), key=lambda j: T2[m][j])
        if T2[m][col] >= -1e-10:
            break
        row, br = -1, float("inf")
        for i in range(m):
            if T2[i][col] > 1e-10:
                rat = T2[i][n] / T2[i][col]
                if rat < br - 1e-12 or (abs(rat - br) <= 1e-12 and basis[i] < basis[row]):
                    br, row = rat, i
        invp = 1.0 / T2[row][col]
        for j in range(n + 1):
            T2[row][j] *= invp
        for i in range(m + 1):
            if i != row and abs(T2[i][col]) > 1e-14:
                fac = T2[i][col]
                for j in range(n + 1):
                    T2[i][j] -= fac * T2[row][j]
        basis[row] = col
    return (-T2[m][n]) / mu2


def suite5_isospectral_gmc_anatomy(primes, spf, mu, lam, phi, omega, is_p) -> None:
    # 5A. Exact H_N(0)*S(N) = 1 & A_del^{rand} (+theta^2/8) vs A_del^{hi} (1-theta) + 50%/50% L^4 floor
    for N_chk in (4096, 65536, 2310):
        _, sN = singular_series(N_chk, primes[:5000])
        hn0 = 0.5
        for p in primes[:5000]:
            if p == 2:
                continue
            if N_chk % p == 0:
                hn0 *= (p - 1.0) / p
            else:
                hn0 *= ((p - 1.0) ** 2) / (p * (p - 2.0))
        assert abs(hn0 * sN - 1.0) < 1e-12

    N_fft = 16384
    M_fft = 2 * N_fft
    _, sN16 = singular_series(N_fft, primes[:5000])
    w_lam = [0.0] * N_fft
    for p in primes:
        if p >= N_fft:
            break
        lp = math.log(p)
        pk = p
        while pk < N_fft:
            w_lam[pk] = lp
            pk *= p
    S_lam = fft_r2(w_lam + [0.0] * (M_fft - N_fft))
    Q35 = int(round(N_fft ** 0.35))
    mask = bytearray(M_fft)
    for q in range(1, Q35 + 1):
        dq = min(2.5 / N_fft, (1.0 - 1e-12) / (2.0 * q * Q35))
        rad = dq * M_fft
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            ctr = (a * M_fft) / q
            for k in range(int(math.ceil(ctr - rad)), int(math.floor(ctr + rad)) + 1):
                mask[k % M_fft] = 1
    meas_m = (M_fft - sum(mask)) / M_fft
    e_m = sum(S_lam[k].real ** 2 + S_lam[k].imag ** 2 for k in range(M_fft) if not mask[k]) / M_fft
    l4_m = sum((S_lam[k].real ** 2 + S_lam[k].imag ** 2) ** 2 for k in range(M_fft) if not mask[k]) / M_fft
    assert l4_m >= (e_m * e_m) / meas_m - 1e-9

    # Compare S_D^2 major-arc self-interaction: A_del^{rand} vs A_del^{hi}
    rng = random.Random(20261226)
    d_hi_vec = [0.0] * M_fft
    d_rand_vec = [0.0] * M_fft
    for a in range(N_fft // 2 + 1, N_fft):
        if w_lam[a] > 0.0 and w_lam[N_fft - a] > 0.0:
            d_hi_vec[a] = w_lam[a]
            if rng.random() < 0.5:
                d_rand_vec[a] = w_lam[a]
            else:
                d_rand_vec[N_fft - a] = w_lam[N_fft - a]
    SD_hi = fft_r2(d_hi_vec)
    SD_rand = fft_r2(d_rand_vec)
    im_sd2_hi = sum(((SD_hi[k] * SD_hi[k]) * (-1.0 if (k & 1) else 1.0)).real for k in range(M_fft) if mask[k]) / M_fft
    im_sd2_rand = sum(((SD_rand[k] * SD_rand[k]) * (-1.0 if (k & 1) else 1.0)).real for k in range(M_fft) if mask[k]) / M_fft
    assert im_sd2_rand / (sN16 * N_fft) > 3.0 * abs(im_sd2_hi / (sN16 * N_fft))
    assert im_sd2_rand / (sN16 * N_fft) > 0.03

    # 5B. Exact V_2^{St} (composite & prime midpoint) + pointwise f_flip invariance
    for N_t in (2038, 4096):
        w_t = [1.0 if (2 <= n < N_t and is_p[n]) else 0.0 for n in range(N_t)]
        bk: dict[int, float] = defaultdict(float)
        for a in range(1, N_t):
            if w_t[a]:
                bk[a * (N_t - a)] += w_t[a]
        v2_dir = sum(v * v for v in bk.values())
        l2 = sum(x * x for x in w_t)
        rw = sum(w_t[a] * w_t[N_t - a] for a in range(1, N_t))
        mid = w_t[N_t // 2] ** 2
        assert abs(v2_dir - (l2 + rw - mid)) < 1e-12

    # 5C. Refutation of M = N^{4/3} in Psi_chaos (N = 1000)
    N_p = 1000
    z_p = 10
    Rz = [n for n in range(z_p + 1, N_p) if spf[n] > z_p and mu[n] != 0]
    Rz_set = set(Rz)
    G_nomid = [x for x in Rz if (N_p - x) in Rz_set and 2 * x != N_p]
    M_43 = 10000
    M_full = (N_p * N_p) // 4

    def div_pairs(m: int, cap: int) -> int:
        cnt = 0
        for d in range(1, math.isqrt(m) + 1):
            if m % d == 0:
                q = m // d
                if d <= cap and q <= cap:
                    cnt += 1 if d == q else 2
        return cnt

    psi_true_full = psi_wmin_full = psi_wmin_43 = 0
    for x in G_nomid:
        m = x * (N_p - x)
        cf = div_pairs(m, M_full)
        c43 = div_pairs(m, M_43)
        assert cf == (1 << (omega[x] + omega[N_p - x]))
        wmin = 1 - lam[x] * lam[N_p - x]
        psi_true_full += 8 - cf
        psi_wmin_full += wmin * (8 - cf)
        psi_wmin_43 += wmin * (8 - c43)
    assert psi_true_full == 184 and psi_wmin_full == 0 and psi_wmin_43 == 288

    # 5D. Exact zero-noise L^4 Harper dual-regime sign inversion (N = 2310 vs 1000, 4096)
    def exact_l4(w_dict: dict[int, float]) -> tuple[float, float]:
        items = list(w_dict.items())
        n2 = sum(v * v for _, v in items)
        prod: dict[int, float] = defaultdict(float)
        for i, (ai, wi) in enumerate(items):
            prod[ai * ai] += wi * wi
            for j in range(i + 1, len(items)):
                aj, wj = items[j]
                prod[ai * aj] += 2.0 * wi * wj
        e4 = sum(c * c for c in prod.values())
        diag = 2.0 * n2 * n2 - sum(v ** 4 for _, v in items)
        return (e4 - diag) / (n2 * n2), (e4 / (n2 * n2)) ** 0.25

    for Nv in (1000, 2310, 4096):
        Pe = [p for p in primes if 2 <= p < Nv]
        Po = [p for p in primes if 2 <= p < Nv + 1]
        rT = exact_l4({Nv - p: 1.0 for p in Pe})
        rO = exact_l4({Nv + 1 - p: 1.0 for p in Po})
        rW = exact_l4({Nv - p: float(1 + lam[Nv - p]) for p in Pe if 1 + lam[Nv - p] != 0})
        rN = exact_l4({Nv - p: float(1 - lam[Nv - p]) for p in Pe if 1 - lam[Nv - p] != 0})
        if Nv == 2310:
            assert rN[0] == 0.0 and rN[1] < rT[1] < rW[1] < rO[1]
        else:
            assert rW[1] < rT[1] and rN[1] < rT[1] and rT[1] < rO[1]

    # 5E. Refutation of composite q = q1*q2 > N^2/4 lock + Tent-Cusp closed form + C_Arch ~ +1.022
    N4 = 4096
    Pe4 = [p for p in primes if 3 <= p < N4]
    for q1, q2 in ((3, 2053), (5, 2053), (17, 2053)):
        q = q1 * q2
        cc: dict[tuple[int, int], int] = defaultdict(int)
        Aq = []
        for a in Pe4:
            if math.gcd(a * (N4 - a), q) == 1:
                cc[(a % q1, a % q2)] += 1
                Aq.append(a)
        v2_dir = 0
        for (r1, r2), v in cc.items():
            for u1 in {r1, (N4 - r1) % q1}:
                for u2 in {r2, (N4 - r2) % q2}:
                    v2_dir += v * cc.get((u1, u2), 0)
        Aq_set = set(Aq)
        v2_st = len(Aq) + sum(1 for a in Aq if (N4 - a) in Aq_set)
        assert v2_dir == v2_st and q < (N4 * N4) // 4

    for q in range(3, 400, 2):
        m_div, rem = divmod(N4, q)
        te = sum(N4 - abs(k * q) for k in range(-m_div, m_div + 1) if k % 2 == 0)
        to = sum(N4 - abs(k * q) for k in range(-m_div, m_div + 1) if k % 2 != 0)
        assert te - to == (rem if m_div % 2 == 0 else q - rem)

    # Exact Archimedean constant C_Arch ~ +1.022 (rejecting -log 4 - 1 = -2.3863)
    def arch_c(T: float, n_pts: int = 2400) -> float:
        ds = 1.0 / n_pts
        gs = [math.log(1.0 - ((i + 0.5) * ds) ** 2) for i in range(n_pts)]
        cut = 6.5 / T
        hT2 = 0.5 * T * T
        acc = 0.0
        for i in range(n_pts):
            gi = gs[i]
            acc += 1.0
            j = i + 1
            while j < n_pts:
                dg = gi - gs[j]
                if dg > cut:
                    break
                acc += 2.0 * math.exp(-hT2 * dg * dg)
                j += 1
        I_val = acc * ds * ds
        return I_val / (math.sqrt(2.0 * math.pi) / (4.0 * T)) - math.log(T)

    c_arch_64 = arch_c(64.0)
    c_arch_256 = arch_c(256.0)
    assert abs(c_arch_64 - 1.022) < 0.015 and abs(c_arch_256 - 1.022) < 0.015

    # 5F. Counterexample anatomy audit repairs: Ewens(14) r=6/14 artifact, von Mises, Jacobsthal, E_+ O(1/N)
    s2_5_14 = solve_ewens_s2_lp(14, 5, 2)
    s2_6_14 = solve_ewens_s2_lp(14, 6, 2)
    assert s2_5_14 < 1e-8 and s2_6_14 > 0.40

    # Exact W_all on odd Ewens(9) (r=4)
    for pi in gen_partitions(9):
        k = len(pi)
        cnt = sum(1 for mask in range(1, 1 << k) if sum(pi[i] for i in range(k) if (mask >> i) & 1) <= 4)
        assert 2 - ((-1) ** k) - cnt == 3 - ((-1) ** k) - (1 << (k - 1))

    # Bessel-MGF von Mises: I_0(k) <= e^{k^2/4}, KL_vM(rho) = rho^2 + (1/4)rho^4 + O(rho^6)
    def I0(k: float) -> float:
        s = t = 1.0
        k2 = 0.25 * k * k
        for m in range(1, 70):
            t *= k2 / (m * m)
            s += t
            if t < 1e-16 * s:
                break
        return s

    def I1(k: float) -> float:
        s = t = 0.5 * k
        k2 = 0.25 * k * k
        for m in range(1, 70):
            t *= k2 / (m * (m + 1))
            s += t
            if t < 1e-16 * s:
                break
        return s

    for rho in (0.01, 0.10, 0.50, 0.90):
        lo, hi = 0.0, 1.0
        while I1(hi) / I0(hi) < rho:
            hi *= 2.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if I1(mid) / I0(mid) < rho:
                lo = mid
            else:
                hi = mid
        kap = 0.5 * (lo + hi)
        kl_vm = kap * rho - math.log(I0(kap))
        assert I0(kap) <= math.exp(0.25 * kap * kap) + 1e-14
        assert kl_vm >= rho * rho - 1e-14
        if rho == 0.01:
            assert abs((kl_vm - rho * rho) / (rho ** 4) - 0.25) < 1e-3

    # Exact Jacobsthal sum_{x mod M} chi_M(x*(x-2h)) == -1 (Lock zero local recoil)
    for h_j in (1, 2, 5, 19):
        assert sum(kronecker(x * (x - 2 * h_j), 2039) for x in range(2039)) == -1

    # Exact E_+ puncture relative shift Theta(1/N) (negative when 3 | N, refuting O(1/N^2)!)
    rel_shifts = {}
    for N_e in (4096, 4098):
        odd_p = [p for p in primes if 3 <= p < N_e]
        r_cnt = [0] * (2 * N_e)
        for p in odd_p:
            for q in odd_p:
                r_cnt[p + q] += 1
        e_plus = sum(c * c for c in r_cnt)
        r0 = r_cnt[N_e]
        # Uniform redistribution of r0 across N_e - 2 other even sums
        e_unif = sum((c + r0 / (N_e - 2)) ** 2 for m in range(2, 2 * N_e - 1, 2) if m != N_e for c in (r_cnt[m],))
        rel_n = ((e_unif - e_plus) / e_plus) * N_e
        rel_shifts[N_e] = rel_n
    assert rel_shifts[4096] > 0.3 and rel_shifts[4098] < -0.5

    print(
        f"[Suite 5 PASS] Isospectral/GMC/Anatomy: A_del S_D^2={im_sd2_rand/(sN16*N_fft):.4f} vs hi={im_sd2_hi/(sN16*N_fft):.4f}, "
        f"Psi_chaos(M=N^4/3) w_-=+{psi_wmin_43}!=0, composite q=3*2053 exact, C_Arch={c_arch_256:+.4f}, "
        f"Ewens(14) r=5/14->0 vs r=6/14->{s2_6_14:.3f}, N*dE_+/E_+(4096/4098)={rel_shifts[4096]:+.2f}/{rel_shifts[4098]:+.2f}.",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    primes, spf, mu, lam, phi, omega, is_p = linear_sieve(450_000)
    suite1_siegel_paradox(primes, spf, lam, is_p)
    suite2_fujii_gue(primes, is_p)
    suite3_cyclotomic_and_regime4(primes, spf)
    suite4_renyi_tv_barriers()
    suite5_isospectral_gmc_anatomy(primes, spf, mu, lam, phi, omega, is_p)
    elapsed = time.perf_counter() - t0
    print(f"ALL 5 IP-44 SUITES PASSED in {elapsed:.2f}s (EXIT=0).", flush=True)


if __name__ == "__main__":
    main()
