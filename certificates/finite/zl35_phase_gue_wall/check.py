#!/usr/bin/env python3
"""Wave 24 Independent Blind Replay & Finite Production Certificate.

Target ID: g-zl35-signed-phase-ratio-gue-shift-wall
Standalone pure Python 3 stdlib certificate (candidate for
certificates/finite/zl35_phase_gue_wall/check.py).

Verifies:
  Suite 1: Exact character-table orthogonality (N <= 210) & Gamma/Weierstrass
           log-convexity bounds.
  Suite 2: Held-out unlock {104134, 203776, 132068, 154770} + 5 odd controls
           {95, 105, 121, 1001, 1019}: real-axis negativity, off-axis collapse
           vs holomorphic phase survival, ZL-35 modulus paradox inversion
           (t=0 vs t=1..5), sharp profile sign transition (delta=0.50,0.20;
           alpha=1,2,3), C3 & w_- immunity.
  Suite 3: Live Backlund-certified Riemann zeta zeros (first 60) — Adversary A
           rigid Stirling midpoint flip tau_flip(N) = pi/(2*log(N/2)) vs naive
           shift + smooth GUE-preserving twist across all 4 held-out centers.
  Suite 4: Live Backlund-certified Dirichlet L(s, chi) zeros across all 11
           conductors / 24 independent L-functions covering {22, 30, 32, 60} —
           Adversary B exact signed-wave annihilation + Parseval conservation +
           held-out unfolded displacement ceiling.
  Suite 5: Exact mod-N mollifier dead zone (M < q_1(N)) vs threshold M = q_1(N)
           (weighted sigma=1/2 wrap-around share, unweighted First-Term
           Critical-Line Sign-Inversion F(q_1), C3 leakage, w_- == 0) +
           Primorial Landau totient constant cap C_Landau < 2.
  Suite 6: Exact conductor-N shell dichotomy (2||N vacuum phi*(N)=0 vs 4|N
           Mobius telescoping closed form), N=2^k 3-adic doubling 1x/2x/4x
           calibration, composite N=12 positive counterexample, and bilinear
           w_- / w_evil / f_sel audit across all 4 held-out centers + 5 odds.
  Suite 7: Four mandatory failure injections (FI-1..FI-4).

Honesty boundary: Fixed-even binary Goldbach (1+1) and Selberg parity weight
w_- = 1 - lambda x lambda remain strictly UNPROVED / UNBROKEN.
"""

from __future__ import annotations

import argparse
import array
import cmath
import math
import os
import statistics
import sys
import time
import tracemalloc

HELD_OUT = (104134, 203776, 132068, 154770)
ODD_CONTROLS = (95, 105, 121, 1001, 1019)
SMALL_ORTH_EVEN = (12, 30, 60, 100, 128, 134, 210)
SMALL_ORTH_ODD = (95, 105, 121)
MAX_N = 204000

# High-precision twin-prime constant C_2 and Landau totient constant C_Landau
ZETA3_REF = 1.2020569031595942
C_LANDAU_REF = 315.0 * ZETA3_REF / (2.0 * math.pi ** 4)

# Bernoulli numbers B_{2k} / (2k)! for Euler-Maclaurin (k = 1..9)
_B2K_OVER_FACT = (
    1.0 / 12.0,
    -1.0 / 720.0,
    1.0 / 30240.0,
    -1.0 / 1209600.0,
    1.0 / 47900160.0,
    -691.0 / 1307674368000.0,
    1.0 / 74724249600.0,
    -3617.0 / (510.0 * 20922789888000.0),
    43867.0 / (798.0 * 6402373705728000.0),
)


def read_vmhwm_kib() -> int | None:
    """Read Linux peak RSS (VmHWM in KiB) from /proc/self/status."""
    try:
        with open("/proc/self/status", "r", encoding="ascii", errors="ignore") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1])
    except OSError:
        return None
    return None


# ============================================================================
# Compact Arithmetic Sieve & Number-Theoretic Helpers
# ============================================================================

class ArithmeticTables:
    """Memory-lean arithmetic sieve up to limit (~7 MiB for 204000)."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        spf = array.array("I", range(limit + 1))
        spf[0] = 0
        if limit >= 1:
            spf[1] = 1
        r = int(math.isqrt(limit))
        for i in range(2, r + 1):
            if spf[i] == i:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == j:
                        spf[j] = i
        self.spf = spf

        is_prime = bytearray(limit + 1)
        mu = array.array("b", [0]) * (limit + 1)
        liou = array.array("b", [0]) * (limit + 1)
        omega_big = array.array("B", [0]) * (limit + 1)
        lam = array.array("d", [0.0]) * (limit + 1)
        log_t = array.array("d", [0.0]) * (limit + 1)

        mu[1] = 1
        liou[1] = 1
        primes: list[int] = []
        for n in range(2, limit + 1):
            p = spf[n]
            log_t[n] = math.log(n)
            m = n // p
            liou[n] = -liou[m]
            omega_big[n] = omega_big[m] + 1
            if p == n:
                is_prime[n] = 1
                primes.append(n)
                mu[n] = -1
                lam[n] = log_t[n]
            else:
                if m % p == 0:
                    mu[n] = 0
                    if lam[m] > 0.0:
                        lam[n] = lam[m]
                else:
                    mu[n] = -mu[m]

        self.is_prime = is_prime
        self.primes = primes
        self.mu = mu
        self.liou = liou
        self.omega_big = omega_big
        self.lam = lam
        self.log_t = log_t

        # Compute C_2 directly from sieved primes + tail correction
        c2 = 1.0
        for p in primes:
            if p > 2:
                c2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))
        # Tail: prod_{p > limit} (1 - 1/(p-1)^2) ~ exp(-1/(limit * log(limit)))
        self.c2 = c2 * math.exp(-1.0 / (limit * math.log(limit)))

    def factorize(self, n: int) -> list[tuple[int, int]]:
        out: list[tuple[int, int]] = []
        x = n
        while x > 1:
            p = self.spf[x] if x <= self.limit else self._small_factor(x)
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            out.append((p, e))
        return out

    def _small_factor(self, x: int) -> int:
        for p in self.primes:
            if p * p > x:
                return x
            if x % p == 0:
                return p
        return x

    def phi(self, n: int) -> int:
        res = n
        for p, _ in self.factorize(n):
            res = (res // p) * (p - 1)
        return res

    def phi_star(self, n: int) -> int:
        """Number of primitive Dirichlet characters of conductor n: (mu * phi)(n)."""
        res = 1
        for p, e in self.factorize(n):
            if e == 1:
                res *= p - 2
            else:
                res *= (p ** (e - 2)) * (p - 1) * (p - 1)
        return res

    def q1_odd(self, n: int) -> int:
        """Smallest odd prime not dividing n."""
        for p in self.primes:
            if p > 2 and n % p != 0:
                return p
        raise RuntimeError("q1_odd exceeded sieve limit")

    def singular_series(self, n: int) -> float:
        if n % 2 != 0:
            return 0.0
        val = 2.0 * self.c2
        for p, _ in self.factorize(n):
            if p > 2:
                val *= (p - 1.0) / (p - 2.0)
        return val

    def kappa(self, n: int) -> float:
        if n % 2 != 0:
            return 0.0
        return self.phi(n) * self.singular_series(n) / n

    def coprime_mask(self, n: int) -> bytearray:
        mask = bytearray([1]) * n
        mask[0] = 0
        for p, _ in self.factorize(n):
            mask[p::p] = bytearray(len(mask[p::p]))
        return mask

    def build_c3_units(self, n: int, coprime: bytearray) -> tuple[list[int], list[int], int]:
        """Construct zero-Goldbach C3 set on units (Z/nZ)^x matching IP-54 Beurling surgery.

        Deletes D = {p prime in [n/2, n) : (p, n)=1 and n-p prime} and inserts
        |D| distinct coprime composites (preferring semiprimes nearest to each p)
        m in (n/2, n) with n-m not prime. Guarantees exact |C3| = |P_units| and
        r_2(C3; n) == 0.
        """
        is_p = self.is_prime
        ob = self.omega_big
        p_units = [p for p in self.primes if p < n and coprime[p]]
        half = n // 2
        deleted: list[int] = []
        c3_set: set[int] = set()
        for p in p_units:
            if p >= half and is_p[n - p]:
                deleted.append(p)
            else:
                c3_set.add(p)

        used = set(c3_set)
        semiprime_hits = 0
        for p in deleted:
            # First try nearest unused coprime semiprime m > half with n-m not prime
            chosen = -1
            for pass_semi in (True, False):
                for delta in range(1, n):
                    found = False
                    for cand in (p + delta, p - delta):
                        if half < cand < n and coprime[cand] and not is_p[cand]:
                            if cand not in used and not is_p[n - cand]:
                                if (not pass_semi) or ob[cand] == 2:
                                    chosen = cand
                                    found = True
                                    if pass_semi:
                                        semiprime_hits += 1
                                    break
                    if found:
                        break
                if chosen != -1:
                    break
            assert chosen != -1, f"Failed to construct C3 replacement for N={n}, p={p}"
            used.add(chosen)
            c3_set.add(chosen)

        c3_units = sorted(c3_set)
        assert len(c3_units) == len(p_units), "C3 cardinality mismatch"
        assert not any((n - x) in c3_set for x in c3_units), "C3 must be strictly 0-GB"
        return p_units, c3_units, semiprime_hits


# ============================================================================
# Complex Special Functions & Live Backlund-Certified Zero Solvers
# ============================================================================

# Precomputed tables for fast Euler-Maclaurin zeta(1/2 + it)
_ZETA_LOG = [0.0] + [math.log(n) for n in range(1, 200)]
_ZETA_INV_SQRT = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 200)]


def clog_gamma(z: complex) -> complex:
    """High-precision principal log Gamma(z) on Re(z) > 0 via Stirling shift."""
    shift_log = 0j
    w = z
    # For |Im(z)| >= 20, |z| >= 20 so unshifted 7-term Stirling has error < 1e-17
    if abs(w.imag) < 20.0:
        target_re = 9.0 if abs(w.imag) < 12.0 else 5.0
        while w.real < target_re:
            shift_log += cmath.log(w)
            w += 1.0
    inv = 1.0 / w
    inv2 = inv * inv
    # Unrolled Stirling series (7 terms, < 1e-14 error)
    s = inv * (
        0.08333333333333333
        + inv2
        * (
            -0.002777777777777778
            + inv2
            * (
                0.0007936507936507937
                + inv2
                * (
                    -0.0005952380952380953
                    + inv2
                    * (
                        0.0008417508417508418
                        + inv2 * (-0.0019175269175269176 + inv2 * 0.00641025641025641)
                    )
                )
            )
        )
    )
    return (w - 0.5) * cmath.log(w) - w + 0.9189385332046727 + s - shift_log


def hurwitz_zeta(s: complex, a: float, m_cut: int) -> complex:
    """Euler-Maclaurin evaluation of Hurwitz zeta(s, a) for a in (0, 1]."""
    sr = s.real
    si = s.imag
    re_tot = 0.0
    im_tot = 0.0
    cos_fn = math.cos
    sin_fn = math.sin
    if a == 1.0 and sr == 0.5 and m_cut < len(_ZETA_LOG):
        for n in range(1, m_cut + 1):
            amp = _ZETA_INV_SQRT[n]
            ang = -si * _ZETA_LOG[n]
            re_tot += amp * cos_fn(ang)
            im_tot += amp * sin_fn(ang)
    else:
        log_fn = math.log
        exp_fn = math.exp
        for n in range(m_cut):
            v = n + a
            lv = log_fn(v)
            amp = exp_fn(-sr * lv)
            ang = -si * lv
            re_tot += amp * cos_fn(ang)
            im_tot += amp * sin_fn(ang)
    total = complex(re_tot, im_tot)
    x = m_cut + a
    lx = math.log(x)
    x_neg_s = cmath.exp(-s * lx)
    total += (x * x_neg_s) / (s - 1.0) + 0.5 * x_neg_s
    inv_x = 1.0 / x
    inv_x2 = inv_x * inv_x
    poch = s
    power = x_neg_s * inv_x
    total += _B2K_OVER_FACT[0] * poch * power
    for k in range(1, len(_B2K_OVER_FACT)):
        poch *= (s + (2 * k - 1)) * (s + (2 * k))
        power *= inv_x2
        total += _B2K_OVER_FACT[k] * poch * power
    return total


def hurwitz_zeta_half_precomp(
    t_val: float,
    x: float,
    lx: float,
    inv_sqrt_list: list[float],
    log_list: list[float],
) -> complex:
    """Fast Euler-Maclaurin Hurwitz zeta(1/2 + it, a) using precomputed (1/sqrt, log)."""
    re_tot = 0.0
    im_tot = 0.0
    cos_fn = math.cos
    sin_fn = math.sin
    for amp, lv in zip(inv_sqrt_list, log_list):
        ang = -t_val * lv
        re_tot += amp * cos_fn(ang)
        im_tot += amp * sin_fn(ang)
    s = complex(0.5, t_val)
    x_neg_s = cmath.exp(-s * lx)
    total = complex(re_tot, im_tot) + (x * x_neg_s) / (s - 1.0) + 0.5 * x_neg_s
    inv_x = 1.0 / x
    inv_x2 = inv_x * inv_x
    poch = s
    power = x_neg_s * inv_x
    total += _B2K_OVER_FACT[0] * poch * power
    for k in range(1, len(_B2K_OVER_FACT)):
        poch *= (s + (2 * k - 1)) * (s + (2 * k))
        power *= inv_x2
        total += _B2K_OVER_FACT[k] * poch * power
    return total


def riemann_zeta(s: complex) -> complex:
    m_cut = max(20, int(0.85 * abs(s.imag)) + 16)
    return hurwitz_zeta(s, 1.0, m_cut)


def hardy_z_zeta(t: float) -> tuple[float, float]:
    """Return (Z(t), residual_imag) on critical line s = 1/2 + it."""
    theta = clog_gamma(0.25 + 0.5j * t).imag - 0.5 * t * math.log(math.pi)
    val = cmath.exp(1j * theta) * riemann_zeta(0.5 + 1j * t)
    return val.real, abs(val.imag)


def backlund_count_zeta(t_val: float) -> float:
    """Backlund argument principle N(T) = theta(T)/pi + 1 + S(T)."""
    theta = clog_gamma(0.25 + 0.5j * t_val).imag - 0.5 * t_val * math.log(math.pi)
    # Track arg zeta(sigma + i*t_val) continuously from sigma=3.0 down to 0.5
    steps = 40
    sigmas = [3.0 - 2.5 * i / steps for i in range(steps + 1)]
    z_prev = riemann_zeta(complex(sigmas[0], t_val))
    arg_acc = cmath.phase(z_prev)
    for sig in sigmas[1:]:
        z_cur = riemann_zeta(complex(sig, t_val))
        dphi = cmath.phase(z_cur / z_prev)
        assert abs(dphi) < 1.2, f"Large phase jump {dphi} in Backlund zeta at T={t_val}"
        arg_acc += dphi
        z_prev = z_cur
    return (theta + arg_acc) / math.pi + 1.0


def _brent_root(fn, a: float, b: float, fa: float, fb: float, tol: float = 1e-13) -> float:
    """Deterministic secant/bisection root solver on bracket [a, b]."""
    lo, hi, flo, fhi = a, b, fa, fb
    for _ in range(60):
        if abs(hi - lo) < tol:
            break
        if fhi != flo:
            mid = hi - fhi * (hi - lo) / (fhi - flo)
            if not (lo + 0.05 * (hi - lo) < mid < hi - 0.05 * (hi - lo)):
                mid = 0.5 * (lo + hi)
        else:
            mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) < 1e-14:
            return mid
        if (flo <= 0.0 and fmid <= 0.0) or (flo >= 0.0 and fmid >= 0.0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return 0.5 * (lo + hi)


def compute_certified_zeta_zeros(count: int = 60) -> tuple[list[float], float, float, float]:
    """Compute and Backlund-certify the first `count` positive Riemann zeta zeros."""
    zeros: list[float] = []
    max_z_res = 0.0
    max_imag_res = 0.0
    t = 10.0
    dt = 0.28
    z_prev, im_prev = hardy_z_zeta(t)
    max_imag_res = max(max_imag_res, im_prev)

    def z_real(x: float) -> float:
        return hardy_z_zeta(x)[0]

    while len(zeros) < count:
        t_next = t + dt
        z_next, im_next = hardy_z_zeta(t_next)
        max_imag_res = max(max_imag_res, im_next)
        if z_prev * z_next <= 0.0:
            root = _brent_root(z_real, t, t_next, z_prev, z_next, tol=1e-14)
            z_at, im_at = hardy_z_zeta(root)
            max_z_res = max(max_z_res, abs(z_at))
            max_imag_res = max(max_imag_res, im_at)
            zeros.append(root)
        t, z_prev = t_next, z_next

    # Backlund certification at T_low = 10.0 and T_high = zeros[-1] + 0.35
    n_low = backlund_count_zeta(10.0)
    t_high = zeros[-1] + 0.35
    n_high = backlund_count_zeta(t_high)
    assert abs(n_low - 0.0) < 1e-5, f"Backlund failed at T=10: {n_low}"
    assert abs(n_high - count) < 1e-5, f"Backlund missed/extra zeros at T={t_high}: {n_high}"
    return zeros, max_z_res, max_imag_res, n_high


# ============================================================================
# Multiplicative Character Tables (Small N <= 210) & Dirichlet L-Zero Solver
# ============================================================================

def _primitive_root_odd_prime_power(p: int, e: int) -> int:
    mod = p ** e
    phi = (p - 1) * (p ** (e - 1))
    # Factor phi
    facs: list[int] = []
    x = phi
    d = 2
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        facs.append(x)
    for g in range(2, mod):
        if math.gcd(g, p) != 1:
            continue
        if all(pow(g, phi // q, mod) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root for {p}^{e}")


def build_character_group(n: int, tables: ArithmeticTables) -> tuple[list[int], list[list[complex]], list[int]]:
    """Build all phi(n) Dirichlet characters mod n and their exact conductors.

    Returns:
      units: sorted list of units in [1, n-1]
      chars: list of length phi(n), each a list of length n with chi[m] (0 if gcd>1)
      conductors: exact conductor q(chi) for each character
    """
    facs = tables.factorize(n)
    # Cyclic component decompositions: (modulus_comp, order, discrete_log_dict)
    comps: list[tuple[int, int, dict[int, int], int]] = []
    # Each component tuple: (p, order, dlog_map_mod_pe, p_power_mod)
    for p, e in facs:
        pe = p ** e
        if p == 2:
            if e == 1:
                continue
            elif e == 2:
                # (Z/4Z)^x = {1, 3} cyclic of order 2
                comps.append((2, 2, {1: 0, 3: 1}, 4))
            else:
                # (Z/2^e Z)^x = <-1> x <5>, orders 2 and 2^{e-2}
                ord5 = 1 << (e - 2)
                dlog_sign: dict[int, int] = {}
                dlog_five: dict[int, int] = {}
                val = 1
                for j in range(ord5):
                    dlog_sign[val] = 0
                    dlog_five[val] = j
                    neg = (pe - val) % pe
                    dlog_sign[neg] = 1
                    dlog_five[neg] = j
                    val = (val * 5) % pe
                comps.append((2, 2, dlog_sign, pe))
                comps.append((2, ord5, dlog_five, pe))
        else:
            g = _primitive_root_odd_prime_power(p, e)
            ord_p = (p - 1) * (p ** (e - 1))
            dlog: dict[int, int] = {}
            val = 1
            for j in range(ord_p):
                dlog[val] = j
                val = (val * g) % pe
            comps.append((p, ord_p, dlog, pe))

    units = [m for m in range(1, n) if math.gcd(m, n) == 1]

    # Enumerate exponent tuples over all cyclic components
    orders = [c[1] for c in comps]
    exps_list: list[tuple[int, ...]] = [()]
    for ord_c in orders:
        exps_list = [e_tup + (k,) for e_tup in exps_list for k in range(ord_c)]

    chars: list[list[complex]] = []
    conductors: list[int] = []
    # Precompute component indices per unit
    unit_dlogs = [[c[2][u % c[3]] for c in comps] for u in units]

    # Group components by prime p to determine exact p-part of conductor
    prime_to_comp_idx: dict[int, list[int]] = {}
    for idx, c in enumerate(comps):
        prime_to_comp_idx.setdefault(c[0], []).append(idx)

    for e_tup in exps_list:
        chi = [0j] * n
        for u_idx, u in enumerate(units):
            angle = 0.0
            dlogs = unit_dlogs[u_idx]
            for c_idx, k in enumerate(e_tup):
                if k:
                    angle += (2.0 * math.pi * k * dlogs[c_idx]) / orders[c_idx]
            chi[u] = cmath.exp(1j * angle)
        chars.append(chi)

        # Compute exact conductor q(chi) = prod_p q_p(chi)
        cond = 1
        for p, e in facs:
            if p == 2 and e == 1:
                continue
            c_idxs = prime_to_comp_idx[p]
            if all(e_tup[i] == 0 for i in c_idxs):
                continue
            if p == 2:
                if e == 2:
                    cond *= 4
                else:
                    k_sign = e_tup[c_idxs[0]]
                    k_five = e_tup[c_idxs[1]]
                    if k_five == 0:
                        cond *= 4 if k_sign == 1 else 1
                    else:
                        # Order of character on <5> determines 2-adic conductor:
                        # 5^{2^{r-2}} == 1 (mod 2^r) => need ord | 2^{r-2} => r = 2 + v2(ord)
                        ord5 = orders[c_idxs[1]]
                        sub_ord = ord5 // math.gcd(ord5, k_five)
                        cond *= 4 * sub_ord
            else:
                ord_p = orders[c_idxs[0]]
                k_p = e_tup[c_idxs[0]]
                # Minimal p^r such that chi trivial on 1 + p^r Z_p:
                # 1 + p^r has index (p-1)*p^{r-1} in (Z/p^e Z)^x
                # So chi is trivial on kernel iff k_p is divisible by p^{e - r}
                v = 0
                tmp = k_p
                while tmp % p == 0 and v < e - 1:
                    tmp //= p
                    v += 1
                r_p = e - v
                cond *= p ** r_p
        conductors.append(cond)

    return units, chars, conductors


def _char_sig(chi: list[complex], units: list[int]) -> tuple[tuple[float, float], ...]:
    """Branch-cut-free quantized character signature (handles -1 and -0.0 identically)."""
    return tuple((round(chi[u].real, 5) + 0.0, round(chi[u].imag, 5) + 0.0) for u in units)


def compute_certified_dirichlet_zeros(
    conductors_needed: list[int],
    t_max: float,
    tables: ArithmeticTables,
) -> tuple[dict[tuple[int, tuple], list[float]], int, float, float]:
    """Compute and Backlund-certify zeros of all primitive Dirichlet L(s, chi)
    with conductor q in conductors_needed on |t| <= t_max."""
    zeros_map: dict[tuple[int, tuple], list[float]] = {}
    total_indep_l = 0
    max_z_res = 0.0
    max_im_res = 0.0
    m_cut = 12  # Accurate to < 2e-12 for |t| <= 16 with 9 Bernoulli terms

    for q in conductors_needed:
        units, chars, conds = build_character_group(q, tables)
        prim_indices = [i for i, c in enumerate(conds) if c == q]

        seen_sigs: set[tuple] = set()
        indep_chars: list[tuple[list[complex], tuple, tuple, int, float, bool]] = []
        for idx in prim_indices:
            chi = chars[idx]
            sig = _char_sig(chi, units)
            if sig in seen_sigs:
                continue
            conj_chi = [v.conjugate() for v in chi]
            sig_conj = _char_sig(conj_chi, units)
            is_real = sig == sig_conj
            seen_sigs.add(sig)
            seen_sigs.add(sig_conj)
            parity_a = 1 if chi[q - 1].real < 0.0 else 0
            tau = sum(chi[u] * cmath.exp(2j * math.pi * u / q) for u in units)
            eps = tau / ((1j ** parity_a) * math.sqrt(q))
            assert abs(abs(eps) - 1.0) < 1e-11, f"Gauss sum norm error for q={q}"
            arg_eps = cmath.phase(eps)
            indep_chars.append((chi, sig, sig_conj, parity_a, arg_eps, is_real))
            total_indep_l += 1

        # Precompute (1/sqrt(n+u/q), log(n+u/q)) once per residue u for fast Hurwitz evals
        log_q = math.log(q)
        log_q_pi = math.log(q / math.pi)
        hz_precomp = []
        for u in units:
            a = u / q
            inv_sq = [1.0 / math.sqrt(n + a) for n in range(m_cut)]
            logs = [math.log(n + a) for n in range(m_cut)]
            x_end = m_cut + a
            hz_precomp.append((x_end, math.log(x_end), inv_sq, logs))

        # Scan ONLY t >= 0 and use exact conjugate symmetry hurwitz_zeta(1/2-it, a) = conj(hurwitz_zeta(1/2+it, a))!
        dt = 0.35
        n_half = int(round(t_max / dt))
        t_grid_pos = [t_max * i / n_half for i in range(n_half + 1)]
        has_complex = any(not item[5] for item in indep_chars)
        t_grid = ([-x for x in reversed(t_grid_pos[1:])] + t_grid_pos) if has_complex else t_grid_pos

        z_tracks: list[list[float]] = [[0.0] * len(t_grid) for _ in indep_chars]
        chi_u_lists = [[chi[u] for u in units] for chi, *_ in indep_chars]
        for idx_p, t_val in enumerate(t_grid_pos):
            hz_pos = [hurwitz_zeta_half_precomp(t_val, xe, lxe, isq, lg) for xe, lxe, isq, lg in hz_precomp]
            q_neg_pos = cmath.exp(complex(-0.5, -t_val) * log_q)
            lg0_p = clog_gamma(0.25 + 0.5j * t_val).imag
            lg1_p = clog_gamma(0.75 + 0.5j * t_val).imag
            pos_slot = (n_half + idx_p) if has_complex else idx_p
            for c_i, (_chi, _sig, _sc, a_par, arg_eps, _is_real) in enumerate(indep_chars):
                cu = chi_u_lists[c_i]
                l_val = q_neg_pos * sum(cu[j] * hz_pos[j] for j in range(len(units)))
                theta = 0.5 * t_val * log_q_pi + (lg1_p if a_par else lg0_p) - 0.5 * arg_eps
                z_c = cmath.exp(1j * theta) * l_val
                max_im_res = max(max_im_res, abs(z_c.imag))
                z_tracks[c_i][pos_slot] = z_c.real

            if has_complex and idx_p > 0:
                hz_neg = [v.conjugate() for v in hz_pos]
                q_neg_neg = q_neg_pos.conjugate()
                neg_slot = n_half - idx_p
                t_neg = -t_val
                for c_i, (_chi, _sig, _sc, a_par, arg_eps, is_real) in enumerate(indep_chars):
                    if is_real:
                        continue
                    cu = chi_u_lists[c_i]
                    l_val = q_neg_neg * sum(cu[j] * hz_neg[j] for j in range(len(units)))
                    theta = 0.5 * t_neg * log_q_pi - (lg1_p if a_par else lg0_p) - 0.5 * arg_eps
                    z_c = cmath.exp(1j * theta) * l_val
                    max_im_res = max(max_im_res, abs(z_c.imag))
                    z_tracks[c_i][neg_slot] = z_c.real

        # Precompute shared horizontal Backlund Hurwitz values at t = +t_max (conjugate gives -t_max!)
        steps_b = 10
        sigmas_b = [3.0 - 2.5 * k / steps_b for k in range(steps_b + 1)]
        hz_edge_pos = [[hurwitz_zeta(complex(sg, t_max), u / q, 11) for u in units] for sg in sigmas_b]
        q_edge_pos = [cmath.exp(-complex(sg, t_max) * log_q) for sg in sigmas_b]

        for c_i, (chi, sig, sig_conj, a_par, arg_eps, is_real) in enumerate(indep_chars):
            chi_u = chi_u_lists[c_i]

            def eval_z_single(tv: float, _cu=chi_u, _a=a_par, _ae=arg_eps) -> float:
                q_ns = cmath.exp(complex(-0.5, -tv) * log_q)
                l_val = q_ns * sum(
                    _cu[j] * hurwitz_zeta_half_precomp(tv, xe, lxe, isq, lg)
                    for j, (xe, lxe, isq, lg) in enumerate(hz_precomp)
                )
                lg = clog_gamma((0.5 + _a + 1j * tv) * 0.5).imag
                theta = 0.5 * tv * log_q_pi + lg - 0.5 * _ae
                return (cmath.exp(1j * theta) * l_val).real

            def eval_l_single(s_val: complex, _cu=chi_u) -> complex:
                return cmath.exp(-s_val * log_q) * sum(
                    _cu[j] * hurwitz_zeta(s_val, u / q, 11) for j, u in enumerate(units)
                )

            track = z_tracks[c_i]
            roots: list[float] = []
            start_j = n_half if (is_real and has_complex) else 0
            for j in range(start_j, len(t_grid) - 1):
                z0, z1 = track[j], track[j + 1]
                if z0 == 0.0:
                    roots.append(t_grid[j])
                elif z0 * z1 < 0.0:
                    r = _brent_root(eval_z_single, t_grid[j], t_grid[j + 1], z0, z1, tol=1e-12)
                    max_z_res = max(max_z_res, abs(eval_z_single(r)))
                    roots.append(r)
            if is_real:
                roots = sorted([-r for r in roots if r > 1e-9] + roots)

            def arg_l_edge(is_pos: bool) -> float:
                t_edge = t_max if is_pos else -t_max

                def track_seg(s_hi: float, z_hi: complex, s_lo: float, z_lo: complex, depth: int) -> float:
                    dphi = cmath.phase(z_lo / z_hi)
                    if abs(dphi) < 0.6 or depth >= 12:
                        assert abs(dphi) < 1.2, f"Backlund L jump {dphi} q={q} at t={t_edge}"
                        return dphi
                    sm = 0.5 * (s_hi + s_lo)
                    zm = eval_l_single(complex(sm, t_edge))
                    return track_seg(s_hi, z_hi, sm, zm, depth + 1) + track_seg(sm, zm, s_lo, z_lo, depth + 1)

                if is_pos:
                    z_vals = [
                        q_edge_pos[k] * sum(chi_u[j] * hz_edge_pos[k][j] for j in range(len(units)))
                        for k in range(len(sigmas_b))
                    ]
                else:
                    z_vals = [
                        q_edge_pos[k].conjugate()
                        * sum(chi_u[j] * hz_edge_pos[k][j].conjugate() for j in range(len(units)))
                        for k in range(len(sigmas_b))
                    ]
                acc = cmath.phase(z_vals[0])
                for idx_s in range(1, len(sigmas_b)):
                    acc += track_seg(sigmas_b[idx_s - 1], z_vals[idx_s - 1], sigmas_b[idx_s], z_vals[idx_s], 0)
                return acc

            lg_top = clog_gamma((0.5 + a_par + 1j * t_max) * 0.5).imag
            if is_real:
                n_backlund = (t_max * log_q_pi + 2.0 * lg_top + 2.0 * arg_l_edge(True)) / math.pi
            else:
                n_backlund = (
                    t_max * log_q_pi + 2.0 * lg_top + arg_l_edge(True) - arg_l_edge(False)
                ) / math.pi
            assert abs(n_backlund - len(roots)) < 1e-4, (
                f"Dirichlet Backlund mismatch q={q}: expected {n_backlund:.5f}, found {len(roots)}"
            )

            roots.sort()
            zeros_map[(q, sig)] = roots
            if not is_real:
                zeros_map[(q, sig_conj)] = sorted([-r for r in roots])

    return zeros_map, total_indep_l, max_z_res, max_im_res


# ============================================================================
# Helper Math Functions (GUE stats, Pearson r, Beta/Gamma, Asymptotic Shells)
# ============================================================================

def pearson_r(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def unfold_zeta(gamma: float) -> float:
    return (gamma / (2.0 * math.pi)) * math.log(gamma / (2.0 * math.pi * math.e)) + 0.875


def gue_stats(gammas: list[float]) -> dict[str, float]:
    """Compute empirical 2-, 3-, 4-point, nearest-neighbor, and number-variance stats."""
    u = [unfold_zeta(g) for g in gammas]
    s = [u[i + 1] - u[i] for i in range(len(u) - 1)]
    ms = sum(s) / len(s)
    s_norm = [x / ms for x in s]
    # 2-point: spacing variance, var(u_{j+2}-u_j), Montgomery F_M(0.5), form factor K_M(1.0)
    var1 = sum((x - 1.0) ** 2 for x in s_norm) / len(s_norm)
    d2 = [u[i + 2] - u[i] for i in range(len(u) - 2)]
    md2 = sum(d2) / len(d2)
    var2 = sum((x - md2) ** 2 for x in d2) / len(d2)
    # 3-point: consecutive spacing ratio <r_3>, 3rd central moment m_3
    r3 = [min(s_norm[i], s_norm[i + 1]) / max(s_norm[i], s_norm[i + 1]) for i in range(len(s_norm) - 1)]
    mean_r3 = sum(r3) / len(r3)
    m3 = sum((x - 1.0) ** 3 for x in s_norm) / len(s_norm)
    # 4-point: 4th central moment m_4, var(u_{j+3}-u_j)
    m4 = sum((x - 1.0) ** 4 for x in s_norm) / len(s_norm)
    d3 = [u[i + 3] - u[i] for i in range(len(u) - 3)]
    md3 = sum(d3) / len(d3)
    var3 = sum((x - md3) ** 2 for x in d3) / len(d3)
    # Exact continuous number variance Sigma^2(L=1.5) over [u[0], u[-1] - L]
    l_win = 1.5
    u_min, u_max = u[0], u[-1] - l_win
    # Breakpoints where N([x, x+L]) changes: u_j (count -1) and u_j - L (count +1)
    events: list[tuple[float, int]] = []
    for x in u:
        if u_min < x < u_max:
            events.append((x, -1))
        xm = x - l_win
        if u_min < xm < u_max:
            events.append((xm, +1))
    events.sort()
    cur_c = sum(1 for x in u if u_min <= x < u_min + l_win)
    prev_x = u_min
    sum1 = 0.0
    sum2 = 0.0
    for ex, dc in events:
        dx = ex - prev_x
        if dx > 0.0:
            sum1 += cur_c * dx
            sum2 += cur_c * cur_c * dx
        cur_c += dc
        prev_x = ex
    dx_end = u_max - prev_x
    if dx_end > 0.0:
        sum1 += cur_c * dx_end
        sum2 += cur_c * cur_c * dx_end
    span = u_max - u_min
    mc = sum1 / span
    sigma2_l = sum2 / span - mc * mc
    return {
        "var1": var1,
        "var2": var2,
        "mean_r3": mean_r3,
        "m3": m3,
        "m4": m4,
        "var3": var3,
        "sigma2_L1.5": sigma2_l,
    }


def raw_gue_difference_invariants(gammas: list[float]) -> tuple[list[float], float, float, float]:
    """Raw difference-only invariants (exact 0 drift under rigid shift)."""
    spacings = [gammas[i + 1] - gammas[i] for i in range(len(gammas) - 1)]
    m = len(gammas)
    # Montgomery F_M(alpha=0.7) with Gaussian window
    f_val = 0.0
    for i in range(m):
        gi = gammas[i]
        for j in range(m):
            d = gi - gammas[j]
            f_val += math.exp(-0.1 * d * d) * math.cos(0.7 * d)
    f_val /= m
    # Spectral form factor K_M(u=1.3)
    re_s = sum(math.cos(1.3 * g) for g in gammas)
    im_s = sum(math.sin(1.3 * g) for g in gammas)
    k_val = (re_s * re_s + im_s * im_s) / m
    # 3-point difference invariant R_3
    r3_val = 0.0
    for i in range(m - 2):
        d1 = gammas[i + 1] - gammas[i]
        d2 = gammas[i + 2] - gammas[i + 1]
        r3_val += math.exp(-0.05 * (d1 * d1 + d2 * d2))
    r3_val /= m - 2
    return spacings, f_val, k_val, r3_val


def beta_gamma_ratio(sigma: float, t: float = 0.0) -> float:
    """Exact |Gamma(2-sigma+it)|^2 / Gamma(2-2*sigma)."""
    lg_num = clog_gamma(complex(2.0 - sigma, t))
    lg_den = math.lgamma(2.0 - 2.0 * sigma)
    return math.exp(2.0 * lg_num.real - lg_den)


def eval_orthogonality_dual(
    n: int,
    phi_n: int,
    items: list[tuple[int, float]],
    sigma: float,
    t: float,
    weight_map: dict[int, float],
    log_t: array.array,
) -> dict[str, float]:
    """Exact O(|items|) orthogonality dual for J_N^mod, J_N^phase, and J_N^hol."""
    p0_re = 0.0
    p0_im = 0.0
    e_tot = 0.0
    s_mod = 0.0
    s_hol_re = 0.0
    s_hol_im = 0.0

    # Pre-cache b_m = f(m) * m^{-sigma-it} for items
    b_re: dict[int, float] = {}
    b_im: dict[int, float] = {}
    for m, fm in items:
        lm = log_t[m]
        amp = fm * math.exp(-sigma * lm)
        if t == 0.0:
            re, im = amp, 0.0
        else:
            ang = -t * lm
            re, im = amp * math.cos(ang), amp * math.sin(ang)
        b_re[m] = re
        b_im[m] = im
        p0_re += re
        p0_im += im
        e_tot += re * re + im * im

    for m, _ in items:
        k = n - m
        if k in b_re:
            rm, im_ = b_re[m], b_im[m]
            rk, ik = b_re[k], b_im[k]
            # b_m * conj(b_k): real part sums to S_full (imaginary part cancels by m<->k)
            s_mod += rm * rk + im_ * ik
            # b_m * b_k (holomorphic non-conjugate pairing)
            s_hol_re += rm * rk - im_ * ik
            s_hol_im += rm * ik + im_ * rk

    e0 = (p0_re * p0_re + p0_im * p0_im) / phi_n
    e_np = e_tot - e0
    s_np = s_mod - e0
    # Holomorphic principal subtraction: (1/phi(N)) * P_0^2
    p0_sq_re = (p0_re * p0_re - p0_im * p0_im) / phi_n
    p0_sq_im = (2.0 * p0_re * p0_im) / phi_n
    hol_np = complex(s_hol_re - p0_sq_re, s_hol_im - p0_sq_im)
    hol_full = complex(s_hol_re, s_hol_im)
    q_signed = s_np / e_np if e_np > 0.0 else 0.0
    return {
        "S_full": s_mod,
        "E0": e0,
        "E_tot": e_tot,
        "E_np": e_np,
        "S_np": s_np,
        "Q_signed": q_signed,
        "Q_mod": abs(q_signed),
        "hol_full_abs": abs(hol_full),
        "hol_np_abs": abs(hol_np),
    }


def t_prim_asymptotic_4div(n: int, tables: ArithmeticTables) -> float:
    """Exact Mobius telescoping asymptotic closed form for T_prim(N; Lambda, 1/2, 0)
    normalized by 1/phi(N) (target.md Theorem 4.2)."""
    facs = tables.factorize(n)
    odd_primes = [p for p, _ in facs if p > 2]
    # Generate all squarefree divisors r | n
    sqf_divs = [(1, 1)]  # (r, mu(r))
    for p in [2] + odd_primes:
        sqf_divs += [(r * p, -mu_r) for r, mu_r in sqf_divs]
    phi_n = tables.phi(n)
    s_base_cache: dict[int, float] = {}
    total = 0.0
    for r, mu_r in sqf_divs:
        d = n // r
        phi_d = tables.phi(d)
        # d is always even because 4 | n and r is squarefree!
        s_d = s_base_cache.get(d)
        if s_d is None:
            s_d = tables.singular_series(d)
            s_base_cache[d] = s_d
        # Odd primes dividing d (already accounted for in s_d)
        d_odd_set = {p for p, _ in tables.factorize(d) if p > 2}
        inner = 0.0
        for j in range(1, 2 * r):
            # S(j * d) = s_d * prod_{p | j, p > 2, p nmid d} (p-1)/(p-2)
            s_jd = s_d
            x = j
            while x > 1:
                p = tables.spf[x] if x <= tables.limit else tables._small_factor(x)
                while x % p == 0:
                    x //= p
                if p > 2 and p not in d_odd_set:
                    s_jd *= (p - 1.0) / (p - 2.0)
            if j <= r:
                integ = math.pi
            else:
                integ = 2.0 * math.asin((2 * r - j) / j)
            inner += integ * s_jd
        total += mu_r * (phi_d / phi_n) * inner
    return total


def t_prim_exact_dual(
    n: int,
    pp_units: list[tuple[int, float]],
    tables: ArithmeticTables,
    sigma: float = 0.5,
) -> float:
    """Exact O(d_sqf(N) * pi(N)) orthogonality dual for T_prim(N; f, sigma, 0)
    normalized by 1/phi(N), using residue-class grouping mod (N/r)."""
    facs = tables.factorize(n)
    primes_n = [p for p, _ in facs]
    sqf_divs = [(1, 1)]
    for p in primes_n:
        sqf_divs += [(r * p, -mu_r) for r, mu_r in sqf_divs]
    phi_n = tables.phi(n)
    log_t = tables.log_t
    # Precompute weighted values b_m = f(m) * m^{-sigma}
    vals = [(m, fm * math.exp(-sigma * log_t[m])) for m, fm in pp_units]
    total = 0.0
    for r, mu_r in sqf_divs:
        d = n // r
        phi_d = tables.phi(d)
        buckets: dict[int, float] = {}
        for m, bm in vals:
            rem = m % d
            buckets[rem] = buckets.get(rem, 0.0) + bm
        s_d = 0.0
        for rem, v in buckets.items():
            comp = (d - rem) % d
            vc = buckets.get(comp)
            if vc is not None:
                s_d += v * vc
        total += mu_r * (phi_d / phi_n) * s_d
    return total


# ============================================================================
# Verification Suites
# ============================================================================

def suite_1_character_orthogonality_and_gamma(tables: ArithmeticTables) -> dict[str, float]:
    print("=== SUITE 1: Exact Character-Table Orthogonality (N <= 210) & Gamma Log-Convexity ===")
    max_err_mod = 0.0
    max_err_phase = 0.0
    max_err_denom = 0.0
    max_err_tprim = 0.0
    max_err_w_profile = 0.0

    # 1A. Character-by-character orthogonality across small even + odd moduli
    test_pts = ((0.5, 0.0), (0.5, 1.5), (0.35, 2.0))
    for n in SMALL_ORTH_EVEN + SMALL_ORTH_ODD:
        units, chars, conds = build_character_group(n, tables)
        phi_n = len(chars)
        assert phi_n == tables.phi(n)
        # Verify phi*(N) by direct conductor count
        prim_cnt = sum(1 for c in conds if c == n)
        assert prim_cnt == tables.phi_star(n), f"phi* mismatch at N={n}"
        if n % 4 == 2:
            assert prim_cnt == 0

        lam_items = [(u, tables.lam[u]) for u in units if tables.lam[u] > 0.0]
        lam_map = dict(lam_items)
        for sigma, t in test_pts:
            # Precompute b_m = f(m) * m^{-sigma-it} once outside chi loop
            bm_list = [(m, fm * cmath.exp(complex(-sigma, -t) * tables.log_t[m])) for m, fm in lam_items]
            # Direct character sum
            s_mod_ch = 0j
            s_ph_ch = 0j
            e_np_ch = 0.0
            for chi, q_cond in zip(chars, conds):
                p_val = sum(bm * chi[m] for m, bm in bm_list)
                p_conj_chi = sum(bm * chi[m].conjugate() for m, bm in bm_list)
                sign = chi[n - 1].real
                p2 = p_val.real ** 2 + p_val.imag ** 2
                s_mod_ch += sign * p2
                s_ph_ch += sign * p_val * p_conj_chi
                if q_cond != 1:
                    e_np_ch += p2
            s_mod_ch /= phi_n
            s_ph_ch /= phi_n
            e_np_ch /= phi_n

            dual = eval_orthogonality_dual(n, phi_n, lam_items, sigma, t, lam_map, tables.log_t)
            max_err_mod = max(max_err_mod, abs(s_mod_ch.real - dual["S_full"]), abs(s_mod_ch.imag))
            max_err_phase = max(
                max_err_phase,
                abs(abs(s_ph_ch) - dual["hol_full_abs"]),
            )
            max_err_denom = max(max_err_denom, abs(e_np_ch - dual["E_np"]))

        # Verify smooth bump profile W(u) = (u*(1-u))^2 orthogonality at (0, 0)
        w_items = [(u, tables.lam[u] * ((u / n) * (1.0 - u / n)) ** 2) for u in units if tables.lam[u] > 0.0]
        s_w_ch = 0.0
        for chi in chars:
            if all(abs(chi[u] - 1.0) < 1e-12 for u in units):
                continue
            pv = sum(fm * chi[m] for m, fm in w_items)
            s_w_ch += chi[n - 1].real * (pv.real ** 2 + pv.imag ** 2)
        dual_w = eval_orthogonality_dual(n, phi_n, w_items, 0.0, 0.0, dict(w_items), tables.log_t)
        max_err_w_profile = max(max_err_w_profile, abs(s_w_ch / phi_n - dual_w["S_np"]))

        # Verify top primitive shell telescoping directly against conductor == n characters
        if n in (12, 30, 60, 100, 128, 134, 210):
            t_prim_ch = 0.0
            for chi, c in zip(chars, conds):
                if c == n:
                    pv = sum(fm * chi[m] * math.exp(-0.5 * tables.log_t[m]) for m, fm in lam_items)
                    t_prim_ch += chi[n - 1].real * (pv.real ** 2 + pv.imag ** 2)
            t_prim_ch /= phi_n
            t_prim_d = t_prim_exact_dual(n, lam_items, tables, sigma=0.5)
            max_err_tprim = max(max_err_tprim, abs(t_prim_ch - t_prim_d))

    assert max_err_mod < 1e-11, f"Orthogonality mod error too large: {max_err_mod}"
    assert max_err_phase < 1e-11, f"Orthogonality phase error too large: {max_err_phase}"
    assert max_err_denom < 1e-11, f"Orthogonality denom error too large: {max_err_denom}"
    assert max_err_w_profile < 1e-10, f"Profile orthogonality error: {max_err_w_profile}"
    assert max_err_tprim < 1e-12, f"T_prim telescoping error: {max_err_tprim}"

    # 1B. Unconditional Gamma log-convexity & Weierstrass-Gamma off-axis certificates
    prev_bg = 1.0
    for sig_i in range(1, 100):
        sig = sig_i / 100.0
        bg = beta_gamma_ratio(sig, 0.0)
        assert 0.0 < bg < 1.0 and bg < prev_bg, f"Gamma log-convexity failed at sigma={sig}"
        prev_bg = bg
    assert abs(beta_gamma_ratio(0.5, 0.0) - math.pi / 4.0) < 1e-14
    for t in (0.5, 1.0, 2.0, 3.0, 4.0, 5.0):
        bg_t = beta_gamma_ratio(0.5, t)
        exact_t = math.pi * (0.25 + t * t) / math.cosh(math.pi * t)
        assert abs(bg_t - exact_t) < 1e-14 and bg_t < math.pi / 4.0
        # Holomorphic ratio at sigma = 1/2
        lg_hol = 2.0 * clog_gamma(complex(1.5, -t)) - clog_gamma(complex(1.0, -2.0 * t))
        r_hol_num = math.exp(lg_hol.real)
        r_hol_exact = (0.25 + t * t) * math.sqrt(math.pi * math.tanh(math.pi * t) / t)
        assert abs(r_hol_num - r_hol_exact) < 1e-13

    print(
        f"  [PASS] 10 small moduli character-table check: max_err_mod={max_err_mod:.2e}, "
        f"max_err_phase={max_err_phase:.2e}, max_err_denom={max_err_denom:.2e}, "
        f"max_err_tprim={max_err_tprim:.2e}"
    )
    print(f"  [PASS] Gamma log-convexity & exact off-axis Euler/Weierstrass identities verified (< 1e-13)")
    return {
        "max_err_mod": max_err_mod,
        "max_err_phase": max_err_phase,
        "max_err_denom": max_err_denom,
        "max_err_tprim": max_err_tprim,
    }


def eval_orthogonality_dual_fast(
    phi_n: int,
    items: list[tuple[int, float]],
    pairs: list[tuple[int, int, float, float]],
    sigma: float,
    t_list: tuple[float, ...],
    log_t: array.array,
) -> dict[float, dict[str, float]]:
    """Fast exact O(|items| + |pairs|) orthogonality dual across multiple t values.

    Precomputes m^{-sigma} and unit rotation m^{-i} once, avoiding repeated exp/cos/sin
    and avoiding hash-table construction per t.
    """
    exp_fn = math.exp
    cos_fn = math.cos
    sin_fn = math.sin
    e_tot = 0.0
    amps: list[float] = []
    # Check if t_list is consecutive integers starting at 0 or 1 to use complex recurrence
    is_int_seq = all(abs(tv - round(tv)) < 1e-12 and tv >= 0 for tv in t_list)
    max_t_int = int(round(max(t_list))) if is_int_seq else 0

    for m, fm in items:
        a = fm * exp_fn(-sigma * log_t[m])
        amps.append(a)
        e_tot += a * a

    out: dict[float, dict[str, float]] = {}
    if is_int_seq and max_t_int <= 6 and len(t_list) > 1:
        # Compute P_0(t) for t = 0..max_t_int via recurrence z_t = z_{t-1} * z_1
        p0_re = [0.0] * (max_t_int + 1)
        p0_im = [0.0] * (max_t_int + 1)
        for (m, _), a in zip(items, amps):
            lm = log_t[m]
            c1 = cos_fn(-lm)
            s1 = sin_fn(-lm)
            p0_re[0] += a
            cr, ci = a, 0.0
            for ti in range(1, max_t_int + 1):
                cr, ci = cr * c1 - ci * s1, cr * s1 + ci * c1
                p0_re[ti] += cr
                p0_im[ti] += ci

        # Compute S_full(t) and S_hol(t) ONLY over actual Goldbach pairs (tiny!)
        s_mod = [0.0] * (max_t_int + 1)
        s_hol_re = [0.0] * (max_t_int + 1)
        s_hol_im = [0.0] * (max_t_int + 1)
        for m, k, fm, fk in pairs:
            lm = log_t[m]
            lk = log_t[k]
            amk = fm * fk * exp_fn(-sigma * (lm + lk))
            # Mod pairing: cos(t * (lk - lm)); Hol pairing: exp(-i*t*(lm + lk))
            cd = cos_fn(lk - lm)
            sd = sin_fn(lk - lm)
            cs = cos_fn(-(lm + lk))
            ss = sin_fn(-(lm + lk))
            s_mod[0] += amk
            s_hol_re[0] += amk
            dr, di = amk, 0.0
            hr, hi = amk, 0.0
            for ti in range(1, max_t_int + 1):
                dr, di = dr * cd - di * sd, dr * sd + di * cd
                hr, hi = hr * cs - hi * ss, hr * ss + hi * cs
                s_mod[ti] += dr
                s_hol_re[ti] += hr
                s_hol_im[ti] += hi

        for tv in t_list:
            ti = int(round(tv))
            pr, pi_ = p0_re[ti], p0_im[ti]
            e0 = (pr * pr + pi_ * pi_) / phi_n
            e_np = e_tot - e0
            s_np = s_mod[ti] - e0
            p0_sq_re = (pr * pr - pi_ * pi_) / phi_n
            p0_sq_im = (2.0 * pr * pi_) / phi_n
            hol_np = complex(s_hol_re[ti] - p0_sq_re, s_hol_im[ti] - p0_sq_im)
            hol_full = complex(s_hol_re[ti], s_hol_im[ti])
            q_s = s_np / e_np if e_np > 0.0 else 0.0
            out[tv] = {
                "S_full": s_mod[ti],
                "E0": e0,
                "E_tot": e_tot,
                "E_np": e_np,
                "S_np": s_np,
                "Q_signed": q_s,
                "Q_mod": abs(q_s),
                "hol_full_abs": abs(hol_full),
                "hol_np_abs": abs(hol_np),
            }
        return out

    # General single-t path
    for tv in t_list:
        if tv == 0.0:
            p0_re = sum(amps)
            p0_im = 0.0
            s_mod = sum(fm * fk * exp_fn(-sigma * (log_t[m] + log_t[k])) for m, k, fm, fk in pairs)
            s_hol_re, s_hol_im = s_mod, 0.0
        else:
            p0_re = 0.0
            p0_im = 0.0
            for (m, _), a in zip(items, amps):
                ang = -tv * log_t[m]
                p0_re += a * cos_fn(ang)
                p0_im += a * sin_fn(ang)
            s_mod = 0.0
            s_hol_re = 0.0
            s_hol_im = 0.0
            for m, k, fm, fk in pairs:
                lm, lk = log_t[m], log_t[k]
                amk = fm * fk * exp_fn(-sigma * (lm + lk))
                s_mod += amk * cos_fn(tv * (lk - lm))
                angs = -tv * (lm + lk)
                s_hol_re += amk * cos_fn(angs)
                s_hol_im += amk * sin_fn(angs)
        e0 = (p0_re * p0_re + p0_im * p0_im) / phi_n
        e_np = e_tot - e0
        s_np = s_mod - e0
        p0_sq_re = (p0_re * p0_re - p0_im * p0_im) / phi_n
        p0_sq_im = (2.0 * p0_re * p0_im) / phi_n
        hol_np = complex(s_hol_re - p0_sq_re, s_hol_im - p0_sq_im)
        hol_full = complex(s_hol_re, s_hol_im)
        q_s = s_np / e_np if e_np > 0.0 else 0.0
        out[tv] = {
            "S_full": s_mod,
            "E0": e0,
            "E_tot": e_tot,
            "E_np": e_np,
            "S_np": s_np,
            "Q_signed": q_s,
            "Q_mod": abs(q_s),
            "hol_full_abs": abs(hol_full),
            "hol_np_abs": abs(hol_np),
        }
    return out


def suite_2_heldout_zl35_and_profiles(tables: ArithmeticTables) -> dict[str, dict]:
    print("\n=== SUITE 2: Held-Out Unlock — Real-Axis Negativity, Off-Axis Collapse, ZL-35 & Profiles ===")
    results: dict[str, dict] = {"held_out": {}, "odd": {}, "c3_cache": {}}
    lam = tables.lam
    liou = tables.liou
    log_t = tables.log_t

    for n in HELD_OUT:
        facs = tables.factorize(n)
        phi_n = tables.phi(n)
        phi_s = tables.phi_star(n)
        q1 = tables.q1_odd(n)
        sn = tables.singular_series(n)
        kap = tables.kappa(n)
        ln = math.log(n)
        cop = tables.coprime_mask(n)
        pp_items = [(m, lam[m]) for m in range(2, n) if cop[m] and lam[m] > 0.0]
        pp_pairs = [(m, n - m, fm, lam[n - m]) for m, fm in pp_items if cop[n - m] and lam[n - m] > 0.0]
        p_units, c3_units, semi_hits = tables.build_c3_units(n, cop)
        results["c3_cache"][n] = (p_units, c3_units)
        p_items = [(p, log_t[p]) for p in p_units]
        p_pairs = [(p, n - p, log_t[p], log_t[n - p]) for p in p_units if tables.is_prime[n - p] and cop[n - p]]
        c3_items = [(m, log_t[m]) for m in c3_units]
        c3_pairs: list[tuple[int, int, float, float]] = []  # Certified 0-GB!

        # 2A+2B+2C fused: single pass over pp_items for Lambda(0.5), Lambda(sig_ip54), P(sig_ip54),
        # plus O(|D|) delta update for C3(sig_ip54)!
        sig_ip54 = 0.5 + 1.0 / ln
        sigmas = (0.25, 0.5, sig_ip54, 0.75)
        exp_fn = math.exp
        cos_fn = math.cos
        sin_fn = math.sin
        is_p = tables.is_prime

        # Real-axis sigma = 0.25 and 0.75 (t = 0 only)
        real_axis = {
            0.25: eval_orthogonality_dual_fast(phi_n, pp_items, pp_pairs, 0.25, (0.0,), log_t)[0.0],
            0.75: eval_orthogonality_dual_fast(phi_n, pp_items, pp_pairs, 0.75, (0.0,), log_t)[0.0],
        }

        # Fused t=0..5 principal & L^2 sums for Lambda(0.5), Lambda(sig_ip54), and P(sig_ip54)
        p0_l05_r = [0.0] * 6
        p0_l05_i = [0.0] * 6
        p0_lip_r = [0.0] * 6
        p0_lip_i = [0.0] * 6
        p0_p_r = [0.0] * 6
        p0_p_i = [0.0] * 6
        et_l05 = 0.0
        et_lip = 0.0
        et_p = 0.0

        for m, fm in pp_items:
            lm = log_t[m]
            a05 = fm * exp_fn(-0.5 * lm)
            aip = fm * exp_fn(-sig_ip54 * lm)
            et_l05 += a05 * a05
            et_lip += aip * aip
            prime_flag = bool(is_p[m])
            if prime_flag:
                et_p += aip * aip
            c1 = cos_fn(-lm)
            s1 = sin_fn(-lm)
            p0_l05_r[0] += a05
            p0_lip_r[0] += aip
            if prime_flag:
                p0_p_r[0] += aip
            cr, ci = 1.0, 0.0
            for ti in range(1, 6):
                cr, ci = cr * c1 - ci * s1, cr * s1 + ci * c1
                p0_l05_r[ti] += a05 * cr
                p0_l05_i[ti] += a05 * ci
                p0_lip_r[ti] += aip * cr
                p0_lip_i[ti] += aip * ci
                if prime_flag:
                    p0_p_r[ti] += aip * cr
                    p0_p_i[ti] += aip * ci

        # Delta update P -> C3 using only deleted primes and inserted composites (10x faster!)
        p_set = set(p_units)
        c3_set = set(c3_units)
        del_p = p_set - c3_set
        ins_c = c3_set - p_set
        p0_c3_r = p0_p_r[:]
        p0_c3_i = p0_p_i[:]
        et_c3 = et_p
        for m in del_p:
            lm = log_t[m]
            aip = lm * exp_fn(-sig_ip54 * lm)
            et_c3 -= aip * aip
            c1, s1 = cos_fn(-lm), sin_fn(-lm)
            p0_c3_r[0] -= aip
            cr, ci = 1.0, 0.0
            for ti in range(1, 6):
                cr, ci = cr * c1 - ci * s1, cr * s1 + ci * c1
                p0_c3_r[ti] -= aip * cr
                p0_c3_i[ti] -= aip * ci
        for m in ins_c:
            lm = log_t[m]
            aip = lm * exp_fn(-sig_ip54 * lm)
            et_c3 += aip * aip
            c1, s1 = cos_fn(-lm), sin_fn(-lm)
            p0_c3_r[0] += aip
            cr, ci = 1.0, 0.0
            for ti in range(1, 6):
                cr, ci = cr * c1 - ci * s1, cr * s1 + ci * c1
                p0_c3_r[ti] += aip * cr
                p0_c3_i[ti] += aip * ci

        # Fused Goldbach pair sums for Lambda(0.5), Lambda(sig_ip54), and P(sig_ip54)
        s_l05 = [0.0] * 6
        h_l05_r = [0.0] * 6
        h_l05_i = [0.0] * 6
        s_lip = [0.0] * 6
        s_p = [0.0] * 6
        for m, k, fm, fk in pp_pairs:
            lm, lk = log_t[m], log_t[k]
            l_sum = lm + lk
            a05 = fm * fk * exp_fn(-0.5 * l_sum)
            aip = fm * fk * exp_fn(-sig_ip54 * l_sum)
            both_p = bool(is_p[m] and is_p[k])
            cd, sd = cos_fn(lk - lm), sin_fn(lk - lm)
            cs, ss = cos_fn(-l_sum), sin_fn(-l_sum)
            s_l05[0] += a05
            h_l05_r[0] += a05
            s_lip[0] += aip
            if both_p:
                s_p[0] += aip
            dr, di = 1.0, 0.0
            hr, hi = 1.0, 0.0
            for ti in range(1, 6):
                dr, di = dr * cd - di * sd, dr * sd + di * cd
                hr, hi = hr * cs - hi * ss, hr * ss + hi * cs
                s_l05[ti] += a05 * dr
                h_l05_r[ti] += a05 * hr
                h_l05_i[ti] += a05 * hi
                s_lip[ti] += aip * dr
                if both_p:
                    s_p[ti] += aip * dr

        def pack_point(s_m: float, pr: float, pi_: float, et: float, hr: float = 0.0, hi: float = 0.0) -> dict[str, float]:
            e0 = (pr * pr + pi_ * pi_) / phi_n
            enp = et - e0
            snp = s_m - e0
            qs = snp / enp if enp > 0.0 else 0.0
            return {
                "S_full": s_m,
                "E0": e0,
                "E_tot": et,
                "E_np": enp,
                "S_np": snp,
                "Q_signed": qs,
                "Q_mod": abs(qs),
                "hol_full_abs": math.hypot(hr, hi),
            }

        real_axis[0.5] = pack_point(s_l05[0], p0_l05_r[0], 0.0, et_l05, s_l05[0], 0.0)
        real_axis[sig_ip54] = pack_point(s_lip[0], p0_lip_r[0], 0.0, et_lip)
        ratio_half = real_axis[0.5]["S_full"] / real_axis[0.5]["E0"]
        rho_asymp_half = kap * (math.pi / 4.0)

        off_half = {}
        zl35_lam_all = {}
        zl35_p_all = {}
        zl35_c3_all = {}
        for ti in range(6):
            ft = float(ti)
            zl35_lam_all[ft] = pack_point(s_lip[ti], p0_lip_r[ti], p0_lip_i[ti], et_lip)
            zl35_p_all[ft] = pack_point(s_p[ti], p0_p_r[ti], p0_p_i[ti], et_p)
            zl35_c3_all[ft] = pack_point(0.0, p0_c3_r[ti], p0_c3_i[ti], et_c3)
            if ti >= 1:
                d = pack_point(s_l05[ti], p0_l05_r[ti], p0_l05_i[ti], et_l05, h_l05_r[ti], h_l05_i[ti])
                r_mod_th = kap * math.pi * (0.25 + ti * ti) / math.cosh(math.pi * ti)
                r_ph_th = kap * (0.25 + ti * ti) * math.sqrt(math.pi * math.tanh(math.pi * ti) / ti)
                off_half[ti] = {
                    "mod_ratio": abs(d["S_full"]) / d["E0"],
                    "mod_th": r_mod_th,
                    "phase_ratio": d["hol_full_abs"] / d["E0"],
                    "phase_th": r_ph_th,
                }

        zl35_p_t0 = zl35_p_all[0.0]
        zl35_c3_t0 = zl35_c3_all[0.0]
        t0_p_over_c3 = zl35_p_t0["Q_mod"] / zl35_c3_t0["Q_mod"]
        zl35_p_mod = [zl35_p_all[float(t)]["Q_mod"] for t in (1, 2, 3, 4, 5)]
        zl35_c3_mod = [zl35_c3_all[float(t)]["Q_mod"] for t in (1, 2, 3, 4, 5)]
        med_p_c3 = statistics.median(zl35_p_mod) / statistics.median(zl35_c3_mod)
        t5_p_c3 = zl35_p_mod[-1] / zl35_c3_mod[-1]
        noise_scale = math.sqrt(sn * (ln ** 3) / n)

        # 2D. Smooth / narrow profile transitions at (sigma=0, t=0) for invent.md I-P1
        # Single-pass computation over pp_items, pp_pairs, c3_items, and p_pairs
        pnames = ("delta_0.50", "delta_0.20", "alpha_1", "alpha_2", "alpha_3")
        p0_lam = [0.0] * 5
        et_lam = [0.0] * 5
        g_lam = [0.0] * 5
        g_wm_lam = [0.0] * 5
        p0_c3 = [0.0] * 5
        et_c3 = [0.0] * 5
        inv_n = 1.0 / n

        for m, fm in pp_items:
            u = m * inv_n
            u1 = u * (1.0 - u)
            w1 = 1.0 if 0.30 < u < 0.70 else 0.0
            w2 = u1
            w3 = u1 * u1
            w4 = w3 * u1
            ws = (1.0, w1, w2, w3, w4)
            for i in range(5):
                b = fm * ws[i]
                p0_lam[i] += b
                et_lam[i] += b * b

        for m, k, fm, fk in pp_pairs:
            u = m * inv_n
            u1 = u * (1.0 - u)
            w1 = 1.0 if 0.30 < u < 0.70 else 0.0
            w2 = u1
            w3 = u1 * u1
            w4 = w3 * u1
            # Profiles are symmetric: W(m/n) == W(k/n)
            prod = fm * fk
            wm_fac = 1 - liou[m] * liou[k]
            ws = (1.0, w1, w2, w3, w4)
            for i in range(5):
                wsq = ws[i] * ws[i]
                g_lam[i] += prod * wsq
                if wm_fac:
                    g_wm_lam[i] += wm_fac * prod * wsq

        for m, fm in c3_items:
            u = m * inv_n
            u1 = u * (1.0 - u)
            w1 = 1.0 if 0.30 < u < 0.70 else 0.0
            w2 = u1
            w3 = u1 * u1
            w4 = w3 * u1
            ws = (1.0, w1, w2, w3, w4)
            for i in range(5):
                b = fm * ws[i]
                p0_c3[i] += b
                et_c3[i] += b * b

        # Assert exact 0.0 w_- annihilation on prime pairs across all profiles
        assert all(1 - liou[m] * liou[k] == 0 for m, k, _, _ in p_pairs)

        profiles = {}
        for i, pname in enumerate(pnames):
            e0_l = (p0_lam[i] * p0_lam[i]) / phi_n
            snp_l = g_lam[i] - e0_l
            enp_l = et_lam[i] - e0_l
            e0_c = (p0_c3[i] * p0_c3[i]) / phi_n
            enp_c = et_c3[i] - e0_c
            profiles[pname] = {
                "Q_lam": snp_l / enp_l,
                "Q_c3": -e0_c / enp_c,
                "np_frac": snp_l / g_lam[i] if g_lam[i] > 0.0 else 0.0,
                "wminus_lam_rel": abs(g_wm_lam[i]) / g_lam[i] if g_lam[i] > 0.0 else 0.0,
            }

        results["held_out"][n] = {
            "factors": facs,
            "phi": phi_n,
            "phi_star": phi_s,
            "q1": q1,
            "S": sn,
            "kappa": kap,
            "rho_asymp_half": rho_asymp_half,
            "ratio_half": ratio_half,
            "real_axis": {sig: real_axis[sig]["Q_signed"] for sig in sigmas},
            "real_axis_Snp": {sig: real_axis[sig]["S_np"] for sig in sigmas},
            "off_half": off_half,
            "zl35_lam": {t: (zl35_lam_all[float(t)]["S_np"], abs(zl35_lam_all[float(t)]["S_full"]) / zl35_lam_all[float(t)]["E0"], zl35_lam_all[float(t)]["S_full"]) for t in (1, 2, 3, 4, 5)},
            "noise_scale": noise_scale,
            "zl35_t0_p_q": zl35_p_t0["Q_signed"],
            "zl35_t0_c3_q": zl35_c3_t0["Q_signed"],
            "t0_p_over_c3": t0_p_over_c3,
            "t0_pred": 1.0 - kap * (math.pi / 4.0),
            "med_p_c3": med_p_c3,
            "t5_p_c3": t5_p_c3,
            "c3_semiprimes": (semi_hits, len(c3_units) - len(set(p_units) & set(c3_units))),
            "profiles": profiles,
        }
        fac_str = "*".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in facs)
        q50_2nd = (kap - 1.0) * (n / phi_n) / (ln - 1.0 - n / phi_n)
        max_wm_rel = max(profiles[k]["wminus_lam_rel"] for k in pnames)
        print(
            f"  N={n} ({fac_str}): phi*={phi_s}, q1={q1}, kappa={kap:.5f}, "
            f"S/E0(0.5)={ratio_half:.4f} (th {rho_asymp_half:.4f}), "
            f"ZL35 t=0 P/C3={t0_p_over_c3:.4f} (th {1-rho_asymp_half:.4f}), "
            f"t=1..5 med P/C3={med_p_c3:.4f}, t=5={t5_p_c3:.4f}"
        )
        print(
            f"    Profiles Q(0,0): d.50={profiles['delta_0.50']['Q_lam']:+.5f} (2nd-ord {q50_2nd:+.5f}), "
            f"d.20={profiles['delta_0.20']['Q_lam']:+.5f} (np_frac={profiles['delta_0.20']['np_frac']:.4f} vs th {1-0.4/kap:.4f}), "
            f"a1={profiles['alpha_1']['Q_lam']:+.5f}, a2={profiles['alpha_2']['Q_lam']:+.5f}, a3={profiles['alpha_3']['Q_lam']:+.5f}, "
            f"max_w-_lam={max_wm_rel:.4f}"
        )

    # 2E. All 5 canonical odd controls {95, 105, 121, 1001, 1019}
    print("  Odd controls {95, 105, 121, 1001, 1019}:")
    for n in ODD_CONTROLS:
        phi_n = tables.phi(n)
        cop = tables.coprime_mask(n)
        pp_items = [(m, tables.lam[m]) for m in range(2, n) if cop[m] and tables.lam[m] > 0.0]
        p_items = [(p, tables.log_t[p]) for p in tables.primes if p < n and cop[p]]
        r_p = sum(1 for p, _ in p_items if tables.is_prime[n - p])
        d_half = eval_orthogonality_dual(n, phi_n, pp_items, 0.5, 0.0, dict(pp_items), tables.log_t)
        d_d50 = eval_orthogonality_dual(n, phi_n, pp_items, 0.0, 0.0, dict(pp_items), tables.log_t)
        w20 = [(m, fm) for m, fm in pp_items if 0.30 < m / n < 0.70]
        d_d20 = eval_orthogonality_dual(n, phi_n, w20, 0.0, 0.0, dict(w20), tables.log_t)
        wa3 = [(m, fm * ((m / n) * (1.0 - m / n)) ** 3) for m, fm in pp_items]
        d_a3 = eval_orthogonality_dual(n, phi_n, wa3, 0.0, 0.0, dict(wa3), tables.log_t)
        assert d_half["Q_signed"] < 0.0 and d_d50["Q_signed"] < 0.0 and d_d20["Q_signed"] < 0.0 and d_a3["Q_signed"] < 0.0
        results["odd"][n] = {
            "r_p": r_p,
            "Q_half": d_half["Q_signed"],
            "Q_d50": d_d50["Q_signed"],
            "Q_d20": d_d20["Q_signed"],
            "Q_a3": d_a3["Q_signed"],
        }
        print(
            f"    odd N={n:4d} (r_P={r_p}): Q(1/2,0)={d_half['Q_signed']:+.5f}, "
            f"Q(d=.5)={d_d50['Q_signed']:+.5f}, Q(d=.2)={d_d20['Q_signed']:+.5f}, Q(a=3)={d_a3['Q_signed']:+.5f}"
        )

    return results


def suite_3_gue_adversary_a(zeros60: list[float]) -> dict[str, dict]:
    print("\n=== SUITE 3: Live 60 Backlund-Certified Zeta Zeros — Adversary A (Rigid Flip & Smooth Twist) ===")
    zeros30 = zeros60[:30]
    zeros45 = zeros60[:45]

    base_sp30, base_f30, base_k30, base_r30 = raw_gue_difference_invariants(zeros30)
    base_sp45, base_f45, base_k45, base_r45 = raw_gue_difference_invariants(zeros45)
    base_gue60 = gue_stats(zeros60)

    def eval_z_gb_012(gammas: list[float], x_val: float) -> tuple[complex, complex, complex]:
        """Compute Z_GB^(m) for m=0,1,2 simultaneously with a single clog_gamma per pair."""
        lx = math.log(x_val)
        k_len = len(gammas)
        lg_single = [clog_gamma(complex(0.5, g)) for g in gammas]
        ph_single = [cmath.exp(1j * g * lx) for g in gammas]
        t0 = t1 = t2 = 0j
        for i in range(k_len):
            gi = gammas[i]
            lgi = lg_single[i]
            phi_i = ph_single[i]
            s_ii = complex(1.0, 2.0 * gi)
            b0 = cmath.exp(2.0 * lgi - clog_gamma(s_ii)) * (phi_i * phi_i)
            b1 = b0 / s_ii
            b2 = b1 / (s_ii + 1.0)
            t0 += b0
            t1 += b1
            t2 += b2
            for j in range(i + 1, k_len):
                s_ij = complex(1.0, gi + gammas[j])
                b0 = 2.0 * cmath.exp(lgi + lg_single[j] - clog_gamma(s_ij)) * (phi_i * ph_single[j])
                b1 = b0 / s_ij
                b2 = b1 / (s_ij + 1.0)
                t0 += b0
                t1 += b1
                t2 += b2
        return t0, t1, t2

    def eval_z_gb2(gammas: list[float], x_val: float) -> complex:
        """Fast Z_GB^(2) using inlined unshifted 5-term Stirling on Re=3, Im>=28 (<1e-16 err)."""
        lx = math.log(x_val)
        k_len = len(gammas)
        lg_single = [clog_gamma(complex(0.5, g)) for g in gammas]
        ph_single = [cmath.exp(1j * g * lx) for g in gammas]
        cexp = cmath.exp
        clog = cmath.log
        total = 0j
        for i in range(k_len):
            gi = gammas[i]
            lgi = lg_single[i]
            phi_i = ph_single[i]
            w = complex(3.0, 2.0 * gi)
            inv = 1.0 / w
            inv2 = inv * inv
            lg_d = (
                (w - 0.5) * clog(w)
                - w
                + 0.9189385332046727
                + inv * (0.08333333333333333 + inv2 * (-0.002777777777777778 + inv2 * (0.0007936507936507937 + inv2 * (-0.0005952380952380953 + inv2 * 0.0008417508417508418))))
            )
            total += cexp(2.0 * lgi - lg_d) * (phi_i * phi_i)
            for j in range(i + 1, k_len):
                w = complex(3.0, gi + gammas[j])
                inv = 1.0 / w
                inv2 = inv * inv
                lg_d = (
                    (w - 0.5) * clog(w)
                    - w
                    + 0.9189385332046727
                    + inv * (0.08333333333333333 + inv2 * (-0.002777777777777778 + inv2 * (0.0007936507936507937 + inv2 * (-0.0005952380952380953 + inv2 * 0.0008417508417508418))))
                )
                total += 2.0 * cexp(lgi + lg_single[j] - lg_d) * (phi_i * ph_single[j])
        return total

    def eval_wave_on_grid(gammas: list[float], x_grid: list[float], mode: str) -> list[float]:
        """Evaluate W_2^{dbl}(x) or W_mid^{dbl}(x) on grid efficiently."""
        k_len = len(gammas)
        a_shift = 0.0 if mode == "cesaro2" else 2.0
        m_den = 2.0 if mode == "cesaro2" else 4.0
        lg_s = [clog_gamma(complex(0.5 + a_shift, g)) for g in gammas]
        # Precompute symmetric kernel matrix K_{ij} and sum_g = g_i + g_j
        pairs: list[tuple[complex, float]] = []
        for i in range(k_len):
            gi = gammas[i]
            lgi = lg_s[i]
            pairs.append((cmath.exp(2.0 * lgi - clog_gamma(complex(1.0 + m_den, 2.0 * gi))), 2.0 * gi))
            for j in range(i + 1, k_len):
                k_val = 2.0 * cmath.exp(lgi + lg_s[j] - clog_gamma(complex(1.0 + m_den, gi + gammas[j])))
                pairs.append((k_val, gi + gammas[j]))
        out: list[float] = []
        for xv in x_grid:
            lx = math.log(xv)
            val = 0.0
            for kv, sg in pairs:
                ang = sg * lx
                val += kv.real * math.cos(ang) - kv.imag * math.sin(ang)
            out.append(2.0 * val)
        return out

    # Precompute unshifted W_2 and W_mid kernels on zeros45
    res: dict[str, dict] = {}
    for n0 in HELD_OUT:
        ln0 = math.log(n0)
        tau_flip = math.pi / (2.0 * math.log(n0 / 2.0))
        tau_naive = math.pi / (2.0 * ln0)

        # 3A. Attack.md A-3: first 30 zeros, rigid shift tau_flip, angle of Z_GB^(m)(tau_flip)/Z_GB^(m)(0) for m=0,1,2
        z30_shifted = [g + tau_flip for g in zeros30]
        sp_s, f_s, k_s, r_s = raw_gue_difference_invariants(z30_shifted)
        raw_drift30 = max(
            max(abs(a - b) for a, b in zip(base_sp30, sp_s)),
            abs(base_f30 - f_s),
            abs(base_k30 - k_s),
            abs(base_r30 - r_s),
        )
        assert raw_drift30 < 1e-12
        angles_m = {}
        flips_m = {}
        z0_all = eval_z_gb_012(zeros30, float(n0))
        z1_all = eval_z_gb_012(z30_shifted, float(n0))
        for m_ord in (0, 1, 2):
            z0 = z0_all[m_ord]
            z1 = z1_all[m_ord]
            angles_m[m_ord] = math.degrees(cmath.phase(z1 / z0))
            flips_m[m_ord] = (2.0 * z0.real, 2.0 * z1.real)

        # 3B. Target.md T-P4: first 45 zeros, local window [0.92 N0, 1.08 N0], W_2^{dbl} & W_mid^{dbl}
        z45_flip = [g + tau_flip for g in zeros45]
        z45_naive = [g + tau_naive for g in zeros45]
        sp45_s, f45_s, k45_s, r45_s = raw_gue_difference_invariants(z45_flip)
        raw_drift45 = max(
            max(abs(a - b) for a, b in zip(base_sp45, sp45_s)),
            abs(base_f45 - f45_s),
            abs(base_k45 - k45_s),
            abs(base_r45 - r45_s),
        )
        assert raw_drift45 < 1e-12
        grid = [n0 * (0.92 + 0.16 * i / 24.0) for i in range(25)]
        w2_base = eval_wave_on_grid(zeros45, grid, "cesaro2")
        w2_flip = eval_wave_on_grid(z45_flip, grid, "cesaro2")
        w2_naive = eval_wave_on_grid(z45_naive, grid, "cesaro2")
        wm_base = eval_wave_on_grid(zeros45, grid, "mid")
        wm_flip = eval_wave_on_grid(z45_flip, grid, "mid")
        wm_naive = eval_wave_on_grid(z45_naive, grid, "mid")
        r_w2_flip = pearson_r(w2_base, w2_flip)
        r_w2_naive = pearson_r(w2_base, w2_naive)
        r_wm_flip = pearson_r(wm_base, wm_flip)
        r_wm_naive = pearson_r(wm_base, wm_naive)

        # 3C. Invent.md I-P3(1): 60 zeros, smooth twist g + (c / log N) * tanh(g / 2.0)
        tanh_vals = [math.tanh(g / 2.0) for g in zeros60]

        def w2_smooth(c_val: float) -> float:
            gs = [g + (c_val / ln0) * th for g, th in zip(zeros60, tanh_vals)]
            return 2.0 * eval_z_gb2(gs, float(n0)).real

        w0_val = w2_smooth(0.0)
        # Coarse 7-point scan on [0, pi] (half-period ~ 1.67) + Stirling flip point
        c_stirling = 0.5 * math.pi * ln0 / math.log(n0 / 2.0)
        c_grid = [0.0, 0.55, 1.10, c_stirling, 2.20, 2.75, 3.14]
        w_vals = [w0_val] + [w2_smooth(cv) for cv in c_grid[1:]]
        c_zero = None
        for idx in range(len(c_grid) - 1):
            if w_vals[idx] * w_vals[idx + 1] <= 0.0:
                cand_z = _brent_root(w2_smooth, c_grid[idx], c_grid[idx + 1], w_vals[idx], w_vals[idx + 1], tol=1e-12)
                if 0.0 < cand_z < math.pi:
                    c_zero = cand_z
                    break
        assert c_zero is not None, f"Failed to find Adversary A root for N={n0}"
        w_at_zero = abs(w2_smooth(c_zero)) / abs(w0_val)
        cand_flips = [(cv, wv / w0_val) for cv, wv in zip(c_grid[1:], w_vals[1:])]
        qualifying = [(cv, rat) for cv, rat in cand_flips if 0.0 < cv < 1.5 * math.pi and rat <= -0.85]
        if qualifying:
            best_c_flip, best_ratio = min(qualifying, key=lambda pair: pair[0])
        else:
            best_c_flip, best_ratio = min(cand_flips, key=lambda pair: pair[1])

        # Compute max |Delta GUE| at max(|c_zero|, |best_c_flip|)
        c_check = max(abs(c_zero), abs(best_c_flip))
        g_twisted = [g + (c_check / ln0) * th for g, th in zip(zeros60, tanh_vals)]
        gue_tw = gue_stats(g_twisted)
        max_d_gue = max(abs(gue_tw[k] - base_gue60[k]) for k in base_gue60)
        raw_sp_tw = max(
            abs((g_twisted[i + 1] - g_twisted[i]) - (zeros60[i + 1] - zeros60[i]))
            for i in range(len(zeros60) - 1)
        )

        res[n0] = {
            "tau_flip": tau_flip,
            "tau_naive": tau_naive,
            "raw_drift30": raw_drift30,
            "raw_drift45": raw_drift45,
            "angles_m": angles_m,
            "flips_m": flips_m,
            "r_w2_flip": r_w2_flip,
            "r_w2_naive": r_w2_naive,
            "r_wm_flip": r_wm_flip,
            "r_wm_naive": r_wm_naive,
            "c_zero": c_zero,
            "w_zero_rel": w_at_zero,
            "c_flip": best_c_flip,
            "w_flip_ratio": best_ratio,
            "max_d_gue": max_d_gue,
            "raw_sp_tw": raw_sp_tw,
        }
        print(
            f"  N={n0}: tau_flip={tau_flip:.5f}, 30-zero angles(m=0,1,2)="
            f"({angles_m[0]:+.2f}°, {angles_m[1]:+.2f}°, {angles_m[2]:+.2f}°), "
            f"45-zero r(W2)={r_w2_flip:.5f} vs naive {r_w2_naive:.5f}, "
            f"r(Wmid)={r_wm_flip:.5f} vs naive {r_wm_naive:.5f}"
        )
        print(
            f"    60-zero smooth Adv-A: c_zero={c_zero:.4f} (|W/W0|={w_at_zero:.2e}), "
            f"c_flip={best_c_flip:.4f} (W/W0={best_ratio:+.4f}), "
            f"max|dGUE|={max_d_gue:.2e}, max_raw_sp_drift={raw_sp_tw:.2e}"
        )
    return res


def suite_4_dirichlet_adversary_b(tables: ArithmeticTables, suite2_res: dict) -> dict:
    print("\n=== SUITE 4: Live Backlund-Certified Dirichlet L-Zeros — Adversary B & Held-Out Scaling ===")
    conds_needed = [3, 4, 5, 8, 11, 12, 15, 16, 20, 32, 60]
    zeros_map, n_indep, max_z_res, max_im_res = compute_certified_dirichlet_zeros(conds_needed, 15.0, tables)
    total_zeros_all = sum(len(v) for v in zeros_map.values())
    assert max_z_res < 1e-11 and max_im_res < 1e-10
    print(
        f"  [PASS] Backlund-certified {total_zeros_all} Dirichlet L-zeros across "
        f"{len(conds_needed)} conductors / {n_indep} independent L-functions "
        f"(max|Z|={max_z_res:.2e}, max|Im|={max_im_res:.2e})"
    )

    # Adversary B on N in {22, 30, 32, 60} with W(u) = 30 u^2 (1-u)^2, H = 1.5
    h_scale = 1.5

    def w_hat(s: complex) -> complex:
        return 60.0 / ((s + 2.0) * (s + 3.0) * (s + 4.0))

    adv_b_small = {}
    for n in (22, 30, 32, 60):
        ln = math.log(n)
        units, chars, conds = build_character_group(n, tables)
        # Map each non-principal chi mod n to its inducing primitive character's zeros
        chi_zero_lists: list[tuple[int, list[float], list[complex]]] = []
        # Cache primitive character signatures per conductor
        prim_tables: dict[int, tuple[list[int], list[list[complex]], list[int]]] = {}
        for q in set(conds):
            if q > 1:
                prim_tables[q] = build_character_group(q, tables)

        for chi, q in zip(chars, conds):
            if q == 1:
                continue
            # Identify primitive character chi* mod q inducing chi
            u_q, ch_q, c_q = prim_tables[q]
            # Find matching primitive chi* mod q: chi*(m) == chi(m) for all m coprime to n
            matched_sig = None
            for chi_p, cp in zip(ch_q, c_q):
                if cp != q:
                    continue
                if all(abs(chi_p[u % q] - chi[u]) < 1e-9 for u in units):
                    matched_sig = _char_sig(chi_p, u_q)
                    break
            assert matched_sig is not None, f"Could not match inducing character for N={n}, q={q}"
            z_list = zeros_map[(q, matched_sig)]
            parity = 1 if chi[n - 1].real > 0.0 else -1
            chi_zero_lists.append((parity, z_list, [math.tanh(g / h_scale) for g in z_list]))

        def z_w_chi(z_list: list[float], th_list: list[float], c_val: float) -> complex:
            acc = 0j
            for g, th in zip(z_list, th_list):
                gt = g + (c_val / ln) * th
                s = complex(0.5, gt)
                acc -= w_hat(s) * cmath.exp(s * ln)
            return acc

        # Determine sensitivity sign s_chi = sgn(d/dc |Z_W(chi; c)|^2 |_{c=0})
        even_items = []
        odd_items = []
        e_plus0 = 0.0
        e_minus0 = 0.0
        for parity, zl, thl in chi_zero_lists:
            z0 = z_w_chi(zl, thl, 0.0)
            p0 = z0.real ** 2 + z0.imag ** 2
            eps_fd = 1e-5
            zp = z_w_chi(zl, thl, eps_fd)
            zm = z_w_chi(zl, thl, -eps_fd)
            deriv = ((zp.real ** 2 + zp.imag ** 2) - (zm.real ** 2 + zm.imag ** 2)) / (2.0 * eps_fd)
            sgn_d = 1.0 if deriv >= 0.0 else -1.0
            if parity == 1:
                even_items.append((zl, thl, sgn_d))
                e_plus0 += p0
            else:
                odd_items.append((zl, thl, sgn_d))
                e_minus0 += p0

        sig_minus0 = e_plus0 - e_minus0
        sig_plus0 = e_plus0 + e_minus0
        target_half = 0.5 * sig_plus0

        def solve_group(grp: list[tuple[list[float], list[float], float]], target: float) -> float:
            def f(alpha: float) -> float:
                tot = 0.0
                for zl, thl, sgn_d in grp:
                    zv = z_w_chi(zl, thl, alpha * sgn_d)
                    tot += zv.real ** 2 + zv.imag ** 2
                return tot - target

            f0 = f(0.0)
            step = -0.1 if f0 > 0.0 else 0.1
            a, fa = 0.0, f0
            b = step
            fb = f(b)
            while fa * fb > 0.0 and abs(b) < 6.0:
                a, fa = b, fb
                b += step * 1.5
                fb = f(b)
            assert fa * fb <= 0.0, f"Adversary B failed to bracket at N={n}"
            return _brent_root(f, min(a, b), max(a, b), fa if a < b else fb, fb if a < b else fa, tol=1e-13)

        alpha_p = solve_group(even_items, target_half)
        alpha_m = solve_group(odd_items, target_half)
        e_p_ann = sum(abs(z_w_chi(zl, thl, alpha_p * sd)) ** 2 for zl, thl, sd in even_items)
        e_m_ann = sum(abs(z_w_chi(zl, thl, alpha_m * sd)) ** 2 for zl, thl, sd in odd_items)
        sig_minus_ann = e_p_ann - e_m_ann
        sig_plus_ann = e_p_ann + e_m_ann
        rel_parseval_err = abs(sig_plus_ann - sig_plus0) / sig_plus0
        max_c = max(abs(alpha_p), abs(alpha_m))
        # Unfolded displacement relative to mean spacing 2*pi/log(N)
        unfolded_disp = max_c / (2.0 * math.pi)
        assert abs(sig_minus_ann) < 1e-9, f"Adv B signed annihilation failed at N={n}: {sig_minus_ann}"
        assert rel_parseval_err < 1e-12, f"Adv B Parseval conservation failed at N={n}: {rel_parseval_err}"
        adv_b_small[n] = {
            "sig_minus0": sig_minus0,
            "sig_minus_ann": sig_minus_ann,
            "rel_parseval": rel_parseval_err,
            "max_c": max_c,
            "unfolded_disp": unfolded_disp,
        }
        print(
            f"    Adv-B N={n:2d}: Sigma_Z^(-) {sig_minus0:+9.3f} -> {sig_minus_ann:+.2e}, "
            f"Parseval rel err={rel_parseval_err:.2e}, max|c|={max_c:.4f}, disp/sbar={unfolded_disp:.4f}"
        )

    # Held-out Adversary B scaling ceiling (invent.md I-P3(2)) on W_2(u) = 30 u^2 (1-u)^2
    held_b = {}
    for n in HELD_OUT:
        q_a2 = suite2_res["held_out"][n]["profiles"]["alpha_2"]["Q_lam"]
        unfolded_req = 0.25 * abs(q_a2)
        eps_req = 2.0 * math.pi * unfolded_req
        sup_dprime = eps_req / (h_scale * math.log(n))
        held_b[n] = {"Q_a2": q_a2, "unfolded_req": unfolded_req, "sup_dprime": sup_dprime}
        print(
            f"    Held-out Adv-B scaling N={n}: Q(a=2)={q_a2:+.5f}, "
            f"eps_req/(2pi)={unfolded_req:.5f}, sup|delta'|={sup_dprime:.5f}"
        )

    return {
        "total_zeros": total_zeros_all,
        "n_indep": n_indep,
        "small": adv_b_small,
        "held_out": held_b,
    }


def suite_5_mollifier_and_landau(tables: ArithmeticTables, c3_cache: dict) -> dict:
    print("\n=== SUITE 5: Mod-N Mollifier Dead Zone vs M=q1(N) Sign Inversion & Landau Totient Cap ===")
    out: dict[str, dict] = {"held_out": {}, "landau": {}}

    for n in HELD_OUT:
        q1 = tables.q1_odd(n)
        sn = tables.singular_series(n)
        cop = tables.coprime_mask(n)
        # 5A. Verify exact dead zone 1 <= M < q1(N)
        d_below = [d for d in range(1, q1) if math.gcd(d, n) == 1]
        assert d_below == [1], f"Non-trivial coprime d < q1(N) at N={n}: {d_below}"

        # 5B. Target.md T-P3: weighted sigma=1/2, t=0 on Lambda at M = q1(N)
        pp_units = [m for m in range(2, n) if cop[m] and tables.lam[m] > 0.0]
        lam = tables.lam
        is_p = tables.is_prime
        log_t = tables.log_t
        liou = tables.liou

        cross_half_k = [0.0] * (q1 + 1)
        inv_sqrt_q1 = 1.0 / math.sqrt(q1)
        for m1 in pp_units:
            m2 = (-q1 * m1) % n
            if m2 > 0 and cop[m2] and lam[m2] > 0.0:
                k_ch = (q1 * m1 + m2) // n
                cross_half_k[k_ch] += lam[m1] * lam[m2] * inv_sqrt_q1 / math.sqrt(m1 * m2)
        n_odd_set = {p for p, _ in tables.factorize(n) if p > 2}
        w_weights = []
        for k_ch in range(1, q1):
            boost = 1.0
            x = k_ch
            while x > 1:
                p = tables.spf[x]
                while x % p == 0:
                    x //= p
                if p > 2 and p != q1 and p not in n_odd_set:
                    boost *= (p - 1.0) / (p - 2.0)
            w_weights.append(boost * math.asin(1.0 / math.sqrt(k_ch)))
        w_pred = sum(w_weights[1:]) / sum(w_weights)
        w_emp = sum(cross_half_k[2:q1]) / sum(cross_half_k[1:q1])
        k_q1_resid = cross_half_k[q1]
        k2_th = (math.pi * (q1 - 1.0) / (2.0 * q1 * (q1 - 2.0))) * sn
        k2_emp = cross_half_k[2]

        # 5C. Invent.md I-P4: unweighted a_m = 1_P(m) log(m) (and Lambda, C3, w_-) with M_N(chi) = 1 - chi(q1)/sqrt(q1)
        p_units, c3_units = c3_cache[n]
        c3_set = set(c3_units)

        diag_p = 0.0
        wrap_p = 0.0
        diag_lam = 0.0
        wrap_lam = 0.0
        wminus_lam_diff = 0.0
        wminus_p_val = 0.0
        c3_diag = 0.0
        c3_wrap = 0.0

        for m1 in pp_units:
            l1 = lam[m1]
            # Diagonal m1 + m2 = N
            m2d = n - m1
            if cop[m2d] and lam[m2d] > 0.0:
                prod_d = l1 * lam[m2d]
                diag_lam += prod_d
                wminus_lam_diff += (1 - liou[m1] * liou[m2d]) * prod_d * (1.0 + 1.0 / q1)
                if is_p[m1] and is_p[m2d]:
                    diag_p += prod_d
                    wminus_p_val += (1 - liou[m1] * liou[m2d]) * prod_d * (1.0 + 1.0 / q1)
            # Off-diagonal q1*m1 + m2 == 0 (mod N)
            m2w = (-q1 * m1) % n
            if m2w > 0 and cop[m2w] and lam[m2w] > 0.0:
                prod_w = l1 * lam[m2w]
                wrap_lam += prod_w
                wminus_lam_diff -= 2.0 * inv_sqrt_q1 * (1 - liou[m1] * liou[m2w]) * prod_w
                if is_p[m1] and is_p[m2w]:
                    wrap_p += prod_w
                    wminus_p_val -= 2.0 * inv_sqrt_q1 * (1 - liou[m1] * liou[m2w]) * prod_w

        for m1 in c3_units:
            l1 = log_t[m1]
            if (n - m1) in c3_set:
                c3_diag += l1 * log_t[n - m1]
            m2w = (-q1 * m1) % n
            if m2w in c3_set:
                c3_wrap += l1 * log_t[m2w]

        assert c3_diag == 0.0, "C3 diagonal must be exact 0"
        assert wminus_p_val == 0.0, "w_- on primes must be exact 0"

        m_p_total = (1.0 + 1.0 / q1) * diag_p - 2.0 * inv_sqrt_q1 * wrap_p
        m_p_norm = m_p_total / (sn * n)
        wrap_p_norm = (-2.0 * inv_sqrt_q1 * wrap_p) / (sn * n)
        wrap_th = -2.0 * ((q1 - 1.0) ** 2) / ((q1 ** 1.5) * (q1 - 2.0))
        f_q1_th = 1.0 + 1.0 / q1 + wrap_th
        c3_moll_val = -2.0 * inv_sqrt_q1 * c3_wrap
        wminus_lam_rel = abs(wminus_lam_diff) / ((1.0 + 1.0 / q1) * diag_lam)

        out["held_out"][n] = {
            "q1": q1,
            "w_emp": w_emp,
            "w_pred": w_pred,
            "k_q1_resid": k_q1_resid,
            "k2_emp": k2_emp,
            "k2_th": k2_th,
            "f_q1_emp": m_p_norm,
            "f_q1_th": f_q1_th,
            "wrap_emp": wrap_p_norm,
            "wrap_th": wrap_th,
            "c3_moll": c3_moll_val,
            "wminus_lam_rel": wminus_lam_rel,
        }
        print(
            f"  N={n} (q1={q1:2d}): weighted wrap={w_emp:.4f} (pred {w_pred:.4f}, k=q1 res={k_q1_resid:.4f}), "
            f"k2={k2_emp:.4f} (th {k2_th:.4f})"
        )
        print(
            f"    Unweighted F(q1)={m_p_norm:+.5f} (th {f_q1_th:+.5f}), "
            f"Wrap/(SN)={wrap_p_norm:+.5f} (th {wrap_th:+.5f}), C3_leak={c3_moll_val:+.1f}, w-_lam_rel={wminus_lam_rel:.5f}"
        )

    # 5D. Landau totient constant cap C_Landau < 2: direct character enum on P_3#, P_4#, held-out sqfree 2||N, and r=100
    for r_pr, pr_n in ((3, 30), (4, 210)):
        _, _, conds = build_character_group(pr_n, tables)
        # Active squarefree divisors d | pr_n with (d, q(chi)) == 1
        facs_pr = [p for p, _ in tables.factorize(pr_n)]
        sqf_d = [1]
        for p in facs_pr:
            sqf_d += [d * p for d in sqf_d]
        enum_avg = sum(
            sum(1.0 / d for d in sqf_d if math.gcd(d, q) == 1) for q in conds
        ) / len(conds)
        form_avg = 1.5
        for p in facs_pr:
            if p > 2:
                form_avg *= 1.0 + 1.0 / (p * (p - 1))
        assert abs(enum_avg - form_avg) < 1e-13, f"Landau formula mismatch at P_{r_pr}#"
        out["landau"][f"P_{r_pr}#"] = form_avg

    for n in HELD_OUT:
        facs = tables.factorize(n)
        if n % 4 == 2 and all(e == 1 for _, e in facs):
            val = 1.5
            for p, _ in facs:
                if p > 2:
                    val *= 1.0 + 1.0 / (p * (p - 1))
            assert val < C_LANDAU_REF < 2.0
            out["landau"][f"N={n}"] = val

    # Primorial r = 100
    val_100 = 1.5
    for p in tables.primes[1:100]:
        val_100 *= 1.0 + 1.0 / (p * (p - 1))
    assert val_100 < C_LANDAU_REF < 2.0
    out["landau"]["P_100#"] = val_100
    out["landau"]["C_Landau"] = C_LANDAU_REF
    print(
        f"  [PASS] Landau totient cap: P_3#={out['landau']['P_3#']:.6f}, P_4#={out['landau']['P_4#']:.6f}, "
        + ", ".join(f"{k}={v:.6f}" for k, v in out["landau"].items() if k.startswith("N="))
        + f", P_100#={val_100:.7f} < C_Landau={C_LANDAU_REF:.7f} < 2.0"
    )
    return out


def suite_6_conductor_shells_and_parity_audit(tables: ArithmeticTables) -> dict:
    print("\n=== SUITE 6: Conductor-N Shells (2||N vs 4|N), 2^k 3-Adic Calibration & w_-/w_evil Audit ===")
    out: dict[str, dict] = {"shells": {}, "pow2": {}, "parity_heldout": {}, "parity_odd": {}}
    lam = tables.lam
    is_p = tables.is_prime
    liou = tables.liou
    log_t = tables.log_t

    # 6A. Held-out conductor-N shell dichotomy (T-P5, I-P5a)
    for n in HELD_OUT:
        facs = tables.factorize(n)
        phi_n = tables.phi(n)
        phi_s = tables.phi_star(n)
        sn = tables.singular_series(n)
        cop = tables.coprime_mask(n)
        pp_items = [(m, lam[m]) for m in range(2, n) if cop[m] and lam[m] > 0.0]

        if n % 4 == 2:
            assert phi_s == 0
            # Verify mod (N/2) zero wrap-around on odd units: m + n == 0 (mod N/2) <=> m + n = N
            half = n // 2
            s_full_n = sum(
                lam[m] * lam[n - m] / math.sqrt(m * (n - m))
                for m, _ in pp_items
                if cop[n - m] and lam[n - m] > 0.0
            )
            buckets_h: dict[int, float] = {}
            for m, fm in pp_items:
                r = m % half
                buckets_h[r] = buckets_h.get(r, 0.0) + fm / math.sqrt(m)
            s_mod_half = sum(v * buckets_h.get((half - r) % half, 0.0) for r, v in buckets_h.items())
            assert abs(s_full_n - s_mod_half) < 1e-11, f"2||N mod(N/2) zero-wrap failed at N={n}"
            t_prim_emp = 0.0
            t_prim_th = 0.0
            zero_gb_shift_err = 0.0
            print(f"  N={n} (2||N): phi*=0, T_prim=0, mod(N/2) zero-wrap diff={abs(s_full_n-s_mod_half):.2e}")
        else:
            assert n % 4 == 0 and phi_s > 0
            # Verify exact phi*(N)/phi(N) product formula (I-P5a)
            frac_th = 0.5
            for p, e in facs:
                if p > 2:
                    frac_th *= (p - 2.0) / (p - 1.0) if e == 1 else (p - 1.0) / p
            assert abs(phi_s / phi_n - frac_th) < 1e-14
            t_prim_emp = t_prim_exact_dual(n, pp_items, tables, sigma=0.5)
            t_prim_th = t_prim_asymptotic_4div(n, tables)
            # Verify exact 0-GB shift equals -(phi*(N)/phi(N)) * S_N^(N)
            s_n_only = sum(
                lam[m] * lam[n - m] / math.sqrt(m * (n - m))
                for m, _ in pp_items
                if cop[n - m] and lam[n - m] > 0.0
            )
            # Exact algebraic check: in Mobius telescoping, coefficient of m+n=N is sum_{r|N} mu(r)*phi(N/r)/phi(N) = phi*(N)/phi(N)
            zero_gb_shift_err = abs(
                sum(
                    tables.mu[r] * tables.phi(n // r) / phi_n
                    for r in _sqf_divisors(facs)
                )
                - phi_s / phi_n
            )
            assert zero_gb_shift_err < 1e-14
            diff_over_s = abs(t_prim_emp - t_prim_th) / sn
            print(
                f"  N={n} (4|N): phi*={phi_s} (frac={phi_s/phi_n:.5f}), "
                f"T_prim={t_prim_emp:+.5f} vs closed-form {t_prim_th:+.5f} "
                f"(|diff|/S={diff_over_s:.4f}), 0-GB shift=-{(phi_s/phi_n)*s_n_only:.4f}"
            )
        out["shells"][n] = {
            "phi_star": phi_s,
            "phi_frac": phi_s / phi_n,
            "t_prim_emp": t_prim_emp,
            "t_prim_th": t_prim_th,
            "diff_over_s": abs(t_prim_emp - t_prim_th) / sn,
        }

    # 6B. N = 2^k 3-adic doubling 1x/2x/4x calibration & composite N=12 positive counterexample
    asin13 = math.asin(1.0 / 3.0)
    print(
        f"  2^k 3-adic doubling calibration (theory 1/N: {-asin13:.4f}, 1/phi: {-2*asin13:.4f}, 1/phi*: {-4*asin13:.4f} * S):"
    )
    for k in (10, 12, 14):
        nk = 1 << k
        sn = tables.singular_series(nk)
        s_n = sum(lam[m] * lam[nk - m] / math.sqrt(m * (nk - m)) for m in range(1, nk, 2) if lam[m] > 0 and lam[nk - m] > 0)
        s_h = sum(lam[m] * lam[nk // 2 - m] / math.sqrt(m * (nk // 2 - m)) for m in range(1, nk // 2, 2) if lam[m] > 0 and lam[nk // 2 - m] > 0)
        s_3h = sum(lam[m] * lam[3 * nk // 2 - m] / math.sqrt(m * (3 * nk // 2 - m)) for m in range(nk // 2 + 1, nk, 2) if lam[m] > 0 and lam[3 * nk // 2 - m] > 0)
        # Per-phi*(2^k) = S_N - S_{N/2} - S_{3N/2}; per-phi(2^k) = 1/2 of that; per-N = 1/4 of that
        per_phistar = (s_n - s_h - s_3h) / sn
        per_phi = 0.5 * per_phistar
        per_n = 0.25 * per_phistar
        out["pow2"][nk] = {"s_3h_over_s": s_3h / sn, "per_n": per_n, "per_phi": per_phi, "per_phistar": per_phistar}
        print(
            f"    2^{k:2d}={nk:5d}: S_{{3N/2}}/S={s_3h/sn:.4f} (th 4*asin(1/3)={4*asin13:.4f}), "
            f"T/S [1/N, 1/phi, 1/phi*] = [{per_n:+.4f}, {per_phi:+.4f}, {per_phistar:+.4f}]"
        )
    # Composite 12 | N positive counterexample (N = 12)
    cop12 = tables.coprime_mask(12)
    pp12 = [(m, lam[m]) for m in range(2, 12) if cop12[m] and lam[m] > 0.0]
    t12_emp = t_prim_exact_dual(12, pp12, tables, sigma=0.5)
    t12_th = t_prim_asymptotic_4div(12, tables)
    assert t12_emp > 0.0 and t12_th > 0.0
    out["n12_counterexample"] = {"emp": t12_emp, "th": t12_th}
    print(f"    Composite 4|N counterexample N=12: T_prim_emp={t12_emp:+.5f} > 0, closed-form={t12_th:+.5f} > 0")

    # 6C. Bilinear w_- / w_evil / f_sel audit across all 4 held-out centers & 5 odd controls (attack.md A-4)
    def bilinear_audit(n: int, compute_t2: bool = True) -> dict[str, float]:
        phi_n = tables.phi(n)
        cop = tables.coprime_mask(n)
        # Density-matched sieve weight nu(m) = (N / phi(N)) * 1_{(m,N)=1, m >= 2}
        # Pure float arithmetic (zero per-item complex allocations)
        dens = n / phi_n
        d2 = dens * dens
        sum_liou = 0
        cnt_m2 = 0
        p0_u = p0_l = p0_p = p0_fsel = p0_lam = 0.0
        p2_ur = p2_ui = p2_lr = p2_li = p2_pr = p2_pi = p2_fr = p2_fi = p2_vr = p2_vi = 0.0
        g0_uu = g0_ll = g0_pl = g0_pp = g0_fsel = g0_lam = 0.0
        g2_uur = g2_uui = g2_llr = g2_lli = g2_plr = g2_pli = g2_ppr = g2_ppi = g2_fr = g2_fi = g2_vr = g2_vi = 0.0
        rp_cnt = 0
        sqrt_fn = math.sqrt
        cos_fn = math.cos
        sin_fn = math.sin
        half = n // 2
        liou_a = liou
        isp_a = is_p
        lam_a = lam
        log_a = log_t

        for m in range(2, half + 1):
            if not cop[m]:
                continue
            k = n - m
            if not cop[k]:
                continue
            is_mid = m == k
            lm_l = liou_a[m]
            lk_l = liou_a[k]
            ip_m = isp_a[m]
            ip_k = isp_a[k]
            vn_m = lam_a[m]
            vn_k = lam_a[k]
            inv_sm = 1.0 / sqrt_fn(m)

            if is_mid:
                sum_liou += lm_l
                cnt_m2 += 1
                if ip_m:
                    rp_cnt += 1
                fs_m = (1.0 + lm_l) * dens
                p0_u += dens * inv_sm
                p0_l += (lm_l * dens) * inv_sm
                if ip_m:
                    p0_p += dens * inv_sm
                p0_fsel += fs_m * inv_sm
                if vn_m:
                    p0_lam += vn_m * inv_sm
                w0 = inv_sm * inv_sm
                g0_uu += d2 * w0
                g0_ll += (d2 * lm_l * lm_l) * w0
                if ip_m:
                    g0_pl += (2.0 * d2 * lm_l) * w0
                    g0_pp += d2 * w0
                g0_fsel += (fs_m * fs_m) * w0
                if vn_m:
                    g0_lam += (vn_m * vn_m) * w0
                if compute_t2:
                    ang_m = -2.0 * log_a[m]
                    mr = inv_sm * cos_fn(ang_m)
                    mi = inv_sm * sin_fn(ang_m)
                    p2_ur += dens * mr
                    p2_ui += dens * mi
                    p2_lr += (lm_l * dens) * mr
                    p2_li += (lm_l * dens) * mi
                    if ip_m:
                        p2_pr += dens * mr
                        p2_pi += dens * mi
                    p2_fr += fs_m * mr
                    p2_fi += fs_m * mi
                    if vn_m:
                        p2_vr += vn_m * mr
                        p2_vi += vn_m * mi
                    wr = mr * mr - mi * mi
                    wi = 2.0 * mr * mi
                    g2_uur += d2 * wr
                    g2_uui += d2 * wi
                    g2_llr += d2 * wr
                    g2_lli += d2 * wi
                    if ip_m:
                        g2_plr += (2.0 * d2 * lm_l) * wr
                        g2_pli += (2.0 * d2 * lm_l) * wi
                        g2_ppr += d2 * wr
                        g2_ppi += d2 * wi
                    g2_fr += (fs_m * fs_m) * wr
                    g2_fi += (fs_m * fs_m) * wi
                    if vn_m:
                        g2_vr += (vn_m * vn_m) * wr
                        g2_vi += (vn_m * vn_m) * wi
            else:
                sum_liou += lm_l + lk_l
                cnt_m2 += 2
                if ip_m and ip_k:
                    rp_cnt += 2
                inv_sk = 1.0 / sqrt_fn(k)
                fs_m = (1.0 + lm_l) * dens
                fs_k = (1.0 + lk_l) * dens
                p0_u += dens * (inv_sm + inv_sk)
                p0_l += dens * (lm_l * inv_sm + lk_l * inv_sk)
                if ip_m:
                    p0_p += dens * inv_sm
                if ip_k:
                    p0_p += dens * inv_sk
                p0_fsel += fs_m * inv_sm + fs_k * inv_sk
                if vn_m:
                    p0_lam += vn_m * inv_sm
                if vn_k:
                    p0_lam += vn_k * inv_sk

                w0 = 2.0 * inv_sm * inv_sk
                g0_uu += d2 * w0
                ll_prod = lm_l * lk_l
                g0_ll += (d2 * ll_prod) * w0
                pl_c = (lk_l if ip_m else 0) + (lm_l if ip_k else 0)
                if pl_c:
                    g0_pl += (d2 * pl_c) * w0
                if ip_m and ip_k:
                    g0_pp += d2 * w0
                if fs_m and fs_k:
                    g0_fsel += (fs_m * fs_k) * w0
                if vn_m and vn_k:
                    g0_lam += (vn_m * vn_k) * w0

                if compute_t2:
                    ang_m = -2.0 * log_a[m]
                    ang_k = -2.0 * log_a[k]
                    mr, mi = inv_sm * cos_fn(ang_m), inv_sm * sin_fn(ang_m)
                    kr, ki = inv_sk * cos_fn(ang_k), inv_sk * sin_fn(ang_k)
                    p2_ur += dens * (mr + kr)
                    p2_ui += dens * (mi + ki)
                    p2_lr += dens * (lm_l * mr + lk_l * kr)
                    p2_li += dens * (lm_l * mi + lk_l * ki)
                    if ip_m:
                        p2_pr += dens * mr
                        p2_pi += dens * mi
                    if ip_k:
                        p2_pr += dens * kr
                        p2_pi += dens * ki
                    if fs_m:
                        p2_fr += fs_m * mr
                        p2_fi += fs_m * mi
                    if fs_k:
                        p2_fr += fs_k * kr
                        p2_fi += fs_k * ki
                    if vn_m:
                        p2_vr += vn_m * mr
                        p2_vi += vn_m * mi
                    if vn_k:
                        p2_vr += vn_k * kr
                        p2_vi += vn_k * ki

                    wr = 2.0 * (mr * kr - mi * ki)
                    wi = 2.0 * (mr * ki + mi * kr)
                    g2_uur += d2 * wr
                    g2_uui += d2 * wi
                    g2_llr += (d2 * ll_prod) * wr
                    g2_lli += (d2 * ll_prod) * wi
                    if pl_c:
                        g2_plr += (d2 * pl_c) * wr
                        g2_pli += (d2 * pl_c) * wi
                    if ip_m and ip_k:
                        g2_ppr += d2 * wr
                        g2_ppi += d2 * wi
                    if fs_m and fs_k:
                        fmk = fs_m * fs_k
                        g2_fr += fmk * wr
                        g2_fi += fmk * wi
                    if vn_m and vn_k:
                        vmk = vn_m * vn_k
                        g2_vr += vmk * wr
                        g2_vi += vmk * wi

        if cop[n - 1] and lam_a[n - 1] > 0.0:
            vne = lam_a[n - 1]
            inv_se = 1.0 / sqrt_fn(n - 1)
            p0_lam += vne * inv_se
            if compute_t2:
                ang_e = -2.0 * log_a[n - 1]
                p2_vr += vne * inv_se * cos_fn(ang_e)
                p2_vi += vne * inv_se * sin_fn(ang_e)

        j0_lam = g0_lam - (p0_lam * p0_lam) / phi_n
        j0_wminus = (g0_uu - g0_ll) - (p0_u * p0_u - p0_l * p0_l) / phi_n
        j0_wevil = (g0_uu + g0_pl + g0_pp) - (p0_u * p0_u + 2.0 * p0_p * p0_l + p0_p * p0_p) / phi_n
        j0_fsel = g0_fsel - (p0_fsel * p0_fsel) / phi_n

        if compute_t2:
            inv_phi = 1.0 / phi_n
            j2_lam = math.hypot(g2_vr - (p2_vr * p2_vr - p2_vi * p2_vi) * inv_phi, g2_vi - 2.0 * p2_vr * p2_vi * inv_phi)
            p2u_sr, p2u_si = p2_ur * p2_ur - p2_ui * p2_ui, 2.0 * p2_ur * p2_ui
            p2l_sr, p2l_si = p2_lr * p2_lr - p2_li * p2_li, 2.0 * p2_lr * p2_li
            p2p_sr, p2p_si = p2_pr * p2_pr - p2_pi * p2_pi, 2.0 * p2_pr * p2_pi
            p2pl_r, p2pl_i = 2.0 * (p2_pr * p2_lr - p2_pi * p2_li), 2.0 * (p2_pr * p2_li + p2_pi * p2_lr)
            p2f_sr, p2f_si = p2_fr * p2_fr - p2_fi * p2_fi, 2.0 * p2_fr * p2_fi
            j2_wminus = math.hypot((g2_uur - g2_llr) - (p2u_sr - p2l_sr) * inv_phi, (g2_uui - g2_lli) - (p2u_si - p2l_si) * inv_phi)
            j2_wevil = math.hypot((g2_uur + g2_plr + g2_ppr) - (p2u_sr + p2pl_r + p2p_sr) * inv_phi, (g2_uui + g2_pli + g2_ppi) - (p2u_si + p2pl_i + p2p_si) * inv_phi)
            j2_fsel = math.hypot(g2_fr - p2f_sr * inv_phi, g2_fi - p2f_si * inv_phi)
        else:
            j2_lam = j2_wminus = j2_wevil = j2_fsel = 0.0

        return {
            "r_p": rp_cnt,
            "E_liou": sum_liou / cnt_m2 if cnt_m2 else 0.0,
            "j0_lam": j0_lam,
            "j0_wminus": j0_wminus,
            "j0_wevil": j0_wevil,
            "j0_fsel": j0_fsel,
            "j2_lam": j2_lam,
            "j2_wminus": j2_wminus,
            "j2_wevil": j2_wevil,
            "j2_fsel": j2_fsel,
        }

    print("  Bilinear w_- / w_evil / f_sel audit (density-matched nu=(N/phi(N))*1_{coprime,m>=2}):")
    for n in HELD_OUT:
        a = bilinear_audit(n, compute_t2=True)
        out["parity_heldout"][n] = a
        print(
            f"    N={n}: r_P={a['r_p']:4d}, E[liou]={a['E_liou']:+.4f}, "
            f"J_np(1/2,0) [Lam, w-, wevil, fsel]=[{a['j0_lam']:+.2f}, {a['j0_wminus']:+.2f}, {a['j0_wevil']:+.2f}, {a['j0_fsel']:+.2f}], "
            f"|J_ph,np(1/2,2)|=[{a['j2_lam']:.2f}, {a['j2_wminus']:.2f}, {a['j2_wevil']:.2f}, {a['j2_fsel']:.2f}]"
        )
    for n in ODD_CONTROLS:
        a = bilinear_audit(n, compute_t2=False)
        out["parity_odd"][n] = a
        print(
            f"    odd N={n:4d}: r_P={a['r_p']:2d}, E[liou]={a['E_liou']:+.4f}, "
            f"J_np(1/2,0) [Lam, w-, wevil, fsel]=[{a['j0_lam']:+.2f}, {a['j0_wminus']:+.2f}, {a['j0_wevil']:+.2f}, {a['j0_fsel']:+.2f}]"
        )
    return out


def _sqf_divisors(facs: list[tuple[int, int]]) -> list[int]:
    out = [1]
    for p, _ in facs:
        out += [r * p for r in out]
    return out


def suite_7_failure_injections(
    tables: ArithmeticTables,
    zeros60: list[float],
    suite2_res: dict,
    suite3_res: dict,
    suite5_res: dict,
    suite6_res: dict,
) -> dict[str, str]:
    print("\n=== SUITE 7: Four Mandatory Failure Injections (FI-1..FI-4) ===")
    verdicts: dict[str, str] = {}

    # FI-1: Drop chi(-1) inside character sum on N=128 + false "negativity => r_P > 0" on odd control 1001
    units, chars, _ = build_character_group(128, tables)
    lam_items = [(u, tables.lam[u]) for u in units if tables.lam[u] > 0.0]
    corrupted_unsigned = sum(
        abs(sum(fm * chi[m] / math.sqrt(m) for m, fm in lam_items)) ** 2 for chi in chars
    ) / len(chars)
    true_signed = sum(
        chi[127].real * abs(sum(fm * chi[m] / math.sqrt(m) for m, fm in lam_items)) ** 2 for chi in chars
    ) / len(chars)
    fi1_orth_err = abs(corrupted_unsigned - true_signed)
    odd_1001_q = suite2_res["odd"][1001]["Q_half"]
    odd_1001_rp = suite2_res["odd"][1001]["r_p"]
    assert fi1_orth_err > 5.0 and odd_1001_q < -0.2 and odd_1001_rp == 0
    verdicts["FI-1"] = f"CAUGHT (drop chi(-1) err={fi1_orth_err:.2f} >> 1e-10; odd N=1001 Q={odd_1001_q:+.4f}<0 with r_P=0)"
    print(f"  [PASS] FI-1: {verdicts['FI-1']}")

    # FI-2: Non-rigid jitter breaks GUE invariance (>0.1 >> 1e-12) AND naive shift tau_naive degrades flip vs Stirling tau_flip
    z30 = zeros60[:30]
    sp0, f0, k0, r0 = raw_gue_difference_invariants(z30)
    z30_jitter = [g + (0.25 if i % 2 == 0 else -0.25) for i, g in enumerate(z30)]
    spj, fj, kj, rj = raw_gue_difference_invariants(z30_jitter)
    jitter_drift = max(max(abs(a - b) for a, b in zip(sp0, spj)), abs(f0 - fj), abs(k0 - kj), abs(r0 - rj))
    worst_naive_r = max(suite3_res[n]["r_w2_naive"] for n in HELD_OUT)
    best_flip_r = max(suite3_res[n]["r_w2_flip"] for n in HELD_OUT)
    assert jitter_drift > 0.4 and worst_naive_r > -0.990 and best_flip_r < -0.990
    verdicts["FI-2"] = (
        f"CAUGHT (jitter GUE drift={jitter_drift:.3f} >> 1e-12; "
        f"naive shift fails r<-0.990 with r={worst_naive_r:.5f} vs Stirling flip r={best_flip_r:.5f})"
    )
    print(f"  [PASS] FI-2: {verdicts['FI-2']}")

    # FI-3: False zero-wrap-around / positivity hypothesis at M = q1(N) on q1=3 targets & C3
    q1_3_targets = [n for n in HELD_OUT if suite5_res["held_out"][n]["q1"] == 3]
    assert len(q1_3_targets) == 3
    for n in q1_3_targets:
        assert suite5_res["held_out"][n]["f_q1_emp"] < -0.15
        assert abs(suite5_res["held_out"][n]["wrap_emp"]) > 1.4
        assert suite5_res["held_out"][n]["c3_moll"] < -1000.0
    verdicts["FI-3"] = (
        f"CAUGHT (all {len(q1_3_targets)} q1=3 held-outs flip negative F_emp in "
        f"[{min(suite5_res['held_out'][n]['f_q1_emp'] for n in q1_3_targets):+.4f}, "
        f"{max(suite5_res['held_out'][n]['f_q1_emp'] for n in q1_3_targets):+.4f}], "
        f"C3 leaks {suite5_res['held_out'][104134]['c3_moll']:+.1f})"
    )
    print(f"  [PASS] FI-3: {verdicts['FI-3']}")

    # FI-4: Naive phi*>0 on 2||N, missing 3-adic doubling on 2^k, and false universal T_prim<0 on 4|N (N=12)
    assert tables.phi_star(104134) == 0 and tables.phi_star(154770) == 0
    s3h_16384 = suite6_res["pow2"][16384]["s_3h_over_s"]
    wrong_no_doubling = 2.0 * math.asin(1.0 / 3.0)
    t12_emp = suite6_res["n12_counterexample"]["emp"]
    assert abs(s3h_16384 - wrong_no_doubling) > 0.45 and t12_emp > 0.05
    verdicts["FI-4"] = (
        f"CAUGHT (phi*(104134)=phi*(154770)=0; 2^14 S_3h/S={s3h_16384:.4f} rejects "
        f"no-doubling {wrong_no_doubling:.4f}; N=12 T_prim={t12_emp:+.4f}>0)"
    )
    print(f"  [PASS] FI-4: {verdicts['FI-4']}")
    return verdicts


# ============================================================================
# Unblinded Frozen Prediction Scorecard (Zero Moved Goalposts)
# ============================================================================

def evaluate_frozen_scorecard(
    tables: ArithmeticTables,
    s1: dict,
    s2: dict,
    s3: dict,
    s4: dict,
    s5: dict,
    s6: dict,
) -> list[tuple[str, str, str]]:
    print("\n=== UNBLINDED FROZEN PREDICTION SCORECARD (target.md / attack.md / invent.md) ===")
    rows: list[tuple[str, str, str]] = []

    def rec(pid: str, passed: bool, detail: str) -> None:
        status = "PASS" if passed else "MISS"
        rows.append((pid, status, detail))
        print(f"  [{status}] {pid}: {detail}")

    # --- target.md T-P1..T-P5 ---
    tp1_ok = True
    tp1_notes = []
    for n in HELD_OUT:
        d = s2["held_out"][n]
        all_neg = all(q < 0.0 for q in d["real_axis"].values())
        band_lo = 0.85 * d["rho_asymp_half"]
        band_hi = 1.15 * d["rho_asymp_half"]
        in_band = band_lo <= d["ratio_half"] <= band_hi and d["ratio_half"] < 0.91
        c3_inv = 0.20 <= d["t0_p_over_c3"] <= 0.85
        ok_n = all_neg and in_band and c3_inv
        tp1_ok = tp1_ok and ok_n
        tp1_notes.append(f"{n}:neg={all_neg},S/E0={d['ratio_half']:.3f} in [{band_lo:.3f},{band_hi:.3f}],P/C3={d['t0_p_over_c3']:.3f}")
    rec("T-P1", tp1_ok, "; ".join(tp1_notes))

    tp2_ok = True
    tp2_notes = []
    for n in HELD_OUT:
        d = s2["held_out"][n]
        s_np_1, rat_1, _ = d["zl35_lam"][1]
        t1_ok = s_np_1 < 0.0 and rat_1 < 0.45
        t45_ok = all(abs(d["zl35_lam"][t][2]) <= 5.0 * d["noise_scale"] for t in (4, 5))
        tp2_ok = tp2_ok and t1_ok and t45_ok
        tp2_notes.append(f"{n}:t1_rat={rat_1:.3f},t45_max/sig={max(abs(d['zl35_lam'][t][2]) for t in (4,5))/d['noise_scale']:.2f}")
    rec("T-P2", tp2_ok, "; ".join(tp2_notes))

    tp3_ok = True
    tp3_notes = []
    for n in HELD_OUT:
        d = s5["held_out"][n]
        ok_n = abs(d["w_emp"] - d["w_pred"]) <= 0.08 and d["k_q1_resid"] < 0.05
        tp3_ok = tp3_ok and ok_n
        tp3_notes.append(f"{n}(q1={d['q1']}):w={d['w_emp']:.4f} vs {d['w_pred']:.4f},res={d['k_q1_resid']:.4f}")
    rec("T-P3", tp3_ok, "; ".join(tp3_notes))

    tp4_ok = True
    tp4_notes = []
    for n in HELD_OUT:
        d = s3[n]
        ok_n = (
            d["raw_drift45"] < 1e-12
            and d["r_w2_flip"] < -0.990
            and d["r_wm_flip"] < -0.990
            and d["r_w2_flip"] < d["r_w2_naive"]
            and d["r_wm_flip"] < d["r_wm_naive"]
        )
        tp4_ok = tp4_ok and ok_n
        tp4_notes.append(f"{n}:rW2={d['r_w2_flip']:.5f}<{d['r_w2_naive']:.5f},rWm={d['r_wm_flip']:.5f}")
    rec("T-P4", tp4_ok, "; ".join(tp4_notes))

    tp5_ok = True
    tp5_notes = []
    for n in HELD_OUT:
        d = s6["shells"][n]
        if n % 4 == 2:
            ok_n = d["phi_star"] == 0 and d["t_prim_emp"] == 0.0
        else:
            ok_n = d["phi_star"] > 0 and d["diff_over_s"] < 0.25
        tp5_ok = tp5_ok and ok_n
        tp5_notes.append(f"{n}:phi*={d['phi_star']},|diff|/S={d['diff_over_s']:.4f}")
    rec("T-P5", tp5_ok, "; ".join(tp5_notes))

    # --- attack.md Table + A-1..A-4 ---
    # Frozen Table analytical bounds:
    # 104134: phi*=0, q1=3, rho_asymp in [0.5185, 0.5193]
    # 203776: phi*=50432, q1=3, rho_asymp ~ 0.51850
    # 132068: phi*>0, q1=3, rho_asymp in [0.5185, 0.5215]
    # 154770: phi*=0, q1=13, rho_asymp ~ 0.76631
    d104 = s2["held_out"][104134]
    d203 = s2["held_out"][203776]
    d132 = s2["held_out"][132068]
    d154 = s2["held_out"][154770]
    a_tbl_104 = (d104["phi_star"] == 0 and d104["q1"] == 3 and 0.5185 <= d104["rho_asymp_half"] <= 0.5193 and d104["real_axis"][0.5] < 0)
    a_tbl_203 = (d203["phi_star"] == 50432 and d203["q1"] == 3 and abs(d203["rho_asymp_half"] - 0.51850) < 0.001 and d203["real_axis"][0.5] < 0)
    a_tbl_132 = (d132["phi_star"] > 0 and d132["q1"] == 3 and 0.5185 <= d132["rho_asymp_half"] <= 0.5215 and d132["real_axis"][0.5] < 0)
    a_tbl_154 = (d154["phi_star"] == 0 and d154["q1"] == 13 and abs(d154["rho_asymp_half"] - 0.76631) < 0.001 and d154["real_axis"][0.5] < 0)
    rec(
        "A-Table",
        a_tbl_104 and a_tbl_203 and a_tbl_132 and a_tbl_154,
        f"104134:rho={d104['rho_asymp_half']:.5f}({'OK' if a_tbl_104 else 'MISS'}), "
        f"203776:phi*={d203['phi_star']},rho={d203['rho_asymp_half']:.5f}({'OK' if a_tbl_203 else 'MISS'}), "
        f"132068:rho={d132['rho_asymp_half']:.5f}({'OK' if a_tbl_132 else 'MISS'}), "
        f"154770:rho={d154['rho_asymp_half']:.5f}({'OK' if a_tbl_154 else 'MISS'})",
    )

    a1_ok = s1["max_err_mod"] < 1e-10 and s1["max_err_phase"] < 1e-10 and s1["max_err_denom"] < 1e-10
    rec("A-1", a1_ok, f"max_err_mod={s1['max_err_mod']:.2e}, max_err_phase={s1['max_err_phase']:.2e}")

    # A-2: phase_ratio tracks phase_th across t=1..5 (within 40% relative or clear growth) & mod collapses at t=1,2
    a2_ok = True
    a2_notes = []
    for n in HELD_OUT:
        oh = s2["held_out"][n]["off_half"]
        phase_grows = oh[5]["phase_ratio"] > 5.0 * oh[1]["phase_ratio"]
        # Check t=5 phase_ratio within 35% of phase_th
        ph_track = 0.65 <= oh[5]["phase_ratio"] / oh[5]["phase_th"] <= 1.35
        mod_small_t1 = oh[1]["mod_ratio"] < 0.45
        ok_n = phase_grows and ph_track and mod_small_t1
        a2_ok = a2_ok and ok_n
        a2_notes.append(f"{n}:ph(5)={oh[5]['phase_ratio']:.2f}/th={oh[5]['phase_th']:.2f},mod(1)={oh[1]['mod_ratio']:.3f}")
    rec("A-2", a2_ok, "; ".join(a2_notes))

    # A-3: 30 zeros, all 12 cases (4 N x 3 m) rotate by 180 +/- 10 deg (i.e. |abs(angle)-180| <= 10)
    a3_ok = True
    a3_notes = []
    for n in HELD_OUT:
        d = s3[n]
        errs = [abs(abs(d["angles_m"][m]) - 180.0) for m in (0, 1, 2)]
        ok_n = d["raw_drift30"] < 1e-12 and max(errs) <= 10.0
        a3_ok = a3_ok and ok_n
        a3_notes.append(f"{n}:max|180-ang|={max(errs):.2f}°")
    rec("A-3", a3_ok, "; ".join(a3_notes))

    # A-4: w_-, w_evil, f_sel all strictly negative at (1/2, 0) & Theta(1) at (1/2, 2) on all 4 held-outs
    a4_ok = True
    a4_notes = []
    for n in HELD_OUT:
        a = s6["parity_heldout"][n]
        ok_n = a["j0_wminus"] < 0.0 and a["j0_wevil"] < 0.0 and a["j0_fsel"] < 0.0 and a["j2_wminus"] > 0.5 and a["j2_wevil"] > 0.5
        a4_ok = a4_ok and ok_n
        a4_notes.append(f"{n}:w-={a['j0_wminus']:+.2f},wev={a['j0_wevil']:+.2f},fs={a['j0_fsel']:+.2f}")
    rec("A-4", a4_ok, "; ".join(a4_notes))

    # --- invent.md I-P1..I-P5 ---
    ip1_ok = True
    ip1_notes = []
    for n in HELD_OUT:
        d = s2["held_out"][n]
        kap = d["kappa"]
        pr = d["profiles"]
        q50_th = (kap - 1.0) * (n / d["phi"]) / math.log(n)
        c1 = pr["delta_0.50"]["Q_lam"] < 0.0 and abs(pr["delta_0.50"]["Q_lam"] - q50_th) / abs(q50_th) <= 0.15
        c2 = pr["delta_0.20"]["Q_lam"] > 0.0 and abs(pr["delta_0.20"]["np_frac"] - (1.0 - 0.40 / kap)) <= 0.08
        s_a1 = (pr["alpha_1"]["Q_lam"] > 0.0) == (kap * 1.2 > 1.0)
        s_a2 = (pr["alpha_2"]["Q_lam"] > 0.0) == (kap * (10.0 / 7.0) > 1.0)
        s_a3 = pr["alpha_3"]["Q_lam"] > 0.0
        c4 = all(pr[k]["Q_c3"] < 0.0 for k in pr) and all(pr[k]["wminus_lam_rel"] < 0.03 for k in pr)
        ok_n = c1 and c2 and s_a1 and s_a2 and s_a3 and c4
        ip1_ok = ip1_ok and ok_n
        ip1_notes.append(f"{n}:c1={c1},c2={c2},a123={s_a1 and s_a2 and s_a3},c4={c4}")
    rec("I-P1", ip1_ok, "; ".join(ip1_notes))

    ip2_ok = True
    ip2_notes = []
    for n in HELD_OUT:
        d = s2["held_out"][n]
        c1 = (
            d["zl35_t0_c3_q"] < d["zl35_t0_p_q"] < 0.0
            and abs(d["t0_p_over_c3"] - d["t0_pred"]) <= 0.10
        )
        c2 = 0.55 <= d["med_p_c3"] <= 1.55 and 0.70 <= d["t5_p_c3"] <= 1.35
        ok_n = c1 and c2
        ip2_ok = ip2_ok and ok_n
        ip2_notes.append(f"{n}:t0={d['t0_p_over_c3']:.3f}(th {d['t0_pred']:.3f}),med={d['med_p_c3']:.3f},t5={d['t5_p_c3']:.3f}")
    rec("I-P2", ip2_ok, "; ".join(ip2_notes))

    ip3_ok = True
    ip3_notes = []
    for n in HELD_OUT:
        d3 = s3[n]
        d4 = s4["held_out"][n]
        c1 = (
            d3["w_zero_rel"] < 1e-11
            and d3["w_flip_ratio"] <= -0.85
            and d3["max_d_gue"] < 3.0e-3
            and d3["raw_sp_tw"] < 5.0e-6
        )
        lim_b = 0.015 if n % 3 != 0 else 0.08
        c2 = d4["unfolded_req"] < lim_b and d4["sup_dprime"] < 0.04
        ok_n = c1 and c2
        ip3_ok = ip3_ok and ok_n
        ip3_notes.append(f"{n}:A_dGUE={d3['max_d_gue']:.2e},flip={d3['w_flip_ratio']:.2f},B_disp={d4['unfolded_req']:.4f}<{lim_b}")
    rec("I-P3", ip3_ok, "; ".join(ip3_notes))

    ip4_ok = True
    ip4_notes = []
    for n in HELD_OUT:
        d = s5["held_out"][n]
        c2 = abs(d["f_q1_emp"] - d["f_q1_th"]) <= 0.04 and abs(d["wrap_emp"] - d["wrap_th"]) <= 0.04
        if d["q1"] == 3:
            c2 = c2 and (-0.25 <= d["f_q1_emp"] <= -0.16)
        else:
            c2 = c2 and (d["f_q1_emp"] > 0.0)
        c3 = d["c3_moll"] < 0.0 and d["wminus_lam_rel"] < 0.015
        ok_n = c2 and c3
        ip4_ok = ip4_ok and ok_n
        ip4_notes.append(f"{n}(q1={d['q1']}):F={d['f_q1_emp']:+.4f}(th {d['f_q1_th']:+.4f}),W={d['wrap_emp']:+.4f}(th {d['wrap_th']:+.4f})")
    rec("I-P4", ip4_ok, "; ".join(ip4_notes))

    ip5_ok = True
    ip5_notes = []
    for n in HELD_OUT:
        d = s6["shells"][n]
        ok_n = (d["phi_star"] == 0) if (n % 4 == 2) else (d["phi_star"] > 0)
        ip5_ok = ip5_ok and ok_n
        ip5_notes.append(f"{n}:phi*={d['phi_star']}")
    landau_ok = all(v < C_LANDAU_REF < 2.0 for k, v in s5["landau"].items() if k != "C_Landau")
    ip5_ok = ip5_ok and landau_ok
    rec("I-P5", ip5_ok, "; ".join(ip5_notes) + f"; Landau<{C_LANDAU_REF:.6f}<2.0={landau_ok}")

    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 24 Independent Replay & Finite Production Certificate")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc peak heap tracking")
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.tracemalloc:
        tracemalloc.start()

    print("Wave 24 Independent Blind Replay (g-zl35-signed-phase-ratio-gue-shift-wall)")
    print("Honesty boundary: Fixed-even 1+1 and Selberg w_- remain UNPROVED / UNBROKEN.\n")

    t_marks = [time.perf_counter()]
    tables = ArithmeticTables(MAX_N)
    t_marks.append(time.perf_counter())
    s1 = suite_1_character_orthogonality_and_gamma(tables)
    t_marks.append(time.perf_counter())
    s2 = suite_2_heldout_zl35_and_profiles(tables)
    t_marks.append(time.perf_counter())

    zeros60, max_z_res, max_im_res, n_high = compute_certified_zeta_zeros(60)
    assert max_z_res < 1e-11 and max_im_res < 1e-11
    print(
        f"\n[CERT] First 60 Riemann zeta zeros Backlund-certified: "
        f"gamma_1={zeros60[0]:.9f}, gamma_60={zeros60[-1]:.9f}, "
        f"N(T_high)={n_high:.6f}, max|Z|={max_z_res:.2e}, max|Im|={max_im_res:.2e}"
    )
    t_marks.append(time.perf_counter())

    s3 = suite_3_gue_adversary_a(zeros60)
    t_marks.append(time.perf_counter())
    s4 = suite_4_dirichlet_adversary_b(tables, s2)
    t_marks.append(time.perf_counter())
    s5 = suite_5_mollifier_and_landau(tables, s2["c3_cache"])
    t_marks.append(time.perf_counter())
    s6 = suite_6_conductor_shells_and_parity_audit(tables)
    t_marks.append(time.perf_counter())
    s7 = suite_7_failure_injections(tables, zeros60, s2, s3, s5, s6)
    t_marks.append(time.perf_counter())

    scorecard = evaluate_frozen_scorecard(tables, s1, s2, s3, s4, s5, s6)
    n_pass = sum(1 for _, st, _ in scorecard if st == "PASS")
    n_miss = sum(1 for _, st, _ in scorecard if st == "MISS")

    elapsed = time.perf_counter() - t0
    phase_names = ("sieve", "S1", "S2", "zeta60", "S3", "S4", "S5", "S6", "S7")
    phase_str = ", ".join(f"{nm}={t_marks[i+1]-t_marks[i]:.2f}s" for i, nm in enumerate(phase_names))
    vmhwm_kib = read_vmhwm_kib()
    vmhwm_str = f"{vmhwm_kib / 1024.0:.2f} MiB ({vmhwm_kib} KiB)" if vmhwm_kib is not None else "unavailable"
    tm_str = ""
    if args.tracemalloc:
        cur_b, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        tm_str = f" | tracemalloc peak={peak_b / (1024.0 * 1024.0):.2f} MiB"

    print(
        f"\n=== SUMMARY ===\n"
        f"Unconditional certificates & FI-1..FI-4: ALL PASS\n"
        f"Unblinded frozen predictions: {n_pass} PASS, {n_miss} MISS (out of {len(scorecard)})\n"
        f"Phase breakdown: {phase_str}\n"
        f"Wall time: {elapsed:.2f} s | Linux VmHWM peak RSS: {vmhwm_str}{tm_str}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
